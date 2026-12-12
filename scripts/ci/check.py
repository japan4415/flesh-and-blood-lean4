"""Select checks from raw Git objects and reject private files before distribution."""

import argparse
import hashlib
import io
import json
import re
import subprocess
import tarfile
import zipfile
from pathlib import Path, PurePosixPath

FIXTURES = {
    path: digest
    for digest, path in (
        row.split()
        for row in Path(__file__)
        .with_name("runtime-fixtures.sha256")
        .read_text()
        .splitlines()
    )
}
WEIGHTS = {
    ".pt",
    ".ptl",
    ".pth",
    ".ckpt",
    ".onnx",
    ".safetensors",
    ".bin",
    ".npy",
    ".npz",
    ".pickle",
    ".pkl",
    ".parquet",
    ".h5",
    ".gguf",
    ".tflite",
    ".joblib",
}
PRIVATE = {
    "runs",
    "replays",
    "kifu",
    "kifus",
    "checkpoints",
    "selfplay",
    "self-play",
    "self_play",
    "credentials",
    ".aws",
    ".git",
}
CREDENTIAL = re.compile(
    rb"-----BEGIN (?:[A-Z0-9 ]+ )?PRIVATE KEY-----|gh[pousr]_[A-Za-z0-9]{30,}|"
    rb"(?:AKIA|ASIA)(?![A-Z0-9]{9}EXAMPLE)[A-Z0-9]{16}|cfat_[a-zA-Z0-9_-]{25,}"
)
LIMIT = 4 * 1024 * 1024


class Blocked(ValueError):
    """Never include potentially sensitive file names or contents in CI diagnostics."""


def inspect(name, stream, *, image=False, source=False):
    path = PurePosixPath(name.replace("\\", "/"))
    lower = path.name.lower()
    if (
        path.is_absolute()
        or ".." in path.parts
        or PRIVATE.intersection(p.lower() for p in path.parts)
        or lower.startswith((".env", ".dev.vars", "credentials.json", "secrets.json"))
        or lower.endswith((".jsonl", ".ndjson", ".key", ".p12"))
    ):
        raise Blocked("private path")
    if lower.endswith(".pem") and lower != "cacert.pem":
        raise Blocked("PEM data")
    if image and str(path) in FIXTURES:
        if hashlib.file_digest(stream, "sha256").hexdigest() != FIXTURES[str(path)]:
            raise Blocked("modified runtime fixture")
        return
    if path.suffix.lower() in WEIGHTS:
        raise Blocked("model or training data")
    head = stream.read(4096)
    if head.startswith(b"version https://git-lfs.github.com/spec/"):
        raise Blocked("LFS pointer")
    if head.startswith(b"PK\x03\x04"):
        # The Python base image ships ensurepip and setuptools packaging samples.
        if (
            image
            and str(path).startswith("usr/local/lib/python3.13/")
            and lower.endswith((".whl", ".zip", ".egg"))
        ):
            payload = head + stream.read(LIMIT)
            if len(payload) > LIMIT:
                raise Blocked("oversized nested package")
            archive(io.BytesIO(payload))
            return
        raise Blocked("unexpected nested archive")
    if head.startswith((b"\x93NUMPY", b"PAR1", b"\x80\x02", b"\x80\x04", b"\x80\x05")):
        raise Blocked("serialized data or nested archive")
    if head[8:9] == b"{" and b'"data_offsets"' in head and b'"dtype"' in head:
        raise Blocked("tensor data")
    if source and b"\0" in head:
        raise Blocked("binary source file")
    if (
        image
        and str(path).startswith(("usr/", "lib/"))
        and path.suffix not in {".json", ".csv", ".pem"}
    ):
        return
    data = head + stream.read(LIMIT)
    if source and len(data) > LIMIT:
        raise Blocked("oversized source file")
    if CREDENTIAL.search(data):
        raise Blocked("credential")
    if re.search(rb'"kifu_id"\s*:\s*"[^"]+"', data) and re.search(
        rb'"actions"\s*:\s*\[', data
    ):
        raise Blocked("saved game")


def archive(file, *, image=False):
    if not image and zipfile.is_zipfile(file):
        with zipfile.ZipFile(file) as z:
            for member in z.infolist():
                if not member.is_dir():
                    with z.open(member) as stream:
                        inspect(member.filename, stream)
        return
    with tarfile.open(file, mode="r:*") as tar:
        if not image:
            inspect_tar(tar, image=False)
            return
        # docker save records every layer, including files hidden by later whiteouts.
        manifests = json.load(tar.extractfile("manifest.json"))
        if not manifests:
            raise Blocked("empty image")
        for manifest in manifests:
            inspect("config.json", tar.extractfile(manifest["Config"]))
            if not manifest["Layers"]:
                raise Blocked("missing layers")
            for name in manifest["Layers"]:
                with tarfile.open(fileobj=tar.extractfile(name), mode="r|*") as layer:
                    inspect_tar(layer, image=True)


def inspect_tar(tar, *, image):
    for member in tar:
        if member.isfile():
            if (
                image
                and member.size == 0
                and PurePosixPath(member.name).name.startswith(".wh.")
            ):
                continue
            inspect(member.name, tar.extractfile(member), image=image)
        elif not image and not member.isdir():
            raise Blocked("unexpected archive entry")


def git(*args):
    return subprocess.check_output(["git", *args])


def changes(base, head):
    # Inspect each revision, including files added and deleted within the same PR.
    commits = git("rev-list", f"{base}..{head}").decode().splitlines()
    seen = set()
    paths = set()
    for commit in commits:
        records = git(
            "diff-tree",
            "--root",
            "-m",
            "-r",
            "--raw",
            "--no-abbrev",
            "--no-commit-id",
            "--no-renames",
            "-z",
            commit,
        ).split(b"\0")
        for meta, raw in zip(records[::2], records[1::2]):
            path = raw.decode()
            paths.add(path)
            _, mode, _, oid, status = meta.split()
            if status == b"D" or (path, oid) in seen:
                continue
            if mode not in (b"100644", b"100755"):
                raise Blocked("unexpected Git entry")
            seen.add((path, oid))
            if int(git("cat-file", "-s", oid)) > LIMIT:
                raise Blocked("oversized Git blob")
            inspect(path, io.BytesIO(git("cat-file", "blob", oid)), source=True)
    return paths


def targets(paths):
    jobs = set()
    for path in paths:
        if path.startswith(("ai/", "FabBridge/")) or path == "FabBridge.lean":
            jobs.add("ai")
        elif path == "FabWasm.lean":
            jobs.update(("engine", "kodachi"))
        elif path.startswith(("cloudflare/", "web/")):
            jobs.add("kodachi")
        elif not (
            path.startswith("docs/") or path in {"README.md", "NOTICE", "LICENSE"}
        ):
            jobs.update(("engine", "ai", "kodachi"))
    return jobs


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--git", nargs=2, metavar=("BASE", "HEAD"))
    parser.add_argument("--image", type=Path)
    parser.add_argument("files", nargs="*", type=Path)
    args = parser.parse_args()
    if args.git:
        jobs = targets(changes(*args.git))
        for name in ("engine", "ai", "kodachi"):
            print(f"{name}={str(name in jobs).lower()}")
    if args.image:
        archive(args.image, image=True)
    for file in args.files:
        if file.is_dir():
            for item in file.rglob("*"):
                if item.is_symlink():
                    raise Blocked("unexpected output symlink")
                if item.is_file():
                    with item.open("rb") as stream:
                        inspect(item.relative_to(file).as_posix(), stream)
            continue
        if file.suffix in {".zip", ".whl", ".gz", ".tar"}:
            archive(file)
        else:
            with file.open("rb") as stream:
                inspect(file.name, stream)
