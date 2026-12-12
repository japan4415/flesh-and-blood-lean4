"""Build and smoke-test the public Linux bundle in Release Build."""

import argparse
import hashlib
import json
import platform
import shutil
import subprocess
import tarfile
from pathlib import Path
from tempfile import TemporaryDirectory

import check
from duel_parity import FIXTURES

ARCHIVE = "fab-linux-x86_64.tar.gz"
SERVER = "fab-env-server"
FORMATS = ("silver_age", "classic_constructed")
BINARIES = ("fab", SERVER)
PAYLOAD = (*BINARIES, "NOTICE", *(f"cards_{fmt}.json" for fmt in FORMATS))
MEMBERS = (*PAYLOAD, "version.json", "SHA256SUMS")
WASM = ("fab.js", "fab.wasm")
ASSETS = (ARCHIVE, "version.json", *WASM)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def sums(root, names):
    return "".join(f"{digest(root / name)}  {name}\n" for name in names)


def catalog(server, fmt):
    return subprocess.check_output(
        [server, "--export-cards", "--format", fmt], timeout=60
    )


def package(out):
    out.mkdir()
    for name in WASM:
        shutil.copyfile(Path(".lake/wasm/output") / name, out / name)
    with TemporaryDirectory() as temp:
        root = Path(temp)
        shutil.copyfile("NOTICE", root / "NOTICE")
        for name in BINARIES:
            src = "fab-wasm" if name == "fab" else name
            shutil.copy(Path(".lake/build/bin") / src, root / name)
        formats = {}
        for fmt in FORMATS:
            source = Path("data/normalized") / (fmt.replace("_", "-") + "-cards.json")
            metadata = json.loads(source.read_bytes())
            filename = f"cards_{fmt}.json"
            (root / filename).write_bytes(catalog(root / SERVER, fmt))
            formats[fmt] = {
                "catalog": filename,
                "source_commit": metadata["source_commit"],
                "effective_date": metadata["effective_date"],
            }
        version = {
            "commit": subprocess.check_output(
                ["git", "rev-parse", "HEAD"], text=True
            ).strip(),
            "toolchain": Path("lean-toolchain").read_text().strip(),
            "platform": "linux-x86_64",
            "formats": formats,
            "sha256": {name: digest(root / name) for name in PAYLOAD}
            | {name: digest(out / name) for name in WASM},
        }
        (root / "version.json").write_text(json.dumps(version, indent=2) + "\n")
        shutil.copyfile(root / "version.json", out / "version.json")
        (root / "SHA256SUMS").write_text(sums(root, MEMBERS[:-1]))
        with tarfile.open(out / ARCHIVE, "w:gz", compresslevel=6) as tar:
            for name in MEMBERS:
                info = tarfile.TarInfo(name)
                info.mode = 0o755 if name in BINARIES else 0o644
                info.size = (root / name).stat().st_size
                with (root / name).open("rb") as stream:
                    tar.addfile(info, stream)
    (out / "SHA256SUMS").write_text(sums(out, ASSETS))


def extract(archive, root):
    with tarfile.open(archive, "r:gz") as tar:
        if sorted(tar.getnames()) != sorted(MEMBERS):
            raise ValueError("unexpected release members")
        for item in tar.getmembers():
            mode = 0o755 if item.name in BINARIES else 0o644
            if not item.isfile() or item.mode != mode:
                raise ValueError("invalid release member type or permissions")
        tar.extractall(root, filter="data")
    for name in MEMBERS:
        with (root / name).open("rb") as stream:
            check.inspect(name, stream)
    if (root / "SHA256SUMS").read_text() != sums(root, MEMBERS[:-1]):
        raise ValueError("payload checksum mismatch")


def play(server, fixture):
    fmt = fixture.name
    hero, *equip = fixture.equipment.split()
    cards = fixture.cards.split() * fixture.copies
    pool = equip + cards + fixture.extras.split()
    result = subprocess.check_output(
        [server, "--validate-deck", fmt, hero, *pool], timeout=60
    )
    if result.strip() != b"ok":
        raise ValueError(f"{fmt}: deck validation failed")
    deck = {"hero": hero, "equip": equip, "deck": cards, "pool": pool}
    commands = [
        {"cmd": "ping"},
        {
            "cmd": "register_matchup",
            "matchup_id": 1,
            "deck0": deck,
            "deck1": deck,
            "config": {"format": fmt},
        },
        {"cmd": "reset", "slot": 0, "matchup_id": 1, "seed": 42},
        {"cmd": "step", "slot": 0, "action_idx": 0},
        {"cmd": "quit"},
    ]
    output = subprocess.check_output(
        [server],
        cwd=server.parent,
        timeout=60,
        text=True,
        input="".join(json.dumps(cmd) + "\n" for cmd in commands),
    )
    replies = [json.loads(line) for line in output.splitlines()]
    if len(replies) != len(commands) or not all(r.get("ok") for r in replies):
        raise ValueError(f"{fmt}: server rejected command")
    ping, _, start, step, _ = replies
    if (
        not ping["pong"]
        or start["num_actions"] < 1
        or step["decisions"] != start["decisions"] + 1
    ):
        raise ValueError(f"{fmt}: no progress")


def verify(out):
    if platform.machine() != "x86_64" or shutil.which("lean") or shutil.which("lake"):
        raise RuntimeError("verify in the clean x86-64 container")
    if (out / "SHA256SUMS").read_text() != sums(out, ASSETS):
        raise ValueError("release checksum mismatch")
    with TemporaryDirectory() as temp, TemporaryDirectory() as isolated:
        root = Path(temp)
        extract(out / ARCHIVE, root)
        version = (root / "version.json").read_bytes()
        if version != (out / "version.json").read_bytes() or json.loads(version)[
            "sha256"
        ] != {name: digest(root / name) for name in PAYLOAD} | {
            name: digest(out / name) for name in WASM
        }:
            raise ValueError("inconsistent version metadata")
        pack = subprocess.check_output(
            [root / "fab", *map(str, (0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 0, 1, 0, 0, 1))],
            timeout=60,
        )
        if len(pack.splitlines()) != 16 or not all(
            line.startswith(b"WTR_") for line in pack.splitlines()
        ):
            raise ValueError("invalid WTR pack")
        server = (root / SERVER).rename(Path(isolated) / SERVER)
        for fixture in FIXTURES:
            if (
                catalog(server, fixture.name)
                != (root / f"cards_{fixture.name}.json").read_bytes()
            ):
                raise ValueError("catalog mismatch")
            play(server, fixture)
            print(f"{fixture.name}: catalog, deck and step OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=["package", "verify"])
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    (package if args.command == "package" else verify)(args.directory)
