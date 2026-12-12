import io
import json
import os
import subprocess
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path

import check


def tar_bytes(entries):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tar:
        for name, data in entries.items():
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tar.addfile(info, io.BytesIO(data))
    return buf.getvalue()


class Checks(unittest.TestCase):
    def test_selection(self):
        for path in (
            "Fab/Rules/Setup.lean",
            "data/normalized/test.json",
            "lake-manifest.json",
            ".github/workflows/checks.yml",
            "scripts/constructed-catalog.mjs",
        ):
            self.assertEqual(check.targets([path]), {"engine", "ai", "kodachi"})
        for path in (
            "FabBridge/Main.lean",
            "ai/uv.lock",
            "ai/cloudflare/package-lock.json",
        ):
            self.assertEqual(check.targets([path]), {"ai"})
        self.assertEqual(
            check.targets(
                ["kodachi/web/app.js", "kodachi/cloudflare/package-lock.json"]
            ),
            {"kodachi"},
        )
        self.assertEqual(
            check.targets(["ai/tests/x.py", "kodachi/web/app.js"]), {"ai", "kodachi"}
        )
        self.assertEqual(check.targets(["FabWasm.lean"]), {"engine", "kodachi"})
        self.assertFalse(check.targets(["docs/design.md"]))

    def test_git_intermediate_blob_and_lfs(self):
        with tempfile.TemporaryDirectory() as tmp:
            before = os.getcwd()
            os.chdir(tmp)
            try:

                def git(*args):
                    return (
                        subprocess.check_output(
                            [
                                "git",
                                "-c",
                                "user.name=test",
                                "-c",
                                "user.email=test@example.org",
                                *args,
                            ]
                        )
                        .strip()
                        .decode()
                    )

                git("init", "-q")
                git("commit", "--allow-empty", "-qm", "base")
                base = git("rev-parse", "HEAD")
                path = Path("safe.txt")
                path.write_text(
                    "version https://git-lfs.github.com/spec/v1\noid sha256:" + "0" * 64
                )
                git("add", ".")
                git("commit", "-qm", "pointer")
                path.write_text("clean")
                git("commit", "-qam", "remove pointer")
                with self.assertRaisesRegex(check.Blocked, "LFS"):
                    check.changes(base, "HEAD")
                self.assertEqual(check.changes("HEAD^", "HEAD"), {"safe.txt"})
            finally:
                os.chdir(before)

    def test_payloads(self):
        dummy_id = "dummy"
        game = json.dumps({"kifu_id": dummy_id, "actions": [0]}).encode()
        for name, data in [
            ("copy.txt", game),
            ("other.dat", b"PK\x03\x04"),
            ("checkpoints/x", b""),
            ("x.safetensors", b""),
            ("a", b"ghp_" + b"x" * 36),
            ("replays/1.json", b""),
            (next(iter(check.FIXTURES)), b"modified"),
        ]:
            with self.subTest(name=name), self.assertRaises(check.Blocked):
                check.inspect(name, io.BytesIO(data), image=True)

    def test_archives_and_whiteout(self):
        with tempfile.TemporaryDirectory() as tmp:
            wheel = Path(tmp) / "test.whl"
            with zipfile.ZipFile(wheel, "w") as z:
                z.writestr("package/model.pt", b"dummy")
            with self.assertRaises(check.Blocked):
                check.archive(wheel)
            tar = Path(tmp) / "output.tar"
            tar.write_bytes(tar_bytes({"replays/one.json": b"{}"}))
            with self.assertRaises(check.Blocked):
                check.archive(tar)
            for name in ("srv/ai/model.pt", "srv/ai/app.py"):
                tar.write_bytes(
                    tar_bytes(
                        {
                            "manifest.json": json.dumps(
                                [{"Config": "config", "Layers": ["a", "b"]}]
                            ).encode(),
                            "config": b"{}",
                            "a": tar_bytes({name: b"dummy"}),
                            "b": tar_bytes({"srv/ai/.wh.model.pt": b""}),
                        }
                    )
                )
                if name.endswith(".pt"):
                    with self.assertRaises(check.Blocked):
                        check.archive(tar, image=True)
                else:
                    check.archive(tar, image=True)


if __name__ == "__main__":
    unittest.main()
