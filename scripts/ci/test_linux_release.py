"""Reject unsafe bundles before executing their contents."""

import io
import tarfile
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import check
from linux_release import BINARIES, MEMBERS, extract


class BundleTests(unittest.TestCase):
    def unpack(self, names=MEMBERS, *, mode=0o755, link=False, data=b"test"):
        with TemporaryDirectory() as temp:
            archive = Path(temp) / "test.tar.gz"
            with tarfile.open(archive, "w:gz") as tar:
                for name in names:
                    entry = tarfile.TarInfo(name)
                    entry.mode = mode if name in BINARIES else 0o644
                    if link and name == "fab":
                        entry.type = tarfile.SYMTYPE
                        entry.linkname = "NOTICE"
                    else:
                        entry.size = len(data)
                    tar.addfile(entry, io.BytesIO(data))
            extract(archive, Path(temp) / "out")

    def test_exact_members(self):
        for names in (
            MEMBERS[:-1],
            (*MEMBERS, "fab"),
            (*MEMBERS, "model.pt"),
            ("../fab", *MEMBERS[1:]),
        ):
            with (
                self.subTest(names=names),
                self.assertRaisesRegex(ValueError, "unexpected release members"),
            ):
                self.unpack(names)

    def test_permissions_and_links(self):
        with self.assertRaisesRegex(ValueError, "permissions"):
            self.unpack(mode=0o644)
        with self.assertRaisesRegex(ValueError, "member type"):
            self.unpack(link=True)

    def test_checksum(self):
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.unpack()

    def test_private_content_under_allowed_name(self):
        for data in (
            b"\x93NUMPY",
            b'{"kifu_' + b'id":"test","actions":[]}',
            b"cfat_" + b"x" * 30,
        ):
            with self.assertRaises(check.Blocked):
                self.unpack(data=data)
