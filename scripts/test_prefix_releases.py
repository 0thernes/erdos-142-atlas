"""Negative controls for check_prefix_releases.py. Never edit the working studies."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
import zipfile

import check_prefix_releases as checks


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.base = Path(scratch.name)
        self.folder = self.base / "strict_quarter"
        src = checks.ROOT / "lab" / self.folder.name
        shutil.copytree(src, self.folder, ignore=shutil.ignore_patterns("tmp*", "*.olean"))
        self.pins = json.loads(checks.PINS.read_text(encoding="utf8"))["files"][self.folder.name]

    def reject(self, message):
        with self.assertRaisesRegex(ValueError, message):
            checks.check_study(self.folder, self.pins, False)

    def test_source_edit(self):
        (self.folder / "Audit.lean").write_bytes(b"-- removed statement\n")
        self.reject("source hash")

    def test_extra_source(self):
        (self.folder / "Extra.lean").touch()
        self.reject("inventory")

    def test_paper_edit(self):
        (self.folder / "StrictQuarter.tex").write_bytes(b"")
        self.reject("paper changed")

    def test_dependency(self):
        path = self.folder / "replay.txt"
        path.write_bytes(path.read_bytes().replace(b"propext", b"sorryAx", 1))
        self.reject("unexpected dependency")

    def test_target(self):
        path = self.folder / "replay.txt"
        path.write_bytes(path.read_bytes().replace(b"all_finite_competitors", b"weaker_target"))
        self.reject("missing or duplicate")

    def test_archive(self):
        path = self.base / "bad.zip"
        with zipfile.ZipFile(path, "w") as archive:
            archive.writestr("extra", b"unlisted")
            archive.writestr("SHA256SUMS.txt", b"")
        with self.assertRaisesRegex(ValueError, "ZIP digest"):
            checks.check_archive(path, {"sha256": "0" * 64}, self.base)
        with self.assertRaisesRegex(ValueError, "incomplete or duplicate"):
            checks.check_archive(path, {"sha256": checks.digest(path.read_bytes())}, self.base)


if __name__ == "__main__":
    unittest.main()
