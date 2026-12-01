"""Regression tests for the one-time 1 December errata command."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "apply_errata_2026-12-01.py"
WRONG = b"5,562,969,916,959,121,616,496,435,146,481"
RIGHT = f"{27**11:,}".encode("ascii")
OLD_TIME = 1_000_000_000


class ErrataReplayTests(unittest.TestCase):
    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.root = Path(workspace.name)
        (self.root / "scripts").mkdir()
        self.command = self.root / "scripts" / SCRIPT.name
        shutil.copyfile(SCRIPT, self.command)

    def replay(self):
        return subprocess.check_output(
            [sys.executable, "-B", str(self.command)], cwd=self.root, text=True
        )

    def test_decimal_repair_preserves_archives_correct_files_and_second_run(self):
        registry = self.root / "BOUND_ZOO.csv"
        registry.write_bytes(b'NTB11,"27^11 = ' + WRONG + b'"\r\n')
        correct = self.root / "CLAIMS.md"
        correct.write_bytes(b"| NTB11 | 27^11 = " + RIGHT + b" |\r\n")
        archive = self.root / "ARCHIVED_ERRATA.md"
        original = b"From 27^11 = " + WRONG + b" to 27^11 = " + RIGHT + b"\r\n"
        archive.write_bytes(original)
        for path in (correct, archive):
            os.utime(path, (OLD_TIME, OLD_TIME))

        self.assertIn("replacements=1, files=1", self.replay())
        self.assertEqual(registry.read_bytes(), b'NTB11,"27^11 = ' + RIGHT + b'"\r\n')
        self.assertEqual(archive.read_bytes(), original)
        self.assertEqual(correct.stat().st_mtime, OLD_TIME)
        self.assertEqual(archive.stat().st_mtime, OLD_TIME)

        os.utime(registry, (OLD_TIME, OLD_TIME))
        self.assertIn("replacements=0, files=0", self.replay())
        self.assertEqual(registry.stat().st_mtime, OLD_TIME)

    def test_digest_and_historical_register_updates_are_idempotent(self):
        folder = self.root / "google-ai-search"
        folder.mkdir()
        digest = folder / "DIGEST.md"
        digest.write_bytes(b"the integer-dimension ripple, mixed-radix grids\r\n")
        findings = self.root / "FINDINGS.tsv"
        header = "id\tclass\tzone\tfinding\tevidence\tnext\tstatus\tlabel\r\n"
        old = ("GA06\tblindspot\tWeird\tThe integer-dimension ripple psi(sqrt(log N)) "
               "(rounding the optimal Behrend dimension to an integer) is not tested "
               "anywhere in the atlas.\tgoogle-ai-search/IDEAS.md A3\tcompute Behrend "
               "residuals vs sqrt(log N) mod 1\topen\tspeculation\r\n")
        other = "GA13\tissue\tWeird\tLater audited result\tGR103\tStudy the cases\topen\tderived\r\n"
        findings.write_bytes((header + old + other).encode("utf-8"))

        self.assertIn("replacements=2, files=2", self.replay())
        updated = findings.read_bytes()
        fields = updated.decode("utf-8").splitlines()[1].split("\t")
        self.assertEqual(fields[6:], ["refuted", "derived"])
        self.assertTrue(updated.endswith(other.encode("utf-8")))
        self.assertEqual(digest.read_bytes().count(b"GR97/98"), 1)
        for path in (findings, digest):
            os.utime(path, (OLD_TIME, OLD_TIME))
        self.assertIn("replacements=0, files=0", self.replay())
        self.assertEqual(findings.read_bytes(), updated)
        self.assertEqual(findings.stat().st_mtime, OLD_TIME)
        self.assertEqual(digest.stat().st_mtime, OLD_TIME)
