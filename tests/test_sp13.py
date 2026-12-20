"""Regression tests for the SP-13 evidence checks. No compiler or network required."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_sp13 as audit


class StudyChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bundle = audit.snapshot(audit.STUDY)
        cls.source = cls.bundle["Probe.lean"]
        cls.record = json.loads(cls.bundle["verification.json"])
        cls.finite = json.loads(cls.bundle["finite.json"])

    def test_compatibility_uses_the_requested_compiler(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            pin = work / "lean-toolchain"
            pin.write_bytes(self.bundle["lean-toolchain"])
            with patch.object(audit, "run", return_value="Lean (version 4.35.0, old)") as run:
                with self.assertRaisesRegex(Exception, "Wrong Lean version"):
                    audit.compile_proof(work, "4.37.1")
                run.assert_called_once_with(work, "lean", "--version")
            self.assertEqual(pin.read_bytes(), b"leanprover/lean4:v4.37.1\n")
            self.assertEqual(audit.snapshot(audit.STUDY), self.bundle)

    def test_reference(self):
        audit.check_receipt(self.record, self.source)
        audit.check_counts(self.finite)

    def test_receipt_mutations(self):
        def change(data, path, value):
            for key in path[:-1]:
                data = data[key]
            data[path[-1]] = value

        for path, value in [
            (["source_sha256"], "0" * 64),
            (["targets", 4], "Probe.distinguish"),
            (["checks", 1, "text"], self.record["checks"][1]["text"].replace(
                "Quot.sound", "newAxiom", 1)),
            (["checks", 2, "exit"], 1),
            (["checks", 3, "tool"], "leanchecker"),
            (["checks", 5, "text"], "accepted 1 declarations"),
            (["checks", 7, "text"], "Checked 1872 declarations with no errors"),
            (["checks", 8, "exit"], 0),
            (["checks", 9, "text"], "TooFew.lean:1:1: error: unexpected token"),
            (["checks", 10, "variant_sha256"], "1" * 64),
        ]:
            with self.subTest(path=path):
                mutated = deepcopy(self.record)
                change(mutated, path, value)
                with self.assertRaises(ValueError):
                    audit.check_receipt(mutated, self.source)

    def test_printed_table(self):
        tex = self.bundle["Probe.tex"].decode()
        audit.check_table(tex, self.finite)
        with self.assertRaisesRegex(ValueError, "Printed state table"):
            audit.check_table(tex.replace("4&5&15&762", "4&5&15&763"), self.finite)

    def test_rehashed_change_still_needs_review(self):
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            for name, raw in self.bundle.items():
                (work / name).write_bytes(raw)
            original = self.bundle["Probe.lean"]
            changed = original + b"\n"
            (work / "Probe.lean").write_bytes(changed)
            (work / "SHA256SUMS").write_bytes(self.bundle["SHA256SUMS"].replace(
                audit.sha(original).encode(), audit.sha(changed).encode()))
            with self.assertRaisesRegex(ValueError, "reviewed edition"):
                audit.snapshot(work)

    def test_count_mutations(self):
        for field in ("width", "lower", "residuals", "live_masks", "raw", "D"):
            with self.subTest(field=field):
                data = deepcopy(self.finite)
                data["automata"][0][field] = 100
                with self.assertRaises(ValueError):
                    audit.check_counts(data)
        data = deepcopy(self.finite)
        data["automata"][1] = data["automata"][0]
        with self.assertRaises(ValueError):
            audit.check_counts(data)

    def test_incomplete_duplicate_and_unexpected_manifest_rows(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, raw in self.bundle.items():
                (root / name).write_bytes(raw)
            manifest = root / "SHA256SUMS"
            rows = manifest.read_bytes().splitlines(keepends=True)
            for bad in [rows[1:], rows + rows[:1], rows + [b"0  ../bad\n"]]:
                manifest.write_bytes(b"".join(bad))
                with self.assertRaises(ValueError):
                    audit.snapshot(root)
            manifest.write_bytes(self.bundle["SHA256SUMS"])
            (root / "Probe.lean").write_bytes(self.source + b"\n")
            with self.assertRaisesRegex(ValueError, "Hash mismatch"):
                audit.snapshot(root)

    def test_no_stale_outputs_or_in_place_updates(self):
        def fake_enumeration(folder, *args):
            self.assertNotEqual(folder, audit.STUDY)
            for name in ("finite.json", "verification.json", "Probe.pdf"):
                self.assertFalse((folder / name).exists())
            (folder / "finite.json").write_text("{}", encoding="ascii")

        with patch.object(audit, "run", side_effect=fake_enumeration):
            with self.assertRaisesRegex(ValueError, "Fresh enumeration"):
                audit.replay(audit.STUDY)
        self.assertEqual(audit.snapshot(audit.STUDY), self.bundle)


if __name__ == "__main__":
    unittest.main()
