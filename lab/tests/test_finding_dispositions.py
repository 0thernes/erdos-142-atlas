"""Check issue-register review counts and their local evidence links."""
import importlib.util
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest


SCRIPT = Path(__file__).resolve().parents[2] / "grok-dossier/tools/make_open_issues.py"
spec = importlib.util.spec_from_file_location("atlas_open_issues", SCRIPT)
issues = importlib.util.module_from_spec(spec)
spec.loader.exec_module(issues)


class FindingDispositions(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name) / "repo"
        self.root.mkdir()
        (self.root / "result.md").write_text("# Proof\n")
        (self.root.parent / "outside.md").write_text("other project")
        self.source = [{"id": f"A{i}", "status": status} for i, status in enumerate(
            ("open", "open", "open", "open", "unknown", "fixed"))]

    def row(self, i=0, status="fixed", evidence="result.md"):
        return {"id": f"A{i}", "disposition": status, "evidence": evidence, "reason": "Checked the witness."}

    def test_only_source_open_rows_contribute_to_the_four_counts(self):
        rows = [self.row(0), self.row(1, "partial"), self.row(2, "open"), self.row(4), self.row(5)]
        counts, details = issues.disposition_summary(self.source, rows, self.root)
        self.assertEqual(dict(counts), {"fixed": 1, "partial": 1, "open": 1, "unreviewed": 1})
        self.assertEqual(len(details), 5)
        self.assertIn("| A4 | unknown | fixed |", details[3])

    def test_disposition_ids_and_canonical_evidence_are_unique(self):
        for rows in ([self.row(), self.row()], [self.row(99)], [self.row(evidence="result.md;./result.md")]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                issues.disposition_summary(self.source, rows, self.root)
        with self.assertRaisesRegex(ValueError, "Duplicate finding ID"):
            issues.disposition_summary(self.source + [self.source[0]], [], self.root)
        _, details = issues.disposition_summary(self.source, [self.row(evidence="result.md#proof")], self.root)
        self.assertIn("(<../result.md#proof>)", details[0])

    def test_evidence_must_resolve_to_a_file_inside_this_repository(self):
        for evidence in ("", "missing.md", ".", "../outside.md", str(self.root / "result.md"),
                         "C:/outside.md", "//server/share/paper.md", "result.md;"):
            with self.subTest(evidence=evidence), self.assertRaises(ValueError):
                issues.disposition_summary(self.source, [self.row(evidence=evidence)], self.root)
        alias = self.root / "other-project"
        try:
            alias.symlink_to(self.root.parent, target_is_directory=True)
        except OSError:
            return  # Creating symlinks can require privileges on Windows.
        with self.assertRaisesRegex(ValueError, "out-of-repository"):
            issues.disposition_summary(self.source, [self.row(evidence="other-project/outside.md")], self.root)
