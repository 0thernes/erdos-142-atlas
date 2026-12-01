"""Negative controls for the release site's evidence and internal link checks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest
from unittest.mock import patch

from assemble_pages import check_links
import live_status


class PagesTests(unittest.TestCase):
    def test_public_credit_and_evidence(self):
        import build_site
        from synthesis import WORKSTREAMS

        page = build_site.current_status_html()
        self.assertIn("multi-AI research collaboration", build_site.CREDIT)
        self.assertNotIn("Opus", build_site.CREDIT)
        for name, _, sources in WORKSTREAMS:
            with self.subTest(workstream=name):
                self.assertIn(name, page)
                for _, path in sources:
                    self.assertIn(build_site.file_url(path), page)
        self.assertIn("research-synthesis", page)
        self.assertIn("DeepSeek", page)
        self.assertIn("43 and 44", page)
        self.assertIn("B050", page)

    def test_missing_companion_and_anchor_are_rejected(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "index.html").write_text("", encoding="utf-8")
            pages = {"index.html": '<a href="diagrams.html#pipeline">Diagram</a>'}
            with self.assertRaisesRegex(SystemExit, "missing deployed file"):
                check_links(root, pages)
            (root / "diagrams.html").write_text("<h2 id='wrong'>Pipeline</h2>", encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "missing anchor"):
                check_links(root, pages)
            (root / "diagrams.html").write_text("<h2 id='pipeline'>Pipeline</h2>", encoding="utf-8")
            check_links(root, pages)

    def test_sat_inventory_cannot_mark_missing_or_failed_replay_verified(self):
        with TemporaryDirectory() as temp, patch.object(live_status, "ROOT", Path(temp)):
            base = Path(temp) / "grok-dossier"
            (base / "certs").mkdir(parents=True)
            (base / "certs/inventory.tsv").write_bytes(b"id\tclaim\nSAT312\tfinite bounds, 2 cases\n")
            self.assertEqual(live_status.cake_lpr_count(), (0, 2))
            journal = base / "lab/verified_sat/results.jsonl"
            journal.parent.mkdir(parents=True)
            valid = {"k": 3, "N": 9, "threshold": 6, "claimed_r": 5, "cnf_sha256_match": True,
                     "drup_sha256_match": True, "drat_trim": "VERIFIED", "cake_lpr": "s VERIFIED UNSAT",
                     "lrat_sha256": "a" * 64}
            bad = dict(valid, N=8, drup_sha256_match=False)
            journal.write_text(json.dumps(valid) + "\n" + json.dumps(bad), encoding="utf-8")
            self.assertEqual(live_status.cake_lpr_count(), (1, 2))
            journal.write_text(json.dumps(valid) + "\n" + json.dumps(valid), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Duplicate SAT receipt"):
                live_status.cake_lpr_count()


if __name__ == "__main__":
    unittest.main()
