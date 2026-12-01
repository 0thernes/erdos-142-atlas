"""Negative controls for the release site's evidence and internal link checks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest
from unittest.mock import patch

from assemble_pages import check_links
import live_status


class PagesTests(unittest.TestCase):
    def test_all_pages_have_a_keyboard_shortcut_past_navigation(self):
        import build_site

        main, _, _ = build_site.build()
        for name, html in {"index.html": main, **build_site.companion_pages()}.items():
            with self.subTest(page=name):
                self.assertLess(html.index('href="#page-heading"'), html.index('<nav aria-label="Site">'))
                self.assertIn('<h1 id="page-heading" tabindex="-1">', html)

    def test_public_credit_and_evidence(self):
        import build_site

        page, _, _ = build_site.build()
        self.assertIn("multi-AI", build_site.CREDIT)
        self.assertNotIn("Opus", build_site.CREDIT)
        register = json.loads((build_site.ROOT / "grok-dossier/pages/contributors.json").read_bytes())
        for lane in register["lanes"]:
            self.assertIn(lane["name"], page)
        for mark in ("research-synthesis", "DeepSeek", "B050"):
            self.assertIn(mark, page)

    def test_missing_companion_and_anchor_are_rejected(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "index.html").write_text('<a href="diagrams.html#pipeline">Diagram</a>', encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "missing deployed file"):
                check_links(root)
            (root / "diagrams.html").write_text("<h2 id='wrong'>Pipeline</h2>", encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "missing anchor"):
                check_links(root)
            (root / "diagrams.html").write_text("<h2 id='pipeline'>Pipeline</h2>", encoding="utf-8")
            self.assertEqual(check_links(root), (2, 1, 0))

    def test_nested_white_paper_assets_are_checked(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            pack = root / "white-paper"
            pack.mkdir()
            (pack / "paper.html").write_text('<img src="figure.png">', encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "missing deployed file"):
                check_links(root)

    def test_current_repository_sources_are_checked_without_network(self):
        with TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            page = root / "index.html"
            page.write_text('<a href="https://github.com/0thernes/erdos-142-atlas/blob/main/a%20file.md">Source</a>', encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "missing repository source"):
                check_links(root, root)
            (root / "a file.md").touch()
            self.assertEqual(check_links(root, root), (1, 0, 1))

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
