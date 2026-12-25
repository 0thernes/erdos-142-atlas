"""Negative controls for the release site's evidence and internal link checks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest
from unittest.mock import patch

from assemble_pages import check_links
import live_status


class PagesTests(unittest.TestCase):
    def test_release_navigation_works_before_the_next_tag(self):
        import build_site

        # The working version can change before a release is published.
        with patch.object(build_site, "atlas_version", return_value="77.88.99"):
            main, _, _ = build_site.build()
            pages = {"index.html": main, **build_site.companion_pages()}
        repo = build_site.REPO_URL
        for name, html in pages.items():
            with self.subTest(page=name):
                self.assertIn(f'<a href="{repo}/releases/latest">Latest release</a>', html)
                self.assertIn("v77.88.99", html)
                self.assertNotIn("docs/RELEASE_v77.88.99.md", html)
                self.assertNotIn(f"{repo}/releases/tag/v77.88.99", html)
                self.assertNotIn(">v77.88.99 release</a>", html)
                self.assertNotIn("current tagged edition", html.lower())

    def test_all_pages_have_a_keyboard_shortcut_past_navigation(self):
        import build_site

        main, _, _ = build_site.build()
        for name, html in {"index.html": main, **build_site.companion_pages()}.items():
            with self.subTest(page=name):
                self.assertLess(html.index('href="#page-heading"'), html.index('<nav aria-label="Site">'))
                self.assertIn('<h1 id="page-heading" tabindex="-1">', html)

    def test_plotted_cutoffs_and_group_table_follow_the_certificates(self):
        from fractions import Fraction
        import xml.etree.ElementTree as ET
        import pages_extra

        points = pages_extra._ladder_points()
        self.assertEqual([d for d, _ in points], list(range(1, 85)))
        self.assertEqual([points[i - 1][1] for i in (18, 19, 38, 39, 51, 52, 64, 65, 68, 69, 84)],
                         [Fraction(s) for s in ("6/19", "8/27", "10/39", "3/13", "3/13", "14/65", "14/65", "14/69", "14/69", "1/5", "1/5")])
        page = ET.fromstring("<main>" + pages_extra.diagrams_inner(lambda path: path) + "</main>")
        self.assertEqual(len(page.findall(".//circle/title")), len(points))
        table, = (t for t in page.findall(".//table") if t.find("caption") is not None)
        self.assertEqual([c.text for c in table.findall("./thead/tr/th")],
                         ["Group", "Four terms", "Five terms"])
        self.assertEqual([[c.text.split()[0] for c in row.findall("td")]
                          for row in table.findall("./tbody/tr")],
                         [["36/64", "64/64"], ["36/64", "64/64"], ["36/64", "64/64"],
                          ["34/64", "64/64"], ["32/64", "48/64"], ["28/64", "64/64"]])

    def test_rendered_pages_have_no_raw_latex_or_stray_backticks(self):
        import re
        import build_site

        main, _, _ = build_site.build()
        pages = {"index.html": main, **build_site.companion_pages()}
        raw_rx = re.compile(r"(?:\^\{|\_\{|H_4=|s_4\(|43\^t|20\^t|(?<![A-Za-z0-9_])r_k\(N\)|`[^`<]*`)")
        for name, doc in pages.items():
            with self.subTest(page=name):
                body = doc.split("<body", 1)[1]
                body = re.sub(r"<code\b[^>]*>.*?</code>", " ", body, flags=re.S)
                body = re.sub(r"<style\b[^>]*>.*?</style>", " ", body, flags=re.S)
                body = re.sub(r"<script\b[^>]*>.*?</script>", " ", body, flags=re.S)
                body = re.sub(r"<[^>]+>", " ", body)
                hits = raw_rx.findall(body)
                self.assertEqual(hits, [], f"Raw unrendered math or backticks in {name}: {hits[:8]}")

    def test_public_credit_and_evidence(self):
        import build_site
        data = json.loads((build_site.ROOT / "grok-dossier/pages/contributors.json").read_bytes())

        page, _, _ = build_site.build()
        self.assertIn("multi-AI", build_site.CREDIT)
        self.assertNotIn("Opus", build_site.CREDIT)
        for lane in data["lanes"]:
            with self.subTest(workstream=lane["name"]):
                self.assertIn(lane["name"], page)
                for _, path in lane["references"]:
                    self.assertIn(build_site.file_url(path), page)
        self.assertIn("research-synthesis", page)
        self.assertIn("DeepSeek", page)
        self.assertIn("44-site threshold remains undecided", page)
        self.assertIn("B050", page)

    def test_super_atlas_is_in_the_assembled_artifact(self):
        import build_site
        from assemble_pages import assemble
        with TemporaryDirectory() as temp:
            dst = Path(temp) / "site"
            main, _, _ = build_site.build()
            assemble(build_site.ROOT, dst, {"index.html": main, **build_site.companion_pages()})
            for name in ("Erdos-142-Super-Atlas.html", "check-super-atlas.py"):
                self.assertEqual((dst / "atlas-suite" / name).read_bytes(),
                                 (build_site.ROOT / "atlas-suite" / name).read_bytes())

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

    def test_missing_main_branch_citation_in_copied_paper(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            artifact = root / "site"
            paper = artifact / "white-paper"
            paper.mkdir(parents=True)
            (paper / "atlas.html").write_text(
                '<a href="https://github.com/0thernes/erdos-142-atlas/blob/main/proof.md">proof</a>',
                encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "white-paper/atlas.html: missing repository source"):
                check_links(artifact, root)
            (root / "proof.md").touch()
            check_links(artifact, root)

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
            for k in (3, 4, 5, 6):
                rows = [{"k": k, "N": n, "claimed_r": 5, "cnf_sha256": "a" * 64}
                        for n in (8, 9)] if k == 3 else []
                (base / "lab" / f"g2_k{k}.jsonl").write_text(
                    "\n".join(json.dumps(row) for row in rows), encoding="utf-8")
            valid = {"k": 3, "N": 9, "threshold": 6, "claimed_r": 5, "cnf_sha256_match": True,
                     "drup_sha256_match": True, "drat_trim": "VERIFIED", "cake_lpr": "s VERIFIED UNSAT",
                     "lrat_sha256": "a" * 64}
            bad = dict(valid, N=8, drup_sha256_match=False)
            journal.write_text(json.dumps(valid) + "\n" + json.dumps(bad), encoding="utf-8")
            self.assertEqual(live_status.cake_lpr_count(), (1, 2))
            family = live_status.sat_coverage()[0]
            self.assertEqual((family["cases"], family["verified"], family["status"]), (2, 1, "partial"))
            journal.write_text(json.dumps(dict(valid, N=10)), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Unknown SAT receipt"):
                live_status.cake_lpr_count()
            journal.write_text(json.dumps(valid) + "\n" + json.dumps(valid), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Duplicate SAT receipt"):
                live_status.cake_lpr_count()


    def test_cyclic_sat_requires_complete_unique_receipts(self):
        with TemporaryDirectory() as temp, patch.object(live_status, "ROOT", Path(temp)):
            journal = Path(temp) / "grok-dossier/certs/cyclic_k4_d22/results.jsonl"
            journal.parent.mkdir(parents=True)
            self.assertEqual(live_status.sat_coverage()[-1]["verified"], 0)
            valid = {"k": 4, "D": 22, "P": 23, "w": 10, "cadical": "UNSATISFIABLE",
                     "cadical_exit": 20, "cake_lpr": "s VERIFIED UNSAT", "lrat_bytes": 24,
                     "cnf_sha256": "a" * 64, "lrat_sha256": "b" * 64}
            bad = dict(valid, P=24, lrat_sha256="z" * 64)
            journal.write_text(json.dumps(valid) + "\n" + json.dumps(bad), encoding="utf-8")
            coverage = live_status.sat_coverage()[-1]
            self.assertEqual((coverage["cases"], coverage["verified"], coverage["status"]), (26, 1, "partial"))
            journal.write_text(json.dumps(valid) + "\n" + json.dumps(valid), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "duplicate cyclic SAT period"):
                live_status.sat_coverage()


if __name__ == "__main__":
    unittest.main()
