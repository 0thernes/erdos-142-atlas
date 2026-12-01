"""Proof scope and mathematical notation in the published Lean coverage ledger."""
import unittest
from xml.etree import ElementTree as ET

from build_site import coverage_prose, live_facts, page_lean


class CoverageMathTests(unittest.TestCase):
    def test_inline_tex_keeps_mathematical_structure_and_escapes_prose(self):
        fragment = coverage_prose(r"Prize \$5 & proof: $\beta_k(D)\le\sqrt{N}$")
        root = ET.fromstring(f"<td>{fragment}</td>")
        self.assertEqual(root.text, "Prize $5 & proof: ")
        self.assertIsNotNone(root.find(".//{*}msub"))
        self.assertIsNotNone(root.find(".//{*}msqrt"))
        self.assertIn("≤", "".join(root.itertext()))
        with self.assertRaisesRegex(ValueError, "Unclosed math delimiter"):
            coverage_prose("An incomplete $r_3(n)")

    def test_every_registered_scope_note_is_available_on_the_page(self):
        rows = live_facts()["coverage_rows"]
        page = page_lean()
        for row in rows:
            with self.subTest(claim=row["id"]):
                self.assertIn(coverage_prose(row["statement"]), page)
                if row["note"]:
                    self.assertIn("<p>" + coverage_prose(row["note"]) + "</p>", page)
        self.assertEqual(page.count("<summary>Proof scope</summary>"),
                         sum(bool(row["note"]) for row in rows))
        self.assertNotIn(r"$\beta_", page)
