"""Controls for preserving literal inequalities in the paper series."""
import importlib.util
from pathlib import Path
import unittest


source = Path(__file__).resolve().parents[2] / "papers/suite/tools/verify_glyphs.py"
spec = importlib.util.spec_from_file_location("verify_glyphs", source)
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)


class PrintedInequalityTests(unittest.TestCase):
    def test_literal_relations_and_typeset_math(self):
        signs = verifier.check_pages(r"19≤D≤26, $k\ge5$", ["19 ≤ D ≤ 26", "k ≥ 5"], "P5")
        self.assertEqual(signs, {"≤": 2, "≥": 1})

    def test_missing_glyph_in_a_printed_inequality(self):
        for char in ("\ufffd", "\ufffe", "\uffff"):
            with self.subTest(char=char), self.assertRaisesRegex(ValueError, f"P5 page 2: U\\+{ord(char):04X}"):
                verifier.check_pages("19≤D≤26", ["first page", f"19{char}D{char}26"], "P5")

    def test_silently_lost_relation(self):
        with self.assertRaisesRegex(ValueError, "PDF count for ≤ is 1"):
            verifier.check_pages("19≤D≤26", ["19≤D26"], "P5")
