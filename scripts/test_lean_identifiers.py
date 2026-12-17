"""Exercise both reports on the same Lean declarations and proof terms."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import lean_index
import lean_sorry_fence_audit as fence
from lean_source import mask_noncode


class IdentifierTests(unittest.TestCase):
    def check_reports(self, source, names, counts):
        facts = lean_index.analyse_source(mask_noncode(source))
        self.assertEqual(facts["custom_axioms"], names)
        self.assertEqual((len(facts["sorries"]), facts["admits"], facts["native_decide"]), counts)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Example.lean").write_text(source, encoding="utf-8")
            with patch.object(fence, "ROOT", root):
                report = fence.audit_all()
        self.assertEqual(report["files"][0]["axioms"], names)
        self.assertEqual((report["proved_sorries"], report["total_admits"],
                          report["total_native_decides"]), counts)
        self.assertEqual(bool(report["violations"]), bool(names or any(counts)))
        return facts

    def test_unicode_quoted_private_attributes_and_split_commands(self):
        self.check_reports(
            "axiom α : False\nprivate axiom auxiliaryFact : False\n"
            "axiom «quoted fact» : False\n@[simp] axiom testSimp : (0 : Nat) = 1\n"
            "axiom\n β : False\ntheorem «axiom fake» : True := by trivial\n"
            "private theorem «sorry» : True := by trivial\n"
            "axiom Test.«quoted axiom» : False\n#check «sorry»\n"
            "axiom«edge with space» : False\ntheorem sorry' : True := by trivial\n",
            ["α", "auxiliaryFact", "«quoted fact»", "testSimp", "β",
             "Test.«quoted axiom»", "«edge with space»"], (0, 0, 0))

    def test_escaped_tokens_do_not_hide_a_real_gap(self):
        facts = self.check_reports(
            'def «admit -- native_decide» := "sorry"\n'
            'theorem «sorry /- name» : True := by sorry\n'
            'example : True := by admit\nexample : True := by native_decide\n',
            [], (1, 1, 1))
        self.assertEqual(facts["sorries"][0]["enclosing"], "«sorry /- name»")
        self.assertEqual(facts["sorries"][0]["line"], 2)

    def test_no_violation_from_names_alone(self):
        self.check_reports(
            "theorem «sorry» : True := by trivial\n"
            "def «admit» := 0\ndef «native_decide» := 1\n"
            "def axiomName := 0\n-- axiom commented : False\n",
            [], (0, 0, 0))


if __name__ == "__main__":
    unittest.main()
