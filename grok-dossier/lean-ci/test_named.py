"""Negative controls for the declaration-specific dependency check."""
import unittest

import check_named as audit


class NamedReports(unittest.TestCase):
    def test_expected(self):
        self.assertEqual((len(audit.SCOPE), len(audit.NAMES)), (9, 16))
        audit.validate("\n".join(f"'{n}' depends on axioms: [Quot.sound, propext, Classical.choice]"
                                  for n in audit.NAMES))
        audit.validate("'ok' does not depend on any axioms\n", ("ok",))

    def test_reject_incomplete_and_substituted(self):
        good = "'ok' depends on axioms: [propext]\n"
        for candidate in (
            "", good + good, good.replace("ok", "another"), good + "diagnostic\n",
            good.replace("propext", "sorryAx"), good.replace("propext", "myAx"),
            good.replace("propext", "propext, propext"), good.rstrip("]\n"),
            good.replace("propext", "Lean.ofReduceBool"),
        ):
            with self.subTest(candidate=candidate), self.assertRaises(ValueError):
                audit.validate(candidate, ("ok",))
        with self.assertRaises(ValueError):
            audit.validate(good, ("ok", "missing"))
        with self.assertRaises(ValueError):
            audit.validate("", ())
        with self.assertRaises(ValueError):
            audit.validate(good + good, ("ok", "ok"))


if __name__ == "__main__":
    unittest.main()
