"""Tests for scripts/novelty_gate.py (Grok seat)."""
import importlib.util
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def load_script(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


gate = load_script("novelty_gate")
advisory = load_script("novelty_check")


class NoveltyGate(unittest.TestCase):
    def test_uncited_claim_is_flagged(self):
        self.assertTrue(gate.check_text("first value past the published k=4 range: beta_4(7)=6/11"))

    def test_cited_claim_passes(self):
        self.assertEqual(gate.check_text("new exact certificates for beta_3(28); prior_art: RZ 2009 table stops at 17"), [])

    def test_boundary_hit(self):
        probs = gate.check_text("new exact certificates beta_3(14)=6/19; priority: unverified")
        self.assertTrue(any("published range" in p for p in probs))

    def test_six_term_printed_endpoint(self):
        rule = next(rule for rule in advisory.PRIOR_ART_RULES if rule["id"] == "PA03_RZ2009_BETA6")
        for notation in ("beta_6", "β6", "β₆"):
            with self.subTest(notation=notation):
                inside = f"new exact value for {notation}(5)"
                outside = f"new exact value for {notation}(6)"
                self.assertTrue(any("published range" in p for p in gate.check_text(inside)))
                self.assertFalse(any("published range" in p for p in gate.check_text(outside)))
                self.assertTrue(rule["claim_re"].search(inside))
                self.assertIsNone(rule["claim_re"].search(outside))
                cited = f"{inside} attributed to RZ 2009"
                self.assertEqual(gate.check_text(cited), [])
                self.assertTrue(rule["allow_re"].search(cited))

    def test_non_claim_ignored(self):
        self.assertEqual(gate.check_text("beta_3(14)=6/19 re-verified"), [])

    def test_correction_row_pattern(self):
        m = gate.CORRECTS.search("Prior-art correction (E01). Corrects: D11, B043. RZ 2009 tabulates it.")
        self.assertEqual([t.strip() for t in m.group(1).split(",")], ["D11", "B043"])

    def test_registers_have_no_new_violations(self):
        self.assertEqual(gate.main([]), 0)


if __name__ == "__main__":
    unittest.main()
