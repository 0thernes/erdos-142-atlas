"""Tests for scripts/novelty_gate.py (Grok seat)."""
import importlib.util
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
spec = importlib.util.spec_from_file_location("novelty_gate", ROOT / "scripts" / "novelty_gate.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


class NoveltyGate(unittest.TestCase):
    def test_uncited_claim_is_flagged(self):
        self.assertTrue(gate.check_text("first value past the published k=4 range: beta_4(7)=6/11"))

    def test_cited_claim_passes(self):
        self.assertEqual(gate.check_text("new exact certificates for beta_3(28); prior_art: RZ 2009 table stops at 17"), [])

    def test_boundary_hit(self):
        probs = gate.check_text("new exact certificates beta_3(14)=6/19; priority: unverified")
        self.assertTrue(any("published range" in p for p in probs))

    def test_non_claim_ignored(self):
        self.assertEqual(gate.check_text("beta_3(14)=6/19 re-verified"), [])

    def test_correction_row_pattern(self):
        m = gate.CORRECTS.search("Prior-art correction (E01). Corrects: D11, B043. RZ 2009 tabulates it.")
        self.assertEqual([t.strip() for t in m.group(1).split(",")], ["D11", "B043"])

    def test_registers_have_no_new_violations(self):
        self.assertEqual(gate.main([]), 0)


if __name__ == "__main__":
    unittest.main()
