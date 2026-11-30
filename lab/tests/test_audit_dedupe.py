"""Keep quantifiers, hypotheses and refutations distinguishable after repeated merges."""
from dataclasses import replace
import unittest

from lab.dedupe import Claim, check_idempotence


class AuditDedupeTests(unittest.TestCase):
    def test_disagreement_can_share_wording_and_status(self):
        a = Claim(id="A", seat="Astra", zone="Meta", cls="issue", statement="same words",
                  evidence=["source A"], contradicts=["B"])
        b = replace(a, id="B", seat="Neon", evidence=["source B"], contradicts=[])
        stable, result, _ = check_idempotence([b, a])
        self.assertTrue(stable)
        self.assertEqual([(p["claim_a"], p["claim_b"]) for p in result["conflicts"]], [("A", "B")])

    def test_scope_and_refutations_survive_input_order(self):
        a = Claim(id="A", seat="Astra", zone="Meta", cls="issue", statement="f(N) < C",
                  evidence=["test"], status="accepted", proof_status="derived")
        rows = [a, replace(a, id="B", quantifiers="infinitely often"),
                replace(a, id="C", conditions="under H"), replace(a, id="D", status="refuted"),
                replace(a, id="E", proof_status="unverified"), replace(a, id="F", statement="f(n) < c")]
        for order in (rows, list(reversed(rows))):
            stable, result, _ = check_idempotence(order)
            self.assertTrue(stable)
            self.assertEqual({row["id"] for row in result["claims"]}, set("ABCDEF"))
            self.assertIn("D", result["fixed_point"]["out_ids"])
