"""Permanent regression tests guarding the v0.22.0 Seven-Link Frontier Chain,
first-reported k = 7 bounded-difference ladder (beta_7(1..48)), standalone zero-import
root palomar-package/, 6-kernel verification receipts, and quarantined native
Tsotchke v0.22.0 bridges."""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]

V22_LEAN_MODULES = [
    ("lean/LasserreSzemerediBarrier.lean", [
        "lasserre_szemeredi_degree_barrier",
        "indicator_feasible",
        "naive_bernoulli_fails_k2_r2_N5",
    ]),
    ("lean/Lasserre2SharpTenth.lean", [
        "lasserre2_sharp_tenth_all_N",
        "lasserre2_sharp_tenth_nonvacuity",
        "muTen_feasible",
    ]),
    ("lean/RookFolnerSA4Tower.lean", [
        "sa2_H6_exact_limit_105_over_136",
        "sa2_H8_exact_limit_301_over_358",
        "sa3_H3_sharpened_192_over_497",
        "sa4_H3_strict_four_level_tower",
        "sa3_H4_strict_separation_from_sa2",
    ]),
    ("lean/CsajbokNagyCyclicSat.lean", [
        "csajbok_nagy_all_m",
        "cyclic_3ap_sat_lower_bound_all_m",
        "cyclic_3ap_sat_lower_bound_odd_m",
    ]),
    ("lean/SabatiniBaerTransfer.lean", [
        "subgroup_density_transfer_distinct",
        "baer_even_order_ap_transfer",
        "sabatini_baer_sharpness_obstruction",
    ]),
    ("lean/KaringulaLovettSliceRank.lean", [
        "karingula_lovett_maximal_slice_rank",
        "karingula_lovett_distinct_barrier",
        "f3_sq_k3_vs_k4_sharp_contrast",
    ]),
    ("lean/CutoffK7ExactLadder.lean", [
        "beta_p_exact_all_primes",
        "beta_7_exact_1_to_6",
        "prime_sq_cantor_lower_all_primes",
        "cantor2_has_step_p_sq_ap",
        "k7_D7_witness_37_49_free",
        "k7_D7_roth_escape_step8",
        "k7_D7_tamper_rejected",
        "k7_D7_exact_37_49_transfer",
        "k7_D9_to_D48_exact_36_49_transfer",
    ]),
]


class V22SevenLinkChainTests(unittest.TestCase):
    def test_01_all_seven_lean_modules_zero_sorry_and_registered(self):
        lake = (ROOT / "lean/lakefile.toml").read_text(encoding="utf-8")
        for rel, syms in V22_LEAN_MODULES:
            p = ROOT / rel
            self.assertTrue(p.is_file(), f"Missing {rel}")
            txt = p.read_text(encoding="utf-8")
            mod = p.stem
            self.assertIn(f'name = "{mod}"', lake, f"{mod} not registered in lean/lakefile.toml")
            # Strip comments before checking for sorry / admit / native_decide / axiom
            clean = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            clean = re.sub(r"--[^\n]*", "", clean)
            self.assertIsNone(re.search(r"\bsorry\b", clean), f"{rel} contains sorry")
            self.assertIsNone(re.search(r"\badmit\b", clean), f"{rel} contains admit")
            self.assertIsNone(re.search(r"\bnative_decide\b", clean), f"{rel} contains native_decide")
            self.assertIsNone(re.search(r"(?m)^\s*axiom\b", clean), f"{rel} declares custom axiom")
            for sym in syms:
                self.assertRegex(
                    txt,
                    rf"(?m)^(?:private\s+)?(?:theorem|lemma|def)\s+{re.escape(sym)}\b",
                    f"{rel}: missing declaration {sym}",
                )

    def test_02_verify_chain_v22_axioms_41_theorems(self):
        v = ROOT / "lean/VerifyChainV22Axioms.lean"
        self.assertTrue(v.is_file())
        txt = v.read_text(encoding="utf-8")
        prints = re.findall(r"^#print axioms\b", txt, re.M)
        self.assertEqual(len(prints), 41, f"Expected 41 #print axioms, got {len(prints)}")

    def test_03_six_kernel_receipt_all_seven_modules_pass(self):
        r = ROOT / "lab/out/v22_six_kernel_receipt.txt"
        self.assertTrue(r.is_file(), "Missing lab/out/v22_six_kernel_receipt.txt")
        txt = r.read_text(encoding="utf-8")
        self.assertIn("[2/6] VerifyChainV22Axioms.lean (41/41 theorems): exit=0", txt)
        for rel, _ in V22_LEAN_MODULES:
            mod = Path(rel).stem
            self.assertIn(f"[3/6] leanchecker {mod}: exit=0", txt)
            self.assertIn(f"[4/6] leanchecker-paranoid {mod}: exit=0", txt)
            self.assertIn(f"[5a/6] con-leche --verified {mod}", txt)
            self.assertIn(f"[5b/6] con-ron --verified {mod}", txt)

    def test_04_k7_dual_zig_rust_exact_bit_for_bit_parity(self):
        r = ROOT / "lab/k7_exact_ladder/k7_dual_verify_receipt.txt"
        self.assertTrue(r.is_file(), "Missing k7_dual_verify_receipt.txt")
        txt = r.read_text(encoding="utf-8")
        self.assertIn("ZIG_EXIT=0", txt)
        self.assertIn("RUST_EXIT=0", txt)
        # Confirm exact matching edge counts in both engines
        for expected in ("125631", "25168805", "5689173"):
            self.assertGreaterEqual(
                txt.count(expected), 2, f"Expected dual Zig+Rust match for edge count {expected}"
            )

    def test_05_root_palomar_package_zero_import_and_six_kernels(self):
        pkg = ROOT / "palomar-package"
        chal = (pkg / "Challenge.lean").read_text(encoding="utf-8")
        self.assertIsNone(re.search(r"(?m)^\s*import\b", chal), "Challenge.lean must have zero imports")
        comp = json.loads((pkg / "comparator.json").read_text(encoding="utf-8"))
        self.assertIn("challenge_module", comp)
        rec = (pkg / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("con-leche: accepted 3211 declarations", rec)
        self.assertIn("con-ron: accepted 3211 declarations", rec)
        self.assertIn("Checked 3539 declarations with no typechecker errors", rec)
        self.assertFalse((pkg / ".lake").exists(), "palomar-package/.lake build cache must not remain in tree")

    def test_06_quarantined_tsotchke_v22_bridges(self):
        esh = ROOT / "lab/tsotchke_quantum_bridges/eshkol_v22_receipt.txt"
        ml = ROOT / "lab/tsotchke_quantum_bridges/moonlab_qgtl_v22_receipt.txt"
        self.assertTrue(esh.is_file())
        self.assertTrue(ml.is_file())
        self.assertIn("ESHKOL_V22_CHAIN_AD_AUDIT_PASS", esh.read_text(encoding="utf-8"))
        ml_txt = ml.read_text(encoding="utf-8")
        self.assertIn("MOONLAB_QGTL_QRNG_V22_BRIDGE_ALL_PASS", ml_txt)
        self.assertIn("max_diag_err", ml_txt)


if __name__ == "__main__":
    unittest.main()
