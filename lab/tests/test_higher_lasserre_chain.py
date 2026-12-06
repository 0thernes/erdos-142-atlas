"""Permanent CI regression tests for the v0.21.0 chained frontier suite:
- Link 1: Universal Higher-Order Lasserre Barriers (HigherOrderLasserreBarrier.lean + standalone Palomar package)
- Link 3A: Triple-Crown Open Bounded-Difference Cutoff Breaks (CutoffFrontierV021.lean + C++20/Safe Rust exact parity)
- Link 3B: Universal Prime-k Saturation & Exact s_5(1..42), s_6(1..35) Censuses (HigherKSaturation.lean)
- Link 4: 6-kernel Lean audit receipts + 8-language cross-verification receipts (Eshkol, Moonlab/QGTL/QRNG, ASM/C11, Rust, Zig, Python).
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
CHAIN = ROOT / "lab" / "higher_lasserre_chain"
PALOMAR = ROOT / "lean" / "palomar_higher_lasserre"


class HigherLasserreChainTests(unittest.TestCase):
    def test_01_lean_modules_zero_sorry_zero_native_decide_zero_axiom(self):
        lean_files = [
            ROOT / "lean" / "HigherOrderLasserreBarrier.lean",
            ROOT / "lean" / "HigherKSaturation.lean",
            ROOT / "lean" / "CutoffFrontierV021.lean",
            ROOT / "lean" / "VerifyHigherLasserreAxioms.lean",
            PALOMAR / "Challenge.lean",
            PALOMAR / "Solution.lean",
            PALOMAR / "NonVacuity.lean",
            PALOMAR / "Falsify" / "NegControlBadZero.lean",
        ]
        for path in lean_files:
            self.assertTrue(path.is_file(), f"Missing Lean file: {path}")
            txt = path.read_text(encoding="utf-8")
            # Strip block and line comments before checking for forbidden tokens
            stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            stripped = re.sub(r"--[^\n]*", "", stripped)
            self.assertIsNone(re.search(r"\bsorry\b", stripped), f"sorry found in {path}")
            self.assertIsNone(re.search(r"\badmit\b", stripped), f"admit found in {path}")
            self.assertIsNone(re.search(r"\bnative_decide\b", stripped), f"native_decide found in {path}")
            self.assertIsNone(re.search(r"^\s*axiom\s+", stripped, re.M), f"custom axiom in {path}")

    def test_02_six_kernel_audit_report_all_34_theorems_pass(self):
        rep_path = CHAIN / "six_kernel_audit_report.json"
        self.assertTrue(rep_path.is_file())
        data = json.loads(rep_path.read_text(encoding="utf-8"))
        self.assertEqual(data["status"], "ALL_6_KERNELS_PASS")
        for mod, expected_thms in [
            ("HigherOrderLasserreBarrier", 13),
            ("HigherKSaturation", 13),
            ("CutoffFrontierV021", 8),
        ]:
            m = data["modules"][mod]
            self.assertEqual(m["lean_warning_as_error"]["rc"], 0, mod)
            self.assertEqual(m["theorem_count"], expected_thms, mod)
            self.assertEqual(m["axioms"]["rc"], 0, mod)
            self.assertEqual(m["axioms"]["forbidden"], 0, mod)
            self.assertEqual(m["leanchecker"]["rc"], 0, mod)
            self.assertEqual(m["leanchecker_paranoid"]["rc"], 0, mod)
            self.assertEqual(m["con_leche"]["rc"], 0, mod)
            self.assertEqual(m["con_ron"]["rc"], 0, mod)
            self.assertEqual(m["nanoda_bin"]["rc"], 0, mod)
        self.assertTrue(data["negative_tamper_test"]["pass"])
        self.assertNotEqual(data["negative_tamper_test"]["sorry_rejected_rc"], 0)
        self.assertNotEqual(data["negative_tamper_test"]["wrong_proof_rejected_rc"], 0)

    def test_03_standalone_palomar_package_and_6kernel_receipt(self):
        for fname in (
            "lean-toolchain",
            "lakefile.toml",
            "Challenge.lean",
            "Solution.lean",
            "NonVacuity.lean",
            "Falsify/NegControlBadZero.lean",
            "comparator.json",
            "formalization.yaml",
            "STATEMENT_FIDELITY.md",
            "six_kernel_palomar_receipt.json",
        ):
            self.assertTrue((PALOMAR / fname).is_file(), f"Missing Palomar file: {fname}")
        self.assertFalse((PALOMAR / ".lake").exists(), "Palomar .lake cache must not remain on disk")
        rec = json.loads((PALOMAR / "six_kernel_palomar_receipt.json").read_text(encoding="utf-8"))
        self.assertEqual(rec["lake_build"]["rc"], 0)
        self.assertEqual(rec["falsify_neg_control_bad_zero"]["rc"], 0)
        for mod in ("Solution", "NonVacuity"):
            m = rec["modules"][mod]
            self.assertGreater(m["declarations_verified"], 2000, mod)
            for key in ("leanchecker", "leanchecker_fresh", "leanexport", "con_leche_verified", "con_ron_verified", "nanoda_bin"):
                self.assertEqual(m[key]["rc"], 0, f"{mod}.{key}")

    def test_04_cutoff_breakthroughs_and_rust_exact_visit_parity(self):
        cb = json.loads((CHAIN / "cutoff_breakthroughs_v021.json").read_text(encoding="utf-8"))
        by_k = {entry["k"]: entry for entry in cb["frontiers"]}
        self.assertEqual(by_k[3]["lower_bound"]["fraction"], "17/91")
        self.assertEqual(by_k[3]["upper_bounds_D85"][-1]["fraction"], "5/26")
        self.assertEqual(by_k[4]["lower_bound"]["fraction"], "21/55")
        self.assertEqual(by_k[4]["upper_bounds_D35"][-1]["fraction"], "5/13")
        self.assertEqual(by_k[5]["lower_bound"]["fraction"], "5/9")
        self.assertEqual(by_k[5]["upper_bounds_D25"][-1]["fraction"], "11/19")

        rust_txt = (CHAIN / "cutoff_rust_dual_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("visits=2279529420", rust_txt)
        self.assertIn("visits=5871983093", rust_txt)
        self.assertIn("visits=3808044827", rust_txt)
        self.assertIn("CUTOFF_RUST_DUAL_VERIFIER_ALL_PASS", rust_txt)

    def test_05_s5_s6_exact_censuses_and_all_native_receipts(self):
        sat = json.loads((CHAIN / "s5_s6_exact_censuses.json").read_text(encoding="utf-8"))
        self.assertEqual(len(sat["s_5_1_to_42"]), 42)
        self.assertEqual(sat["s_5_1_to_42"][-1], 18)
        self.assertEqual(len(sat["s_6_1_to_35"]), 35)
        self.assertEqual(sat["s_6_1_to_35"][-1], 20)

        expected_markers = [
            ("eshkol_higher_lasserre_receipt.txt", "ESHKOL_HIGHER_LASSERRE_AD_PASS"),
            ("moonlab_qgtl_qrng_receipt.txt", "MOONLAB_QGTL_QRNG_HIGHER_LASSERRE_PASS"),
            ("asm_c11_verifier_receipt.txt", "HIGHER_LASSERRE_ASM_VERIFIER_ALL_PASS"),
            ("rust_verifier_receipt.txt", "HIGHER_LASSERRE_RUST_VERIFIER_ALL_PASS"),
            ("zig_verifier_receipt.txt", "HIGHER_LASSERRE_ZIG_VERIFIER_ALL_PASS"),
        ]
        for fname, marker in expected_markers:
            txt = (CHAIN / fname).read_text(encoding="utf-8")
            self.assertIn(marker, txt, f"{fname} missing pass marker")

    def test_06_live_python_spectral_and_witness_verifier(self):
        proc = subprocess.run(
            [sys.executable, str(CHAIN / "verify_higher_lasserre.py")],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        )
        self.assertIn("PYTHON_HIGHER_LASSERRE_VERIFIER_ALL_PASS", proc.stdout)


if __name__ == "__main__":
    unittest.main()
