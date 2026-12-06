"""Permanent regression tests guarding the 6-Link Algebraic & Polynomial Obstruction Chain:
- All 19 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, A24 < 5 MiB)
- All 7 headline modules and 48 audited theorems in 5-kernel certification receipts
- Standalone Palomar Registry package (lean/palomar_obstruction_chain/) 6-kernel receipt
- All 5 multi-language native verifier receipts (Zig, Safe Rust, C++20/OpenMP+ASM,
  C11+Moonlab/QGTL/QRNG, and compiled Eshkol AD) with zero tracked binaries
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
RECEIPTS = ROOT / "lab" / "obstruction_chain_engine" / "receipts"
PALOMAR = ROOT / "lean" / "palomar_obstruction_chain"

CHAIN_LEAN_FILES = [
    "lean/LasserreHigherKBarrier.lean",
    "lean/Lasserre2SharpN10.lean",
    "lean/SliceRankObstruction.lean",
    "lean/Z4ExponentialDrop.lean",
    "lean/SabatiniEvenBaerTransfer.lean",
    "lean/CsajbokNagyAllMSat.lean",
    "lean/AvoiderEnforcerK4N16Theory.lean",
    "lean/AvoiderEnforcerK4N16Table0.lean",
    "lean/AvoiderEnforcerK4N16Table1.lean",
    "lean/AvoiderEnforcerK4N16Table.lean",
    "lean/AvoiderEnforcerK4N16Shard0.lean",
    "lean/AvoiderEnforcerK4N16Shard1.lean",
    "lean/AvoiderEnforcerK4N16Shard2.lean",
    "lean/AvoiderEnforcerK4N16Shard3.lean",
    "lean/AvoiderEnforcerK4N16Shard4.lean",
    "lean/AvoiderEnforcerK4N16Shard5.lean",
    "lean/AvoiderEnforcerK4N16Shard6.lean",
    "lean/AvoiderEnforcerK4N16Shard7.lean",
    "lean/AvoiderEnforcerK4N16Uncond.lean",
    "lean/VerifyObstructionChainAxioms.lean",
]


class ObstructionChainIntegrityTests(unittest.TestCase):
    def test_01_all_chain_lean_files_clean_and_a24_compliant(self):
        for rel in CHAIN_LEAN_FILES:
            p = ROOT / rel
            self.assertTrue(p.is_file(), f"Missing {rel}")
            self.assertLessEqual(p.stat().st_size, 5 * 1024 * 1024, f"A24 >5 MiB: {rel}")
            txt = p.read_text(encoding="utf-8")
            # Strip comments before checking for sorry / admit / native_decide / custom axiom
            no_block = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            no_line = re.sub(r"--[^\n]*", "", no_block)
            self.assertIsNone(re.search(r"\bsorry\b", no_line), f"sorry found in {rel}")
            self.assertIsNone(re.search(r"\badmit\b", no_line), f"admit found in {rel}")
            self.assertIsNone(re.search(r"\bnative_decide\b", no_line), f"native_decide found in {rel}")
            self.assertIsNone(re.search(r"(?m)^\s*axiom\s+", no_line), f"custom axiom in {rel}")

    def test_02_five_kernel_receipt_48_theorems_all_pass(self):
        jpath = RECEIPTS / "five_kernel_obstruction_chain_receipt.json"
        tpath = RECEIPTS / "five_kernel_obstruction_chain_receipt.txt"
        self.assertTrue(jpath.is_file())
        self.assertTrue(tpath.is_file())
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["total_theorems"], 48)
        self.assertEqual(len(data["modules"]), 7)
        for mod, mrec in data["per_module"].items():
            self.assertEqual(mrec["leanchecker_exit"], 0, f"{mod} leanchecker")
            self.assertEqual(mrec["leanchecker_paranoid_exit"], 0, f"{mod} paranoid")
            self.assertEqual(mrec["con_leche_exit"], 0, f"{mod} con-leche")
            self.assertEqual(mrec["con_ron_exit"], 0, f"{mod} con-ron")
            self.assertEqual(mrec["nanoda_exit"], 0, f"{mod} nanoda")
        txt = tpath.read_text(encoding="utf-8")
        self.assertIn("ALL 5 INDEPENDENT KERNELS PASSED (6/6 RUNS, 48/48 THEOREMS", txt)
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("trustCompiler", txt)

    def test_03_palomar_obstruction_chain_package_complete(self):
        for fname in (
            "lean-toolchain",
            "lakefile.toml",
            "Challenge.lean",
            "Solution.lean",
            "NonVacuity.lean",
            "Falsify/NegControls.lean",
            "comparator.json",
            "formalization.yaml",
            "STATEMENT_FIDELITY.md",
            "README.md",
            "six_kernel_palomar_receipt.json",
        ):
            self.assertTrue((PALOMAR / fname).is_file(), f"Missing Palomar file {fname}")
        ch = PALOMAR / "Challenge.lean"
        self.assertLessEqual(len(ch.read_text(encoding="utf-8").splitlines()), 1000)
        self.assertLessEqual(ch.stat().st_size, 100 * 1024)
        rec = json.loads((PALOMAR / "six_kernel_palomar_receipt.json").read_text(encoding="utf-8"))
        self.assertTrue(rec["all_pass"])
        self.assertEqual(rec["steps"]["axiom_audit"]["violations"], {})
        self.assertEqual(rec["steps"]["leanchecker"]["exit"], 0)
        self.assertEqual(rec["steps"]["leanchecker_paranoid"]["exit"], 0)
        self.assertEqual(rec["steps"]["con_leche"]["exit"], 0)
        self.assertEqual(rec["steps"]["con_ron"]["exit"], 0)
        self.assertEqual(rec["steps"]["nanoda_bin"]["exit"], 0)
        self.assertTrue(rec["steps"]["live_negative_tamper"]["rejected"])

    def test_04_all_five_native_engines_passed_and_no_binaries_left(self):
        s = json.loads((RECEIPTS / "native_engines_summary.json").read_text(encoding="utf-8"))
        self.assertTrue(s["all_pass"])
        for eng in ("zig", "safe_rust", "cpp20_openmp_x86_asm", "c11_moonlab_qgtl_qrng", "eshkol_ad"):
            self.assertTrue(s["engines"][eng]["pass"], f"Native engine {eng} failed")
        self.assertIn("OBSTRUCTION_CHAIN_ZIG_VERIFIER_ALL_PASS", (RECEIPTS / "zig_obstruction_chain_receipt.txt").read_text(encoding="utf-8"))
        self.assertIn("OBSTRUCTION_CHAIN_RUST_VERIFIER_ALL_PASS", (RECEIPTS / "rust_obstruction_chain_receipt.txt").read_text(encoding="utf-8"))
        self.assertIn("OBSTRUCTION_CHAIN_CPP_ASM_ALL_PASS", (RECEIPTS / "cpp_asm_z4_receipt.txt").read_text(encoding="utf-8"))
        self.assertIn("MOONLAB_SABATINI_QGTL_QRNG_ALL_PASS", (RECEIPTS / "moonlab_sabatini_qgtl_receipt.txt").read_text(encoding="utf-8"))
        self.assertIn("ESHKOL_OBSTRUCTION_CHAIN_AD_ALL_PASS", (RECEIPTS / "eshkol_obstruction_ad_receipt.txt").read_text(encoding="utf-8"))
        eng_dir = ROOT / "lab" / "obstruction_chain_engine"
        leftover_bins = [p for p in eng_dir.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftover_bins, [], f"Compiled binaries left in repo: {leftover_bins}")


if __name__ == "__main__":
    unittest.main()
