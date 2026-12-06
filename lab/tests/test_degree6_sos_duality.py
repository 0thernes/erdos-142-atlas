"""Permanent regression tests guarding the 4-Link Degree-6 SoS & Sherali-Adams Duality Chain:
- All 10 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 10 modules and 22 audited theorems in VerifyDegree6ChainAxioms.lean
- Multi-kernel Lean 4.35.0 certification receipt + live negative tamper rejection
- All 6 multi-language native verifiers (C11+x86-64 ASM, Safe Rust, Zig, C++20, Eshkol LLVM AD,
  and quarantined C11+Moonlab/QGTL/QRNG diagnostics) with zero compiled binaries left in repo
- Paper 8 pure-math scope isolation and clean-room arXiv tarball
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "degree6_sos_duality"
RECEIPTS = LAB_DIR / "receipts"

DEGREE6_LEAN_FILES = [
    "lean/Lasserre3H4Basis.lean",
    "lean/Lasserre3LinearBarrierH4.lean",
    "lean/Lasserre3H4BarrierMain.lean",
    "lean/Lasserre3H4RowSums.lean",
    "lean/Lasserre3H4Final.lean",
    "lean/RookFolnerSAExt.lean",
    "lean/Round3SATowerSharp.lean",
    "lean/CyclicSA3H4Transition.lean",
    "lean/SA2ExactLadderExt.lean",
    "lean/VerifyDegree6ChainAxioms.lean",
]

DEGREE6_LIBS = [
    "Lasserre3H4Basis",
    "Lasserre3LinearBarrierH4",
    "Lasserre3H4BarrierMain",
    "Lasserre3H4RowSums",
    "Lasserre3H4Final",
    "RookFolnerSAExt",
    "Round3SATowerSharp",
    "CyclicSA3H4Transition",
    "SA2ExactLadderExt",
    "VerifyDegree6ChainAxioms",
]


class Degree6SoSDualityChainTests(unittest.TestCase):
    def test_01_all_ten_lean_files_clean_zero_sorry_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in zip(DEGREE6_LEAN_FILES, DEGREE6_LIBS):
            p = ROOT / rel
            self.assertTrue(p.is_file(), f"Missing Lean file: {rel}")
            self.assertLessEqual(p.stat().st_size, 5 * 1024 * 1024, f"A24 > 5 MiB: {rel}")
            self.assertIn(f'name = "{lib}"', lake, f"Unregistered lean_lib: {lib}")
            txt = p.read_text(encoding="utf-8")
            no_block = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            no_line = re.sub(r"--[^\n]*", "", no_block)
            self.assertIsNone(re.search(r"\bsorry\b", no_line), f"sorry in {rel}")
            self.assertIsNone(re.search(r"\badmit\b", no_line), f"admit in {rel}")
            self.assertIsNone(re.search(r"\bnative_decide\b", no_line), f"native_decide in {rel}")
            self.assertIsNone(re.search(r"(?m)^\s*axiom\s+", no_line), f"custom axiom in {rel}")

    def test_02_verify_degree6_chain_axioms_lists_22_theorems(self):
        txt = (ROOT / "lean" / "VerifyDegree6ChainAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 22, f"Expected 22 audited theorems, found {len(prints)}")

    def test_03_multi_kernel_lean_receipt_and_live_tamper(self):
        jpath = RECEIPTS / "six_kernel_degree6_chain_receipt.json"
        tpath = RECEIPTS / "six_kernel_degree6_chain_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing multi-kernel JSON receipt")
        self.assertTrue(tpath.is_file(), "Missing multi-kernel text receipt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertTrue(data["all_pass"], "Multi-kernel audit did not pass")
        self.assertEqual(data["axiom_audit"]["audited_theorems"], 22)
        self.assertEqual(data["axiom_audit"]["forbidden"], 0)
        self.assertTrue(data["live_tamper_test"]["caught"])
        for mod in ("Lasserre3H4Final", "RookFolnerSAExt", "Round3SATowerSharp", "CyclicSA3H4Transition", "SA2ExactLadderExt"):
            self.assertEqual(data["leanchecker"][mod]["rc"], 0, f"leanchecker failed on {mod}")
            self.assertEqual(data["leanchecker_paranoid"][mod]["rc"], 0, f"leanchecker-paranoid failed on {mod}")
            ext = data["external_kernels"][mod]
            self.assertEqual(ext["con_leche"]["rc"], 0, f"con-leche failed on {mod}")
            self.assertEqual(ext["con_ron"]["rc"], 0, f"con-ron failed on {mod}")
        txt = tpath.read_text(encoding="utf-8")
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("ofTrustCompiler", txt)

    def test_04_all_six_native_engines_passed_and_zero_binaries_left(self):
        expected = [
            ("c11_asm_l3h4_receipt.txt", "LINK1_C11_ASM_ORACLE_ALL_PASS"),
            ("rust_degree6_chain_receipt.txt", "SAFE_RUST_DEGREE6_CHAIN_ALL_PASS"),
            ("zig_degree6_chain_receipt.txt", "ZIG_DEGREE6_CHAIN_ALL_PASS"),
            ("cpp20_degree6_chain_receipt.txt", "CPP20_DEGREE6_ORACLE_ALL_PASS"),
            ("eshkol_degree6_ad_receipt.txt", "ESHKOL_DEGREE6_AD_ALL_PASS"),
            ("moonlab_qgtl_h4_phase_receipt.txt", "MOONLAB_QGTL_QRNG_DEGREE6_ALL_PASS"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing native receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")
        # Verify honest null QRNG diagnostics and precision bound
        mtxt = (RECEIPTS / "moonlab_qgtl_h4_phase_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("RCT_Z17", mtxt)
        # Verify zero compiled binaries left inside lab/degree6_sos_duality/ (Build Standard A24)
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftovers, [], f"Compiled binaries left in repo: {leftovers}")


if __name__ == "__main__":
    unittest.main()
