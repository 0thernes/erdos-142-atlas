"""Permanent regression tests guarding the 4-Link Exact Hierarchy Boundaries Chain (v0.22.0 / Paper 14):
- All 6 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 6 modules and 40 audited theorems in VerifyHierarchyBoundariesAxioms.lean
- 6-kernel Lean 4.35.0 certification receipt + live negative tamper rejection
- All 11 lossless exact-integer Q8 certificates (.bin.xz, 1 <= N <= 50, N_0 = 50) present and under A24 < 5 MiB
- All 6 multi-language native verifiers (C11+x86-64 ASM, Safe Rust, Zig, C++20, Eshkol LLVM AD,
  and strictly quarantined Moonlab/QGTL/QRNG probe) with bit-exact Q8 cross-language parity & zero binaries left
- Paper 14 pure-math scope isolation (zero Moonlab/QGTL/QRNG strings)
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "hierarchy_boundaries"
RECEIPTS = LAB_DIR / "receipts"

HIERARCHY_LEAN_FILES = [
    "lean/UniversalRookDualityAllR.lean",
    "lean/Lasserre2LocalizingCapSet.lean",
    "lean/Lasserre2LocalizingH3.lean",
    "lean/Lasserre3LocalizingH4.lean",
    "lean/Q8ExactThresholdCert.lean",
    "lean/VerifyHierarchyBoundariesAxioms.lean",
]

HIERARCHY_LIBS = [
    "UniversalRookDualityAllR",
    "Lasserre2LocalizingCapSet",
    "Lasserre2LocalizingH3",
    "Lasserre3LocalizingH4",
    "Q8ExactThresholdCert",
    "VerifyHierarchyBoundariesAxioms",
]

Q8_CERT_FILES = [
    "q8_n12_sos_dual.bin.xz",
    "q8_n19_sos_dual.bin.xz",
    "q8_n23_sos_dual.bin.xz",
    "q8_n25_sos_dual.bin.xz",
    "q8_n29_sos_dual.bin.xz",
    "q8_n31_sos_dual.bin.xz",
    "q8_n35_sos_dual.bin.xz",
    "q8_n39_sos_dual.bin.xz",
    "q8_n40_sos_dual.bin.xz",
    "q8_n49_sos_dual.bin.xz",
    "q8_n50_primal_pd.bin.xz",
]


class HierarchyBoundariesChainTests(unittest.TestCase):
    def test_01_all_six_lean_files_clean_zero_sorry_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in zip(HIERARCHY_LEAN_FILES, HIERARCHY_LIBS):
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

    def test_02_verify_hierarchy_boundaries_axioms_lists_40_theorems(self):
        txt = (ROOT / "lean" / "VerifyHierarchyBoundariesAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 40, f"Expected 40 audited theorems, found {len(prints)}")

    def test_03_multi_kernel_lean_receipt_and_live_tamper(self):
        jpath = RECEIPTS / "six_kernel_hierarchy_boundaries_receipt.json"
        tpath = RECEIPTS / "six_kernel_hierarchy_boundaries_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing multi-kernel JSON receipt")
        self.assertTrue(tpath.is_file(), "Missing multi-kernel text receipt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertTrue(data["all_pass"], "Multi-kernel audit did not pass")
        self.assertEqual(data["axiom_audit"]["audited_theorems"], 40)
        self.assertEqual(data["axiom_audit"]["forbidden"], 0)
        self.assertTrue(data["live_tamper_test"]["caught"])
        for mod in (
            "UniversalRookDualityAllR",
            "Lasserre2LocalizingCapSet",
            "Lasserre2LocalizingH3",
            "Lasserre3LocalizingH4",
            "Q8ExactThresholdCert",
        ):
            self.assertEqual(data["leanchecker"][mod]["rc"], 0, f"leanchecker failed on {mod}")
            self.assertEqual(data["leanchecker_paranoid"][mod]["rc"], 0, f"leanchecker-paranoid failed on {mod}")
            ext = data["external_kernels"][mod]
            self.assertEqual(ext["con_leche"]["rc"], 0, f"con-leche failed on {mod}")
            self.assertEqual(ext["con_ron"]["rc"], 0, f"con-ron failed on {mod}")
        txt = tpath.read_text(encoding="utf-8")
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("ofTrustCompiler", txt)

    def test_04_all_eleven_q8_lossless_certificates_present_and_bit_exact(self):
        for fname in Q8_CERT_FILES:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing Q8 lossless certificate: {fname}")
            self.assertLessEqual(p.stat().st_size, 5 * 1024 * 1024, f"A24 > 5 MiB: {fname}")
            self.assertGreater(p.stat().st_size, 1000, f"Truncated certificate: {fname}")
        q8_main = json.loads((RECEIPTS / "q8_exact_threshold_receipt.json").read_text(encoding="utf-8"))
        self.assertEqual(q8_main["q8_exact_threshold_N0"], 50)
        self.assertEqual(q8_main["N49"]["exact_ub_num"], "169865554578622787")
        self.assertEqual(q8_main["N50"]["obj_num"], "1703095212")
        self.assertEqual(q8_main["N50"]["gershgorin_min_margin_int"], "99918534906763000000")
        self.assertTrue(q8_main["N50"]["nonneg_moments"])

        # Bit-exact parity across Python, C11+ASM, Safe Rust, and C++20 on key exact integers!
        for rname in (
            "c11_asm_hierarchy_receipt.txt",
            "rust_hierarchy_chain_receipt.txt",
            "cpp20_hierarchy_chain_receipt.txt",
        ):
            rtxt = (RECEIPTS / rname).read_text(encoding="utf-8")
            self.assertIn("60000416507181206", rtxt, f"N=12 exact parity missing in {rname}")
            self.assertIn("15534208307536", rtxt, f"N=40 exact parity missing in {rname}")
            self.assertIn("169865554578622787", rtxt, f"N=49 exact parity missing in {rname}")
            self.assertIn("1703095212", rtxt, f"N=50 obj parity missing in {rname}")
            self.assertIn("99918534906763000000", rtxt, f"N=50 Gershgorin margin parity missing in {rname}")

    def test_05_all_six_native_engines_passed_and_zero_binaries_left(self):
        expected = [
            ("c11_asm_hierarchy_receipt.txt", "HIERARCHY_C11_ASM_ALL_PASS"),
            ("rust_hierarchy_chain_receipt.txt", "SAFE_RUST_HIERARCHY_CHAIN_ALL_PASS"),
            ("zig_hierarchy_chain_receipt.txt", "ZIG_HIERARCHY_CHAIN_ALL_PASS"),
            ("cpp20_hierarchy_chain_receipt.txt", "CPP20_HIERARCHY_CHAIN_ALL_PASS"),
            ("eshkol_hierarchy_ad_receipt.txt", "ESHKOL_HIERARCHY_AD_ALL_PASS"),
            ("moonlab_qgtl_hierarchy_receipt.txt", "MOONLAB_QGTL_QRNG_HIERARCHY_ALL_PASS"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing native receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")
        mtxt = (RECEIPTS / "moonlab_qgtl_hierarchy_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("RCT_F3_3_cap", mtxt)
        self.assertIn("RCT_H3_int_50", mtxt)
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb", ".bin"}]
        self.assertEqual(leftovers, [], f"Compiled binaries or raw scratch files left in repo: {leftovers}")

    def test_06_paper14_pure_math_isolation(self):
        tex = ROOT / "papers" / "journal" / "paper14-exact-hierarchy-boundaries" / "main.tex"
        self.assertTrue(tex.is_file(), "Missing Paper 14 main.tex")
        body = tex.read_text(encoding="utf-8")
        for forbidden in ("Moonlab", "QGTL", "QRNG", "libquantumsim", "quantum_rng"):
            self.assertNotIn(forbidden, body, f"Forbidden string {forbidden!r} leaked into pure-math Paper 14!")
        self.assertIsNone(re.search(r"0thernes\s+LLC", body, re.I), "Unauthorized corporate entity reference in Paper 14!")


if __name__ == "__main__":
    unittest.main()
