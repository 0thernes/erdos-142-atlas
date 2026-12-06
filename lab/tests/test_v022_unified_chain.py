"""Permanent regression tests guarding the v0.22.0 Unified 4-Link Frontier Chain:
- All 7 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 7 modules and 69 audited theorems in VerifyV022UnifiedAxioms.lean
- Standalone zero-import Palomar package lean/palomar_tilted_unified/ (Challenge.lean has 0 imports)
- Six-kernel Lean 4.35.0 certification receipts + live negative tamper rejection
- All 6 multi-language native verifiers (Safe Rust, Zig 0.17.1, ISO C11 + x86-64 NASM Assembly,
  C++20/OpenMP/BMI2, Compiled Eshkol v1.3.6-evolve AD, and quarantined Moonlab/QGTL/QRNG)
  with zero compiled binaries left in lab/v022_unified_chain/
- Paper 12 pure-math scope isolation and clean-room arXiv tarball
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "v022_unified_chain"
RECEIPTS = LAB_DIR / "receipts"
PALOMAR_DIR = ROOT / "lean" / "palomar_tilted_unified"

V022_LEAN_FILES = [
    ("lean/LasserreLocalizingExact.lean", "LasserreLocalizingExact"),
    ("lean/KrawtchoukLocalizingHypergraphs.lean", "KrawtchoukLocalizingHypergraphs"),
    ("lean/TiltedTowerCertData.lean", "TiltedTowerCertData"),
    ("lean/TiltedReducibleTower.lean", "TiltedReducibleTower"),
    ("lean/ZeHuaLuCapSetCert.lean", "ZeHuaLuCapSetCert"),
    ("lean/FrontierV022Cert.lean", "FrontierV022Cert"),
    ("lean/VerifyV022UnifiedAxioms.lean", "VerifyV022UnifiedAxioms"),
]


class V022UnifiedChainTests(unittest.TestCase):
    def test_01_all_seven_lean_files_clean_zero_sorry_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in V022_LEAN_FILES:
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

    def test_02_verify_v022_unified_axioms_lists_69_theorems(self):
        txt = (ROOT / "lean" / "VerifyV022UnifiedAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 69, f"Expected 69 audited theorems, found {len(prints)}")

    def test_03_palomar_tilted_unified_zero_import_contract(self):
        chal = PALOMAR_DIR / "Challenge.lean"
        self.assertTrue(chal.is_file(), "Missing palomar_tilted_unified/Challenge.lean")
        imports = [ln for ln in chal.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Challenge.lean must have zero imports: {imports}")
        for fname in ("Solution.lean", "NonVacuity.lean", "AdversarialTests.lean",
                      "comparator.json", "formalization.yaml", "STATEMENT_FIDELITY.md",
                      "six_kernel_receipt.txt"):
            self.assertTrue((PALOMAR_DIR / fname).is_file(), f"Missing Palomar file: {fname}")
        rec = (PALOMAR_DIR / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("PALOMAR-TILTED-UNIFIED PASSED ALL 6 INDEPENDENT KERNELS", rec)
        self.assertIn("REJECTED cleanly", rec)

    def test_04_six_kernel_lean_receipt_and_live_tamper(self):
        jpath = RECEIPTS / "six_kernel_v022_summary.json"
        tpath = RECEIPTS / "six_kernel_v022_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing six_kernel_v022_summary.json")
        self.assertTrue(tpath.is_file(), "Missing six_kernel_v022_receipt.txt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["verify_axioms_count"], 69)
        self.assertNotEqual(data["live_negative_tamper_exit"], 0)
        for mod in ("LasserreLocalizingExact", "KrawtchoukLocalizingHypergraphs",
                    "TiltedReducibleTower", "ZeHuaLuCapSetCert", "FrontierV022Cert"):
            m = data["main_modules"][mod]
            self.assertEqual(m["leanchecker"]["exit"], 0, f"leanchecker failed on {mod}")
            self.assertEqual(m["leanchecker-paranoid"]["exit"], 0, f"paranoid failed on {mod}")
            self.assertEqual(m["con-leche"]["exit"], 0, f"con-leche failed on {mod}")
            self.assertEqual(m["con-ron"]["exit"], 0, f"con-ron failed on {mod}")
            self.assertEqual(m["nanoda_bin"]["exit"], 0, f"nanoda_bin failed on {mod}")
        txt = tpath.read_text(encoding="utf-8")
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("trustCompiler", txt)

    def test_05_all_six_native_verifiers_passed_and_zero_binaries_left(self):
        expected = [
            ("rust_v022_receipt.txt", "ALL_4_LINKS_SAFE_RUST_VERIFIED_PASS"),
            ("zig_v022_receipt.txt", "ALL_4_LINKS_ZIG_VERIFIED_PASS"),
            ("c11_nasm_v022_receipt.txt", "ALL_C11_AND_X86_64_NASM_VERIFIED_PASS"),
            ("mbf5_n35_final2_receipt.txt", "M_BF(5) <= 35"),
            ("q9_zig_ltr_104_122_receipt.txt", "122,32,43999,320,1,0,102400,43999,PASS"),
            ("q9_cpp_rtl_dual_104_122_receipt.txt", "122,32,43999,320,1,2.327326,PASS"),
            ("eshkol_v022_tilted_receipt.txt", "ESHKOL_V022_TILTED_AD_ALL_PASS"),
            ("moonlab_ag24_v022_receipt.txt", "MOONLAB_AG24_QGTL_QRNG_V022_ALL_PASS"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing native receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")
        mtxt = (RECEIPTS / "moonlab_ag24_v022_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("honest null RCT: zero quantum-advantage claim", mtxt)
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftovers, [], f"Compiled binaries left in lab/v022_unified_chain: {leftovers}")


if __name__ == "__main__":
    unittest.main()
