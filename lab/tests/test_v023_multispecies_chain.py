"""Permanent regression tests guarding the v0.23.0 Five-Link Unified Frontier Chain:
- All 7 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 7 modules and 53 audited theorems in VerifyV023UnifiedAxioms.lean
- Standalone zero-import Palomar package lean/palomar_multispecies_chain/ (Challenge.lean has 0 imports, no .lake/ left behind)
- Six-kernel Lean 4.35.0 certification receipts + live negative tamper rejection
- All 8-language native verifiers (Safe Rust, Zig 0.17.1, ISO C11 + x86-64 NASM Assembly,
  C++20/OpenMP/BMI2 1+eps df-pn & cutoff solver, Compiled Eshkol v1.3.6-evolve AD, and
  quarantined Moonlab/QGTL/QRNG honest null RCT) with zero compiled binaries left in lab/v023_multispecies_chain/
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "v023_multispecies_chain"
RECEIPTS = LAB_DIR / "receipts"
PALOMAR_DIR = ROOT / "lean" / "palomar_multispecies_chain"

V023_LEAN_FILES = [
    ("lean/MultiSpeciesCertData.lean", "MultiSpeciesCertData"),
    ("lean/MultiSpeciesReducibleTower.lean", "MultiSpeciesReducibleTower"),
    ("lean/SubKrawtchoukCapAndH3Loc.lean", "SubKrawtchoukCapAndH3Loc"),
    ("lean/SubKrawtchoukUniversalLoc.lean", "SubKrawtchoukUniversalLoc"),
    ("lean/SubKrawtchoukH4Loc.lean", "SubKrawtchoukH4Loc"),
    ("lean/FrontierV023Cert.lean", "FrontierV023Cert"),
    ("lean/VerifyV023UnifiedAxioms.lean", "VerifyV023UnifiedAxioms"),
]


class V023MultiSpeciesChainTests(unittest.TestCase):
    def test_01_all_seven_lean_files_clean_zero_sorry_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in V023_LEAN_FILES:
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

    def test_02_verify_v023_unified_axioms_lists_53_theorems(self):
        txt = (ROOT / "lean" / "VerifyV023UnifiedAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 53, f"Expected 53 audited theorems, found {len(prints)}")

    def test_03_palomar_multispecies_chain_zero_import_contract_and_hygiene(self):
        chal = PALOMAR_DIR / "Challenge.lean"
        self.assertTrue(chal.is_file(), "Missing palomar_multispecies_chain/Challenge.lean")
        imports = [ln for ln in chal.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Challenge.lean must have zero imports: {imports}")
        self.assertFalse((PALOMAR_DIR / ".lake").exists(), "Leftover .lake/ build cache in palomar_multispecies_chain/")
        for fname in (
            "Solution.lean",
            "NonVacuity.lean",
            "AdversarialTests.lean",
            "comparator.json",
            "formalization.yaml",
            "STATEMENT_FIDELITY.md",
            "six_kernel_receipt.txt",
        ):
            self.assertTrue((PALOMAR_DIR / fname).is_file(), f"Missing Palomar file: {fname}")
        rec = (PALOMAR_DIR / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("PALOMAR-MULTISPECIES-CHAIN PASSED ALL 6 INDEPENDENT KERNELS", rec)
        self.assertIn("REJECTED cleanly", rec)

    def test_04_six_kernel_lean_receipt_and_live_tamper(self):
        jpath = RECEIPTS / "six_kernel_v023_summary.json"
        tpath = RECEIPTS / "six_kernel_v023_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing six_kernel_v023_summary.json")
        self.assertTrue(tpath.is_file(), "Missing six_kernel_v023_receipt.txt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["verify_axioms_count"], 53)
        self.assertNotEqual(data["live_negative_tamper_exit"], 0)
        for mod in (
            "MultiSpeciesReducibleTower",
            "SubKrawtchoukCapAndH3Loc",
            "SubKrawtchoukUniversalLoc",
            "SubKrawtchoukH4Loc",
            "FrontierV023Cert",
        ):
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

    def test_05_all_multi_language_verifiers_passed_and_zero_binaries_left(self):
        expected = [
            ("rust_v023_receipt.txt", "RUST_V023_MULTISPECIES_ALL_PASS"),
            ("zig_v023_receipt.txt", "ZIG_V023_MULTISPECIES_ALL_PASS"),
            ("c11_nasm_v023_receipt.txt", "C11_NASM_V023_ALL_PASS"),
            ("mbf5_v023_tt26_closure_receipt.txt", "mv=13 => Maker"),
            ("mbf5_exact_sweep_34_33_32_31_receipt.txt", "DFPN_SUMMARY k=5 N=34 BF: Maker=16/17"),
            ("k9_k8_exact_ladder_v023_receipt.txt", "RESULT k=8 D=10 frac=43/56 (0.767857) status=PROVED"),
            ("k9_d9_upper_39_49_receipt.txt", "RESULT k=9 D=9 frac=39/49 (0.795918) status=PROVED"),
            ("eshkol_v023_ad_receipt.txt", "ESHKOL_V023_MULTISPECIES_AD_ALL_PASS"),
            ("moonlab_qgtl_qrng_v023_receipt.txt", "MOONLAB_QGTL_QRNG_V023_ALL_PASS"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing native receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")
        mtxt = (RECEIPTS / "moonlab_qgtl_qrng_v023_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("honest null RCT: zero quantum-advantage claim", mtxt)
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftovers, [], f"Compiled binaries left in lab/v023_multispecies_chain: {leftovers}")


if __name__ == "__main__":
    unittest.main()
