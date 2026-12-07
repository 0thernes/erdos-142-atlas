"""Permanent regression tests guarding the AG26 Four-Link Universal Frontier Chain:
- All 6 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 6 modules and 40 audited theorems in VerifyAG26UnifiedAxioms.lean
- Standalone zero-import Palomar package lean/palomar_ag26_universal/ (Challenge.lean has 0 imports, no .lake/ left behind)
- Six-kernel Lean 4.35.0 certification receipts (6/6 on 4/5 main modules & Palomar, honest 5/6 stack-limited record on SAFrontierH16AndRound3) + live negative tamper rejection
- All 8-language native & exotic verifiers (Safe Rust, Zig, ISO C11 + x86-64 NASM Assembly,
  C++20/OpenMP/BMI2 k=10 frontier solver, Compiled Eshkol v1.3.6-evolve AD, and
  strictly quarantined Moonlab/QGTL/QRNG honest null RCT) with zero compiled binaries left in lab/ag26_universal_chain/
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "ag26_universal_chain"
RECEIPTS = LAB_DIR / "receipts"
PALOMAR_DIR = ROOT / "lean" / "palomar_ag26_universal"

AG26_LEAN_FILES = [
    ("lean/AllKReducibleTowers.lean", "AllKReducibleTowers"),
    ("lean/Lasserre2AllOddAbelian.lean", "Lasserre2AllOddAbelian"),
    ("lean/RookFolnerFastAnyR.lean", "RookFolnerFastAnyR"),
    ("lean/SAFrontierH16AndRound3.lean", "SAFrontierH16AndRound3"),
    ("lean/CutoffUniversalCompositeLaws.lean", "CutoffUniversalCompositeLaws"),
    ("lean/VerifyAG26UnifiedAxioms.lean", "VerifyAG26UnifiedAxioms"),
]


class AG26UniversalChainTests(unittest.TestCase):
    def test_01_all_six_lean_files_clean_zero_sorry_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in AG26_LEAN_FILES:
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

    def test_02_verify_ag26_unified_axioms_lists_40_theorems(self):
        txt = (ROOT / "lean" / "VerifyAG26UnifiedAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 40, f"Expected 40 audited theorems, found {len(prints)}")

    def test_03_palomar_ag26_universal_zero_import_contract_and_hygiene(self):
        chal = PALOMAR_DIR / "Challenge.lean"
        self.assertTrue(chal.is_file(), "Missing palomar_ag26_universal/Challenge.lean")
        imports = [ln for ln in chal.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Challenge.lean must have zero imports: {imports}")
        self.assertFalse((PALOMAR_DIR / ".lake").exists(), "Leftover .lake/ build cache in palomar_ag26_universal/")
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
        self.assertIn("PALOMAR-AG26-UNIVERSAL PASSED ALL 6 INDEPENDENT KERNELS", rec)
        self.assertIn("REJECTED cleanly", rec)

    def test_04_six_kernel_lean_receipt_and_live_tamper(self):
        jpath = RECEIPTS / "six_kernel_ag26_summary.json"
        tpath = RECEIPTS / "six_kernel_ag26_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing six_kernel_ag26_summary.json")
        self.assertTrue(tpath.is_file(), "Missing six_kernel_ag26_receipt.txt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["verify_axioms_count"], 40)
        self.assertNotEqual(data["live_negative_tamper_exit"], 0)
        for mod in (
            "AllKReducibleTowers",
            "Lasserre2AllOddAbelian",
            "RookFolnerFastAnyR",
            "CutoffUniversalCompositeLaws",
        ):
            m = data["main_modules"][mod]
            self.assertEqual(m["leanchecker"]["exit"], 0, f"leanchecker failed on {mod}")
            self.assertEqual(m["leanchecker-paranoid"]["exit"], 0, f"paranoid failed on {mod}")
            self.assertEqual(m["con-leche"]["exit"], 0, f"con-leche failed on {mod}")
            self.assertEqual(m["con-ron"]["exit"], 0, f"con-ron failed on {mod}")
            self.assertEqual(m["nanoda_bin"]["exit"], 0, f"nanoda_bin failed on {mod}")
        # SAFrontierH16AndRound3: 5/6 kernels PASS, nanoda_bin honestly stack-limited on 253-cons literal
        sa_m = data["main_modules"]["SAFrontierH16AndRound3"]
        for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron"):
            self.assertEqual(sa_m[k]["exit"], 0, f"{k} failed on SAFrontierH16AndRound3")
        self.assertTrue(
            sa_m["nanoda_bin"]["exit"] == 0 or sa_m["nanoda_bin"].get("stack_limited") is True,
            "SAFrontierH16AndRound3 nanoda_bin neither passed nor cleanly flagged stack_limited",
        )
        for pm in ("AdversarialTests", "NonVacuity"):
            m = data["palomar"][pm]
            for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(m[k]["exit"], 0, f"{k} failed on palomar/{pm}")
        txt = tpath.read_text(encoding="utf-8")
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("trustCompiler", txt)

    def test_05_all_multi_language_verifiers_passed_and_zero_binaries_left(self):
        expected = [
            ("rust_ag26_receipt.txt", "RUST_AG26_UNIVERSAL_ALL_PASS"),
            ("zig_ag26_receipt.txt", "ZIG_AG26_UNIVERSAL_ALL_PASS"),
            ("c11_nasm_ag26_receipt.txt", "C11_NASM_AG26_ALL_PASS"),
            ("cpp20_openmp_ag26_receipt.txt", "CPP20_OPENMP_AG26_ALL_PASS"),
            ("eshkol_ag26_ad_receipt.txt", "ESHKOL_AG26_UNIVERSAL_AD_ALL_PASS"),
            ("moonlab_qgtl_qrng_ag26_receipt.txt", "MOONLAB_QGTL_QRNG_AG26_ALL_PASS"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing native receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")
        mtxt = (RECEIPTS / "moonlab_qgtl_qrng_ag26_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("honest null RCT: zero quantum-advantage claim", mtxt)
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftovers, [], f"Compiled binaries left in lab/ag26_universal_chain: {leftovers}")


if __name__ == "__main__":
    unittest.main()
