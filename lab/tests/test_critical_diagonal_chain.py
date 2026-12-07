"""Permanent regression tests guarding the 4-Link Critical-Diagonal Frontier Chain (CD26, Paper 16):
- All 5 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 5 modules and 48 audited theorems in VerifyCriticalDiagV23Axioms.lean
- Standalone zero-import Palomar package lean/palomar_critical_diagonal_v23/ (Challenge.lean has 0 imports, zero .lake/ cache)
- Six-kernel Lean 4.35.0 certification receipts + live negative tamper rejection
- All 5 multi-language native verifiers (Safe Rust, Zig, C++20/OpenMP/ASM, Compiled Eshkol v1.3.6-evolve AD,
  and quarantined Moonlab/QGTL/QRNG) with zero compiled binaries left in lab/critical_diagonal_chain/
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "critical_diagonal_chain"
RECEIPTS = LAB_DIR / "receipts"
PALOMAR_DIR = ROOT / "lean" / "palomar_critical_diagonal_v23"

CD26_LEAN_FILES = [
    ("lean/LasserreCriticalDiagonalAllR.lean", "LasserreCriticalDiagonalAllR"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "Lasserre2AllPrimesCapSet"),
    ("lean/BaerNilpotentAndArfProduct.lean", "BaerNilpotentAndArfProduct"),
    ("lean/SharpIntervalSaturation.lean", "SharpIntervalSaturation"),
    ("lean/VerifyCriticalDiagV23Axioms.lean", "VerifyCriticalDiagV23Axioms"),
]


class CriticalDiagonalChainTests(unittest.TestCase):
    def test_01_all_five_lean_files_clean_zero_sorry_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in CD26_LEAN_FILES:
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

    def test_02_verify_critical_diag_axioms_lists_48_theorems(self):
        txt = (ROOT / "lean" / "VerifyCriticalDiagV23Axioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 48, f"Expected 48 audited theorems, found {len(prints)}")

    def test_03_palomar_critical_diagonal_zero_import_contract_and_no_lake(self):
        chal = PALOMAR_DIR / "Challenge.lean"
        self.assertTrue(chal.is_file(), "Missing palomar_critical_diagonal_v23/Challenge.lean")
        imports = [ln for ln in chal.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Challenge.lean must have zero imports: {imports}")
        for fname in ("Solution.lean", "NonVacuity.lean", "AdversarialTests.lean",
                      "comparator.json", "formalization.yaml", "STATEMENT_FIDELITY.md",
                      "README.md", "six_kernel_receipt.txt"):
            self.assertTrue((PALOMAR_DIR / fname).is_file(), f"Missing Palomar file: {fname}")
        self.assertFalse((PALOMAR_DIR / ".lake").exists(), "Palomar .lake/ cache must be cleaned (A24)")
        rec = (PALOMAR_DIR / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("ALL 6 INDEPENDENT KERNELS", rec)
        self.assertIn("REJECTED cleanly", rec)

    def test_04_six_kernel_lean_receipt_and_live_tamper(self):
        jpath = RECEIPTS / "six_kernel_cd26_summary.json"
        tpath = RECEIPTS / "six_kernel_cd26_receipt.txt"
        vpath = RECEIPTS / "verify_axioms_cd26_verbatim.txt"
        self.assertTrue(jpath.is_file(), "Missing six_kernel_cd26_summary.json")
        self.assertTrue(tpath.is_file(), "Missing six_kernel_cd26_receipt.txt")
        self.assertTrue(vpath.is_file(), "Missing verify_axioms_cd26_verbatim.txt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["verify_axioms_count"], 48)
        self.assertNotEqual(data["live_negative_tamper_exit"], 0)
        for mod in ("LasserreCriticalDiagonalAllR", "Lasserre2AllPrimesCapSet",
                    "BaerNilpotentAndArfProduct", "SharpIntervalSaturation"):
            m = data["main_modules"][mod]
            self.assertEqual(m["leanchecker"]["exit"], 0, f"leanchecker failed on {mod}")
            self.assertEqual(m["leanchecker-paranoid"]["exit"], 0, f"paranoid failed on {mod}")
            self.assertEqual(m["con-leche"]["exit"], 0, f"con-leche failed on {mod}")
            self.assertEqual(m["con-ron"]["exit"], 0, f"con-ron failed on {mod}")
            self.assertEqual(m["nanoda_bin"]["exit"], 0, f"nanoda_bin failed on {mod}")
        for pm in ("AdversarialTests", "NonVacuity"):
            m = data["palomar"][pm]
            for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(m[k]["exit"], 0, f"{k} failed on palomar/{pm}")
        for txt in (tpath.read_text(encoding="utf-8"), vpath.read_text(encoding="utf-8")):
            self.assertNotIn("sorryAx", txt)
            self.assertNotIn("ofReduceBool", txt)
            self.assertNotIn("trustCompiler", txt)

    def test_05_all_five_native_verifiers_passed_and_zero_binaries_left(self):
        expected = [
            ("rust_cd26_receipt.txt", "SAFE_RUST_CD26_CHAIN_ALL_PASS"),
            ("zig_cd26_receipt.txt", "ZIG_CD26_CHAIN_ALL_PASS"),
            ("cpp20_asm_cd26_receipt.txt", "CPP20_ASM_CD26_CHAIN_ALL_PASS"),
            ("eshkol_cd26_ad_receipt.txt", "ESHKOL_CD26_AD_ALL_PASS"),
            ("moonlab_qgtl_qrng_cd26_receipt.txt", "MOONLAB_QGTL_QRNG_CD26_ALL_PASS"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing native receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")
        mtxt = (RECEIPTS / "moonlab_qgtl_qrng_cd26_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("HONEST_NULL_QUARANTINED", mtxt)
        jpath = RECEIPTS / "multilang_cd26_summary.json"
        self.assertTrue(jpath.is_file(), "Missing multilang_cd26_summary.json")
        summary = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertTrue(summary["all_pass"], "multilang_cd26_summary all_pass must be True")
        self.assertEqual(len(summary["engines"]), 5)
        for ename, info in summary["engines"].items():
            self.assertTrue(info["pass"], f"Engine {ename} did not pass")
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftovers, [], f"Compiled binaries left in lab/critical_diagonal_chain: {leftovers}")


if __name__ == "__main__":
    unittest.main()
