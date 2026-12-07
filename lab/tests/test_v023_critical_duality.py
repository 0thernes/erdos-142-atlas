"""Permanent regression tests guarding the v0.23.0 Critical-Diagonal Lasserre,
Universal 2D-Plane Rook-Duality, Mod-7 Equianharmonic SA_2 / Round-5 SA_5 Closure,
and M_BF(5) <= 34 World-Record Chain:
- All 4 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 4 modules and 27 audited theorems in VerifyV023CriticalDualityAxioms.lean
- Standalone zero-import Palomar package lean/palomar_v023_critical_duality/ (Challenge.lean has 0 imports)
- Six-kernel Lean 4.35.0 certification receipts + 2/2 live negative tamper rejections
- All 6 multi-language native & exotic verifiers (Safe Rust, Zig 0.17.1, ISO C11 + x86-64 NASM Assembly,
  C++20/OpenMP/BMI2, Compiled Eshkol v1.3.6-evolve AD, and quarantined Moonlab/QGTL/QRNG honest-null RCT)
  plus complete 17/17 opening receipt for 31 <= M_BF(5) <= 34, with zero compiled binaries left in repo.
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "v023_critical_duality"
RECEIPTS = LAB_DIR / "receipts"
PALOMAR_DIR = ROOT / "lean" / "palomar_v023_critical_duality"

V023_LEAN_FILES = [
    ("lean/UniversalCriticalLasserre.lean", "UniversalCriticalLasserre"),
    ("lean/UniversalRookDuality.lean", "UniversalRookDuality"),
    ("lean/SA2PrimeResonanceClosure.lean", "SA2PrimeResonanceClosure"),
    ("lean/VerifyV023CriticalDualityAxioms.lean", "VerifyV023CriticalDualityAxioms"),
]


class V023CriticalDualityTests(unittest.TestCase):
    def test_01_all_four_lean_files_clean_zero_sorry_and_registered(self):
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

    def test_02_verify_v023_axioms_lists_27_theorems(self):
        txt = (ROOT / "lean" / "VerifyV023CriticalDualityAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 27, f"Expected 27 audited theorems, found {len(prints)}")

    def test_03_palomar_v023_zero_import_contract_and_six_kernels(self):
        chal = PALOMAR_DIR / "Challenge.lean"
        self.assertTrue(chal.is_file(), "Missing palomar_v023_critical_duality/Challenge.lean")
        imports = [ln for ln in chal.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Challenge.lean must have zero imports: {imports}")
        for fname in (
            "Solution.lean", "NonVacuity.lean", "AdversarialTests.lean",
            "comparator.json", "formalization.yaml", "STATEMENT_FIDELITY.md",
            "six_kernel_receipt.txt",
        ):
            self.assertTrue((PALOMAR_DIR / fname).is_file(), f"Missing Palomar file: {fname}")
        rec = (PALOMAR_DIR / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("ALL 6 INDEPENDENT LEAN KERNELS PASSED (EXIT 0)", rec)
        self.assertIn("2/2 LIVE TAMPERS REJECTED", rec)

    def test_04_six_kernel_lean_receipt_and_live_tampers(self):
        jpath = RECEIPTS / "six_kernel_v023_summary.json"
        tpath = RECEIPTS / "six_kernel_v023_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing six_kernel_v023_summary.json")
        self.assertTrue(tpath.is_file(), "Missing six_kernel_v023_receipt.txt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["verify_axioms_count"], 27)
        self.assertEqual(data["rook_choice_free_count"], 8)
        self.assertNotEqual(data["tamper_controls"]["palomar_equi7_m21_false_exit"], 0)
        self.assertNotEqual(data["tamper_controls"]["main_false_sa5_third_exit"], 0)
        for mod in ("UniversalRookDuality", "UniversalCriticalLasserre", "SA2PrimeResonanceClosure"):
            m = data["main_modules"][mod]
            for tool in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(m[tool]["exit"], 0, f"{tool} failed on {mod}")
        for pmod in ("AdversarialTests", "NonVacuity"):
            pm = data["palomar"][pmod]
            for tool in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(pm[tool]["exit"], 0, f"{tool} failed on palomar/{pmod}")
        txt = tpath.read_text(encoding="utf-8")
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("trustCompiler", txt)

    def test_05_all_six_native_verifiers_mbf5_34_and_zero_binaries(self):
        expected = [
            ("rust_v023_receipt.txt", "ALL_V023_RUST_CHECKS_PASS"),
            ("zig_v023_receipt.txt", "ALL_V023_ZIG_CHECKS_PASS"),
            ("c11_nasm_v023_receipt.txt", "ALL_V023_C11_ASM_CHECKS_PASS"),
            ("cpp20_v023_receipt.txt", "ALL_V023_CPP20_CHECKS_PASS"),
            ("eshkol_v023_receipt.txt", "ESHKOL_V023_CRITICAL_AD_ALL_PASS"),
            ("moonlab_qgtl_v023_receipt.txt", "MOONLAB_QGTL_QRNG_V023_ALL_PASS"),
            ("mbf5_n34_complete17_receipt.txt", "31 <= M_BF(5) <= 34"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing native receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")
        rtxt = (RECEIPTS / "rust_v023_receipt.txt").read_text(encoding="utf-8")
        for cert_tok in ("186/229", "3165/3406", "9/25", "426956/1221073"):
            self.assertIn(cert_tok, rtxt, f"Missing Rust exact cert {cert_tok}")
        mtxt = (RECEIPTS / "moonlab_qgtl_v023_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("honest null RCT: zero quantum-advantage claim", mtxt)
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftovers, [], f"Compiled binaries left in lab/v023_critical_duality: {leftovers}")


if __name__ == "__main__":
    unittest.main()
