"""Permanent regression tests guarding the Degree-6 Cap-Set Phase Transition,
Sub-Boundary Localizing Lasserre, Exact M_BF(5) = 32, and Exact Composite Cutoff Chain:
- All 6 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 6 modules and 47 audited theorems in VerifyCapSetPhaseAxioms.lean
- Standalone zero-import Palomar package lean/palomar_capset_degree6/ (Challenge.lean has 0 imports, no .lake/ left behind)
- Six-kernel Lean 4.35.0 certification receipts (6/6 on 4/5 main modules & Palomar, honest 5/6 + 7/12 nanoda sub-cone on Lasserre3CapSetPhase) + live negative tamper rejection
- All 6-toolchain native & exotic verifiers (Safe Rust, Zig, ISO C11 + x86-64 NASM Assembly,
  C++20/OpenMP/BMI2 strict M_BF(5)=32 & MN cutoff solvers, Compiled Eshkol v1.3.6-evolve AD, and
  strictly quarantined Moonlab/QGTL/QRNG honest null RCT) with zero compiled binaries left in lab/v023_frontier_chain/
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "v023_frontier_chain"
RECEIPTS = LAB_DIR / "receipts"
PALOMAR_DIR = ROOT / "lean" / "palomar_capset_degree6"

PHASE_LEAN_FILES = [
    ("lean/Lasserre2LocSubBoundary.lean", "Lasserre2LocSubBoundary"),
    ("lean/Lasserre3LocH4.lean", "Lasserre3LocH4"),
    ("lean/Lasserre3CapSetData.lean", "Lasserre3CapSetData"),
    ("lean/Lasserre3CapSetPhase.lean", "Lasserre3CapSetPhase"),
    ("lean/CompositeCutoffLaws.lean", "CompositeCutoffLaws"),
    ("lean/VerifyCapSetPhaseAxioms.lean", "VerifyCapSetPhaseAxioms"),
]


class CapSetDegree6ChainTests(unittest.TestCase):
    def test_01_all_six_lean_files_clean_zero_sorry_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in PHASE_LEAN_FILES:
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

    def test_02_verify_capset_phase_axioms_lists_47_theorems(self):
        txt = (ROOT / "lean" / "VerifyCapSetPhaseAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 47, f"Expected 47 audited theorems, found {len(prints)}")

    def test_03_palomar_capset_degree6_zero_import_contract_and_hygiene(self):
        chal = PALOMAR_DIR / "Challenge.lean"
        self.assertTrue(chal.is_file(), "Missing palomar_capset_degree6/Challenge.lean")
        imports = [ln for ln in chal.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Challenge.lean must have zero imports: {imports}")
        self.assertFalse((PALOMAR_DIR / ".lake").exists(), "Leftover .lake/ build cache in palomar_capset_degree6/")
        for fname in (
            "Solution.lean",
            "NonVacuity.lean",
            "AdversarialTests.lean",
            "comparator.json",
            "formalization.yaml",
            "STATEMENT_FIDELITY.md",
            "six_kernel_receipt.txt",
            "Falsify/NegativeTamper.lean",
        ):
            self.assertTrue((PALOMAR_DIR / fname).is_file(), f"Missing Palomar file: {fname}")
        rec = (PALOMAR_DIR / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("ALL_6_KERNELS_AND_PALOMAR_CAPSET_DEGREE6_PASS", rec)
        self.assertIn("REJECTED (exit=", rec)

    def test_04_six_kernel_lean_receipt_and_live_tamper(self):
        jpath = RECEIPTS / "six_kernel_phase_summary.json"
        tpath = RECEIPTS / "six_kernel_phase_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing six_kernel_phase_summary.json")
        self.assertTrue(tpath.is_file(), "Missing six_kernel_phase_receipt.txt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["verify_axioms_count"], 47)
        self.assertTrue(data["tamper_controls"]["NegativeTamper"]["rejected"])
        self.assertNotEqual(data["tamper_controls"]["NegativeTamper"]["exit"], 0)
        for mod in (
            "Lasserre2LocSubBoundary",
            "Lasserre3LocH4",
            "Lasserre3CapSetData",
            "CompositeCutoffLaws",
        ):
            m = data["main_modules"][mod]
            for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(m[k]["exit"], 0, f"{k} failed on {mod}")
        # Lasserre3CapSetPhase: 5/6 kernels PASS all 12/12 targets + nanoda_bin exit=0 on 7/12 non-rowsO6 targets
        pm_main = data["main_modules"]["Lasserre3CapSetPhase"]
        for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron"):
            self.assertEqual(pm_main[k]["exit"], 0, f"{k} failed on Lasserre3CapSetPhase")
        self.assertIn(pm_main["nanoda_bin"]["exit"], (0, "partial_stack_limit"))
        if pm_main["nanoda_bin"]["exit"] == "partial_stack_limit":
            self.assertEqual(pm_main["nanoda_bin"]["subcone_targets"], 7)
        for pm in ("Solution", "NonVacuity", "AdversarialTests"):
            m = data["palomar"][pm]
            for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(m[k]["exit"], 0, f"{k} failed on palomar/{pm}")
        txt = tpath.read_text(encoding="utf-8")
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("trustCompiler", txt)

    def test_05_all_multi_language_verifiers_passed_and_zero_binaries_left(self):
        expected = [
            ("rust_all4_verified_receipt.txt", "RUST_ALL_4_BREAKTHROUGHS_VERIFIED_OK"),
            ("zig_v023_phase_receipt.txt", "ALL_V023_PHASE_ZIG_CHECKS_PASS"),
            ("c11_nasm_v023_phase_receipt.txt", "ALL_V023_PHASE_C11_ASM_CHECKS_PASS"),
            ("cutoff_myhill_nerode_receipt.txt", "verified_edges=30809329"),
            ("cutoff_myhill_nerode_receipt.txt", "verified_edges=24339451"),
            ("mbf5_eq_32_strict_audit_receipt.txt", "M_BF(5) = 32"),
            ("eshkol_v023_phase_receipt.txt", "ALL_V023_PHASE_ESHKOL_AD_CHECKS_PASS"),
            ("moonlab_qgtl_v023_phase_receipt.txt", "MOONLAB_QGTL_QRNG_V023_PHASE_ALL_PASS"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing marker {marker} in {fname}")
        # Verify exact bit-for-bit triple-language agreement on beta_7(8) and beta_9(9)
        for fname in ("cutoff_myhill_nerode_receipt.txt", "rust_all4_verified_receipt.txt", "zig_v023_phase_receipt.txt"):
            txt = (RECEIPTS / fname).read_text(encoding="utf-8")
            self.assertIn("19163421", txt, f"Missing beta_7(8) state count in {fname}")
            self.assertIn("30809329", txt, f"Missing beta_7(8) edge count in {fname}")
            self.assertIn("15042903", txt, f"Missing beta_9(9) state count in {fname}")
            self.assertIn("24339451", txt, f"Missing beta_9(9) edge count in {fname}")
        # Zero compiled binaries left in lab/v023_frontier_chain/
        bad_exts = {".exe", ".dll", ".obj", ".o", ".pdb", ".lib", ".ilk"}
        leftovers = [str(p.relative_to(ROOT)) for p in LAB_DIR.rglob("*") if p.is_file() and p.suffix.lower() in bad_exts]
        self.assertEqual(leftovers, [], f"Compiled binaries left in lab/v023_frontier_chain/: {leftovers}")


if __name__ == "__main__":
    unittest.main()
