"""Permanent regression tests guarding the Degree-6 Cap-Set Sandwich & Universal
Prime-Resonance 4-Link Frontier Chain (Paper 21):
- All 7 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all 7 modules and 26 audited theorems in VerifyCapSetDeg6SandwichAxioms.lean
- Standalone zero-import Palomar package lean/palomar_capset_deg6_sandwich/ (Challenge.lean has 0 imports)
  passing all 6 independent Lean kernels + live negative tamper rejection
- Multi-kernel Lean 4.35.0 certification receipts (6/6 on 22/26 theorems across Links 1-3, Master Synthesis,
  and Link 4A universal coprime-step no-go; 5/6 on Link 4B H_17 290-pattern cert + documented Windows 1 MiB
  nanoda_bin stack limit) + live NegativeTamperCapSetDeg6.lean rejection (exit != 0)
- All 6 multi-language native & exotic verifiers (Safe Rust #![forbid(unsafe_code)], Zig 0.17.1,
  ISO C11 + x86-64 NASM Assembly, C++20/OpenMP zero-symmetry concrete spectral eigensolver,
  Compiled Eshkol v1.3.6-evolve AD, and strictly quarantined Moonlab/QGTL/QRNG honest-null RCT),
  with zero compiled binaries left in the repository.
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "capset_deg6_sandwich_chain"
RECEIPTS = LAB_DIR / "receipts"
QUARANTINE = LAB_DIR / "quantum_quarantine"
PALOMAR_DIR = ROOT / "lean" / "palomar_capset_deg6_sandwich"

CHAIN_LEAN_FILES = [
    ("lean/Lasserre3CapSetCert.lean", "Lasserre3CapSetCert"),
    ("lean/Lasserre3CapSetPairs.lean", "Lasserre3CapSetPairs"),
    ("lean/Lasserre3CapSetLinearBarrier.lean", "Lasserre3CapSetLinearBarrier"),
    ("lean/Lasserre3CapSetUpper.lean", "Lasserre3CapSetUpper"),
    ("lean/Lasserre3CapSetF33Exact.lean", "Lasserre3CapSetF33Exact"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "SA2PrimeResonanceAllOddP"),
    ("lean/VerifyCapSetDeg6SandwichAxioms.lean", "VerifyCapSetDeg6SandwichAxioms"),
]


class CapSetDeg6SandwichChainTests(unittest.TestCase):
    def test_01_all_seven_lean_files_clean_zero_sorry_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in CHAIN_LEAN_FILES:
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
        self.assertTrue((ROOT / "lean" / "NegativeTamperCapSetDeg6.lean").is_file())
        self.assertNotIn('name = "NegativeTamperCapSetDeg6"', lake)

    def test_02_verify_axioms_lists_26_theorems(self):
        txt = (ROOT / "lean" / "VerifyCapSetDeg6SandwichAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 26, f"Expected 26 audited theorems, found {len(prints)}")

    def test_03_palomar_zero_import_contract_and_six_kernels(self):
        chal = PALOMAR_DIR / "Challenge.lean"
        self.assertTrue(chal.is_file(), "Missing palomar_capset_deg6_sandwich/Challenge.lean")
        imports = [ln for ln in chal.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Challenge.lean must have zero imports: {imports}")
        for fname in (
            "Solution.lean", "NonVacuity.lean", "AdversarialTests.lean",
            "NegativeTamperPalomar.lean", "comparator.json", "formalization.yaml",
            "STATEMENT_FIDELITY.md", "six_kernel_receipt.txt",
        ):
            self.assertTrue((PALOMAR_DIR / fname).is_file(), f"Missing Palomar file: {fname}")
        rec = (PALOMAR_DIR / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("PASSED ALL 6/6 INDEPENDENT LEAN KERNELS + LIVE TAMPER REJECTION!", rec)
        self.assertIn("[TAMPER] NegativeTamperPalomar.lean: REJECTED cleanly (exit=1", rec)
        for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
            self.assertNotIn(bad, rec)

    def test_04_six_kernel_lean_receipt_and_live_tamper(self):
        jpath = RECEIPTS / "six_kernel_results.json"
        tpath = RECEIPTS / "six_kernel_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing six_kernel_results.json")
        self.assertTrue(tpath.is_file(), "Missing six_kernel_receipt.txt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["headline_theorems_count"], 26)
        self.assertEqual(len(data["axioms"]), 26)
        self.assertNotEqual(data["tamper"]["exit"], 0)
        for mod in data["modules"]:
            self.assertEqual(data["leanchecker"][mod]["exit"], 0)
            self.assertEqual(data["leanchecker_paranoid"][mod]["exit"], 0)
        for grp in (
            "Lasserre3CapSetBarrier",
            "Lasserre3CapSetUpper",
            "Lasserre3CapSetF33Exact",
            "SA2PrimeResonanceAllOddP_Universal",
            "VerifyCapSetDeg6SandwichAxioms",
        ):
            g = data["exports"][grp]
            self.assertEqual(g["con_leche"]["exit"], 0, f"con-leche failed on {grp}")
            self.assertEqual(g["con_ron"]["exit"], 0, f"con-ron failed on {grp}")
            self.assertEqual(g["nanoda_bin"]["exit"], 0, f"nanoda_bin failed on {grp}")
        h17 = data["exports"]["SA2PrimeResonanceAllOddP_H17"]
        self.assertEqual(h17["con_leche"]["exit"], 0)
        self.assertEqual(h17["con_ron"]["exit"], 0)
        txt = tpath.read_text(encoding="utf-8")
        for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
            self.assertNotIn(bad, txt)

    def test_05_all_six_native_verifiers_and_zero_binaries(self):
        expected = [
            (RECEIPTS / "rust_chain_receipt.txt", "ALL_CAPSET_DEG6_RUST_CHECKS_PASS"),
            (RECEIPTS / "zig_chain_receipt.txt", "ALL_CAPSET_DEG6_ZIG_CHECKS_PASS"),
            (RECEIPTS / "c11_nasm_chain_receipt.txt", "ALL_CAPSET_DEG6_C11_ASM_CHECKS_PASS"),
            (RECEIPTS / "cpp20_chain_receipt.txt", "ALL_CAPSET_DEG6_CPP20_CHECKS_PASS"),
            (RECEIPTS / "eshkol_chain_receipt.txt", "ESHKOL_CAPSET_DEG6_AD_ALL_PASS"),
            (QUARANTINE / "moonlab_qgtl_receipt.txt", "MOONLAB_QGTL_QRNG_CAPSET_DEG6_ALL_PASS"),
        ]
        for p, marker in expected:
            self.assertTrue(p.is_file(), f"Missing native receipt: {p}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {p}")
        rtxt = (RECEIPTS / "rust_chain_receipt.txt").read_text(encoding="utf-8")
        for tok in ("3856/4129", "REJECTED cleanly", "MAXIMAL_LINE_FREE"):
            self.assertIn(tok, rtxt, f"Missing Rust exact cert token {tok}")
        mtxt = (QUARANTINE / "moonlab_qgtl_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("honest null RCT: zero quantum-advantage claim", mtxt)
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftovers, [], f"Compiled binaries left in lab/capset_deg6_sandwich_chain: {leftovers}")


if __name__ == "__main__":
    unittest.main()
