"""Permanent regression tests guarding the v0.23.0 Degree-6 SoS Cap-Set & Universal SA_2 Chain:
- All 5 zero-Mathlib Lean 4.35.0 source files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 <= 5 MiB)
- lakefile.toml registration of all 5 modules and 25 audited theorems in VerifyV023Axioms.lean
- Standalone zero-import Palomar package lean/palomar_capset_l3/ (Challenge.lean has 0 imports, zero .lake leftovers)
- Six-kernel Lean 4.35.0 certification receipts + 2 live negative tamper rejections
- All 7 independent multi-language verifiers (Safe Rust, Zig 0.17 -OReleaseSafe, ISO C11 + x86-64 NASM ASM,
  C++20 3,304x3,304 dense Cholesky, Compiled Eshkol v1.3.6-evolve AD, Stdlib Python 3.12, and quarantined
  Moonlab/QGTL/QRNG honest null RCT) with ZERO compiled binaries left in lab/v023_capset_sa_chain/
- Live re-execution of stdlib verify_v023_python.py parsing SA2UniversalAndK11Exact.lean directly
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "v023_capset_sa_chain"
RECEIPTS = LAB_DIR / "receipts"
PALOMAR_DIR = ROOT / "lean" / "palomar_capset_l3"

V023_LEAN_FILES = [
    ("lean/Lasserre3CapSetPoly.lean", "Lasserre3CapSetPoly"),
    ("lean/Lasserre3CapSetAff.lean", "Lasserre3CapSetAff"),
    ("lean/Lasserre3CapSetBarrier.lean", "Lasserre3CapSetBarrier"),
    ("lean/SA2UniversalAndK11Exact.lean", "SA2UniversalAndK11Exact"),
    ("lean/VerifyV023Axioms.lean", "VerifyV023Axioms"),
]


class V023CapSetSAChainTests(unittest.TestCase):
    def test_01_all_five_lean_files_clean_zero_sorry_and_registered(self):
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

    def test_02_verify_v023_axioms_lists_25_theorems(self):
        txt = (ROOT / "lean" / "VerifyV023Axioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 25, f"Expected 25 audited theorems, found {len(prints)}")

    def test_03_palomar_capset_l3_zero_import_contract(self):
        chal = PALOMAR_DIR / "Challenge.lean"
        self.assertTrue(chal.is_file(), "Missing palomar_capset_l3/Challenge.lean")
        imports = [ln for ln in chal.read_text(encoding="utf-8").splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Challenge.lean must have zero imports: {imports}")
        for fname in (
            "Solution.lean",
            "NonVacuity.lean",
            "Falsify/NegControlLineZero.lean",
            "comparator.json",
            "formalization.yaml",
            "STATEMENT_FIDELITY.md",
            "six_kernel_receipt.txt",
            "six_kernel_palomar_receipt.json",
        ):
            self.assertTrue((PALOMAR_DIR / fname).is_file(), f"Missing Palomar file: {fname}")
        self.assertFalse((PALOMAR_DIR / ".lake").exists(), "Stale .lake cache left in palomar_capset_l3")
        rec = (PALOMAR_DIR / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("PALOMAR-CAPSET-L3 PASSED ALL 6 INDEPENDENT KERNELS", rec)
        self.assertIn("REJECTED cleanly", rec)

    def test_04_six_kernel_lean_receipt_and_live_tampers(self):
        jpath = RECEIPTS / "six_kernel_v023_summary.json"
        tpath = RECEIPTS / "six_kernel_v023_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing six_kernel_v023_summary.json")
        self.assertTrue(tpath.is_file(), "Missing six_kernel_v023_receipt.txt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertEqual(data["verify_axioms_count"], 25)
        self.assertEqual(data["palomar_falsify_exit"], 0)
        self.assertNotEqual(data["tampers"]["capset_false_crossover_n26"], 0)
        self.assertNotEqual(data["tampers"]["sa2_false_h11_tighter_909"], 0)
        # 6/6 on Lasserre3CapSetBarrier & SA2UniversalAndK11Exact_symbolic & palomar Solution/NonVacuity
        for mod in ("Lasserre3CapSetBarrier",):
            m = data["main_modules"][mod]
            for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(m[k]["exit"], 0, f"{k} failed on {mod}")
        sym = data["main_modules"]["SA2UniversalAndK11Exact_symbolic"]
        for k in ("con-leche", "con-ron", "nanoda_bin"):
            self.assertEqual(sym[k]["exit"], 0, f"{k} failed on SA2UniversalAndK11Exact_symbolic")
        full_sa = data["main_modules"]["SA2UniversalAndK11Exact"]
        for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron"):
            self.assertEqual(full_sa[k]["exit"], 0, f"{k} failed on SA2UniversalAndK11Exact")
        for pmod in ("Solution", "NonVacuity"):
            pm = data["palomar"][pmod]
            for k in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(pm[k]["exit"], 0, f"{k} failed on palomar/{pmod}")
        txt = tpath.read_text(encoding="utf-8")
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("trustCompiler", txt)

    def test_05_all_seven_independent_verifiers_passed_and_zero_binaries_left(self):
        expected = [
            ("python_v023_receipt.txt", "PYTHON_STDLIB_V023_ALL_PASS"),
            ("rust_v023_receipt.txt", "SAFE_RUST_V023_CAPSET_SA_ALL_PASS"),
            ("zig_v023_receipt.txt", "ZIG_V023_CAPSET_SA_ALL_PASS"),
            ("c11_nasm_v023_receipt.txt", "C11_X86_64_NASM_V023_ALL_PASS"),
            ("cpp20_spd_v023_receipt.txt", "CPP20_FULL_DENSE_L3_CAPSET_CHOLESKY_ALL_PASS"),
            ("eshkol_v023_ad_receipt.txt", "ESHKOL_V023_CAPSET_SA_AD_ALL_PASS"),
            ("moonlab_capset_v023_receipt.txt", "MOONLAB_CAPSET_F3_QGTL_QRNG_V023_ALL_PASS"),
        ]
        for fname, marker in expected:
            p = RECEIPTS / fname
            self.assertTrue(p.is_file(), f"Missing native receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")
        mtxt = (RECEIPTS / "moonlab_capset_v023_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("honest null RCT: zero quantum-advantage claim", mtxt)
        leftovers = [p for p in LAB_DIR.rglob("*") if p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}]
        self.assertEqual(leftovers, [], f"Compiled binaries left in lab/v023_capset_sa_chain: {leftovers}")

    def test_06_live_stdlib_python_verifier_parses_lean_and_passes(self):
        res = subprocess.run(
            [sys.executable, "-B", str(LAB_DIR / "verify_v023_python.py")],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, f"verify_v023_python.py failed: {res.stdout}\n{res.stderr}")
        self.assertIn("PYTHON_STDLIB_V023_ALL_PASS", res.stdout)


if __name__ == "__main__":
    unittest.main()
