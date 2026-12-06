"""Permanent regression tests guarding the 5-Link Frontier Chain (`FV22B1`-`FV22B5`, Papers 9 & 10):
- All 6 zero-Mathlib Lean 4.35.0 source files + 3 Palomar Lean files (0 sorry, 0 admit, 0 native_decide, 0 custom axioms, A24 < 5 MiB)
- lakefile.toml registration of all headline modules and 39 audited theorems in VerifyFrontierV21Axioms.lean
- Multi-kernel Lean 4.35.0 certification receipt + live negative tamper rejection (`NegativeTamperV21.lean`)
- Standalone zero-import Palomar bundle (`lab/frontier_v21_chain/palomar/`) + fresh leanchecker receipt
- All 5 multi-language native verifiers (Safe Rust, Zig, C++20/OpenMP/x86-64 popcntq, Eshkol LLVM AD,
  and quarantined C11+Moonlab/QGTL/QRNG honest null RCT) with zero compiled binaries left in repo
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "frontier_v21_chain"
RESULTS = LAB_DIR / "results"
PALOMAR = LAB_DIR / "palomar"

HEADLINE_LEAN_FILES = [
    ("lean/Lasserre3H4LinearBarrier.lean", "Lasserre3H4LinearBarrier"),
    ("lean/Lasserre2CapSetBarrier.lean", "Lasserre2CapSetBarrier"),
    ("lean/ExtraspecialExactArfWitt.lean", "ExtraspecialExactArfWitt"),
    ("lean/SabatiniBaerTransfer.lean", "SabatiniBaerTransfer"),
    ("lean/CsajbokNagySaturation.lean", "CsajbokNagySaturation"),
    ("lean/VerifyFrontierV21Axioms.lean", "VerifyFrontierV21Axioms"),
]


def _strip_lean_comments(txt: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


class FrontierV21ChainTests(unittest.TestCase):
    def test_01_all_headline_and_palomar_lean_files_clean_and_registered(self):
        lake = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        for rel, lib in HEADLINE_LEAN_FILES:
            p = ROOT / rel
            self.assertTrue(p.is_file(), f"Missing Lean file: {rel}")
            self.assertLessEqual(p.stat().st_size, 5 * 1024 * 1024, f"A24 > 5 MiB: {rel}")
            self.assertIn(f'name = "{lib}"', lake, f"Unregistered lean_lib: {lib}")
            code = _strip_lean_comments(p.read_text(encoding="utf-8"))
            self.assertIsNone(re.search(r"\bsorry\b", code), f"sorry in {rel}")
            self.assertIsNone(re.search(r"\badmit\b", code), f"admit in {rel}")
            self.assertIsNone(re.search(r"\bnative_decide\b", code), f"native_decide in {rel}")
            self.assertIsNone(re.search(r"(?m)^\s*axiom\s+", code), f"custom axiom in {rel}")

        # NegativeTamperV21 must exist and have no sorry/custom axiom
        tamper = ROOT / "lean" / "NegativeTamperV21.lean"
        self.assertTrue(tamper.is_file(), "Missing lean/NegativeTamperV21.lean")
        tcode = _strip_lean_comments(tamper.read_text(encoding="utf-8"))
        self.assertIsNone(re.search(r"\bsorry\b|\badmit\b|\bnative_decide\b", tcode))

        # Palomar Challenge.lean must be strictly zero-import
        ch = PALOMAR / "Challenge.lean"
        self.assertTrue(ch.is_file(), "Missing palomar/Challenge.lean")
        ch_code = _strip_lean_comments(ch.read_text(encoding="utf-8"))
        self.assertIsNone(re.search(r"(?m)^\s*import\s+", ch_code), "palomar/Challenge.lean must be zero-import")
        for fname in ("Challenge.lean", "Solution.lean", "NonVacuity.lean"):
            fp = PALOMAR / fname
            self.assertTrue(fp.is_file(), f"Missing palomar/{fname}")
            fcode = _strip_lean_comments(fp.read_text(encoding="utf-8"))
            self.assertIsNone(re.search(r"\bsorry\b|\badmit\b|\bnative_decide\b", fcode), f"forbidden token in palomar/{fname}")
            self.assertIsNone(re.search(r"(?m)^\s*axiom\s+", fcode), f"custom axiom in palomar/{fname}")

    def test_02_verify_frontier_v21_axioms_lists_39_theorems(self):
        txt = (ROOT / "lean" / "VerifyFrontierV21Axioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+\S+", txt)
        self.assertEqual(len(prints), 39, f"Expected 39 audited theorems, found {len(prints)}")

    def test_03_multi_kernel_lean_receipt_and_live_tamper(self):
        jpath = RESULTS / "six_kernel_frontier_v21_receipt.json"
        tpath = RESULTS / "six_kernel_frontier_v21_receipt.txt"
        self.assertTrue(jpath.is_file(), "Missing multi-kernel JSON receipt")
        self.assertTrue(tpath.is_file(), "Missing multi-kernel text receipt")
        data = json.loads(jpath.read_text(encoding="utf-8"))
        self.assertTrue(data["all_pass"], "Multi-kernel audit did not pass")
        self.assertEqual(data["axiom_audit"]["audited_theorems"], 39)
        self.assertEqual(data["axiom_audit"]["forbidden"], 0)
        self.assertTrue(data["negative_tamper"]["caught"], "Negative tamper was not rejected")
        for mod in (
            "Lasserre2CapSetBarrier",
            "ExtraspecialExactArfWitt",
            "SabatiniBaerTransfer",
            "CsajbokNagySaturation",
            "Lasserre3H4LinearBarrier",
        ):
            self.assertEqual(data["leanchecker"][mod]["rc"], 0, f"leanchecker failed on {mod}")
            self.assertEqual(data["leanchecker_paranoid"][mod]["rc"], 0, f"leanchecker-paranoid failed on {mod}")
            ext = data["external_kernels"][mod]
            self.assertEqual(ext["con_leche"]["rc"], 0, f"con-leche failed on {mod}")
            self.assertEqual(ext["con_ron"]["rc"], 0, f"con-ron failed on {mod}")
            self.assertEqual(ext["nanoda"]["rc"], 0, f"nanoda failed on {mod}")
        txt = tpath.read_text(encoding="utf-8")
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("ofTrustCompiler", txt)

    def test_04_palomar_bundle_and_all_five_native_receipts_and_zero_binaries(self):
        expected = [
            ("rust_verifier_receipt.txt", "ALL_5_LINKS_SAFE_RUST_PASS"),
            ("zig_verifier_receipt.txt", "ALL_5_LINKS_ZIG_PASS"),
            ("cpp_omp_asm_verifier_receipt.txt", "ALL_5_LINKS_CPP_OMP_ASM_PASS"),
            ("eshkol_ad_receipt.txt", "ESHKOL_FRONTIER_V22_AD_PASS"),
            ("moonlab_qgtl_qrng_receipt.txt", "MOONLAB_ARF_WITT_QGTL_QRNG_ALL_PASS"),
            ("palomar_receipt.txt", "leanchecker --fresh NonVacuity rc=0"),
        ]
        for fname, marker in expected:
            p = RESULTS / fname
            self.assertTrue(p.is_file(), f"Missing receipt: {fname}")
            self.assertIn(marker, p.read_text(encoding="utf-8"), f"Missing pass marker in {fname}")

        # Palomar metadata files must exist
        for mf in ("comparator.json", "STATEMENT_FIDELITY.md", "README.md", "lean-toolchain", "lakefile.toml"):
            self.assertTrue((PALOMAR / mf).is_file(), f"Missing palomar/{mf}")

        # Verify zero compiled binaries left inside lab/frontier_v21_chain/ (Build Standard A24)
        leftovers = [
            p for p in LAB_DIR.rglob("*")
            if ".lake" not in p.parts and p.suffix.lower() in {".exe", ".dll", ".o", ".obj", ".pdb"}
        ]
        self.assertEqual(leftovers, [], f"Compiled binaries left in repo: {leftovers}")


if __name__ == "__main__":
    unittest.main()
