#!/usr/bin/env python3
"""Permanent Regression Test Suite for AG27 / Paper 19 Four-Link Frontier Chain:
  - Link 1: Walsh-Hoffman Omega(4^n/n) collapse in (Z/4Z)^n, folded 7-cube 22 <= alpha(Q_7) <= 26,
            projective double-counting & tightened (Z/4Z)^5 in [428, 488]
  - Link 2: All-order r >= 3 critical-diagonal full-localizing Lasserre barrier (zero density loss)
  - Link 3: Universal k >= 3 super-critical full-localizing Lasserre barrier Omega_k(N^{1 - 1/k})
  - Link 4: Complete 2D full-localizing Lasserre phase diagram (2 <= r <= k, k >= 3) & Palomar bundle

SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
LEAN_DIR = ROOT / "lean"
PALOMAR_DIR = LEAN_DIR / "palomar_ag27_spectral_sos"
LAB_DIR = ROOT / "lab" / "ag27_spectral_sos"
RECEIPT_DIR = LAB_DIR / "receipts"


def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    return "\n".join(ln.split("--", 1)[0] for ln in src.splitlines())


class TestAG27SpectralSoS(unittest.TestCase):
    def test_01_lean_modules_zero_sorry_zero_native_decide_zero_axiom(self) -> None:
        modules = [
            LEAN_DIR / "Z4WalshHoffmanCollapse.lean",
            LEAN_DIR / "LasserreLocalizingCriticalAllR.lean",
            LEAN_DIR / "LasserreSuperCriticalAllK.lean",
            LEAN_DIR / "Lasserre2DPhaseDiagramMaster.lean",
            LEAN_DIR / "VerifyAG27Axioms.lean",
            PALOMAR_DIR / "Challenge.lean",
            PALOMAR_DIR / "Solution.lean",
            PALOMAR_DIR / "NonVacuity.lean",
            PALOMAR_DIR / "AdversarialTests.lean",
        ]
        for p in modules:
            self.assertTrue(p.is_file(), f"Missing Lean file: {p}")
            code = strip_lean_comments(p.read_text(encoding="utf-8"))
            self.assertNotRegex(code, r"\bsorry\b", f"Forbidden sorry in {p}")
            self.assertNotRegex(code, r"\badmit\b", f"Forbidden admit in {p}")
            self.assertNotRegex(code, r"\bnative_decide\b", f"Forbidden native_decide in {p}")
            self.assertNotRegex(code, r"(?m)^\s*axiom\b", f"Forbidden custom axiom in {p}")

        # Palomar Challenge.lean must have ZERO imports
        chal_lines = (PALOMAR_DIR / "Challenge.lean").read_text(encoding="utf-8").splitlines()
        imports = [ln for ln in chal_lines if ln.strip().startswith("import ")]
        self.assertEqual(imports, [], f"Palomar Challenge.lean has imports: {imports}")

    def test_02_headline_symbols_present_verbatim(self) -> None:
        expected = {
            LEAN_DIR / "Z4WalshHoffmanCollapse.lean": [
                "theorem walsh_hoffman_folded_cube",
                "theorem nonHyperplane_odd_cycle_spectral_bound",
                "theorem z4Pow_walsh_hoffman_all_n",
                "theorem z4Pow_macroscopic_collapse_all_ge_6",
                "theorem heavy_hyperplane_f2_5_le_22",
                "theorem z4Pow5_heavy_card_le_474",
                "theorem upper_Z4Pow5_488",
                "theorem lower_Z4Pow5_428",
                "theorem upper_Z4Pow6_1958",
                "theorem upper_Z4Pow7_7488",
                "theorem upper_Z4Pow10_477332",
                "theorem foldedCube7_bounds",
            ],
            LEAN_DIR / "LasserreLocalizingCriticalAllR.lean": [
                "theorem quadShift_muBern_mobius",
                "theorem bernoulli_loc_quarter_slack",
                "theorem critMoment_loc_psd",
                "theorem critical_diagonal_full_loc_barrier",
                "theorem lasserre_critical_diagonal_full_loc_all_r",
                "theorem lasserre4_H5_full_loc_all_N",
                "theorem lasserre5_H6_full_loc_all_N",
                "theorem lasserre6_H7_full_loc_all_N",
            ],
            LEAN_DIR / "LasserreSuperCriticalAllK.lean": [
                "theorem ceilKthRoot_spec",
                "theorem abs_deltaInt_le_inter",
                "theorem abs_deltaShiftInt_le_inter",
                "theorem asymmetric_amgm_dom",
                "theorem kapTwinAllK_complete",
                "theorem deltaInt_supercritical_support",
                "theorem deltaShiftInt_supercritical_support",
                "theorem supercritical_moment_psd",
                "theorem loc_zero_row_of_subset_edge",
                "theorem supercritical_loc_psd",
                "theorem lasserre_supercritical_full_loc_all_k",
                "theorem lasserre3_H3_full_loc_N23",
                "theorem lasserre4_H4_full_loc_N34",
                "theorem lasserre5_H5_full_loc_N45",
                "theorem lasserre6_H6_full_loc_N56",
            ],
            LEAN_DIR / "Lasserre2DPhaseDiagramMaster.lean": [
                "theorem lasserre2_H3_full_loc_unified",
                "theorem lasserre_complete_2d_full_loc_phase_diagram",
                "theorem ag27_unified_four_link_master",
            ],
        }
        for path, syms in expected.items():
            txt = path.read_text(encoding="utf-8")
            for s in syms:
                self.assertIn(s, txt, f"Missing symbol '{s}' in {path.name}")

    def test_03_six_kernel_receipts_and_live_tampers(self) -> None:
        summary = json.loads((RECEIPT_DIR / "six_kernel_ag27_summary.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["verify_axioms_count"], 38)
        for mod in (
            "Z4WalshHoffmanCollapse",
            "LasserreLocalizingCriticalAllR",
            "LasserreSuperCriticalAllK",
            "Lasserre2DPhaseDiagramMaster",
        ):
            rec = summary["main_modules"][mod]
            for tool in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(rec[tool]["exit"], 0, f"{mod}/{tool} did not exit 0")
        for pm in ("AdversarialTests", "NonVacuity"):
            rec = summary["palomar"][pm]
            for tool in ("leanchecker", "leanchecker-paranoid", "con-leche", "con-ron", "nanoda_bin"):
                self.assertEqual(rec[tool]["exit"], 0, f"palomar/{pm}/{tool} did not exit 0")
        for tname in ("main_tamper_z4_487_false_witness", "palomar_tamper_ceil_root_false"):
            trec = summary["tampers"][tname]
            self.assertNotEqual(trec["exit"], 0)
            self.assertEqual(trec["expected"], "Type mismatch")
            self.assertTrue(trec["verified"])
        self.assertTrue((RECEIPT_DIR / "six_kernel_ag27_receipt.txt").is_file())
        self.assertTrue((PALOMAR_DIR / "six_kernel_receipt.txt").is_file())

    def test_04_seven_native_toolchain_receipts_and_no_binaries(self) -> None:
        summary = json.loads((RECEIPT_DIR / "native_suite_ag27_summary.json").read_text(encoding="utf-8"))
        expected_keys = [
            "python_exact",
            "safe_rust",
            "zig_asm",
            "cpp20_openmp_jacobi",
            "iso_c11_asm",
            "eshkol_ad",
            "moonlab_qgtl_qrng_quarantined",
        ]
        for k in expected_keys:
            self.assertIn(k, summary, f"Missing native toolchain result: {k}")
            self.assertEqual(summary[k]["exit"], 0, f"Toolchain {k} failed")
        self.assertIn("zero_eigs=16", summary["cpp20_openmp_jacobi"]["stdout"])
        self.assertIn("zero_eigs=3", summary["cpp20_openmp_jacobi"]["stdout"])
        self.assertIn("zero_eigs=4", summary["cpp20_openmp_jacobi"]["stdout"])
        self.assertIn("MOONLAB_QGTL_QRNG_AG27_ALL_PASS", summary["moonlab_qgtl_qrng_quarantined"]["stdout"])

        forbidden_ext = {".exe", ".dll", ".o", ".obj", ".lib", ".a", ".pdb"}
        for f in LAB_DIR.rglob("*"):
            if f.is_file():
                self.assertNotIn(f.suffix.lower(), forbidden_ext, f"Committed binary violates A24: {f}")

    def test_05_checksums_sha256_and_live_python_replay(self) -> None:
        manifest = LAB_DIR / "CHECKSUMS.sha256"
        self.assertTrue(manifest.is_file(), "Missing lab/ag27_spectral_sos/CHECKSUMS.sha256")
        entries: dict[str, str] = {}
        for ln in manifest.read_text(encoding="utf-8").splitlines():
            ln = ln.strip()
            if not ln:
                continue
            digest, rel = ln.split("  ", 1)
            entries[rel] = digest
        actual_files = sorted(
            f.relative_to(LAB_DIR).as_posix()
            for f in LAB_DIR.rglob("*")
            if f.is_file() and f.name != "CHECKSUMS.sha256" and "__pycache__" not in f.parts
        )
        self.assertEqual(sorted(entries.keys()), actual_files, "CHECKSUMS.sha256 file list mismatch")
        for rel, expected_hash in entries.items():
            actual_hash = hashlib.sha256((LAB_DIR / rel).read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            self.assertEqual(actual_hash, expected_hash, f"SHA-256 mismatch on {rel}")

        # Compare literal bytes after recomputation. A regression test must never
        # refresh the evidence it is supposed to verify.
        script = str(LAB_DIR / "verify_ag27_exact.py")
        receipt = RECEIPT_DIR / "verify_ag27_python_receipt.json"
        before = receipt.stat().st_mtime_ns
        p = subprocess.run([sys.executable, script, "--check"], capture_output=True, text=True)
        self.assertEqual(receipt.stat().st_mtime_ns, before)
        optimized = subprocess.run([sys.executable, "-O", script, "--check"],
                                   capture_output=True, text=True)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("requires Python assertions", optimized.stderr)
        self.assertEqual(p.returncode, 0, f"Live verify_ag27_exact.py failed: {p.stderr}")
        self.assertIn("PYTHON 3.12 EXACT ARBITRARY-PRECISION AG27 AUDIT: PASS", p.stdout)


if __name__ == "__main__":
    unittest.main()
