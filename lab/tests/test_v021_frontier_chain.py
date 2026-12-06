#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
Permanent regression & artifact integrity tests for `lab/v021_frontier_chain/`.
"""
from __future__ import annotations

import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LAB = ROOT / "lab" / "v021_frontier_chain"


class TestV021FrontierChain(unittest.TestCase):
    def test_01_native_receipts_present_and_pass(self) -> None:
        checks = {
            "rust_receipt.txt": "V021_SAFE_RUST_CLEAN_ROOM_ALL_PASS",
            "zig_receipt.txt": "V021_ZIG_RELEASESAFE_ALL_PASS",
            "cpp20_asm_receipt.txt": "V021_CPP20_X86_ASM_ALL_PASS",
            "eshkol_v021_receipt.txt": "ESHKOL_V021_FRONTIER_AD_ALL_PASS",
            "moonlab_qgtl_sabatini_qrng_receipt.txt": "V021_MOONLAB_QGTL_SABATINI_QRNG_ALL_PASS",
        }
        for fname, marker in checks.items():
            p = LAB / fname
            self.assertTrue(p.exists(), f"Missing receipt: {p}")
            text = p.read_text(encoding="utf-8")
            self.assertIn(marker, text, f"Missing PASS marker {marker} in {fname}")

    def test_02_no_compiled_binaries_in_lab(self) -> None:
        bad_exts = {".exe", ".dll", ".o", ".obj", ".pdb", ".so", ".dylib"}
        for p in LAB.rglob("*"):
            if p.is_file():
                self.assertNotIn(p.suffix.lower(), bad_exts, f"Compiled binary leaked into repo: {p}")

    def test_03_exact_summary_json_invariants(self) -> None:
        summary = json.loads((LAB / "v021_exact_summary.json").read_text(encoding="utf-8"))
        ex = summary["exact_cross_checks"]
        self.assertEqual(ex["link2_rook_sa2"]["H_6"], "105/136")
        self.assertEqual(ex["link2_rook_sa2"]["H_7"], "186/229")
        self.assertEqual(ex["link2_h7_width"], "1/3664")
        self.assertEqual(ex["link3_z4pow4_pareto_profiles"], 235)
        self.assertEqual(ex["link3_z4pow4_case1_heavy_exact"], 120)
        self.assertEqual(ex["link3_z4pow4_case2_noheavy_exact"], 128)
        self.assertEqual(ex["link3_z4pow4_exact_alpha4"], 128)
        self.assertFalse(ex["link3_z4pow5_512_all_hyperplane_sat"])

        rct = summary["rct_b28_b32"]
        self.assertEqual(rct["total_trials"], 200)
        self.assertEqual(rct["n_per_arm"], 50)
        self.assertEqual(set(rct["arms"].keys()), {"QRNG", "RDSEED", "MOONLAB_BORN", "SPLITMIX64"})
        for arm, stats_d in rct["arms"].items():
            self.assertLessEqual(stats_d["max"], 128, f"Arm {arm} exceeded exact optimum 128!")

    def test_04_moonlab_spectral_precision(self) -> None:
        text = (LAB / "moonlab_qgtl_sabatini_qrng_receipt.txt").read_text(encoding="utf-8")
        rows = [ln for ln in text.splitlines() if ln.startswith("MOONLAB_GROUP,")]
        self.assertEqual(len(rows), 6)
        for ln in rows:
            fields = dict(tok.split("=", 1) for tok in ln.split(",") if "=" in tok)
            self.assertLess(float(fields["max_err"]), 1e-12)
            self.assertAlmostEqual(float(fields["trace"]), 1.0, places=10)

    def test_05_lean_six_modules_exist_zero_sorry(self) -> None:
        lean_dir = ROOT / "lean"
        for mod in [
            "LasserreAllLevelBarrier.lean",
            "Lasserre2Sharp10.lean",
            "RookFolnerTower.lean",
            "Z4SurplusCollapse.lean",
            "SabatiniNilpotentBridge.lean",
            "CyclicSaturationSqrt.lean",
        ]:
            p = lean_dir / mod
            self.assertTrue(p.exists(), f"Missing Lean module: {p}")
            src = p.read_text(encoding="utf-8")
            import re
            code = re.sub(r"/-.*?-/", "", src, flags=re.S)
            for line in code.splitlines():
                stripped = line.split("--")[0]
                self.assertNotIn("native_decide", stripped.split(), f"native_decide in {mod}: {line}")
                self.assertNotIn("sorry", stripped.split(), f"sorry in {mod}: {line}")

    def test_06_six_kernel_audit_and_palomar(self) -> None:
        audit_json = LAB / "six_kernel_audit_report.json"
        audit_txt = LAB / "six_kernel_v021_audit.txt"
        self.assertTrue(audit_json.exists(), "Missing six_kernel_audit_report.json")
        self.assertTrue(audit_txt.exists(), "Missing six_kernel_v021_audit.txt")
        self.assertIn("SIX_KERNEL_V021_AUDIT_ALL_PASS", audit_txt.read_text(encoding="utf-8"))
        rep = json.loads(audit_json.read_text(encoding="utf-8"))
        self.assertEqual(rep["status"], "ALL_6_KERNELS_PASS")
        self.assertEqual(rep["total_modules"], 6)
        self.assertEqual(rep["total_headline_theorems"], 40)
        for mod in [
            "LasserreAllLevelBarrier",
            "Lasserre2Sharp10",
            "RookFolnerTower",
            "Z4SurplusCollapse",
            "SabatiniNilpotentBridge",
            "CyclicSaturationSqrt",
        ]:
            m = rep["modules"][mod]
            for k in ("lean_warning_as_error", "leanchecker", "leanchecker_paranoid", "con_leche", "con_ron", "nanoda_bin"):
                self.assertEqual(m[k]["rc"], 0, f"Kernel {k} failed on {mod}")
        self.assertEqual(rep["umbrella_fresh_audit"]["leanchecker_fresh"]["rc"], 0)
        self.assertEqual(rep["umbrella_fresh_audit"]["leanchecker_paranoid_fresh"]["rc"], 0)
        self.assertTrue(rep["negative_tamper_test"]["pass"])
        # Palomar bundle contract
        pal = ROOT / "lean" / "palomar_frontier_chain"
        for rel in [
            "lean-toolchain", "lakefile.toml", "Challenge.lean", "Solution.lean",
            "NonVacuity.lean", "Falsify.lean", "Falsify/NegControlV021.lean",
            "VerifyAxioms.lean", "comparator.json", "formalization.yaml", "STATEMENT_FIDELITY.md",
        ]:
            self.assertTrue((pal / rel).is_file(), f"Missing Palomar file: {rel}")


if __name__ == "__main__":
    unittest.main()
