"""Permanent CI regression tests for the v0.22.0 4-link Erdős #142 frontier chain:
- Link 1 (Q7): Critical-Diagonal Lasserre Linear Blindness (k = r + 1, r >= 3) & Complete Closed Half-Plane Closure (k >= max(3, r + 1)) + sharp (3, 3) sub-diagonal obstruction (CriticalLasserreLinearBarrier.lean + standalone lean/palomar_critical_lasserre/).
- Link 2 (Q13): Complete 16-Orbit Classification of ALL 102,942 valid Central-N_8 Order-64 Exponent-4 Groups, 35-Gap Impossibility, Refutation of Commutator-Rank Monotonicity (4/4 rank-3 bounce to 36), and Pure-Algebraic Zero-LRAT Twist2 = 34 (Order64OrbitTables.lean + Order64Exponent4Classification.lean).
- Link 3 (Q6): Exact Zero-Gap SA_2(H_6) = 105/136 & SA_2(H_8) = 301/358, tightened SA_2(H_7) in [186/229, 13/16], sharpened SA_3(H_3) <= 848/2177 < 46/117 < 2/5, and exact cyclic prime AGL(1, F_p) closures SA_3(Z_11) = SA_3(Z_13) = 8/21 & SA_2(Z_11, k=7) = 186/229 (RookFolnerExactExt.lean).
- Link 4 (Q14): 100% Unconditional All-N Classification of Strict 4-AP Avoider-Enforcer Games for both starting players via 8 reflection-reduced shards X0..X7 + enforcer_rev (AvoiderEnforcerK4Unconditional.lean + checkEnfDAGFrom_sound in AvoiderEnforcerTheory.lean).
- Multi-kernel receipts, 7-language native receipts (Eshkol AD, NASM ASM+C11, Safe Rust, Zig, C++20, Python, plus strictly quarantined Moonlab/QGTL/QRNG honest null RCT on Twist2).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
CHAIN = ROOT / "lab" / "v022_frontier_chain"
PALOMAR = ROOT / "lean" / "palomar_critical_lasserre"


class V022FrontierChainTests(unittest.TestCase):
    def test_01_all_v022_lean_files_zero_sorry_zero_native_decide_zero_axiom(self):
        lean_files = [
            ROOT / "lean" / "CriticalLasserreLinearBarrier.lean",
            ROOT / "lean" / "Order64OrbitTables.lean",
            ROOT / "lean" / "Order64Exponent4Classification.lean",
            ROOT / "lean" / "RookFolnerExactExt.lean",
            ROOT / "lean" / "AvoiderEnforcerTheory.lean",
            ROOT / "lean" / "AvoiderEnforcerK4Unconditional.lean",
            ROOT / "lean" / "VerifyV022Axioms.lean",
            PALOMAR / "Challenge.lean",
            PALOMAR / "Solution.lean",
            PALOMAR / "NonVacuity.lean",
            PALOMAR / "Falsify" / "NegControlBadZero.lean",
        ] + [ROOT / "lean" / f"AvoiderEnforcerK4N16X{i}.lean" for i in range(8)]

        for path in lean_files:
            self.assertTrue(path.is_file(), f"Missing Lean file: {path}")
            txt = path.read_text(encoding="utf-8")
            stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            stripped = re.sub(r"--[^\n]*", "", stripped)
            self.assertIsNone(re.search(r"\bsorry\b", stripped), f"sorry found in {path}")
            self.assertIsNone(re.search(r"\badmit\b", stripped), f"admit found in {path}")
            self.assertIsNone(re.search(r"\bnative_decide\b", stripped), f"native_decide found in {path}")
            self.assertIsNone(re.search(r"^\s*axiom\s+", stripped, re.M), f"custom axiom in {path}")

    def test_02_verify_v022_axioms_lists_30_headline_theorems(self):
        ax_file = ROOT / "lean" / "VerifyV022Axioms.lean"
        txt = ax_file.read_text(encoding="utf-8")
        prints = re.findall(r"^#print axioms\s+([A-Za-z0-9_.]+)", txt, re.M)
        self.assertEqual(len(prints), 30, f"Expected 30 #print axioms, found {len(prints)}")

    def test_03_multi_kernel_audit_report_all_4_links_and_tamper(self):
        rep_path = CHAIN / "six_kernel_audit_report.json"
        self.assertTrue(rep_path.is_file())
        data = json.loads(rep_path.read_text(encoding="utf-8"))
        self.assertIn(data["status"], ("ALL_6_KERNELS_PASS", "ALL_KERNELS_PASS"))
        # Strict 6/6 kernels on Links 1, 2, AvoiderEnforcerTheory, and Palomar
        for mod, expected_thms in [
            ("CriticalLasserreLinearBarrier", 7),
            ("Order64Exponent4Classification", 10),
            ("AvoiderEnforcerTheory", 3),
        ]:
            m = data["modules"][mod]
            self.assertEqual(m["theorem_count"], expected_thms, mod)
            self.assertEqual(m["lean_warning_as_error"]["rc"], 0, mod)
            self.assertEqual(m["axioms"]["rc"], 0, mod)
            self.assertEqual(m["axioms"]["forbidden"], 0, mod)
            self.assertEqual(m["leanchecker"]["rc"], 0, mod)
            self.assertEqual(m["leanchecker_paranoid"]["rc"], 0, mod)
            self.assertEqual(m["con_leche"]["rc"], 0, mod)
            self.assertEqual(m["con_ron"]["rc"], 0, mod)
            self.assertEqual(m["nanoda_bin"]["rc"], 0, mod)
        # Link 3: 5/6 kernels (nanoda_bin hits known Windows stack limit on M=10 list reduction)
        m3 = data["modules"]["RookFolnerExactExt"]
        self.assertEqual(m3["theorem_count"], 9)
        for k in ("lean_warning_as_error", "leanchecker", "leanchecker_paranoid", "con_leche", "con_ron"):
            self.assertEqual(m3[k]["rc"], 0, f"RookFolnerExactExt.{k}")
        self.assertEqual(m3["axioms"]["forbidden"], 0)
        # Link 4: 8-shard unconditional closure (lean -Werror, axioms, leanchecker, leanchecker-paranoid)
        m4 = data["modules"]["AvoiderEnforcerK4Unconditional"]
        self.assertEqual(m4["theorem_count"], 4)
        for k in ("lean_warning_as_error", "leanchecker", "leanchecker_paranoid"):
            self.assertEqual(m4[k]["rc"], 0, f"AvoiderEnforcerK4Unconditional.{k}")
        self.assertEqual(m4["axioms"]["forbidden"], 0)
        # Live tamper rejections
        self.assertTrue(data["negative_tamper_test"]["pass"])
        self.assertNotEqual(data["negative_tamper_test"]["sorry_rejected_rc"], 0)
        self.assertNotEqual(data["negative_tamper_test"]["wrong_proof_rejected_rc"], 0)

    def test_04_standalone_palomar_critical_lasserre_6_kernels_clean(self):
        for fname in (
            "lean-toolchain",
            "lakefile.toml",
            "Challenge.lean",
            "Solution.lean",
            "NonVacuity.lean",
            "Falsify/NegControlBadZero.lean",
            "six_kernel_palomar_receipt.json",
        ):
            self.assertTrue((PALOMAR / fname).is_file(), f"Missing Palomar file: {fname}")
        self.assertFalse((PALOMAR / ".lake").exists(), "Palomar .lake build cache must be cleaned")
        rec = json.loads((PALOMAR / "six_kernel_palomar_receipt.json").read_text(encoding="utf-8"))
        self.assertEqual(rec["status"], "ALL_6_KERNELS_PASS")
        a = rec["audit"]
        self.assertEqual(a["theorem_count"], 4)
        self.assertEqual(a["kernels_passed"], 6)
        for k in ("lean_warning_as_error", "leanchecker", "leanchecker_paranoid", "con_leche", "con_ron", "nanoda_bin"):
            self.assertEqual(a[k]["rc"], 0, f"Palomar.{k}")
        self.assertEqual(a["axioms"]["forbidden"], 0)

    def test_05_all_6_native_receipts_and_sha256_report_parity(self):
        rep = json.loads((CHAIN / "v022_verification_report.json").read_text(encoding="utf-8"))
        self.assertEqual(rep["status"], "ALL_V022_VERIFIERS_PASS")
        self.assertEqual(rep["links"]["link2_order64_classification"]["valid_cocycles"], 102942)
        self.assertEqual(rep["links"]["link2_order64_classification"]["orbits"], 16)
        self.assertEqual(rep["links"]["link4_ae_k4_unconditional"]["internal_dag_nodes"], 31729)
        for name, info in rep["native_receipts"].items():
            p = CHAIN / info["file"]
            self.assertTrue(p.is_file(), f"Missing receipt {p}")
            self.assertTrue(info["pass"], name)
            txt = p.read_text(encoding="utf-8")
            self.assertIn(info["marker"], txt, f"{name} missing pass marker")
            actual_sha = hashlib.sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            self.assertEqual(actual_sha, info["sha256"], f"{name} SHA-256 drift")

    def test_06_quarantined_twist2_rct_honest_null(self):
        txt = (CHAIN / "moonlab_qgtl_qrng_v022_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("QUARANTINE_NOTE=Exploratory_diagnostic_only_never_cited_in_pure_math_Papers_1_to_5", txt)
        self.assertIn("HONEST_NULL_NO_QUANTUM_ADVANTAGE", txt)
        self.assertIn("welch_z=-1.488", txt)

    def test_07_live_python_cross_verifier(self):
        proc = subprocess.run(
            [sys.executable, str(CHAIN / "verify_v022_chain.py")],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        )
        self.assertIn("V022_PYTHON_CROSS_VERIFIER_PASS", proc.stdout)


if __name__ == "__main__":
    unittest.main()
