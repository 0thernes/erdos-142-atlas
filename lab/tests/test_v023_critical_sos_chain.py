"""Permanent regression tests guarding the v0.23.0 (Edition 11.0, Paper 17)
4-Link Critical SoS & Exact Frontiers Chain:
  - Link 1: Universal all-k >= 4 critical-diagonal L_{k-1}^+(H_k(N)) barrier (LasserreKMinus1Barrier.lean)
  - Link 2: Exact pure unconstrained Degree-6 cyclic phase transition at p = 23
            (Lasserre3CyclicPhaseTheory/FastCheck/DualSmall/Dual17/Dual19/P23B0/PhaseTransition.lean
             + 4-language bit-exact 1,795x1,795 23-circulant SDD congruence)
  - Link 3: Unbroken 13-rung exact SA_2 Rook-Duality ladder k = 3..15
            (RookFolnerFast.lean, SA2UnbrokenLadder15.lean: k = 11, 13, 14, 15)
  - Link 4: Exact zero-float closure of Open Problem Q8 at N = 49 (exact threshold N_0 = 50)
  - Standalone zero-import Palomar package (lean/palomar_critical_sos/)
  - 6-kernel Lean audit + 5 orthogonal native receipts + A24 binary/size hygiene + Paper 13 isolation.
"""
from __future__ import annotations

import hashlib
import json
import re
import tarfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHAIN = ROOT / "lab" / "v023_critical_sos_chain"
RECEIPTS = CHAIN / "receipts"
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar_critical_sos"
PAPER17 = ROOT / "papers" / "journal" / "paper17-critical-sos-and-exact-frontiers"

V023_LEAN_FILES = [
    "LasserreKMinus1Barrier.lean",
    "Lasserre3CyclicPhaseTheory.lean",
    "Lasserre3CyclicFastCheck.lean",
    "Lasserre3CyclicDualSmall.lean",
    "Lasserre3CyclicDual17.lean",
    "Lasserre3CyclicDual19.lean",
    "Lasserre3CyclicP23B0.lean",
    "Lasserre3CyclicPhaseTransition.lean",
    "RookFolnerFast.lean",
    "SA2UnbrokenLadder15.lean",
    "VerifyV023CriticalSoSAxioms.lean",
]


def _strip_lean_comments(txt: str) -> str:
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", "", txt)
    return txt


class V023CriticalSoSChainTests(unittest.TestCase):
    def test_01_lean_zero_sorry_zero_native_decide(self):
        for fname in V023_LEAN_FILES:
            p = LEAN / fname
            self.assertTrue(p.is_file(), f"Missing Lean file: {p}")
            txt = _strip_lean_comments(p.read_text(encoding="utf-8"))
            self.assertIsNone(re.search(r"\bsorry\b", txt), f"sorry found in {fname}")
            self.assertIsNone(re.search(r"\badmit\b", txt), f"admit found in {fname}")
            self.assertIsNone(re.search(r"\bnative_decide\b", txt), f"native_decide found in {fname}")
            self.assertIsNone(re.search(r"(?m)^axiom\s+", txt), f"custom axiom in {fname}")

    def test_02_palomar_zero_import_challenge_and_files(self):
        req = [
            "lean-toolchain",
            "lakefile.toml",
            "Challenge.lean",
            "Solution.lean",
            "NonVacuity.lean",
            "AdversarialTests.lean",
            "formalization.yaml",
            "comparator.json",
            "STATEMENT_FIDELITY.md",
            "six_kernel_receipt.txt",
        ]
        for fname in req:
            self.assertTrue((PALOMAR / fname).is_file(), f"Missing Palomar file: {fname}")
        ch = (PALOMAR / "Challenge.lean").read_text(encoding="utf-8")
        self.assertIsNone(re.search(r"(?m)^import\s+", ch), "Challenge.lean MUST have zero imports")
        for fname in ("Challenge.lean", "Solution.lean", "NonVacuity.lean", "AdversarialTests.lean"):
            txt = _strip_lean_comments((PALOMAR / fname).read_text(encoding="utf-8"))
            self.assertIsNone(re.search(r"\bsorry\b|\bnative_decide\b", txt), f"Forbidden tactic in {fname}")
        pr = (PALOMAR / "six_kernel_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("PALOMAR_CRITICAL_SOS_6_OF_6_KERNELS_PASS", pr)
        self.assertIn("REJECTED=TRUE", pr)

    def test_03_six_kernel_receipt_complete(self):
        rcpt = (RECEIPTS / "six_kernel_v023_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("SIX_KERNEL_V023_CRITICAL_SOS_ALL_PASS", rcpt)
        self.assertNotIn("sorryAx", rcpt)
        self.assertNotIn("ofReduceBool", rcpt)
        for mod in (
            "LasserreKMinus1Barrier",
            "Lasserre3CyclicPhaseTheory",
            "Lasserre3CyclicFastCheck",
            "Lasserre3CyclicPhaseTransition",
            "RookFolnerFast",
            "SA2UnbrokenLadder15",
        ):
            self.assertIn(mod, rcpt)
        summary = json.loads((RECEIPTS / "six_kernel_v023_summary.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["axioms"]["exit"], 0)
        self.assertGreaterEqual(summary["axioms"]["count"], 30)
        self.assertTrue(summary["tamper"]["palomar_live_false_q8"]["rejected"])

    def test_04_four_language_bit_exact_agreement(self):
        # Cross-check Python JSONs against Safe Rust, Zig+ASM, and ISO C11+NASM ASM receipts
        q8 = json.loads((CHAIN / "q8_n49_exact_closure.json").read_text(encoding="utf-8"))
        self.assertEqual(q8["N"], 49)
        self.assertEqual(q8["r3_49"], 16)
        self.assertTrue(q8["proves_strict_lt_17"])
        self.assertEqual(q8["exact_ub_num"], 1697958880893697)
        self.assertEqual(q8["exact_ub_den"], 100000000000000)

        p23 = json.loads((CHAIN / "l3_p23_primal_summary.json").read_text(encoding="utf-8"))
        self.assertEqual(p23["p"], 23)
        self.assertEqual(p23["r3"], 6)
        self.assertTrue(p23["proves_strict_gap_gt_6"])
        self.assertEqual(p23["exact_obj_num"], 60101806)
        self.assertEqual(int(p23["min_sdd_margin_int"]), 14839605398305664284)

        sa2 = json.loads((CHAIN / "sa2_unbroken_ladder_11_13_14_15.json").read_text(encoding="utf-8"))
        expected_sa2 = {"11": (910, 1021), "13": (1596, 1753), "14": (2041, 2224), "15": (2562, 2773)}
        for k_str, (num_r, den_r) in expected_sa2.items():
            self.assertEqual((sa2[k_str]["numR"], sa2[k_str]["denR"]), (num_r, den_r))

        expected_tokens = [
            "L1Bound(4,3)=2256",
            "L1Bound(5,4)=6920",
            "20001/10000",
            "30001/10000",
            "40003/10000",
            "40002/10000",
            "50006/10000",
            "60010/10000",
            "60101806/10000000",
            "14839605398305664284",
            "0.407192",
            "910/1021",
            "1596/1753",
            "2041/2224",
            "2562/2773",
            "1697958880893697",
            "1696767736995141",
            "1191143898556",
            "102838",
            "tamper_ok=true",
        ]
        for rname in ("rust_v023_receipt.txt", "zig_v023_receipt.txt", "c11_nasm_v023_receipt.txt"):
            txt = (RECEIPTS / rname).read_text(encoding="utf-8")
            for tok in expected_tokens:
                self.assertIn(tok, txt, f"{rname} missing exact token {tok}")

        esh = (RECEIPTS / "eshkol_v023_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("ESHKOL_V023_CRITICAL_AD_ALL_PASS", esh)
        self.assertIn("k=11: R=0.89128305582762", esh)
        self.assertIn("k=15: R=0.9239091236927516", esh)

        moon = (RECEIPTS / "moonlab_qrng_v023_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("MOONLAB_QGTL_QRNG_V023_ALL_PASS", moon)
        self.assertIn("HONEST_NULL_RCT", moon)

    def test_05_a24_size_limit_and_zero_binaries(self):
        forbidden_ext = {".exe", ".dll", ".o", ".obj", ".pdb", ".so", ".a", ".lib"}
        max_bytes = 5 * 1024 * 1024
        for base in (CHAIN, PALOMAR, PAPER17):
            for p in base.rglob("*"):
                if ".lake" in p.parts or p.is_dir():
                    continue
                self.assertNotIn(p.suffix.lower(), forbidden_ext, f"Compiled binary left in repo: {p}")
                self.assertLessEqual(p.stat().st_size, max_bytes, f"A24 >5 MiB violation: {p}")

    def test_06_paper17_pure_math_and_manifest(self):
        tex = (PAPER17 / "main.tex").read_text(encoding="utf-8")
        self.assertIsNone(re.search(r"\b(Moonlab|QGTL|QRNG|libquantumsim|quantum_rng)\b", tex, re.I))
        self.assertIsNone(re.search(r"0thernes\s+LLC", tex, re.I))
        self.assertIn("0009-0006-8168-9648", tex)
        dist = PAPER17 / "dist"
        tar_p = dist / "arxiv_submission.tar.gz"
        with tarfile.open(tar_p, "r:gz") as tf:
            self.assertEqual(sorted(m.name for m in tf.getmembers()), ["main.bbl", "main.tex", "refs.bib"])
        for ln in (dist / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            digest, fname = ln.split(None, 1)
            self.assertEqual(hashlib.sha256((dist / fname.strip()).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
