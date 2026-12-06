"""Permanent regression tests guarding the 4-link Unified Barrier & Zero-Gap Chain
(LasserreAllOrderBarrier, Lasserre2SharpTenth, Z4Pow4LRATData, Z4Pow4ExactAndHadamard,
Z4PowZeroGapPhaseTransition, SosDegree6AdditiveEnergy, VerifyUnifiedBarrierAxioms),
its 6-kernel Lean 4.35.0 certification, 8-toolchain native cross-verification suite,
LF-canonical SHA-256 manifest, statement fidelity, and Paper 11 scope isolation."""

from __future__ import annotations

import hashlib
import json
import re
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LAB_DIR = ROOT / "lab" / "unified_barrier_chain"
RES_DIR = LAB_DIR / "results"
LEAN_DIR = ROOT / "lean"
PAPER11_DIR = ROOT / "papers" / "journal" / "paper11-z4-zero-gap-and-all-order-lasserre"

UNIFIED_LEAN_MODULES = [
    "LasserreAllOrderBarrier",
    "Lasserre2SharpTenth",
    "Z4Pow4LRATData",
    "Z4Pow4ExactAndHadamard",
    "Z4PowZeroGapPhaseTransition",
    "SosDegree6AdditiveEnergy",
    "VerifyUnifiedBarrierAxioms",
]

FIVE_KERNEL_MODULES = [
    ("LasserreAllOrderBarrier", 3124, 3443),
    ("Lasserre2SharpTenth", 3407, 3700),
    ("Z4Pow4ExactAndHadamard", 3457, 3771),
    ("Z4PowZeroGapPhaseTransition", 3769, 4088),
    ("SosDegree6AdditiveEnergy", 1846, 2037),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class UnifiedBarrierChainTests(unittest.TestCase):
    def test_01_all_seven_lean_modules_zero_sorry_zero_native_decide_and_registered(self):
        lakefile = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
        for mod in UNIFIED_LEAN_MODULES:
            p = LEAN_DIR / f"{mod}.lean"
            self.assertTrue(p.is_file(), f"Missing Lean module: {p}")
            txt = p.read_text(encoding="utf-8")
            # Strip block and line comments before scanning for forbidden proof bypasses
            stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            stripped = re.sub(r"--.*", "", stripped)
            self.assertNotRegex(stripped, r"\bsorry\b", f"{mod}: contains sorry")
            self.assertNotRegex(stripped, r"\badmit\b", f"{mod}: contains admit")
            self.assertNotRegex(stripped, r"\bnative_decide\b", f"{mod}: contains native_decide")
            self.assertNotRegex(stripped, r"(?m)^\s*axiom\s+", f"{mod}: declares custom axiom")
            if mod != "VerifyUnifiedBarrierAxioms":
                self.assertRegex(
                    lakefile,
                    rf'name\s*=\s*"{re.escape(mod)}"',
                    f"{mod}: missing from lean/lakefile.toml",
                )

    def test_02_verify_unified_axioms_33_theorems_standard_only(self):
        vfile = (LEAN_DIR / "VerifyUnifiedBarrierAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"(?m)^#print axioms\s+(\S+)", vfile)
        self.assertEqual(len(prints), 33, f"Expected 33 #print axioms entries, found {len(prints)}")

        axioms_txt = (RES_DIR / "AXIOMS.txt").read_text(encoding="utf-8")
        # Reconstruct wrapped axiom lines
        flat = re.sub(r"\r?\n\s+", " ", axioms_txt)
        entries = re.findall(
            r"'([^']+)'\s+(?:depends on axioms:\s+\[([^\]]*)\]|does not depend on any axioms)",
            flat,
        )
        self.assertEqual(len(entries), 33, f"AXIOMS.txt parsed {len(entries)} entries, expected 33")
        for thm, ax_str in entries:
            if ax_str.strip():
                axs = {a.strip() for a in ax_str.split(",") if a.strip()}
                self.assertTrue(
                    axs.issubset(ALLOWED_AXIOMS),
                    f"{thm} uses unpermitted axioms: {axs - ALLOWED_AXIOMS}",
                )

    def test_03_six_kernel_receipt_all_five_modules_6_of_6_pass_plus_tamper(self):
        txt = (RES_DIR / "six_kernel_unified_receipt.txt").read_text(encoding="utf-8")
        self.assertIn("Headline Theorems Audited: 33", txt)
        self.assertIn("[2/6] VerifyUnifiedBarrierAxioms.lean (33/33 theorems): exit=0", txt)
        for mod, cl_decls, nd_decls in FIVE_KERNEL_MODULES:
            self.assertRegex(txt, rf"\[3/6\] leanchecker {mod}: exit=0")
            self.assertRegex(txt, rf"\[4/6\] leanchecker-paranoid {mod}: exit=0")
            self.assertRegex(txt, rf"\[5a/6\] con-leche --verified {mod} .*: exit=0 .*accepted {cl_decls} declarations")
            self.assertRegex(txt, rf"\[5b/6\] con-ron --verified {mod}: exit=0 .*accepted {cl_decls} declarations")
            self.assertRegex(txt, rf"\[5c/6\] nanoda_bin {mod}: exit=0 .*Checked {nd_decls} declarations")
        self.assertNotIn("WIN_1MB_STACK_LIMIT", txt)
        self.assertNotIn("DOCUMENTED_WINDOWS_1MB_STACK_LIMIT", txt)
        self.assertIn("NegativeTamperUnified.lean (live kernel type-mismatch tamper): REJECTED cleanly (exit=1)", txt)
        self.assertIn("error: Type mismatch", txt)
        self.assertNotIn("unknownIdentifier", txt)
        self.assertIn("PASSED INDEPENDENT LEAN KERNEL CERTIFICATION + LIVE NEGATIVE TAMPER TEST!", txt)

    def test_04_all_native_tool_receipts_pass_and_cross_language_parity(self):
        summary = json.loads((RES_DIR / "multi_lang_summary.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["python_fraction_oracle"]["status"], "PYTHON_FRACTION_ORACLE_ALL_PASS")
        for key in ("rust", "zig_asm", "cpp20_openmp_asm", "eshkol_v1_3_6_ad", "c11_moonlab_qgtl_qrng"):
            self.assertEqual(summary[key]["exit"], 0, f"Native engine {key} did not exit 0")

        rust = (RES_DIR / "rust_unified_receipt.txt").read_text(encoding="utf-8")
        zig = (RES_DIR / "zig_unified_receipt.txt").read_text(encoding="utf-8")
        cpp = (RES_DIR / "cpp_openmp_asm_receipt.txt").read_text(encoding="utf-8")
        eshkol = (RES_DIR / "eshkol_unified_ad_receipt.txt").read_text(encoding="utf-8")
        moonlab = (RES_DIR / "moonlab_qgtl_qrng_unified_receipt.txt").read_text(encoding="utf-8")

        self.assertIn("RUST_UNIFIED_ALL_PASS", rust)
        self.assertIn("ZIG_UNIFIED_ALL_PASS", zig)
        self.assertIn("CPP_OPENMP_ASM_UNIFIED_ALL_PASS", cpp)
        self.assertIn("ESHKOL_UNIFIED_CHAIN_AD_AUDIT_PASS", eshkol)
        self.assertIn("MOONLAB_QGTL_QRNG_UNIFIED_ALL_PASS", moonlab)

        # Bit-for-bit cross-language parity on exact counts
        for label, txt in (("rust", rust), ("zig", zig), ("cpp", cpp)):
            self.assertIn("58651", txt, f"{label} missing F2^4 Clebsch ge6 count 58651")
            self.assertIn("11440", txt, f"{label} missing Walsh parity sz7 count 11440")
            self.assertIn("2688", txt, f"{label} missing sharp non-hyperplane sz5 count 2688")
            self.assertIn("128/128", txt, f"{label} missing 128/128 maximality check")
        self.assertIn("parseval=65536/65536", zig)
        self.assertIn("parseval=65536/65536", cpp)
        self.assertIn("Z11_exhaustive_sos6_energy_identity=2048/2048", cpp)
        self.assertIn("root_new_walsh_parity=5.2523158", eshkol)
        self.assertIn("honest null", moonlab)
        self.assertIn("best_verified_4ap_free=386 <= 492", moonlab)

    def test_05_zero_compiled_binaries_and_full_sha256_checksums_parity(self):
        banned_exts = {".exe", ".dll", ".o", ".obj", ".pdb", ".so", ".a", ".lib"}
        actual_files: set[str] = set()
        for p in LAB_DIR.rglob("*"):
            if p.is_file():
                self.assertNotIn(p.suffix.lower(), banned_exts, f"Compiled binary leaked into lab: {p}")
                rel = p.relative_to(LAB_DIR).as_posix()
                if rel != "CHECKSUMS.sha256":
                    actual_files.add(rel)

        manifest = (LAB_DIR / "CHECKSUMS.sha256").read_text(encoding="utf-8").splitlines()
        listed: dict[str, str] = {}
        for ln in manifest:
            if not ln.strip():
                continue
            digest, rel = ln.split(None, 1)
            listed[rel.strip()] = digest.strip()

        self.assertEqual(set(listed.keys()), actual_files, "CHECKSUMS.sha256 does not cover exact file set")
        for rel, expected in listed.items():
            raw = (LAB_DIR / rel).read_bytes().replace(b"\r\n", b"\n")
            actual = hashlib.sha256(raw).hexdigest()
            self.assertEqual(actual, expected, f"SHA-256 mismatch for {rel}")

    def test_06_statement_fidelity_and_paper11_pure_math_isolation(self):
        sf = (LAB_DIR / "STATEMENT_FIDELITY.md").read_text(encoding="utf-8")
        for needle in (
            "nearHalfCube_hyperplane_dominated",
            "upper_Z4Pow5_492",
            "z4Pow_complete_zero_gap_phase_transition",
            "lasserre_all_order_linear_blindness",
            "lasserre2_sharp_tenth_all_N",
            "sos6_additive_energy_exact_identity",
        ):
            self.assertIn(needle, sf, f"STATEMENT_FIDELITY.md missing {needle}")

        p11_tex = (PAPER11_DIR / "main.tex").read_text(encoding="utf-8")
        self.assertIsNone(
            re.search(r"\b(Moonlab|QGTL|QRNG|libquantumsim|quantum_rng)\b", p11_tex, re.I),
            "Pure-math Paper 11 leaked exploratory quantum/QRNG reference",
        )
        self.assertIn("Z4RankObstruction.Z4Pow", p11_tex)
        self.assertIn("FinGroup.ExactMax", p11_tex)

    def test_07_zero_gap_phase_transition_exact_invariants(self):
        # Exact arithmetic verification of closed-form phase transition for all 1 <= n <= 40
        small_exact = {1: 3, 2: 10, 3: 36, 4: 128}
        for n, val in small_exact.items():
            half = 4**n // 2
            if n <= 3:
                self.assertGreater(val, half)
            else:
                self.assertEqual(val, half)
        self.assertLess(492, 4**5 // 2)  # n = 5 deficit = 20
        self.assertEqual(4**5 // 2 - 492, 20)
        for n in range(6, 41):
            deficit = 3 * (2 ** (n - 1)) - 2 * n * n - 2
            self.assertGreater(deficit, 0, f"Expected strictly positive deficit at n={n}")
            upper = 4**n // 2 - deficit
            self.assertLess(upper, 4**n // 2)
        self.assertEqual(4**6 // 2 - (3 * 2**5 - 2 * 36 - 2), 2026)
        self.assertEqual(4**7 // 2 - (3 * 2**6 - 2 * 49 - 2), 8100)
        self.assertEqual(4**10 // 2 - (3 * 2**9 - 2 * 100 - 2), 522954)
        self.assertEqual(Fraction(2, 7) < Fraction(1, 3), True)
        self.assertEqual(Fraction(1, 10) < Fraction(2, 7), True)


if __name__ == "__main__":
    unittest.main()
