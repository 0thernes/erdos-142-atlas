"""Permanent regression & cryptographic-receipt tests for the v0.21.0
Order-3 Lasserre H_3(N) Omega(N^{2/3}), Universal (k-2)-Order Linear Blindness,
L_2^+(H_3) >= N/10, SAFrontierExact (k=7..10 + SA_3(H_5, H_6)), Palomar v021,
Multi-Language Native Verifier, and Q8 Interval Floor-Gap Chain."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar_v021"
LAB = ROOT / "lab" / "lasserre3_h3_sa_frontier"

NEW_LEAN_MODULES = [
    ("LasserreUniversalBarrier.lean", [
        "integral_feasible",
        "bern_walsh_diag",
        "lasserre_even_half_degree_all_r_N",
        "lasserre_even_one_third_all_r_ge_4",
        "lasserre_even_half_density_asymptotic",
    ]),
    ("LasserreKMinus2Barrier.lean", [
        "lasserre_k_minus_2_linear_blindness",
        "lasserre3_H6_sharp_all_N",
        "lasserre3_H6_eleven_thirtyfirsts_all_N",
        "lasserre3_H6_one_third_all_N",
        "lasserre_even_one_third_all_r_ge_3",
        "lasserre3_H5_one_fifth_all_N",
        "nonvacuity_k4_N4",
        "nonvacuity_k5_N5",
        "nonvacuity_k6_N31",
    ]),
    ("Lasserre3BarrierH3.lean", [
        "lasserre3_H3_two_thirds_all_N",
        "lasserre3_H3_omega_N_two_thirds",
        "nonvacuity_L3_H3_N8",
    ]),
    ("Lasserre2LinearBarrier10.lean", [
        "muLin10_feasible",
        "lasserre2_linear_barrier_10_all_N",
        "lasserre2_linear_barrier_10_nonvacuity",
    ]),
    ("SAFrontierExact.lean", [
        "sa2_H7_exact_limit_186_over_229",
        "sa2_H9_exact_limit_456_over_529",
        "sa2_H10_exact_limit_657_over_748",
        "sa3_H5_upper_7_over_10",
        "sa3_H6_upper_3_over_4",
        "sa3_H5_strict_separation_from_sa2",
        "sa3_H6_strict_separation_from_sa2",
    ]),
    ("SA2ExactH8.lean", [
        "sa2_H8_exact_limit_301_over_358",
    ]),
]


def sha256_eol_variants(p: Path) -> set[str]:
    raw = p.read_bytes()
    lf = raw.replace(b"\r\n", b"\n")
    crlf = lf.replace(b"\n", b"\r\n")
    return {
        hashlib.sha256(raw).hexdigest(),
        hashlib.sha256(lf).hexdigest(),
        hashlib.sha256(crlf).hexdigest(),
    }


def strip_lean_comments(src: str) -> str:
    s = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


class Lasserre3H3SAFrontierTests(unittest.TestCase):
    def test_01_lean_hygiene_zero_sorry_zero_native_decide_zero_custom_axiom(self):
        for fname, thms in NEW_LEAN_MODULES:
            p = LEAN / fname
            self.assertTrue(p.is_file(), f"Missing {p}")
            raw = p.read_text(encoding="utf-8")
            self.assertIn("set_option autoImplicit false", raw, f"{fname}: missing autoImplicit false")
            self.assertIn("set_option relaxedAutoImplicit false", raw, f"{fname}: missing relaxedAutoImplicit false")
            self.assertNotRegex(raw, r"0thernes\s+LLC", f"{fname}: forbidden corporate entity string")
            code = strip_lean_comments(raw)
            self.assertNotRegex(code, r"\b(?:sorry|admit|native_decide)\b", f"{fname}: forbidden proof escape")
            self.assertNotRegex(code, r"(?m)^\s*axiom\b", f"{fname}: custom axiom declared")
            for t in thms:
                self.assertRegex(
                    raw,
                    rf"(?m)^(?:private\s+)?theorem\s+{re.escape(t)}\b",
                    f"{fname}: missing theorem {t}",
                )

    def test_02_verify_axioms_and_lakefile_registration(self):
        vfa = (LEAN / "VerifyL3H3SAFrontierAxioms.lean").read_text(encoding="utf-8")
        prints = re.findall(r"^#print axioms\b", vfa, re.M)
        self.assertEqual(len(prints), 28, "VerifyL3H3SAFrontierAxioms.lean must audit 28 flagship theorems")
        lake = (LEAN / "lakefile.toml").read_text(encoding="utf-8")
        for mod in [
            "LasserreUniversalBarrier",
            "LasserreKMinus2Barrier",
            "Lasserre3BarrierH3",
            "Lasserre2LinearBarrier10",
            "SAFrontierExact",
            "SA2ExactH8",
            "VerifyL3H3SAFrontierAxioms",
        ]:
            self.assertIn(f'name = "{mod}"', lake, f"lakefile.toml missing [[lean_lib]] {mod}")
            self.assertIn(f'"{mod}"', lake.splitlines()[2], f"lakefile.toml defaultTargets missing {mod}")

    def test_03_palomar_v021_package_and_six_kernel_receipt(self):
        for rel in [
            "lean-toolchain",
            "lakefile.toml",
            "Challenge.lean",
            "Solution.lean",
            "NonVacuity.lean",
            "Falsify.lean",
            "Falsify/NegControl3APNonZero.lean",
            "VerifyAxioms.lean",
            "NegativeTamperTest.lean",
            "comparator.json",
            "formalization.yaml",
            "STATEMENT_FIDELITY.md",
            "six_kernel_palomar_receipt.json",
        ]:
            self.assertTrue((PALOMAR / rel).is_file(), f"Missing Palomar file: {rel}")

        rec = json.loads((PALOMAR / "six_kernel_palomar_receipt.json").read_text(encoding="utf-8"))
        self.assertTrue(rec["lake_build_wfail"]["passed"])
        self.assertTrue(rec["axioms"]["passed"])
        self.assertEqual(rec["axioms"]["count"], 8)
        self.assertTrue(set(rec["axioms"]["used_axioms"]).issubset({"propext", "Classical.choice", "Quot.sound"}))
        for m in ("Challenge", "Solution", "NonVacuity", "Falsify"):
            self.assertTrue(rec["leanchecker"][m]["passed"])
            self.assertTrue(rec["leanchecker_paranoid"][m]["passed"])
        for k in ("con_leche", "con_ron", "nanoda_bin"):
            self.assertTrue(rec["external_kernels"][k]["passed"])
        self.assertTrue(rec["negative_tamper_control"]["passed"])
        self.assertNotEqual(rec["negative_tamper_control"]["exit_code"], 0)
        for rel, h in rec["source_sha256"].items():
            self.assertIn(h, sha256_eol_variants(PALOMAR / rel), f"Palomar SHA-256 drift on {rel}")

    def test_04_main_six_kernel_receipt(self):
        rp = LAB / "six_kernel_v021_receipt.json"
        self.assertTrue(rp.is_file(), f"Missing {rp}")
        rec = json.loads(rp.read_text(encoding="utf-8"))
        self.assertTrue(rec["axioms"]["passed"])
        self.assertEqual(rec["axioms"]["count"], 28)
        self.assertTrue(set(rec["axioms"]["used_axioms"]).issubset({"propext", "Classical.choice", "Quot.sound"}))
        for m in rec["modules"]:
            self.assertTrue(rec["leanchecker"][m]["passed"])
            self.assertTrue(rec["leanchecker_paranoid"][m]["passed"])
        for grp in ("lasserre_universal_kminus2_h3", "lasserre2_linear_10"):
            for k in ("con_leche", "con_ron", "nanoda_bin"):
                self.assertTrue(rec["external_kernels"][grp][k]["passed"], f"Failed {grp}/{k}")
        for grp in ("sa_frontier_exact", "sa2_exact_h8"):
            for k in ("con_leche", "con_ron"):
                self.assertTrue(rec["external_kernels"][grp][k]["passed"], f"Failed {grp}/{k}")
            nb = rec["external_kernels"][grp]["nanoda_bin"]
            self.assertTrue(nb.get("passed") or nb.get("documented_windows_stack_limit"), f"Unexpected nanoda failure on {grp}")
        self.assertTrue(rec["negative_tamper_control"]["passed"])
        self.assertNotEqual(rec["negative_tamper_control"]["exit_code"], 0)
        for fname, h in rec["source_sha256"].items():
            self.assertIn(h, sha256_eol_variants(LEAN / fname), f"Main Lean SHA-256 drift on {fname}")

    def test_05_multilang_receipt_and_zero_binaries(self):
        rp = LAB / "multilang_verification_receipt.json"
        self.assertTrue(rp.is_file(), f"Missing {rp}")
        rec = json.loads(rp.read_text(encoding="utf-8"))
        for tc in ("safe_rust", "zig_release_safe", "iso_c11_x64_asm", "eshkol_v1_3_6", "qgtl_qrng_rct_paper6_only"):
            self.assertTrue(rec["toolchains"][tc]["passed"], f"Toolchain {tc} did not pass")
        for fname, h in rec["source_sha256"].items():
            self.assertIn(h, sha256_eol_variants(LAB / fname), f"Multi-lang source SHA-256 drift on {fname}")
        # Enforce Build Standard A24: zero stray compiled binaries inside lab/lasserre3_h3_sa_frontier/
        bad_exts = {".exe", ".obj", ".o", ".dll", ".pdb", ".lib"}
        for f in LAB.rglob("*"):
            if f.is_file():
                self.assertNotIn(f.suffix.lower(), bad_exts, f"Stray compiled binary in repo: {f}")
                self.assertLessEqual(f.stat().st_size, 5 * 1024 * 1024, f"A24 >5 MiB violation: {f}")

    def test_06_q8_interval_frontier_and_exact_pd_primal_gap(self):
        fp = ROOT / "lab" / "neon_spectral_sos" / "results" / "interval_l2_z2_frontier.json"
        rows = {int(r["N"]): r for r in json.loads(fp.read_text(encoding="utf-8"))}
        # N = 30..35, 39, 48 all floor-tight by exact zero-float SoS duals
        for n in (30, 31, 32, 33, 34, 35, 39, 48):
            self.assertIn(n, rows, f"Missing N={n} in interval_l2_z2_frontier.json")
            self.assertTrue(rows[n]["tight_floor"], f"Expected floor-tight at N={n}")
        self.assertLess(rows[48]["exact_ub"], 17.0)
        self.assertEqual(rows[48]["r3_N"], 16)
        self.assertEqual(rows[50]["r3_N"], 16)

        cp = LAB / "q8_n49_n50_exact_cert.json"
        self.assertTrue(cp.is_file(), f"Missing {cp}")
        cert = json.loads(cp.read_text(encoding="utf-8"))
        n50 = cert["N50_exact_primal"]
        self.assertTrue(n50["certified_strict_pd"], "N=50 primal must be exact Sylvester-Gershgorin strict-PD")
        self.assertTrue(n50["block_plus"]["certified"])
        self.assertTrue(n50["block_minus"]["certified"])
        self.assertTrue(
            n50["proves_strict_floor_gap_gt_17"],
            f"Expected N=50 exact strict-PD primal > 17, got {n50['exact_primal_obj']}",
        )


if __name__ == "__main__":
    unittest.main()
