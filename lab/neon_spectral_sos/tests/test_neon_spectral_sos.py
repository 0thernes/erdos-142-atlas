#!/usr/bin/env python3
"""
Automated End-to-End Integrity, Arithmetic, and Cross-Artifact Regression Suite
for `lab/neon_spectral_sos/` (Erdos #142 Spectral-SoS & Crystal-Freezing Chain).
"""
import csv
import hashlib
import json
import lzma
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results"
LEAN = ROOT / "lean"
PAPER = ROOT / "paper"


class TestNeonSpectralSos(unittest.TestCase):
    def test_01_cyclic_l2_certs_all_11_primes(self):
        certs = json.loads((RES / "cyclic_l2_sos_certs.json").read_text(encoding="utf-8"))
        self.assertEqual([c["p"] for c in certs], [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41])
        expected_cap3 = {5: 2, 7: 3, 11: 4, 13: 4, 17: 5, 19: 6, 23: 6, 29: 8, 31: 8, 37: 10, 41: 10}
        for c in certs:
            p = c["p"]
            self.assertEqual(c["floor_cap3_proved"], expected_cap3[p], f"p={p}")
            self.assertGreater(c["exact_ub_l2_den"], 0)
            ratio = c["exact_ub_l2_num"] / c["exact_ub_l2_den"]
            self.assertAlmostEqual(ratio, c["exact_ub_l2_float"], places=5)
            if p <= 37:
                self.assertEqual(c["floor_l2_proved"], expected_cap3[p])
            else:
                # p=41: exact cap_3(Z_41) = 9 via LRAT, L_2(Z_41) in [10.293788, 10.848255]
                self.assertEqual(c["floor_l2_proved"], 10)
                self.assertLess(ratio, 10.85)

    def test_02_interval_l2_z2_frontier_14_to_29(self):
        rows = json.loads((RES / "interval_l2_z2_frontier.json").read_text(encoding="utf-8"))
        self.assertEqual([r["N"] for r in rows], list(range(14, 30)))
        for r in rows:
            self.assertTrue(r["tight_floor"], f"N={r['N']} not tight")
            self.assertEqual(r["exact_ub_num"] // r["exact_ub_den"], r["r3_N"])
            self.assertGreater(r["exact_ub_den"], 0)
        by_n = {r["N"]: r for r in rows}
        self.assertLess(by_n[28]["exact_density"], 0.40)
        self.assertLess(by_n[29]["exact_density"], 0.39)

    def test_03_n104_top_tail_failure_and_unique_palindromic_crystal(self):
        with (RES / "tail_logconcavity_double_verified.csv").open("r", encoding="utf-8") as fh:
            rows = list(csv.DictReader(fh))
        by_n = {int(r["N"]): r for r in rows}
        # Verify exact r3 labels (caught & fixed N=95, 96 -> 26!)
        self.assertEqual(int(by_n[95]["r3"]), 26)
        self.assertEqual(int(by_n[96]["r3"]), 26)
        self.assertEqual(int(by_n[100]["r3"]), 27)
        self.assertEqual(int(by_n[104]["r3"]), 28)
        self.assertEqual(int(by_n[105]["r3"]), 28)

        # Verify exact integer log-concavity failure at N=104 and rebound at N=105
        r104 = by_n[104]
        c26, c27, c28 = int(r104["c_r_minus_2"]), int(r104["c_r_minus_1"]), int(r104["c_r"])
        self.assertEqual((c26, c27, c28), (76618, 268, 1))
        self.assertLess(c27 * c27, c26 * c28)
        self.assertEqual(r104["verdict"], "FAIL")

        r105 = by_n[105]
        self.assertGreaterEqual(int(r105["c_r_minus_1"]) ** 2, int(r105["c_r_minus_2"]) * int(r105["c_r"]))
        self.assertEqual(r105["verdict"], "PASS")

        # Verify unique palindromic double-Cantor crystal A_104* directly
        ext = json.loads((RES / "extremal_sets_100_104_105.json").read_text(encoding="utf-8"))
        by_ext = {e["N"]: e for e in ext}
        self.assertEqual(by_ext[100]["count"], 2)
        self.assertEqual(by_ext[104]["count"], 1)
        self.assertEqual(by_ext[105]["count"], 2)
        A104 = by_ext[104]["sets_0idx"][0]
        self.assertEqual(len(A104), 28)
        self.assertEqual([103 - x for x in reversed(A104)], A104)
        L14 = A104[:14]
        self.assertEqual([38 - x for x in reversed(L14)], L14)
        self.assertEqual(A104[14:], [x + 65 for x in L14])
        sset = set(A104)
        for i, a in enumerate(A104):
            for b in A104[i + 1 :]:
                self.assertNotIn(2 * b - a, sset)

    def test_04_order64_lrat_results_and_h4_exponent8(self):
        o64 = json.loads((RES / "order64_lrat_results.json").read_text(encoding="utf-8"))
        by_g = {r["group"]: r for r in o64}
        self.assertEqual(by_g["z4_3"]["alpha4"], 36)
        self.assertEqual(by_g["heisenberg_h4"]["alpha4"], 32)
        self.assertEqual(by_g["z2_z4_z8"]["alpha4"], 32)
        for g in ["z4_3", "heisenberg_h4", "z2_z4_z8"]:
            lrat = by_g[g]["lrat"]
            self.assertIn("s VERIFIED UNSAT", lrat["checker_out"])
            self.assertIn("rat=0", lrat["checker_out"])
            self.assertTrue((ROOT / lrat["cnf"]).exists(), f"Missing CNF for {g}")
            self.assertEqual(len(lrat["raw_lrat_sha256"]), 64)
            arch = lrat.get("lrat_archive")
            if arch:
                arch_path = ROOT / arch
                self.assertTrue(arch_path.exists(), f"Missing archive {arch}")
                self.assertLess(arch_path.stat().st_size, 5_000_000)
                rt_sha = hashlib.sha256(lzma.decompress(arch_path.read_bytes())).hexdigest()
                self.assertEqual(rt_sha, lrat["raw_lrat_sha256"])
        # Verify p=41/43 LRAT proofs & p=41 primal witness exist
        self.assertTrue((RES / "lrat" / "cap3_z41_ge10.lrat").exists())
        self.assertTrue((RES / "lrat" / "cap3_z43_ge10.lrat").exists())
        self.assertTrue((RES / "p41_first_integrality_gap_witness.json").exists())

    def test_05_eshkol_moonlab_qrng_artifacts_valid(self):
        esh = (RES / "eshkol_audit.txt").read_text(encoding="utf-8")
        self.assertIn("3^(-1/3) = 0.693361", esh)
        self.assertIn("exponent alpha=0.7774", esh)

        ml = json.loads((RES / "moonlab_qgtl_audit.json").read_text(encoding="utf-8"))
        by_kn = {(r["kind"], r["n"]): r for r in ml}
        self.assertEqual(by_kn[("interval_N", 14)]["moonlab_S_vN_extremal"], 0.0)
        self.assertGreater(by_kn[("cyclic_Zp", 13)]["moonlab_S_vN_extremal"], 4.5)

        qrng = json.loads((RES / "qrng_alteration_control.json").read_text(encoding="utf-8"))
        self.assertEqual(qrng["seed"], "ERDOS142-NEON-SOS-2026")
        by_qn = {r["N"]: r for r in qrng["rows"]}
        self.assertEqual(by_qn[200]["r3_exact"], 41)
        self.assertGreater(by_qn[200]["ratio_L2_over_alter"], 1.7)

    def test_06_lean_zero_sorry_zero_native_decide_and_no_forbidden_constructs(self):
        for lf in sorted((LEAN / "NeonSpectralSos").glob("*.lean")) + [
            LEAN / "NeonSpectralSos.lean",
            LEAN / "Challenge.lean",
            LEAN / "Solution.lean",
            LEAN / "VerifyAxioms.lean",
        ]:
            txt = lf.read_text(encoding="utf-8")
            # Strip comments before scanning for sorry/admit/native_decide/custom axiom
            clean = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            clean = re.sub(r"--.*", "", clean)
            self.assertNotRegex(clean, r"\bsorry\b", f"sorry found in {lf.name}")
            self.assertNotRegex(clean, r"\badmit\b", f"admit found in {lf.name}")
            self.assertNotRegex(clean, r"\bnative_decide\b", f"native_decide found in {lf.name}")
            self.assertNotRegex(clean, r"^\s*axiom\s+", f"custom axiom found in {lf.name}")

    def test_07_six_kernel_audit_and_pdf_zero_overfull(self):
        audit_txt = (RES / "six_kernel_audit.txt").read_text(encoding="utf-8")
        self.assertIn("ALL 6 STAGES COMPLETED SUCCESSFULLY", audit_txt)
        self.assertIn("con-leche --verified", audit_txt)
        self.assertIn("nanoda_bin", audit_txt)
        self.assertIn("leanchecker --fresh", audit_txt)
        self.assertIn("leanchecker-paranoid --fresh", audit_txt)
        self.assertIn("NegativeTamperTest.lean cleanly REJECTED", audit_txt)

        pdf = PAPER / "Donahue_2026_erdos142_spectral_sos_frontier.pdf"
        self.assertTrue(pdf.exists() and pdf.stat().st_size > 200_000)
        self.assertTrue(pdf.read_bytes().startswith(b"%PDF-"))
        log_path = PAPER / "main.log"
        if log_path.exists():
            log_txt = log_path.read_text(encoding="utf-8", errors="ignore")
            self.assertNotIn("Overfull \\hbox", log_txt)
            self.assertNotIn("Overfull \\vbox", log_txt)

    def test_08_checksums_manifest_integrity(self):
        manifest = ROOT / "CHECKSUMS.sha256"
        self.assertTrue(manifest.exists(), "CHECKSUMS.sha256 missing")
        lines = [l.strip() for l in manifest.read_text(encoding="utf-8").splitlines() if l.strip()]
        self.assertGreaterEqual(len(lines), 15)
        for ln in lines:
            expected_hex, rel = ln.split("  ", 1)
            fpath = ROOT / rel
            self.assertTrue(fpath.exists(), f"Missing checksummed file: {rel}")
            actual_hex = hashlib.sha256(fpath.read_bytes()).hexdigest()
            self.assertEqual(actual_hex, expected_hex, f"SHA-256 mismatch on {rel}")

    def test_09_build_standard_a24_file_size_and_legal_hygiene(self):
        # Every non-ignored source/proof/result file must be strictly < 5 MB (Build Standard A24)
        # and no new public file may assert '0thernes LLC' as legal entity.
        skip_suffixes = {".exe", ".pdb", ".o", ".obj", ".pyc", ".tmp", ".bak"}
        for p in ROOT.rglob("*"):
            if ".lake" in p.parts or "__pycache__" in p.parts or not p.is_file():
                continue
            if p.suffix.lower() in skip_suffixes:
                continue
            if p.name in {"heisenberg_h4_ge33.lrat", "z4_3_ge37.lrat", "z2_z4_z8_ge33.lrat"}:
                continue
            self.assertLess(
                p.stat().st_size,
                5_000_000,
                f"Build Standard A24 violation (>5 MB): {p.relative_to(ROOT)}",
            )
            if p.suffix.lower() in {".md", ".tex", ".lean", ".rs", ".zig", ".c", ".cpp", ".esk", ".yaml"}:
                txt = p.read_text(encoding="utf-8", errors="ignore")
                self.assertNotIn("0thernes llc", txt.lower(), f"Legal entity hygiene violation in {p.name}")

    def test_10_axioms_txt_and_paper_v2_citation_integrity(self):
        ax_path = RES / "AXIOMS.txt"
        self.assertTrue(ax_path.exists(), "results/AXIOMS.txt missing")
        ax_lines = [l.strip() for l in ax_path.read_text(encoding="utf-8").splitlines() if l.strip()]
        self.assertEqual(len(ax_lines), 46)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        zero_ax = 0
        for ln in ax_lines:
            self.assertNotIn("sorryAx", ln)
            self.assertNotIn("_native", ln)
            self.assertNotIn("ofReduceBool", ln)
            if "does not depend on any axioms" in ln:
                zero_ax += 1
            else:
                m = re.search(r"depends on axioms: \[([^\]]*)\]", ln)
                self.assertIsNotNone(m, f"Unexpected axiom line: {ln}")
                used = {x.strip() for x in m.group(1).split(",") if x.strip()}
                self.assertTrue(used.issubset(allowed), f"Disallowed axiom in: {ln}")
        self.assertEqual(zero_ax, 8)

        # Paper v2.1 citation, AMS-LaTeX, U-53, and Playbook v1.3 §5 integrity
        tex = (PAPER / "main.tex").read_text(encoding="utf-8")
        bibs = set(re.findall(r"\\bibitem\{([^}]+)\}", tex))
        cites = {k.strip() for m in re.findall(r"\\cite\{([^}]+)\}", tex) for k in m.split(",")}
        self.assertGreaterEqual(len(bibs), 15)
        self.assertEqual(bibs - cites, set(), "Uncited bibitems in main.tex")
        self.assertEqual(cites - bibs, set(), "Undefined citations in main.tex")
        self.assertIn("R.~Raghavan", tex)
        self.assertIn("C.~Elsholtz and A.~Roth", tex)
        self.assertNotIn("S.~Raghavan", tex)
        self.assertNotIn("M.~Roth", tex)
        self.assertNotIn(" --- ", tex, "Spaced em-dash found in main.tex (AMS style uses unspaced ---)")
        self.assertNotIn("analogue", tex.lower(), "UK spelling 'analogue' in main.tex")
        self.assertIn("CC-BY-4.0", tex)
        self.assertIn("Apache-2.0", tex)
        self.assertIn("Withdrawal", tex)
        self.assertIn("2\\sqrt{2}", tex)


if __name__ == "__main__":
    unittest.main()
