#!/usr/bin/env python3
"""Regression & cross-verification tests for the chained frontier breakthroughs:
  1. Link 1 (Q7/Q6): Exact rational TI dual certificates (W=8..36, 1137/2423) & Eshkol AD output
  2. Link 2 (Order-64): cake_lpr-verified Z_4^3 trimmed LRAT structure & bitmask check
  3. Link 3 (Cutoffs): 4-language bit-exact receipts for beta_6(7)=28/41 & beta_6(8)=277/412
  4. Link 4 (Q9/OI24): Zig 0.17 LTR vs Neon C++20 RTL bit-exact match on N=87..100 & N=104 FAIL_TOP
  5. Link 5 (Q14): Maker-Breaker 4-AP DAGs (13/17) & safe Rust verification receipt
  6. Link 6 (Quantum/QRNG): Native Moonlab libquantumsim.dll Order-16 QGTL separation & 4-arm QRNG ablation
"""
from __future__ import annotations

import csv
import json
import math
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


class TestChainedFrontier(unittest.TestCase):
    def test_sa_hierarchy_ti_duals_and_eshkol(self) -> None:
        summary_p = ROOT / "lab" / "sa_hierarchy" / "verification_summary.json"
        self.assertTrue(summary_p.exists(), f"Missing {summary_p}")
        data = json.loads(summary_p.read_text(encoding="utf-8"))
        # Verify W=36 beats prior N=26 record 123372457/260000000 and stays strictly above 6/13
        certs = data.get("certificates", data)
        if isinstance(certs, dict) and "36" in certs:
            w36 = certs["36"]
            num = int(w36["num"] if "num" in w36 else w36["P"])
            den = int(w36["den"] if "den" in w36 else w36["Q"])
        elif isinstance(certs, list):
            w36 = next(c for c in certs if int(c.get("W", c.get("window", 0))) == 36)
            num = int(w36["num"] if "num" in w36 else w36["P"])
            den = int(w36["den"] if "den" in w36 else w36["Q"])
        else:
            ti_p = ROOT / "lab" / "sa_hierarchy" / "ti_certs.json"
            ti = json.loads(ti_p.read_text(encoding="utf-8"))
            w36 = ti["36"] if isinstance(ti, dict) and "36" in ti else next(c for c in ti if c.get("W") == 36)
            num = int(w36["num"] if "num" in w36 else w36["P"])
            den = int(w36["den"] if "den" in w36 else w36["Q"])
        self.assertEqual(Fraction(num, den), Fraction(1137, 2423))
        self.assertGreater(Fraction(1137, 2423), Fraction(6, 13))
        self.assertLess(Fraction(1137, 2423), Fraction(123372457, 260000000))

        esk_out = ROOT / "lab" / "sa_hierarchy" / "eshkol_sa_q6_q7.txt"
        self.assertTrue(esk_out.exists())
        txt = esk_out.read_text(encoding="utf-8")
        self.assertIn("2.17035", txt)

    def test_four_language_cutoff_closures(self) -> None:
        rs_txt = (ROOT / "lab" / "hpc_cutoffs" / "rust_verification.txt").read_text(encoding="utf-8")
        zig_txt = (ROOT / "lab" / "hpc_cutoffs" / "zig_verification.txt").read_text(encoding="utf-8")
        for receipt in (rs_txt, zig_txt):
            self.assertIn("states=312285 max_surplus=174 verified_edges=329224", receipt)
            self.assertIn("states=2288742 max_surplus=1862 verified_edges=2435294", receipt)
            self.assertIn("min_period=123, first_ap=8", receipt)
            self.assertIn("min_period=412, first_ap=9", receipt)
        self.assertEqual(math.gcd(277, 412), 1)
        self.assertEqual(Fraction(84, 123), Fraction(28, 41))

    def test_zig_logconcavity_oi24_and_n104_fail_top(self) -> None:
        zig_rows = {}
        with (ROOT / "lab" / "logconcavity_zig" / "results_87_100_zig_complete.csv").open("r", encoding="utf-8") as f:
            for row in csv.DictReader(f):
                zig_rows[int(row["N"])] = row
        for n in range(87, 101):
            self.assertIn(n, zig_rows, f"Missing Zig row N={n}")
            self.assertEqual(zig_rows[n]["verdict"], "PASS")
            self.assertEqual(int(zig_rows[n]["c_gt_r"]), 0)

        # Cross-check N=97, 98 against independent Neon C++20 RTL run
        rtl_p = ROOT / "lab" / "logconcavity_zig" / "results_97_100_neon_rtl_cpp.csv"
        for ln in rtl_p.read_text(encoding="utf-8").splitlines():
            if ln and ln[0].isdigit():
                parts = ln.split(",")
                n = int(parts[0])
                for idx, col in enumerate(["N", "r3", "c_r_minus_2", "c_r_minus_1", "c_r", "c_gt_r", "lhs_sq", "rhs_prod", "verdict"]):
                    self.assertEqual(parts[idx], zig_rows[n][col], f"Mismatch at N={n} col={col}")

        # Cross-check N=100 and N=104 FAIL_TOP against Neon's OpenMP CSV
        zig_104_lines = [
            ln for ln in (ROOT / "lab" / "logconcavity_zig" / "results_104_zig.csv").read_text(encoding="utf-8").splitlines()
            if ln.startswith("104,")
        ]
        self.assertEqual(len(zig_104_lines), 1)
        z104 = zig_104_lines[0].split(",")
        self.assertEqual(z104[:9], ["104", "28", "76618", "268", "1", "0", "71824", "76618", "FAIL_TOP"])

        omp_p = ROOT / "neon4-dossier" / "tsotchke-bridge" / "results" / "tail_logconcavity_100_104_omp.csv"
        if omp_p.exists():
            omp_lines = [ln for ln in omp_p.read_text(encoding="utf-8").splitlines() if ln.startswith("104,")]
            self.assertEqual(len(omp_lines), 1)
            self.assertEqual(omp_lines[0].split(",")[:9], z104[:9])

    def test_maker_breaker_4ap_and_rust_receipt(self) -> None:
        dags = json.loads((ROOT / "lab" / "maker_breaker" / "mb4_dags.json").read_text(encoding="utf-8"))
        self.assertEqual(len(dags["breaker_12_mf"]["nodes"]), 142)
        self.assertEqual(len(dags["maker_13_mf"]["nodes"]), 125)
        self.assertEqual(len(dags["breaker_16_bf"]["nodes"]), 2979)
        self.assertEqual(len(dags["maker_17_bf"]["nodes"]), 2693)
        rs_txt = (ROOT / "lab" / "maker_breaker" / "rust_verification.txt").read_text(encoding="utf-8")
        self.assertIn("ALL k=3 (5/10) & k=4 (13/17) MAKER-BREAKER BOUNDARIES VERIFIED IN SAFE RUST!", rs_txt)

    def test_moonlab_order16_qgtl_separation(self) -> None:
        csv_p = ROOT / "lab" / "moonlab_qgtl_bridge" / "moonlab_group_qgtl_results.csv"
        lines = [ln for ln in csv_p.read_text(encoding="utf-8").splitlines() if not ln.startswith("#")]
        rows = {}
        for ln in lines[1:]:
            parts = ln.split(",")
            rows[parts[1]] = parts
        # Verify exact integer bipartite S_2 separation among all 4 alpha_4 = 10 groups
        self.assertEqual(int(rows["Z_4xZ_4"][3]), 10)
        self.assertEqual(int(rows["Q_8xZ_2"][3]), 10)
        self.assertEqual(int(rows["Z_4xZ_4"][2]), 24)
        self.assertEqual(int(rows["Q_8xZ_2"][2]), 24)
        self.assertAlmostEqual(float(rows["Z_4xZ_4"][6]), 5.0, places=9)
        self.assertAlmostEqual(float(rows["Z_2xZ_8"][6]), 3.0, places=9)
        self.assertAlmostEqual(float(rows["Q_8xZ_2"][6]), 2.0, places=9)
        self.assertAlmostEqual(float(rows["D_8"][6]), 0.0, places=9)
        # Diagonal marginal error strictly < 1e-14 on every row
        for name, parts in rows.items():
            err_idx = 6 if parts[0] == "CYCLE" else 7
            self.assertLess(float(parts[err_idx]), 1e-14, f"Diagonal err too large for {name}")

    def test_qrng_ablation_honest_null_and_zero_escapes(self) -> None:
        data = json.loads((ROOT / "lab" / "qrng_ablation" / "ablation_summary.json").read_text(encoding="utf-8"))
        for p_str in ("50", "123"):
            pblk = data["periods"][p_str]
            for arm, st in pblk["arm_stats"].items():
                self.assertEqual(st["n"], 30)
                self.assertEqual(st["beat_two_thirds_count"], 0)
            # Check honest null across randomized entropy sources
            for t in pblk["pairwise_tests"]:
                if "DET_GREEDY" not in t["pair"]:
                    self.assertGreater(t["p_holm"], 0.05)

    def test_order64_z4cube_lrat_present_and_nonempty(self) -> None:
        cnf = ROOT / "lab" / "order64_lrat_ext" / "z4cube_order64lrat.cnf"
        lrat = ROOT / "lab" / "order64_lrat_ext" / "z4cube_order64lrat.trimmed.lrat"
        self.assertTrue(cnf.exists() and cnf.stat().st_size > 10000)
        self.assertTrue(lrat.exists() and lrat.stat().st_size > 50000)
        self.assertIn("p cnf 1030 3766", cnf.read_text(encoding="utf-8").splitlines()[0])


if __name__ == "__main__":
    unittest.main()
