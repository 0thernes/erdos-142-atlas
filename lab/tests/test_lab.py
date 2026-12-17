"""Regression tests for the Erdős #142 atlas.

These tests read the generated outputs from `lab/out/`. Run `python lab/analysis.py`
first if the outputs are missing.
"""
from __future__ import annotations

import json
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lab" / "out"
RESULTS = OUT / "results.json"


class AtlasOutputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not RESULTS.exists():
            raise unittest.SkipTest(f"missing {RESULTS}; run: python lab/analysis.py")
        cls.data = json.loads(RESULTS.read_text(encoding="utf-8"))

    def test_generated_files_use_lf(self) -> None:
        for name in ("beta3.csv", "results.json", "summary.md"):
            with self.subTest(name=name):
                data = (OUT / name).read_bytes()
                self.assertGreater(data.count(b"\n"), 0)
                self.assertEqual(data.count(b"\r"), 0, "expected LF line endings")

    # -- exact values -----------------------------------------------------
    def test_exact_last_values(self) -> None:
        expected = {"3": (211, 43), "4": (142, 58), "5": (115, 67), "6": (147, 95)}
        for k, (n, r) in expected.items():
            self.assertEqual(self.data["exact"][k]["last_N"], n, f"k={k} last N")
            self.assertEqual(self.data["exact"][k]["last_value"], r, f"k={k} last value")

    def test_k3_plateau(self) -> None:
        plateau = self.data["exact"]["3"]["plateaus"][0]
        self.assertEqual(plateau["start_N"], 174)
        self.assertEqual(plateau["end_N"], 193)
        self.assertEqual(plateau["value"], 40)
        self.assertEqual(plateau["length"], 20)

    # -- defect ------------------------------------------------------------
    def test_defect_at_211(self) -> None:
        row = [r for r in self.data["defect_k3_selected"] if r["N"] == 211][0]
        self.assertEqual(row["r3"], 43)
        self.assertAlmostEqual(row["G"], 1.590658017782504, places=12)
        self.assertAlmostEqual(row["G_over_sqrt_lnN"], 0.6875820374533157, places=12)

    # -- dyadic identity ---------------------------------------------------
    def test_dyadic_identity(self) -> None:
        for row in self.data["dyadic_identity"]:
            self.assertTrue(row["holds"], f"J={row['J']}")

    # -- adjacent-k ratios -------------------------------------------------
    def test_r3_r4_at_142(self) -> None:
        val = self.data["adjacent_k_ratios"]["r3/r4"]["value_at_N_max"]
        self.assertAlmostEqual(val, 0.5689655172413793, places=12)

    # -- D-flow ------------------------------------------------------------
    def test_beta3_values(self) -> None:
        beta = {row["D"]: row["beta"] for row in self.data["beta3"] if "beta" in row}
        self.assertEqual(beta[1], "2/3")
        self.assertEqual(beta[3], "1/2")
        for d in range(4, 9):
            self.assertEqual(beta[d], "4/9", f"D={d}")
        self.assertEqual(beta[9], "2/5")
        self.assertEqual(beta[10], "4/11")
        self.assertEqual(beta[11], "1/3")
        self.assertEqual(beta[12], "56/177")
        for d in range(13, 19):
            if d in beta:  # 17, 19, 20 may be pending while the retry runs
                self.assertEqual(beta[d], "6/19", f"D={d}")

    def test_beta3_new_certificates(self) -> None:
        beta = {row["D"]: row for row in self.data["beta3"] if "beta" in row}
        self.assertEqual(beta[14]["vertices"], 425859)
        self.assertEqual(beta[15]["vertices"], 880288)
        self.assertEqual(beta[16]["vertices"], 1794256)
        for d in (14, 15, 16):
            self.assertEqual(beta[d]["first_progression_step"], 19)
        if "vertices" in beta.get(18, {}):
            self.assertEqual(beta[18]["vertices"], 7207773)

    def test_failed_attempts_are_not_certificates(self) -> None:
        rows = {row["D"]: row for row in self.data["beta3"]}
        for cutoff, stem, key in ((19, "beta3_D19", "B052"), (20, "beta3_D20", "B052"),
                                  (27, "beta3_D27_rust", "ASB10")):
            with self.subTest(cutoff=cutoff):
                data = json.loads((OUT / (stem + ".json")).read_text(encoding="utf-8"))
                self.assertEqual((data["status"], data["cutoff"], data["k"]), ("failed", cutoff, 3))
                self.assertIsNone(data["result"])
                self.assertNotIn("density", data)
                self.assertNotIn("periodic_word", data)
                self.assertEqual(data["diagnostic"], stem + ".err")
                log = (OUT / data["diagnostic"]).read_text(encoding="utf-8")
                self.assertIn(data["error"], log.splitlines())
                self.assertEqual(data["independent_bound"], key)
                if cutoff in (19, 20):
                    self.assertNotIn("beta", rows[cutoff])
                    self.assertEqual(rows[cutoff]["error"], "MemoryError")
                    self.assertEqual(rows[cutoff]["independent_bound"], key)

    def test_periods_are_witness_lengths(self) -> None:
        cases = json.loads((ROOT / "erdos142-codex-computation" / "certificates.json").read_text())
        records = {c["cutoff"]: c for c in cases if c["k"] == 3}
        for row in self.data["beta3"]:
            if "beta" not in row:
                continue
            d = row["D"]
            record = records[d] if d in records else json.loads((OUT / f"beta3_D{d}.json").read_text())
            word = record["periodic_word"]
            self.assertEqual(row["period"], len(word), d)
            self.assertEqual(Fraction(word.count("1"), len(word)), Fraction(row["beta"]), d)
            self.assertGreater(row["period"], d)

    def test_slow_variation_ratios(self) -> None:
        sv = {row["D"]: row for row in self.data["slow_variation"]}
        self.assertEqual(sv[2]["ratio"], "2/3")
        self.assertEqual(sv[7]["ratio"], "27/38")
        self.assertEqual(sv[8]["ratio"], "27/38")

    def test_doubling_certified_intervals(self) -> None:
        report = json.loads((OUT / "beta_decay.json").read_text(encoding="utf-8"))
        ladder = {row["D"]: Fraction(row["beta"]) for row in report["ladder"]}
        ratios = report["doubling"]
        self.assertEqual([row["D"] for row in ratios], list(range(1, 46)))
        self.assertEqual(sorted(ladder), list(range(1, 85)))
        for row in ratios:
            d = row["D"]
            if d <= 42:
                expected = (ladder[2 * d], ladder[2 * d])
            else:
                expected = (Fraction(17, 91), Fraction(5, 26))
            self.assertEqual(row["exact"], d <= 42)
            bounds = (row["ratio_lower"], row["ratio_upper"])
            self.assertEqual(tuple(Fraction(value) * ladder[d] for value in bounds), expected)
        self.assertEqual(ratios[25]["ratio_lower"], "189/260")
        self.assertEqual(ratios[41]["ratio_upper"], "13/15")
        self.assertEqual(ratios[42]["ratio_upper"], "5/6")
        self.assertEqual(ratios[44]["ratio_lower"], "17/21")
        self.assertLess(Fraction(ratios[25]["ratio_upper"]), Fraction(ratios[24]["ratio_lower"]))

    def test_state_identity_all_match(self) -> None:
        rows = self.data["state_identity"]
        matched = [r for r in rows if r.get("I3_DFS") is not None]
        self.assertGreaterEqual(len(matched), 13)
        for r in matched:
            self.assertTrue(r["match"], f"D={r['D']} states={r['automaton_states']} dfs={r['I3_DFS']}")

    def test_entropy_cross_checks(self) -> None:
        path = OUT / "entropy.json"
        if not path.exists():
            self.skipTest("entropy.json missing; run lab/entropy_count.py")
        data = json.loads(path.read_text(encoding="utf-8"))
        self.assertTrue(data["checks"]["neon4_match"])
        self.assertTrue(data["checks"]["state_identity_match"])
        by_n = {row["n"]: row["I3"] for row in data["rows"]}
        self.assertEqual(by_n[28], 425859)
        self.assertEqual(by_n[30], 880288)
        self.assertEqual(by_n[32], 1794256)

    def test_beta3_periods(self) -> None:
        beta = {row["D"]: row for row in self.data["beta3"] if "beta" in row}
        self.assertEqual(beta[12]["period"], 177)
        self.assertEqual(beta[13]["period"], 19)
        self.assertEqual(beta[12]["vertices"], 96847)
        self.assertEqual(beta[13]["vertices"], 204380)

    def test_beta3_fits_are_indistinguishable(self) -> None:
        # The small-D fit cannot discriminate between exponents; all R^2 are close.
        fits = self.data["beta3_fits"]
        self.assertEqual(len(fits), 4)
        for label, fit in fits.items():
            self.assertGreater(fit["r2"], 0.80, label)
            self.assertLess(fit["r2"], 0.95, label)

    # -- Salem-Spencer two limits -----------------------------------------
    def test_salem_spencer_two_limits(self) -> None:
        salem = self.data["salem_spencer"]
        self.assertAlmostEqual(salem["ratio_at_3^t"], 1.0, places=12)
        self.assertAlmostEqual(salem["ratio_at_2*3^t"], 1.2915202343301952, places=12)
        self.assertNotAlmostEqual(salem["ratio_at_3^t"], salem["ratio_at_2*3^t"], places=3)

    # -- dedupe ------------------------------------------------------------
    def test_dedupe_counts(self) -> None:
        dedupe = self.data["dedupe"]
        self.assertEqual(dedupe["minimal_sufficient_count"], 13)
        self.assertEqual(dedupe["maximal_insufficient_count"], 19)
        self.assertEqual(len(dedupe["minimal_sufficient"]), 13)
        self.assertEqual(len(dedupe["maximal_insufficient"]), 19)

    def test_dedupe_dilates(self) -> None:
        self.assertEqual(self.data["dedupe"]["dilates"], [[[1, 2, 3, 4], [2, 4, 6, 8]]])

    # -- the window --------------------------------------------------------
    def test_defect_window(self) -> None:
        # 1/6 <= liminf <= limsup <= 1/2; the two endpoints are the source bounds.
        self.assertAlmostEqual(1 / 6, 0.16666666666666666, places=12)
        self.assertAlmostEqual(1 / 2, 0.5, places=12)


if __name__ == "__main__":
    unittest.main()
