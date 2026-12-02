#!/usr/bin/env python3
"""Regression tests for the SAT starter kit.

Run with:
    python -B -m unittest discover -s lab/sat
"""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import bruteforce  # noqa: E402
import drup  # noqa: E402
import encode  # noqa: E402
import solve  # noqa: E402


class EncoderTests(unittest.TestCase):
    def test_every_progression_gets_exactly_one_clause(self):
        for k in (3, 4, 5):
            for n in (6, 9, 12):
                _vars, clauses, records = encode.build_cnf(n, k)
                self.assertEqual(len(clauses), len(records))
                for clause, (terms, _a, _d) in zip(clauses, records):
                    self.assertEqual(clause, [-t for t in terms])

    def test_only_non_constant_progressions_are_constrained(self):
        _vars, _clauses, records = encode.build_cnf(6, 3)
        for _terms, _a, d in records:
            self.assertGreaterEqual(d, 1)

    def test_clause_count_matches_the_closed_form(self):
        # For k terms the number of progressions is sum over d of (n-(k-1)d).
        for n, k in ((10, 3), (12, 4), (9, 5)):
            expected = sum(n - (k - 1) * d for d in range(1, (n - 1) // (k - 1) + 1))
            _vars, clauses, _records = encode.build_cnf(n, k)
            self.assertEqual(len(clauses), expected)

    def test_the_bounded_difference_option_restricts_the_step(self):
        _vars, all_clauses, _all = encode.build_cnf(12, 3)
        _vars, bounded, _rec = encode.build_cnf(12, 3, max_d=1)
        self.assertLess(len(bounded), len(all_clauses))
        for _terms, _a, d in encode.progressions(12, 3, max_d=1):
            self.assertEqual(d, 1)

    def test_the_dump_is_readable(self):
        import io
        buffer = io.StringIO()
        encode.dump(6, 3, stream=buffer)
        text = buffer.getvalue()
        self.assertIn("progressions: 6", text)
        self.assertIn("p cnf 6 6", text)


class CrossCheckTests(unittest.TestCase):
    def test_sat_and_brute_force_agree_on_the_pinned_instances(self):
        data = json.loads((HERE / "instances.json").read_text(encoding="utf-8"))
        for inst in data["instances"]:
            k, n = inst["k"], inst["n"]
            max_d = inst.get("max_d")
            sat_size, _model, _engine = solve.max_size_sat(n, k, max_d)
            brute = bruteforce.max_size(n, k, max_d)
            brute_size = brute[0] if isinstance(brute, tuple) else brute
            self.assertEqual(sat_size, brute_size, "k=%d N=%d" % (k, n))
            self.assertEqual(sat_size, inst["expected"], "k=%d N=%d" % (k, n))

    def test_a_single_element_never_contains_a_progression(self):
        for n in (5, 9):
            self.assertTrue(bruteforce.is_ap_free([1], 3))
            self.assertTrue(bruteforce.is_ap_free([1], 3, max_d=1))

    def test_a_full_arithmetic_progression_is_rejected(self):
        self.assertFalse(bruteforce.is_ap_free([1, 2, 3], 3))
        self.assertFalse(bruteforce.is_ap_free([1, 3, 5], 3))

    def test_the_pinned_values_match_the_canonical_lab_table(self):
        """The instances file must not drift from the lab's own exact table."""
        import bisect
        lab = json.loads((HERE.parents[1] / "lab" / "out" / "results.json").read_text(encoding="utf-8"))
        data = json.loads((HERE / "instances.json").read_text(encoding="utf-8"))
        for inst in data["instances"]:
            k, n = inst["k"], inst["n"]
            recs = sorted((int(r["N"]), int(r["value"]))
                          for r in lab["exact"][str(k)]["records"])
            xs = [r[0] for r in recs]
            i = bisect.bisect_right(xs, n) - 1
            self.assertGreaterEqual(i, 0, "no lab value for k=%d N=%d" % (k, n))
            self.assertEqual(inst["expected"], recs[i][1], "k=%d N=%d" % (k, n))

    def test_ap_free_accepts_adjacent_pairs_for_k_ge_3(self):
        # Regression test: prior chain &= mask >> d bug rejected any 2-term step.
        self.assertTrue(bruteforce.is_ap_free([1, 2, 4, 5], 3))
        self.assertTrue(bruteforce.is_ap_free([2, 3, 5, 6, 7], 4))
        self.assertFalse(bruteforce.is_ap_free([1, 2, 3, 5, 6, 7], 4))  # 1,3,5,7 is a 4-AP (E19)
        self.assertFalse(bruteforce.is_ap_free([1, 2, 3, 4], 4))
        self.assertFalse(bruteforce.is_ap_free([1, 3, 5, 7], 4))

    def test_every_pinned_witness_passes_ap_free_and_dpll_agrees(self):
        data = json.loads((HERE / "instances.json").read_text(encoding="utf-8"))
        for inst in data["instances"]:
            k, n = inst["k"], inst["n"]
            max_d = inst.get("max_d")
            dpll_size, dpll_witness, engine = solve.max_size_sat(n, k, max_d, engine="dpll")
            self.assertEqual(engine, "dpll")
            self.assertEqual(dpll_size, inst["expected"], "dpll k=%d N=%d" % (k, n))
            self.assertTrue(bruteforce.is_ap_free(dpll_witness, k, max_d))
            brute_size, brute_witness = bruteforce.max_size(n, k, max_d)
            self.assertEqual(brute_size, inst["expected"])
            self.assertTrue(bruteforce.is_ap_free(brute_witness, k, max_d))


class DratVerificationTests(unittest.TestCase):
    def test_pure_python_drup_verifier_accepts_valid_and_rejects_tampered(self):
        # Pigeonhole PHP(2,1): (x1), (x2), (-x1 v -x2)
        cnf = [[1], [2], [-1, -2]]
        ok = drup.verify_drup(cnf, ["0"])
        self.assertTrue(ok["valid"], ok)
        # Dropping empty clause must fail
        no_empty = drup.verify_drup(cnf, ["1 2 0"])
        self.assertFalse(no_empty["valid"])
        # Bogus unit clause on a satisfiable formula must fail
        sat_cnf = [[1, 2], [-1, 2]]
        bad_sat = drup.verify_drat(sat_cnf, ["-2 0", "0"])
        self.assertFalse(bad_sat["valid"])
        # Deletion of a required clause makes the remaining formula SAT, so empty clause must fail
        bad_del = drup.verify_drup(cnf, ["d 1 0", "0"])
        self.assertFalse(bad_del["valid"])

    @unittest.skipUnless(solve.pysat_available(), "python-sat required for live DRAT emission")
    def test_live_drat_certification_interval_cyclic_and_saturation(self):
        val, w, _eng, rep = solve.certify_max_size_sat(14, 3)
        self.assertEqual(val, 8)
        self.assertTrue(rep["valid"])
        self.assertTrue(bruteforce.is_ap_free(w, 3))
        # Tampering with a real emitted proof must be rejected
        corrupted = list(rep["proof"])
        corrupted[0] = "1 2 0"
        self.assertFalse(drup.verify_drat(encode.build_cnf(14, 3)[1], corrupted)["valid"])

        cval, cw, _ceng, crep = solve.certify_max_cyclic_sat(19, 3)
        self.assertEqual(cval, 6)
        self.assertTrue(crep["valid"])
        self.assertEqual(len(cw), 6)

        sval, sw, _seng, srep = solve.certify_min_saturation_sat(16, 3)
        self.assertEqual(sval, 4)
        self.assertTrue(srep["valid"])
        self.assertTrue(solve.is_maximal_ap_free(sw, 16, 3))


if __name__ == "__main__":
    unittest.main()
