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


if __name__ == "__main__":
    unittest.main()
