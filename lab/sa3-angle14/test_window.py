#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Small exact controls for the reduction and the dependency report parser."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import unittest

from replay_lean import EXPECTED, check_reports


class WindowChecks(unittest.TestCase):
    def test_thresholds(self):
        six, twelve, upper = Q(952, 2475), Q(1616, 4195), Q(7776, 20165)
        self.assertEqual(upper-six, Q(9704, 9981675))
        self.assertEqual(upper-twelve, Q(6736, 16918435))
        self.assertEqual((twelve-six)/(upper-six), Q(600917, 1017707))
        self.assertIn("6736/16918435", Path(__file__).with_name("rational-window.tex").read_text(encoding="utf-8"))

    def test_rational_rounding(self):
        # The test is finite. The Lean proof quantifies over all positive denominators.
        cases = 0
        for f, g, u, v in product(range(8), range(1, 6), range(8), range(1, 6)):
            x, y = Q(f, g), Q(u, v)
            z = x + y
            a, b, c = (t.__ceil__() for t in (x, y, z))
            self.assertLessEqual(c, a + b)
            self.assertLessEqual(x, a)
            self.assertLessEqual(a, x + 1)
            cases += 1
        self.assertEqual(cases, 1600)
        self.assertGreater(2**2, 1**2 + 1**2)  # Superlinear example violates the hypothesis.

    def test_variable_denominator(self):
        for m in range(1, 10):
            q = 4*m
            # x_n = n/2, B = 2, k = q/2, C = 1
            p, start = max(q//2-2, 0), 4*q
            for n in range(start, start+64):
                f, g = n*(n+1), 2*(n+1)
                self.assertLessEqual(p*n*g, q*f)
                self.assertLessEqual(q*f, (p+4)*n*g)

    def test_dependency_controls(self):
        lines = [f"'{k}' " + ("depends on axioms: [" + ", ".join(v) + "]"
                 if v else "does not depend on any axioms") for k, v in EXPECTED.items()]
        check_reports("\n".join(lines))
        for i, line in enumerate(lines):
            with self.assertRaises(ValueError):
                check_reports("\n".join(lines[:i] + lines[i+1:]))
            with self.assertRaises(ValueError):
                check_reports("\n".join(lines + [line]))
            with self.assertRaises(ValueError):
                bad = f"'{list(EXPECTED)[i]}' depends on axioms: [extraAssumption]"
                check_reports("\n".join(lines[:i]+[bad]+lines[i+1:]))


if __name__ == "__main__":
    unittest.main()

