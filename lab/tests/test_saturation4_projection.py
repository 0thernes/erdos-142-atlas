"""Check the four-term CNF by fixing every site variable on small intervals."""
import importlib.util
import sys
import unittest
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB.parent))
from lab.saturation4_certificates.verify import enumerate_supports, formula, maximal


class SaturationProjection(unittest.TestCase):
    @unittest.skipUnless(importlib.util.find_spec("pysat"), "python-sat required for the CNF replay")
    def test_all_site_assignments_and_all_caps(self):
        from pysat.solvers import Solver
        for n in range(9):
            for cap in range(n + 1):
                with Solver(name="cadical195", bootstrap_with=formula(n, cap).clauses) as solver:
                    for mask in range(1 << n):
                        sites = [x for x in range(1, n + 1) if mask & (1 << (x - 1))]
                        assumptions = [x if x in sites else -x for x in range(1, n+1)]
                        self.assertEqual(solver.solve(assumptions=assumptions),
                                         len(sites) <= cap and maximal(n, sites), (n, cap, mask))

    @unittest.skipUnless(importlib.util.find_spec("pysat"), "python-sat required for the CNF replay")
    def test_count_rejects_a_wrong_minimum_on_either_side(self):
        for cap in (2, 4):
            with self.assertRaises(ValueError):
                enumerate_supports(4, cap)

    def test_direct_checker_rejects_inadmissible_extendible_and_malformed_supports(self):
        self.assertTrue(maximal(4, [1, 2, 3]))
        for bad in ([1, 2, 3, 4], [1, 2], [1, 2, 3, 3], [0, 2, 3], [1, 2, 5]):
            self.assertFalse(maximal(4, bad))
        self.assertTrue(maximal(0, []))

