# SPDX-License-Identifier: Apache-2.0
"""Run with python -B test_certificate.py in the directory of verify.py."""
from fractions import Fraction as Q
from pathlib import Path
import unittest
from unittest.mock import patch

import verify as v


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.b = v.read_profile(Path(__file__).with_name("profile.txt.xz"))

    def test_wrong_shape_or_negative(self):
        for b in (self.b[:-1], [-1]+self.b[1:]):
            with self.assertRaisesRegex(ValueError, "profile"):
                v.check(b)

    def test_inadmissible(self):
        with patch.object(v, "CUTS", v.CUTS[:-1]+((0, 2*v.DEN),)):
            with self.assertRaisesRegex(ValueError, "cut outside"):
                v.check(self.b)

    def test_single_vertex(self):
        b = self.b.copy()
        b[232875] += 10**6
        with self.assertRaisesRegex(ValueError, "main fails at 232875"):
            v.check(b)

    def test_no_notch(self):
        with patch.object(v, "notch", return_value=Q(0)):
            with self.assertRaisesRegex(ValueError, "side condition"):
                v.check(self.b)

    def test_raised_rate(self):
        with patch.object(v, "P", v.P+1):
            with self.assertRaisesRegex(ValueError, "main fails"):
                v.check(self.b)

    def test_false_rounding(self):
        for key in ("NATURAL", "BASE2"):
            with patch.object(v, key, getattr(v, key)-1):
                with self.assertRaisesRegex(ValueError, "interval"):
                    v.constants()

    def test_primitive_at_jumps_and_partial_cells(self):
        # Toy quarter with two cells. Traces 5 and 17 are deliberately distinct.
        with patch.multiple(v, N=2, H=8, SCALE=1):
            b = [1, 3, 5, 17, 16, 20, 6, 7]
            for free in (None, 10):
                a = v.Primitive(b, free)
                cells = [(1,3),(3,5)] + ([(10,10)]*4 if free else
                                         [(17,16),(16,20),(20,6),(6,7)])
                for x in range(-1, 6*13+1):
                    direct = Q(0)
                    for i, (left,right) in enumerate(cells):
                        t = max(Q(0), min(Q(1), Q(x,13)-i))
                        direct += t*(2*left+(right-left)*t)/16
                    self.assertEqual(Q(a.numerator(x,13),16*13**2), direct)
                self.assertGreaterEqual(a.oscillation(-1,1), 1)
                self.assertGreaterEqual(a.oscillation(2*v.DEN-1,2*v.DEN+1),
                                        abs(cells[2][0]-5))


if __name__ == "__main__":
    unittest.main(verbosity=2)
