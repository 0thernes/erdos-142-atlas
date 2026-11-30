"""Focused independent checks of witnesses, conditional reduction, and provenance."""

import hashlib
import itertools
import json
import unittest
from fractions import Fraction
from math import gcd

from census import OUTPUT, REFERENCE, ROOT, density, mask_of, steps, transfers, verify
from pair_check import OUTPUT as PAIR_OUTPUT


def cyclic_avoidance(word, family):
    full = word * (2*max(family)//len(word) + 2)
    return all(
        (full[i], full[i+d], full[i+2*d]) != ("1", "1", "1")
        for i in range(len(word)) for d in family
    )


class SparseFamilies(unittest.TestCase):
    def test_inputs_and_output(self):
        # Git stores these text files with LF. Some existing Windows checkouts use CRLF.
        expected = {
            ROOT / "erdos142-codex-computation/finite_range.py":
                "c1c95374f12135125b506f10721e56b21b6a7fdfc21bcfa831ebf00a27892a90",
            REFERENCE: "c533b7a437db6dc4cd959d164a0a5d18ddf8fe71ed8960be0be67b7382b40ffb",
            OUTPUT: "1bd555c33bd7df007907b49410cde05982825b60bfbf80ba70c7d57a2404910f",
            PAIR_OUTPUT: "d67f7cb3ae59f3fe543807ec8ed369a4d900cea07e9b293f489362b1a6aed389",
        }
        for path, digest in expected.items():
            raw = path.read_bytes().replace(b"\r\n", b"\n")
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest)

    def test_counterexample_without_state_graph(self):
        misses = []
        for zeros in itertools.combinations(range(1,8), 2):
            ones = set(range(1,8)) - set(zeros)
            if all(not {j,j+1,j+2} <= ones for j in range(1,6)):
                misses.append(zeros)
                self.assertTrue({1,4,7} <= ones)
        self.assertEqual(misses, [(2,5),(3,5),(3,6)])
        self.assertTrue(cyclic_avoidance("0101011", (1,3)))
        self.assertTrue(cyclic_avoidance("011", (1,2)))
        self.assertEqual(density("0101011"), Fraction(4,7))
        self.assertEqual(density("011"), Fraction(2,3))

    def test_conditional_four_speed_exceptions(self):
        # Yi–Gill–Bu Theorem 1.1 and equation (2), evaluated only in
        # the range x+y<=18 forced by m<=4. This checks the reduction,
        # not their separate computer-assisted classification.
        cases = {(1,2,3,4), (1,2,3,8)}
        for x in range(1,18):
            for y in range(1,19-x):
                r, s = (y-x)%4, (y-2*x)%4
                if not r or not s or gcd(x,y) != 1 or x == y:
                    continue
                m1 = {1: Fraction(x+y-1,2), 2: Fraction(x+3*y-2,4),
                      3: Fraction(x+3*y-1,2)}[r]
                m3 = {1: Fraction(2*x+y-1,2), 2: Fraction(2*x+3*y-2,4),
                      3: Fraction(2*x+3*y-1,2)}[s]
                if max(m1,m3) <= 4:
                    cases.add(tuple(sorted((x, y, x+y, x+2*y))))
        other = {
            (1,3,4,7): "00011000110101011",
            (1,2,3,8): "00010110100011011",
            (1,3,4,5): "00010110001101000110101011",
            (3,4,7,11): "000001010111101",
            (1,4,5,6): "00000011011011011",
        }
        self.assertEqual(cases, set(other) | {(1,2,3,4)})
        for family, word in other.items():
            self.assertTrue(cyclic_avoidance(word, family))
            self.assertGreater(density(word), Fraction(4,9))

    def test_mask_and_dilation(self):
        for mask in range(512):
            self.assertEqual(mask_of(steps(mask)), mask)
        self.assertTrue(transfers((2,4,6,8), (1,2,3,4)))
        self.assertFalse(transfers((2,4,6,9), (1,2,3,4)))

    def test_reject_bad_witness(self):
        data = json.loads(OUTPUT.read_text(encoding="utf-8"))
        data["lower_witness_by_mask"][1] = "111"
        with self.assertRaisesRegex(ValueError, "invalid lower witness"):
            verify(data)


if __name__ == "__main__":
    unittest.main()
