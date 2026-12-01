"""Finite inputs to the interval certificate gap in P1, Theorem 5.4."""
from fractions import Fraction
import json
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[2]


class CertificateGapTests(unittest.TestCase):
    def test_slopes_and_finite_equalities(self):
        rows = json.loads((ROOT / "grok-dossier/beta_ladder/ladder.json").read_bytes())["rows"]
        self.assertEqual(sorted(row["D"] for row in rows), list(range(1, 39)))
        lines = [(Fraction(row["beta"]), row["max_score"]) for row in rows]
        self.assertEqual(min(slope for slope, _ in lines), Fraction(10, 39))
        self.assertTrue(all(54 * slope.denominator <= 211 * slope.numerator for slope, _ in lines))
        exact = {}
        for line in (ROOT / "opus-dossier/data/b003002.txt").read_text().splitlines():
            fields = line.split()
            if len(fields) == 2 and fields[0].isdigit():
                n, size = map(int, fields)
                exact[n] = size
        equalities = []
        for n in range(1, 212):
            bound = min((s.numerator * n + offset) // s.denominator for s, offset in lines)
            self.assertGreaterEqual(bound, exact[n], n)
            if bound == exact[n]:
                equalities.append(n)
            if n == 211:
                self.assertEqual((bound, exact[n]), (59, 43))
        self.assertEqual((len(equalities), max(equalities)), (29, 44))
