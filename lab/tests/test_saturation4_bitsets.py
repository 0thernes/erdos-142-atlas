"""Verify the census across block boundaries and against the historical results."""
import json
from pathlib import Path
import sys
import unittest

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))
from astra_saturation4 import census, scalar_census


class SaturationBitsets(unittest.TestCase):
    def test_all_three_outputs_match_scalar_across_blocks(self):
        for n in range(13):
            expected = scalar_census(n)
            for width in (1, 3, 6, 16):
                with self.subTest(n=n, width=width):
                    self.assertEqual(census(n, block_bits=width), expected)

    def test_published_baseline_and_four_larger_counts(self):
        original = json.loads((LAB / "astra_saturation4.json").read_bytes())
        self.assertEqual([census(n) for n in range(1, 21)], original)
        neon_path = LAB.parent / "neon4-dossier/lab/results/saturation_s4_1_44.jsonl"
        neon = {r["n"]: r["s4"] for r in map(json.loads, neon_path.read_text().splitlines())}
        for n, expected_count in zip(range(21, 25), [2, 1, 15, 4]):
            result = census(n)
            self.assertEqual((result["minimum"], result["minimizers"]), (neon[n], expected_count))
            sites = set(result["witness"])
            edges = [set(range(a, a+4*d, d)) for a in range(1, n+1)
                     for d in range(1, (n-a)//3+1)]
            self.assertEqual(len(sites), result["minimum"])
            self.assertFalse(any(edge <= sites for edge in edges))
            for missing in set(range(1, n+1)) - sites:
                self.assertTrue(any(edge <= sites | {missing} for edge in edges))
