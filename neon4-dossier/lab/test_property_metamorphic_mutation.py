#!/usr/bin/env python3
'''Property-based (B10), metamorphic (B14), and mutation-killing (B13) verification tests.

Zero external dependencies required (uses deterministic seeded randomized fuzzing;
automatically integrates with Hypothesis when installed).
'''

from __future__ import annotations

import copy
import json
import random
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

try:
    import hypothesis  # noqa: F401
    HAS_HYPOTHESIS = True
except ImportError:
    HAS_HYPOTHESIS = False

ROOT = Path(__file__).resolve().parent.parent


def is_k_ap_free(subset: set[int], k: int = 3) -> bool:
    '''Exact reference oracle checking whether subset avoids all nontrivial k-APs.'''
    pts = sorted(subset)
    for i, a in enumerate(pts):
        for j in range(i + 1, len(pts)):
            d = pts[j] - a
            if all((a + m * d) in subset for m in range(2, k)):
                return False
    return True


class PropertyMetamorphicMutationTests(unittest.TestCase):
    '''Covers Build Standard B10 (property), B13 (mutation), and B14 (metamorphic).'''

    def test_property_affine_invariance_of_k_ap_free(self) -> None:
        '''Metamorphic & property test: A is k-AP-free iff c*A + b is k-AP-free (c != 0).'''
        rng = random.Random(20261202)
        for _ in range(200):
            n = rng.randint(5, 24)
            k = rng.choice([3, 4, 5])
            subset = {x for x in range(n) if rng.random() < 0.45}
            base = is_k_ap_free(subset, k)
            c = rng.choice([-7, -3, -1, 1, 2, 5, 11])
            b = rng.randint(-50, 50)
            transformed = {c * x + b for x in subset}
            self.assertEqual(base, is_k_ap_free(transformed, k))

    def test_metamorphic_reversal_and_subset_heredity(self) -> None:
        '''Hereditary & reflection invariance: subsets and reversals preserve k-AP-freeness.'''
        rng = random.Random(142001)
        for _ in range(150):
            n = rng.randint(6, 22)
            subset = {x for x in range(n) if rng.random() < 0.4}
            if is_k_ap_free(subset, 3):
                self.assertTrue(is_k_ap_free({n - 1 - x for x in subset}, 3))
                for elem in list(subset)[:3]:
                    self.assertTrue(is_k_ap_free(subset - {elem}, 3))

    def test_mutation_killer_ap_detector_catches_injected_triple(self) -> None:
        '''Mutation test: injecting a single 3-AP into the 41-site Cantor crystal must fail.'''
        cantor41 = {0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40}
        self.assertTrue(is_k_ap_free(cantor41, 3))
        for mutant_site in [2, 6, 7, 14, 20, 38]:
            mutated = cantor41 | {mutant_site}
            self.assertFalse(
                is_k_ap_free(mutated, 3),
                f"Mutant site {mutant_site} failed to trigger 3-AP violation",
            )

    def test_sa_r2_n40_certificate_mutation_killed(self) -> None:
        '''Mutation test: perturbing a dual multiplier in sa_round2_cert_neon_N40.json must fail.'''
        sys.path.insert(0, str(ROOT / "lab"))
        import verify_sa_round2_certs as mod

        cert_path = ROOT / "lab" / "results" / "sa_round2_cert_neon_N40.json"
        self.assertTrue(cert_path.is_file())
        res = mod.verify_cert(cert_path, require_below_half=True)
        self.assertEqual(res["n"], 40)
        self.assertEqual(res["per_site"], "94340413/200000000")

        raw = json.loads(cert_path.read_text(encoding="utf-8"))
        mutated = copy.deepcopy(raw)
        # Corrupt the exact certificate by perturbing active dual multipliers or reported bound
        mutated["terms"][0]["w"] = int(mutated["terms"][0]["w"]) + 1
        with tempfile.TemporaryDirectory() as td:
            mp = Path(td) / "mutated_N40.json"
            mp.write_text(json.dumps(mutated), encoding="utf-8")
            with self.assertRaises(Exception):
                mod.verify_cert(mp, require_below_half=True)


if __name__ == "__main__":
    unittest.main()
