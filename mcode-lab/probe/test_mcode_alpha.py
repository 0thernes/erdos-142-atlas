"""Check the production graph and the independent certificate and word verifiers."""
import itertools
import unittest
from fractions import Fraction

import numpy as np

import mcode_alpha as solver


def avoids(bits, k, steps):
    return all(not all(bits[start + j*d] for j in range(k))
               for d in steps for start in range(len(bits) - (k-1)*d))


class ConstraintGraphTests(unittest.TestCase):
    def test_every_small_window_and_edge(self):
        for k, steps in ((2, (1,)), (3, (3,)), (3, (1, 3)), (4, (1, 2))):
            with self.subTest(k=k, steps=steps):
                width = (k-1) * max(steps)
                windows = [w for w in itertools.product((0, 1), repeat=width) if avoids(w, k, steps)]
                states, first, second, bits = solver.build_graph(k, steps)
                self.assertEqual(states, [int("".join(map(str, w)), 2) for w in windows])
                self.assertEqual(bits.tolist(), [w[-1] for w in windows])
                lookup = {w: i for i, w in enumerate(windows)}
                expected = [[] for _ in windows]
                for u, w in enumerate(windows):
                    for last in (0, 1):
                        extended = w + (last,)
                        if avoids(extended, k, steps):
                            expected[lookup[extended[1:]]].append(u)
                self.assertEqual([[u for u in pair if u >= 0] for pair in zip(first, second)], expected)

    def test_sharp_density_and_reachable_witness(self):
        # The all-length Lean theorem for these two steps gives limiting density 4/7.
        graph = solver.build_graph(3, (1, 3))
        ratio = solver.max_cycle_mean(*graph)
        self.assertEqual(ratio, Fraction(4, 7))
        heights = solver.potential(*graph, ratio)
        self.assertTrue(solver.certificate_holds(*graph, heights, ratio))
        word = solver.tight_cycle_word(*graph, heights, ratio)
        self.assertEqual(Fraction(word.count("1"), len(word)), ratio)
        self.assertTrue(avoids(tuple(map(int, word*8)), 3, (1, 3)))

    def test_invalid_certificate_must_fail_even_at_int64_limit(self):
        graph = solver.build_graph(3, (1,))
        for height in (0, np.iinfo(np.int64).max):
            heights = np.full(len(graph[0]), height, dtype=np.int64)
            with np.errstate(over="raise"):
                self.assertFalse(solver.certificate_holds(*graph, heights, Fraction(0)))
        # An extreme constant height still works for the valid upper bound one.
        self.assertTrue(solver.certificate_holds(*graph, heights, Fraction(1)))

    def test_segment_checks_all_phases_for_long_steps(self):
        self.assertFalse(solver.long_segment_avoids("10", 3, (10,)))
        self.assertFalse(solver.long_segment_avoids("10", 3, (10**30,)))
        for length in range(1, 5):
            for symbols in itertools.product("01", repeat=length):
                word = "".join(symbols)
                for k in (2, 3, 4):
                    for d in range(1, 12):
                        self.assertEqual(solver.long_segment_avoids(word, k, (d,)),
                                         solver.word_avoids(word, k, (d,)))


if __name__ == "__main__":
    unittest.main()
