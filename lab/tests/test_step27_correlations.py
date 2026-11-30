"""Check boundary conventions in the all-step correlation estimate."""

import unittest


def starts(mask, step):
    """Bits of occupied sites with an empty step-predecessor, padded by zeros."""
    return bin(mask & ~(mask << step)).count("1")


def triples(mask, step):
    """Number of in-interval triples, including a singleton at step zero."""
    return bin(mask & (mask << step) & (mask << (2 * step))).count("1")


class StepCorrelationTests(unittest.TestCase):
    def test_compare_lags_with_one_translation(self):
        # The translation inequality applies to every finite set and base
        # period. Small periods exercise multiple shifts inside each mask.
        for mask in range(1 << 9):
            for period in (3, 5, 7):
                breaks = starts(mask, period)
                for d in range(2 * period + 1):
                    q, offset = divmod(d + period // 2, period)
                    r = offset - period // 2
                    difference = abs(triples(mask, d) - triples(mask, abs(r)))
                    self.assertLessEqual(difference, 2 * q * breaks, (mask, period, d))

    def test_run_count_with_zero_padding(self):
        for mask in range(1 << 10):
            for step in (1, 2, 4):
                run_starts = mask & ~(mask << step)
                singletons = bin(run_starts & ~(mask >> step)).count("1")
                self.assertEqual(triples(mask, step),
                                 bin(mask).count("1") - 2 * starts(mask, step) + singletons)


if __name__ == "__main__":
    unittest.main()
