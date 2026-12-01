"""Compare the all-length Lean formula with an independent finite recurrence."""
import unittest


class PrescribedStepTests(unittest.TestCase):
    def test_exact_maximum_through_700(self):
        # Earlier sites than the last six cannot complete a step-1 or step-3
        # triple at the next site. Zero padding represents the empty interval.
        scores = {(False,) * 6: 0}
        for n in range(701):
            expected = 4 if n == 5 else (4 * n + 6) // 7
            self.assertEqual(max(scores.values()), expected, f"interval length {n}")
            following = {}
            for suffix, score in scores.items():
                for occupied in (False, True):
                    if occupied and any(suffix[-d] and suffix[-2*d] for d in (1, 3)):
                        continue
                    state = suffix[1:] + (occupied,)
                    following[state] = max(following.get(state, 0), score + occupied)
            scores = following


if __name__ == "__main__":
    unittest.main()
