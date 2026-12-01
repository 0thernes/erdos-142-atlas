#!/usr/bin/env python3
"""Replay the finite cyclic controls used in P1 Proposition 5.7."""

from itertools import combinations


def forbidden_masks(period):
    return {
        sum(1 << site for site in {(a + i * d) % period for i in range(3)})
        for a in range(period)
        for d in range(1, period)
    }


def admissible(support, edges):
    mask = sum(1 << site for site in support)
    return all(mask & edge != edge for edge in edges)


def verify():
    # At even periods a nonzero step can have order two; its two positions
    # still forbid the periodic lift of the corresponding integer AP.
    if admissible((0, 4), forbidden_masks(8)):
        raise ValueError("order-two step was lost")
    for period, support in ((13, (0, 1, 3, 4)), (19, (0, 2, 3, 7, 8, 10))):
        edges = forbidden_masks(period)
        if not admissible(support, edges):
            raise ValueError(f"invalid lower witness for period {period}")
        # Admissibility is hereditary, so testing the first larger weight
        # also excludes all still larger supports.
        for larger in combinations(range(period), len(support) + 1):
            if admissible(larger, edges):
                raise ValueError(f"larger cyclic support at period {period}: {larger}")
    print("PASS: cyclic capacities at 13 and 19; even-period order-two step")


if __name__ == "__main__":
    verify()
