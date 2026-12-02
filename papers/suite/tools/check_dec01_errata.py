#!/usr/bin/env python3
"""Replay the finite counterexamples and the two saturation incidence counts."""

import re
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path


def progressions(n, k):
    """List positive-step k-APs in [0,n), with their ordered sites and bitmasks."""
    return [
        (sites, sum(1 << site for site in sites))
        for step in range(1, (n - 1) // (k - 1) + 1)
        for start in range(n - (k - 1) * step)
        for sites in [tuple(range(start, start + k * step, step))]
    ]


def check_charges(n, k, word, witnesses):
    size = word.bit_count()
    pair_budget = comb(size, 2)
    if (k - 2) * (n - size) > k * pair_budget:
        raise ValueError(f"first saturation inequality failed: {n=}, {k=}, {word=}")
    positions_used = set()
    pair_charges = Counter()
    endpoint_charges = Counter()
    q = (k - 2) // 2
    for missing, sites in witnesses.items():
        if not all(word & (1 << site) for site in sites if site != missing):
            raise ValueError("chosen witness has an extra missing site")
        i = sites.index(missing)
        occupied_positions = [j for j in range(k) if i != j]
        for left, right in combinations(occupied_positions, 2):
            pair = (sites[left], sites[right])
            key = (pair, left, right)
            if key in positions_used:
                raise ValueError("two missing sites charged the same pair and positions")
            positions_used.add(key)
            pair_charges[pair] += 1
        if k < 4:
            continue
        selected = set()
        for direction, length in [(-1, i), (1, k - 1 - i)]:
            for t in range(1, length // 2 + 1):
                u, v = sorted((sites[i + direction * t], sites[i + direction * 2 * t]))
                if missing not in (2 * u - v, 2 * v - u):
                    raise ValueError("pair did not extrapolate to the missing site")
                selected.add((u, v))
        if len(selected) != i // 2 + (k - 1 - i) // 2 or len(selected) < q:
            raise ValueError("endpoint pair count failed")
        endpoint_charges.update(selected)
    if sum(pair_charges.values()) != (n - size) * comb(k - 1, 2):
        raise ValueError("incorrect total number of occupied-pair incidences")
    if max(pair_charges.values(), default=0) > comb(k, 2):
        raise ValueError("occupied pair exceeded its position budget")
    if k >= 4 and (q * (n - size) > 2 * pair_budget or
                   max(endpoint_charges.values(), default=0) > 2):
        raise ValueError("endpoint extrapolation bound failed")
    if k == 4 and n > size * size:
        raise ValueError("four-term consequence failed")


def saturation_regression():
    total = saturated = 0
    for n in range(1, 13):
        for k in range(3, 8):
            aps = progressions(n, k)
            for word in range(1 << n):
                total += 1
                if any(mask & word == mask for _, mask in aps):
                    continue
                witnesses = {}
                for sites, mask in aps:
                    missing = mask & ~word
                    if missing.bit_count() == 1:
                        witnesses.setdefault(missing.bit_length() - 1, sites)
                if len(witnesses) != n - word.bit_count():
                    continue
                saturated += 1
                check_charges(n, k, word, witnesses)
    return total, saturated


def check_short_controls():
    completions = {
        next(iter(set(sites) - {3, 5}))
        for sites, _ in progressions(8, 3) if min(sites) >= 1 and {3, 5} <= set(sites)
    }
    if completions != {1, 4, 7}:
        raise ValueError(f"three-term completion counterexample failed: {completions}")

    aps = progressions(7, 4)
    consecutive = [set(sites) for sites, _ in aps if sites[1] - sites[0] == 1]
    if len(consecutive) != 4 or set.intersection(*consecutive) != {3}:
        raise ValueError("the four length-four windows do not meet at site 4 (one-based)")
    if {sites for sites, _ in aps if sites[1] - sites[0] == 2} != {(0, 2, 4, 6)}:
        raise ValueError("wrong step-two boundary progression")
    optimum = max(word.bit_count() for word in range(128)
                  if all(word & mask != mask for _, mask in aps))
    if optimum != 5:
        raise ValueError("the exact short-interval optimum changed")

    support = sum(1 << i for i in (0, 1, 3, 4))
    if any(support & mask == mask for _, mask in progressions(5, 3)):
        raise ValueError("the five-site remainder witness contains a progression")
    excess = support.bit_count() - Fraction(5, 2)
    triple_slack = 3 * (Fraction(19, 2) - Fraction(22_829_073, 2_500_000))
    if not triple_slack == Fraction(2_762_781, 2_500_000) < excess == Fraction(3, 2):
        raise ValueError("three-block remainder counterexample failed")


def check_ratio_thresholds():
    """Check the printed m cutoffs against the strict exponent inequality."""
    source = Path(__file__).resolve().parents[1] / "p1/src/05_thm.md"
    start = source.read_text(encoding="utf-8").split("**Proposition 5.8.**", 1)[1]
    statement = start.split("\n\n", 1)[0]
    if r"\theta>0" not in statement or r"1/n<\theta" not in statement:
        raise ValueError("Proposition 5.8 lost its positive exponent or strict comparison")
    applications = re.findall(r"\\theta=1/(\d+).*?m\\ge(\d+)", statement)
    if len(applications) != 3:
        raise ValueError("expected three named applications of Proposition 5.8")
    for denominator, threshold in applications:
        exponent = Fraction(1, int(denominator))
        m = int(threshold)
        # For x >= 2 the bit length of x-1 equals ceil(log2 x), exactly.
        below = Fraction(1, (m - 2).bit_length())
        above = Fraction(1, (m - 1).bit_length())
        if not above < exponent <= below:
            raise ValueError(f"incorrect first admissible progression length {m}")


def main():
    check_ratio_thresholds()
    check_short_controls()
    total, saturated = saturation_regression()
    if (total, saturated) != (40_950, 726):
        raise ValueError(f"unexpected coverage: {total=}, {saturated=}")
    print("PASS: ratio thresholds, three completions, four-window parity boundary, five-site remainder")
    print(f"PASS: incidence bounds on {saturated} saturated sets in {total} cases")


if __name__ == "__main__":
    main()
