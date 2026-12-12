# SPDX-License-Identifier: Apache-2.0
"""Exact, independent SA2 replay on fixed intervals. Run with python -B check.py.

The linear functional is stored on square-free occupancy monomials, keyed
by sets of sites represented as bit masks. Expand negative literals by
inclusion-exclusion. No classification into sufficient row types is used.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
import sys


class Violation(ValueError):
    """A failed check paired with a concrete witness."""


def require(test, kind, **witness):
    if not test:
        raise Violation(kind, witness)


def pins(sites, degree):
    """Ordered literal words, including repeated and contradictory factors."""
    for length in range(degree + 1):
        for word in product((*sites, *(-x for x in sites)), repeat=length):
            ones = zeros = 0
            for x in word:
                if x > 0:
                    ones |= x
                else:
                    zeros |= -x
            yield ones, zeros


def indices(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def replay(N, steps, M, a, fault=None):
    sites = tuple(1 << i for i in range(N + 1))
    C = (4 * len(steps) + 4) * 100 ** len(steps)
    R = C ** 2
    unit = 100000 * R * M ** 2
    mass = 13 * unit
    coords = {x: (i * a) % M for i, x in enumerate(sites)}
    require(M >= 50 and M > N and M % 2 and 0 < a < M, "circle", M=M, a=a)
    require(len(set(coords.values())) == len(sites), "injectivity", M=M, a=a)
    stride = [(a * d + M // 2) % M - M // 2 for d in steps]
    for d, z in zip(steps, stride):
        require(0 < d <= N and 50 * abs(z) <= M <= C * abs(z),
                "step", d=d, z=z)
    edges = [(sites[i], sites[i + d], sites[i + 2 * d])
             for d in sorted(set(steps)) for i in range(N + 1 - 2 * d)]
    moments = {0: mass, **{x: 6 * unit + M ** 2 for x in sites}}
    lengths = {}
    for x, y in combinations(sites, 2):
        gap = abs(coords[x] - coords[y])
        lengths[x | y] = length = min(gap, M - gap)
        moments[x | y] = 2 * unit + 336 * R * length ** 2
    # Reconstruct the local triple by the sorted three *unsigned* distances.
    # This differs from the oriented coordinate case split in the Lean files.
    shapes = Counter()
    for x, y, z in combinations(sites, 3):
        i, j, k = sorted((lengths[x | y], lengths[x | z], lengths[y | z]))
        value = 256 * (i ** 2 + j ** 2 + k ** 2)
        if k <= 10 * (M // 50):
            require(i + j == k, "local geometry", sides=[i, j, k])
            if i == j:
                shapes["midpoint"] += 1
                value = 0
            elif 3 * i == j:
                shapes["quarter"] += 1
                if fault != "omit quarter correction":
                    value = 441 * k ** 2
            else:
                shapes["regular"] += 1
        else:
            shapes["far"] += 1
        moments[x | y | z] = R * value

    if fault == "positive edge triple":
        moments[sum(edges[0])] += 1
    if fault == "negative atom":
        moments[sum(edges[0])] = -1
    if fault == "singleton error":
        moments[sites[0]] += 1

    for x in sites:
        require(1300000 * R * (13 * moments[x] - 6 * mass) == 13 * mass,
                "density", site=indices(x))

    @lru_cache(None)
    def atom(ones, zeros):
        if not zeros:
            return moments[ones]
        x = zeros & -zeros
        return atom(ones, zeros ^ x) - atom(ones | x, zeros ^ x)

    atom_count = 0
    for mask in moments:
        ones = mask
        total = 0
        while True:
            p = atom(ones, mask ^ ones)
            require(p >= 0, "atom", ones=indices(ones), zeros=indices(mask ^ ones),
                    numerator=p)
            atom_count += 1
            total += p
            if not ones:
                break
            ones = (ones - 1) & mask
        require(total == mass, "normalization", sites=indices(mask))

    # For each word L of up to two literals, evaluate L X and L (1-X)
    # for every site X, and L (2 - X - Y - Z) for every tested edge.
    word_count = edge_rows = bound_rows = tight_rows = 0
    for ones, zeros in pins(sites, 2):
        word_count += 1
        p = atom(ones, zeros)
        require(not (ones & zeros) or p == 0, "contradiction")
        for x in sites:
            left = atom(ones | x, zeros)
            right = atom(ones, zeros | x)
            if min(left, right) < 0 or left + right != p:
                raise Violation("bounds", dict(ones=indices(ones), zeros=indices(zeros),
                                               site=indices(x), masses=[left, right, p]))
            bound_rows += 2
        for edge in edges:
            slack = 2 * p - sum(atom(ones | x, zeros) for x in edge)
            if slack < 0:
                raise Violation("lift", dict(ones=indices(ones), zeros=indices(zeros),
                                             edge=indices(sum(edge)), numerator=slack))
            tight_rows += slack == 0
            edge_rows += 1
    words = 1 + 2 * len(sites) + (2 * len(sites)) ** 2
    require(word_count == words and edge_rows == words * len(edges)
            and bound_rows == 2 * words * len(sites), "row count")
    return dict(N=N, steps=steps, modulus=M, multiplier=a, signed_steps=stride,
                gap_denominator=1300000 * R, shapes=dict(shapes), atoms=atom_count,
                edges=len(edges), literal_words=word_count, variable_bound_rows=bound_rows,
                edge_rows=edge_rows, tight_edge_rows=tight_rows)


def main():
    cases = [
        (0, [], 51, 1),
        (1, [1], 51, 1),
        (8, [1, 2, 3, 4], 201, 1),
        (11, [1, 1, 11], 551, 550),
        (16, [2, 4], 101, 50),
        (54, [26, 27], 451, 17),
    ]
    results = [replay(*case) for case in cases]
    require({shape for row in results for shape in row["shapes"]}
            == {"midpoint", "quarter", "regular", "far"}, "shape coverage")
    require(any(min(t) < 0 < max(t) for t in (r["signed_steps"] for r in results) if t),
            "mixed signs")
    controls = {}
    for fault, expected in (("omit quarter correction", "lift"),
                            ("positive edge triple", "lift"),
                            ("negative atom", "atom"),
                            ("singleton error", "density")):
        try:
            replay(*cases[2], fault=fault)
        except Violation as error:
            kind, witness = error.args
            require(kind == expected, "wrong failure", fault=fault, kind_received=kind)
            controls[fault] = dict(rejected_by=kind, witness=witness)
        else:
            raise Violation("undetected mutation", fault)
    totals = {key: sum(row[key] for row in results)
              for key in ("atoms", "edges", "variable_bound_rows", "edge_rows")}
    output = json.dumps(dict(cases=results, negative_controls=controls, totals=totals),
                        sort_keys=True, indent=2)
    sys.stdout.buffer.write((output + "\n").encode("ascii"))


if __name__ == "__main__":
    main()
