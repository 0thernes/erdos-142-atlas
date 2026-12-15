#!/usr/bin/env python3
"""
Independent exact zero-float verification & negative-control harness for
SliceRankTorusDecay.lean (Ellenberg-Gijswijt Cap-Set Theorem & All-d, All-m
Discrete d-Torus Midpoint-Reducible Exponential Volume Decay).

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID:  0009-0006-8168-9648
"""

import argparse
from fractions import Fraction
from itertools import product
import math
import sys


def exact_cap_bound_M(d: int) -> int:
    """Exact polynomial-coefficient count M(d) = |{e in {0,1,2}^d : sum(e) <= floor(2d/3)}|."""
    # Dynamic programming over coefficients of (1 + x + x^2)^d
    coeffs = [1]
    for _ in range(d):
        nxt = [0] * (len(coeffs) + 2)
        for i, c in enumerate(coeffs):
            nxt[i] += c
            nxt[i + 1] += c
            nxt[i + 2] += c
        coeffs = nxt
    limit = (2 * d) // 3
    return sum(coeffs[: limit + 1])


def is_cap_set_f3(pts: list[tuple[int, ...]]) -> bool:
    """Exact check: no three distinct points satisfy x + y + z = 0 (mod 3)."""
    s = set(pts)
    if len(s) != len(pts):
        return False
    d = len(pts[0]) if pts else 0
    for i in range(len(pts)):
        x = pts[i]
        for j in range(i + 1, len(pts)):
            y = pts[j]
            z = tuple((-(x[k] + y[k])) % 3 for k in range(d))
            if z in s:
                return False
    return True


def is_midpoint_reducible_torus(pts: set[tuple[int, ...]], mod: int) -> bool:
    """Exact check on (Z/mod Z)^d: iteratively peel midpoint-free elements until empty."""
    rem = set(pts)
    while rem:
        free = []
        for p in rem:
            two_p = tuple((2 * c) % mod for c in p)
            bad = False
            for x in rem:
                if x == p:
                    continue
                y = tuple((two_p[k] - x[k]) % mod for k in range(len(p)))
                if y in rem and y != x:
                    bad = True
                    break
            if not bad:
                free.append(p)
        if not free:
            return False
        rem -= set(free)
    return True


def verify_all(run_controls: bool) -> None:
    # 1. Exact trinomial M(d) table for d = 0..20 and Chernoff inequality check
    p, q = 593, 1000
    S = q * q + p * q + p * p
    W = (p ** 2) * (q ** 4)
    assert S == 1944649
    assert (1000000 ** 3) * (S ** 3) <= (2755105 ** 3) * W
    assert (1000000 ** 3) * (S ** 3) <= (918369 ** 3) * 27 * W

    expected_small = {0: 1, 1: 1, 2: 3, 3: 10, 4: 15, 5: 51, 6: 168, 12: 57720, 20: 128979945}
    for d in range(21):
        md = exact_cap_bound_M(d)
        if d in expected_small:
            assert md == expected_small[d], f"M({d}) mismatch: {md} vs {expected_small[d]}"
        # Check exact integer weighted inequality M(d)^3 * W^d <= S^(3d)
        assert (md ** 3) * (W ** d) <= S ** (3 * d), f"Chernoff failed at d={d}"
        # Check Ellenberg-Gijswijt cap-set exponential ceiling 3*M(d) <= 3*(2.755105)^d
        assert (1000000 ** (3 * d)) * ((3 * md) ** 3) <= 27 * (2755105 ** (3 * d))
        # Check exact torus exponential ceiling (3*M(d) / 3^d) <= 3*(0.918369)^d
        assert (1000000 ** (3 * d)) * ((3 * md) ** 3) <= 27 * (918369 ** (3 * d)) * (3 ** (3 * d))

    # 2. Verify exact known maximal cap sets satisfy 3*M(d) and exponential bound
    known_r3 = {1: 2, 2: 4, 3: 9, 4: 20, 5: 45, 6: 112}
    for d, r3d in known_r3.items():
        assert r3d <= 3 * exact_cap_bound_M(d)
        assert (1000000 ** (3 * d)) * (r3d ** 3) <= 27 * (2755105 ** (3 * d))

    # 3. Concrete d=2, m=2 (Z/6)^2 coset decomposition and reducibility test
    # Lift the 4-cap {(0,0),(0,1),(1,0),(1,1)} into every coset of (Z/6)^2 -> size 16 <= 16 (and <= 3*M(2)*4 = 36)
    base_cap2 = [(0, 0), (0, 1), (1, 0), (1, 1)]
    assert is_cap_set_f3(base_cap2)
    assert is_midpoint_reducible_torus(set(base_cap2), 3)
    torus_lift = set()
    for r0, r1 in product(range(2), repeat=2):
        for v0, v1 in base_cap2:
            torus_lift.add((r0 + 2 * v0, r1 + 2 * v1))
    assert len(torus_lift) == 16
    assert is_midpoint_reducible_torus(torus_lift, 6)
    assert (1000000 ** 6) * (len(torus_lift) ** 3) <= 27 * (918369 ** 6) * (6 ** 6)

    # 4. Exact F_3 indicator expansion verification over all 27 triples
    ind_coeff = {
        (0, 0, 0): 1, (2, 0, 0): 2, (0, 2, 0): 2, (0, 0, 2): 2,
        (1, 1, 0): 1, (1, 0, 1): 1, (0, 1, 1): 1,
    }
    for x, y, z in product(range(3), repeat=3):
        lhs = (1 - (x + y + z) ** 2) % 3
        rhs = sum(c * pow(x, a) * pow(y, b) * pow(z, g) for (a, b, g), c in ind_coeff.items()) % 3
        assert lhs == rhs == (1 if (x + y + z) % 3 == 0 else 0)

    print("PASS: exact M(0..20), Chernoff certificate (p=593,q=1000), F_3 indicator, and (Z/6)^2 coset lift")

    if run_controls:
        # Control 1: Over-tight base 2.755104 must FAIL the exact integer certificate
        assert not ((1000000 ** 3) * (S ** 3) <= (2755104 ** 3) * W), "Control 1 failed!"
        # Control 2: Over-tight torus base 0.918368 must FAIL the exact integer certificate
        assert not ((1000000 ** 3) * (S ** 3) <= (918368 ** 3) * 27 * W), "Control 2 failed!"
        # Control 3: Adding a 3-AP line point (0,2) to base_cap2 breaks BOTH cap-set and reducibility!
        bad_set = base_cap2 + [(0, 2)]
        assert not is_cap_set_f3(bad_set), "Control 3a failed!"
        assert not is_midpoint_reducible_torus(set(bad_set), 3), "Control 3b failed!"
        print("PASS: 3/3 negative controls cleanly rejected")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--controls", action="store_true", help="Run negative controls")
    args = ap.parse_args()
    verify_all(args.controls)


if __name__ == "__main__":
    main()
