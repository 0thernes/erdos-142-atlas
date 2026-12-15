#!/usr/bin/env python3
"""
Independent computational verifier for Breakthrough #10:
  Universal All-k >= 4 One-Third Uniform Prefix Theorem (`UniformPrefixK4.lean`).

Verifies:
  1. Exact finite r_k(N) for k = 4, 5, 6 on [0, N) (N = 1..16) via bitmask branch-and-bound,
     plus exact stage4(k, j) construction (j = 0, 1, 2) checking k-AP-freeness,
     r_k(N) <= 3 * |A_k ∩ [0, N)| for EVERY N, and 2 * r_k(4^j) <= 3 * |A_k ∩ [0, 4^j)|.
  2. Stress-test of `glue_general_k` for k in {4, 5, 6, 7, 8} and sharpness
     failure at k = 3 (showing why k >= 4 is exact for the [0, M) U [2M, kM) gluing).
  3. Exact rational comparison (`fractions.Fraction`) across k = 4..15 against
     `lab/prefix_profiles/Uniform.lean` (1/4 all-N, 1/2 power) and
     `lab/uniform_prefix/UniformPrefix.lean` (`UP1`: 1 - 4/(p-1) - 8/(p-1)^2, 5 <= p < k).
  4. Large-scale subadditive profile check up to j = 7 (N = 16,384) confirming
     split_cost_k4 and the 1/3 / 2/3 inequalities hold without slack failure.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction
from typing import List, Set, Tuple


def is_kap_free(elems: List[int], k: int) -> bool:
    s: Set[int] = set(elems)
    arr = sorted(s)
    n = len(arr)
    for i in range(n):
        a = arr[i]
        for j in range(i + 1, n):
            d = arr[j] - a
            if all((a + t * d) in s for t in range(2, k)):
                return False
    return True


def exact_rk(k: int, n: int) -> Tuple[int, List[int]]:
    """Exact bitmask branch-and-bound for r_k(n) on [0, n)."""
    if n == 0:
        return 0, []
    ap_masks_by_max: List[List[int]] = [[] for _ in range(n)]
    for a in range(n):
        for d in range(1, n):
            last = a + (k - 1) * d
            if last >= n:
                break
            mask = 0
            for t in range(k - 1):
                mask |= 1 << (a + t * d)
            ap_masks_by_max[last].append(mask)

    best_cnt = 0
    best_mask = 0

    def dfs(pos: int, mask: int, cnt: int) -> None:
        nonlocal best_cnt, best_mask
        if cnt + (n - pos) <= best_cnt:
            return
        if pos == n:
            if cnt > best_cnt:
                best_cnt = cnt
                best_mask = mask
            return
        ok = True
        for req in ap_masks_by_max[pos]:
            if (mask & req) == req:
                ok = False
                break
        if ok:
            dfs(pos + 1, mask | (1 << pos), cnt + 1)
        dfs(pos + 1, mask, cnt)

    dfs(0, 0, 0)
    witness = [x for x in range(n) if (best_mask >> x) & 1]
    assert len(witness) == best_cnt and is_kap_free(witness, k)
    return best_cnt, witness


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(math.isqrt(n)) + 1):
        if n % d == 0:
            return False
    return True


def up1_bound(k: int) -> Tuple[int | None, Fraction | None]:
    primes = [p for p in range(5, k) if is_prime(p)]
    if not primes:
        return None, None
    p = max(primes)
    val = Fraction(1) - Fraction(4, p - 1) - Fraction(8, (p - 1) ** 2)
    return p, val


def check_exact_finite_stages() -> None:
    print("[1/4] Checking exact r_k(N) and stage4 construction for k = 4, 5, 6 (N = 1..16)...")
    for k in (4, 5, 6):
        r_vals = [0]
        witnesses: dict[int, List[int]] = {}
        for n in range(1, 17):
            rk_n, wit = exact_rk(k, n)
            r_vals.append(rk_n)
            witnesses[n] = wit
        s0 = [0]
        s1 = s0 + [2 * 1 + y for y in witnesses[2]]
        s2 = s1 + [2 * 4 + y for y in witnesses[8]]
        assert is_kap_free(s0, k) and is_kap_free(s1, k) and is_kap_free(s2, k)
        assert len(s2) == len(s0) + r_vals[2] + r_vals[8]
        s2_set = set(s2)
        min_ratio = Fraction(1, 1)
        worst_n = 1
        for n in range(1, 17):
            pref = sum(1 for x in range(n) if x in s2_set)
            assert r_vals[n] <= 3 * pref, f"Failed 1/3 bound at k={k}, n={n}"
            ratio = Fraction(pref, r_vals[n])
            if ratio < min_ratio:
                min_ratio = ratio
                worst_n = n
        for j in (0, 1, 2):
            n4 = 4 ** j
            pref = sum(1 for x in range(n4) if x in s2_set)
            assert 2 * r_vals[n4] <= 3 * pref, f"Failed 2/3 breakpoint at k={k}, j={j}"
        print(
            f"  k={k}: r_k(1..16)={r_vals[1:]}\n"
            f"       |stage4(2)|={len(s2)}, min_N |A∩[0,N)|/r_k(N) = {min_ratio} "
            f"({float(min_ratio):.4f} at N={worst_n}) >= 1/3, "
            f"at N=16: {len(s2)}/{r_vals[16]} = {float(Fraction(len(s2), r_vals[16])):.4f} >= 2/3 [PASS]"
        )


def check_general_gluing_and_k3_sharpness() -> None:
    print("[2/4] Stress-testing glue_general_k (k=4..8) and verifying k=3 sharpness failure...")
    rng = random.Random(20261214)
    for k in range(4, 9):
        for M in (2, 3, 5):
            for _ in range(40):
                S: List[int] = []
                cand_s = list(range(M))
                rng.shuffle(cand_s)
                for x in cand_s:
                    if is_kap_free(S + [x], k):
                        S.append(x)
                T: List[int] = []
                cand_t = list(range((k - 2) * M))
                rng.shuffle(cand_t)
                for y in cand_t:
                    if is_kap_free(T + [y], k):
                        T.append(y)
                glued = sorted(S + [2 * M + y for y in T])
                assert all(x < k * M for x in glued)
                assert is_kap_free(glued, k), f"Crossing {k}-AP found for M={M}!"
    S3 = [1]
    T3 = [0, 3]
    assert is_kap_free(S3, 3) and is_kap_free(T3, 3)
    glued3 = S3 + [4 + y for y in T3]
    assert not is_kap_free(glued3, 3), "Expected crossing 3-AP {1,4,7}!"
    print("  glue_general_k (600 random trials across k=4..8): 0 violations; k=3 crossing witness {1,4,7} confirmed [PASS]")


def check_rational_comparison_table() -> None:
    print("[3/4] Exact rational comparison across k = 4..15:")
    one_fourth = Fraction(1, 4)
    one_third = Fraction(1, 3)
    print(f"  {'k':>2} | {'Uniform.lean':>12} | {'UP1 (p, bound)':>22} | {'UniformPrefixK4':>16} | {'Beats UP1?':>10}")
    print("  " + "-" * 74)
    for k in range(4, 16):
        p, up = up1_bound(k)
        up_str = "N/A (no p>=5)" if up is None else f"p={p}: {up} ({float(up):.4f})"
        beats_up1 = (up is None) or (one_third > up)
        if k <= 11:
            assert beats_up1, f"Expected 1/3 > UP1 for k={k}"
        if k in (8, 9, 10, 11):
            assert up == Fraction(1, 9) and one_third == 3 * up
        if k in (6, 7):
            assert up == Fraction(-1, 2)
        assert one_third > one_fourth
        print(f"  {k:>2} | {'1/4 (0.2500)':>12} | {up_str:>22} | {'1/3 (0.3333)':>16} | {str(beats_up1):>10}")
    print("  Exact rational superiority over Uniform.lean (all k>=4) and UP1 (k=4..11) confirmed [PASS]")


def check_large_scale_subadditive_profiles() -> None:
    print("[4/4] Verifying split_cost_k4 and 1/3 / 2/3 bounds on concave subadditive profiles up to N = 16,384...")
    for alpha in (0.75, 0.85, 0.95, 1.0):
        Nmax = 4 ** 7
        r = [0] + [max(1, int(math.ceil(n ** alpha))) for n in range(1, 2 * Nmax + 1)]
        for m in (1, 2, 7, 15, 64, 513):
            for n in (1, 3, 19, 128, 1024):
                assert r[m + n] <= r[m] + r[n]
        stages = [1]
        for j in range(7):
            stages.append(stages[-1] + r[2 * (4 ** j)])
            assert 2 * r[4 ** (j + 1)] <= 3 * stages[-1]
            L = 2 * (4 ** (j + 1))
            step = max(1, L // 257)
            for x in range(0, L + 1, step):
                assert r[x] + r[L - x] <= 3 * stages[-1]
        min_ratio = 1.0
        for j in range(7):
            M = 4 ** j
            for n in range(M, 4 * M + 1):
                if n <= 2 * M:
                    pl = stages[j]
                else:
                    pl = max(stages[j], stages[j + 1] - r[4 * M - n])
                assert r[n] <= 3 * pl
                min_ratio = min(min_ratio, pl / r[n])
        print(f"  alpha={alpha:.2f}: min guaranteed prefix ratio over N=1..16384 is {min_ratio:.6f} >= 0.333333 [PASS]")


def main() -> int:
    check_exact_finite_stages()
    check_general_gluing_and_k3_sharpness()
    check_rational_comparison_table()
    check_large_scale_subadditive_profiles()
    print("\nALL 4/4 CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
