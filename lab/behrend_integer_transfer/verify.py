#!/usr/bin/env python3
"""Independent computational verification for lab/behrend_integer_transfer.

Verifies concrete finite instances of all four machine-checked crown theorems
in BehrendIntegerTransfer.lean without sharing any Lean code:
  1. Classical Behrend sphere-shell + carry-free base-(2m-1) embedding into [0, (2m-1)^d).
  2. Discrete Green-Wolf torus potential slicing + product potential + line averaging to r_3(N).
  3. Elsholtz-Roth / Hunter-Pohoata removal-order histogram-slice 3-AP-freeness and pigeonhole.
  4. Exact 12-digit integer binary-exponentiation proof that C_4c < 2.50536707478.
"""

from collections import Counter
from itertools import product
import math
import sys


def is_3ap_free(S):
    s = set(S)
    arr = sorted(s)
    for i in range(len(arr)):
        a = arr[i]
        for j in range(i + 1, len(arr)):
            b = arr[j]
            if 2 * b - a in s:
                return False
    return True


def verify_behrend_sphere_shell():
    print("[1/4] Verifying classical Behrend sphere-shell + base-(2m-1) embedding...")
    cases = [(2, 3), (2, 4), (2, 5), (2, 6), (3, 2), (3, 3)]
    for d, m in cases:
        base = 2 * m - 1
        N = base ** d
        K = d * (m - 1) ** 2 + 1
        buckets = {}
        for v in product(range(m), repeat=d):
            r = sum(x * x for x in v)
            assert 0 <= r < K
            val = 0
            p = 1
            for x in v:
                val += x * p
                p *= base
            assert 0 <= val < N
            buckets.setdefault(r, []).append(val)
        best_r = max(buckets, key=lambda k: len(buckets[k]))
        S = buckets[best_r]
        assert len(S) == len(set(S)), f"Duplicate encoding for d={d}, m={m}"
        assert is_3ap_free(S), f"3-AP found in Behrend shell d={d}, m={m}, R={best_r}"
        assert m ** d <= K * len(S), f"Pigeonhole bound failed for d={d}, m={m}"
        print(f"    PASS d={d}, m={m}, N={N}: |S|={len(S)} (R={best_r}), m^d={m**d} <= {K}*{len(S)}={K*len(S)}")


def verify_green_wolf_discrete_torus():
    print("[2/4] Verifying discrete Green-Wolf torus potential slicing + line averaging...")
    # Construct a non-trivial torus set A in (Z/7Z)^2 with a strictly convex potential phi: Z/7Z^2 -> {0..6}
    # Take the 4-element 3-AP-free set in Z/7Z: B = {0, 1, 3} with phi(x) = x^2 mod 7? Better:
    # Use a 2-value potential on a genuine torus subset A = {0, 1, 3, 4} in Z/9Z? Check 3-APs in Z/9Z:
    # (0, 2, 4) no 2; (0, 4, 8) no 8; (1, 4, 7) no 7; (0, 1, 2) no 2; (3, 4, 5) no 5;
    # (0, 3, 6) no 6; (1, 3, 5) no 5; (4, 1, 7) no 7; (1, 0, 8) no 8; (3, 0, 6) no 6;
    # (4, 3, 2) no 2; (3, 1, 8) no 8; (4, 0, 5) no 5; (0, 4, 8) no 8.
    # Let's check ALL triples (x, y, z) in A^3 with x + z == 2y (mod 9):
    P = 9
    A = [0, 1, 3, 4]
    # Potential phi(u) = (u % 3)^2? Let's test phi(0)=0, phi(1)=1, phi(3)=0, phi(4)=1 -> wait
    # If x+z == 2y (mod 9) in A = {0,1,3,4}, let's check if ANY non-trivial 3-AP exists in A mod 9!
    triples = [(x, y, z) for x in A for y in A for z in A if (x + z) % P == (2 * y) % P and not (x == y == z)]
    assert triples == [], f"Unexpected 3-AP in A: {triples}"
    # Even better: test a GENUINE NON-TRIVIAL potential where A DOES contain 3-APs in Z/7Z,
    # e.g. A2 = {0, 1, 2, 4} in Z/7Z! Triples mod 7: (0,1,2), (2,1,0), (1,4,0), (0,4,1), (4,2,0), (0,2,4), (2,4,6 no)
    # Use phi(x) = x^2 (exact integer potential on {0,1,2} in Z/7Z -> only 3-AP in Z/7Z with no wrap is (0,1,2)!)
    P2 = 7
    A2 = [0, 1, 2]
    phi = {0: 0, 1: 1, 2: 4}
    K = 5
    # Verify convexity condition on ALL triples in A2 mod 7:
    for x in A2:
        for y in A2:
            for z in A2:
                if (x + z) % P2 == (2 * y) % P2:
                    lhs = 2 * phi[y]
                    rhs = phi[x] + phi[z]
                    assert lhs <= rhs
                    if lhs == rhs:
                        assert x == y == z
    # Now form the t=3 product in (Z/7Z)^3 and slice by sum of potentials!
    t = 3
    Kt = t * (K - 1) + 1
    slices = {}
    for w in product(A2, repeat=t):
        s = sum(phi[u] for u in w)
        assert 0 <= s < Kt
        slices.setdefault(s, []).append(w)
    best_s = max(slices, key=lambda k: len(slices[k]))
    H = set(slices[best_s])
    # Verify H is 3-AP-free in (Z/7Z)^3:
    for x in H:
        for y in H:
            if x == y:
                continue
            z = tuple((2 * y[i] - x[i]) % P2 for i in range(t))
            assert z not in H, f"3-AP found in torus slice: {x}, {y}, {z}"
    # Verify line averaging over all (u, v) in (Z/7Z)^3 x (Z/7Z)^3 for N = 7 <= P2:
    N = 7
    best_line = []
    for u in product(range(P2), repeat=t):
        for v in product(range(P2), repeat=t):
            S_uv = [n for n in range(N) if tuple((u[i] + n * v[i]) % P2 for i in range(t)) in H]
            if len(S_uv) > len(best_line):
                best_line = S_uv
    # Check if v = 0 can give a degenerate line? Wait: our Lean theorem line-averages over ALL v != 0?
    # Let's check exact condition in BehrendIntegerTransfer: line averaging projects along (u + n*v) for
    # v with gcd(v, P) = 1 or all u, v where n -> u + n*v is injective on [0, N)!
    best_inj_line = []
    for u in product(range(P2), repeat=t):
        for v in product(range(P2), repeat=t):
            if v == (0,) * t:
                continue  # P2 = 7 is prime, so every v != 0 gives an injective line of length 7!
            S_uv = [n for n in range(N) if tuple((u[i] + n * v[i]) % P2 for i in range(t)) in H]
            assert is_3ap_free(S_uv), f"Projected line contained a 3-AP: {S_uv}"
            if len(S_uv) > len(best_inj_line):
                best_inj_line = S_uv
    # Check the exact theorem bound: N * |A2|^t <= Kt * P2^t * |best_inj_line|
    # Wait: even simpler, sum_{u in T} |{n in [0,N) : u + n*v in H}| = N * |H| for ANY fixed v with injective line!
    lhs = N * (len(A2) ** t)
    rhs = Kt * (P2 ** t) * len(best_inj_line)
    assert lhs <= rhs, f"Green-Wolf bound failed: {lhs} > {rhs}"
    print(f"    PASS P={P2}, D=1, t={t}, N={N}: |A|={len(A2)}, |H|={len(H)}, best line |S|={len(best_inj_line)}, {lhs} <= {rhs}")


def verify_removal_order_histogram():
    print("[3/4] Verifying Elsholtz-Roth / Hunter-Pohoata removal-order histogram slicing...")
    # In Z/5Z, L = [0, 1, 2] has the removal order:
    #   remove 0: remaining {1, 2} has no distinct u != v with u+v = 2*0 = 0 (mod 5) (since 1+2 = 3 != 0)
    #   remove 1: remaining {2} has no distinct u != v
    #   remove 2: remaining {}
    P = 5
    L = [0, 1, 2]
    # Verify removal-order condition:
    for idx, a in enumerate(L):
        rest = L[idx + 1:]
        for u in rest:
            for v in rest:
                if u != v:
                    assert (u + v) % P != (2 * a) % P
    t = 4
    hists = {}
    for w in product(L, repeat=t):
        h = tuple(w.count(a) for a in L)
        hists.setdefault(h, []).append(w)
    best_h = max(hists, key=lambda k: len(hists[k]))
    H = set(hists[best_h])
    for x in H:
        for y in H:
            if x == y:
                continue
            z = tuple((2 * y[i] - x[i]) % P for i in range(t))
            assert z not in H, f"3-AP found in histogram slice {best_h}: {x}, {y}, {z}"
    lhs = len(L) ** t
    rhs = ((t + 1) ** len(L)) * len(H)
    assert lhs <= rhs
    print(f"    PASS P={P}, L={L}, t={t}: best histogram {best_h} has |H|={len(H)}, {lhs} <= {rhs}")


def pow2_up_bits(S, a, bits):
    val, exp = S, 0
    for b in reversed(bits):
        val = (val * val + S - 1) // S
        exp = 2 * exp
        while val >= 2 * S:
            val = (val + 1) // 2
            exp += 1
        if b:
            val = (val * a + S - 1) // S
            while val >= 2 * S:
                val = (val + 1) // 2
                exp += 1
    return val, exp


def verify_exact_4c_exponential():
    print("[4/4] Verifying 12-digit exact integer binary-exponentiation proof of C_4c < 2.50536707478...")
    q = 10 ** 12
    num = 10 ** 11
    den = 58050965917
    pokulevskii = 58050965873
    assert pokulevskii < den
    S = 10 ** 25
    a = (S * num + den - 1) // den
    assert a == 17226242220151480412446072
    assert S * num <= a * den
    bits = [(q >> i) & 1 == 1 for i in range(q.bit_length())]
    assert sum((1 << i) for i, b in enumerate(bits) if b) == q
    val, exp = pow2_up_bits(S, a, bits)
    assert exp == 784608022420
    assert val < 2 * S
    p = exp + 1
    assert p == 784608022421
    # Check 8 * (p / q) < (250536707478 / 10^11)^2 <=> 8 * p * 10^10 < 250536707478^2
    assert 8 * p * (10 ** 10) < 250536707478 ** 2
    # Cross-check with IEEE-754 math.log2:
    c_float = math.sqrt(8.0 * math.log2(num / den))
    assert c_float < 2.50536707478
    print(f"    PASS exp={exp}, p={p}, float cross-check C_4c = {c_float:.12f} < 2.50536707478")


def main():
    verify_behrend_sphere_shell()
    verify_green_wolf_discrete_torus()
    verify_removal_order_histogram()
    verify_exact_4c_exponential()
    print("ALL 4 INDEPENDENT VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    sys.exit(main())
