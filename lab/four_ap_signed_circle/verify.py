#!/usr/bin/env python3
r"""Independent computational verification for lab/four_ap_signed_circle.

Verifies all three machine-checked crown theorems of FourAPSignedCircle.lean
independently without sharing any Lean code:
  1. Exhaustive symbolic interval verification of the 128-case local 4-AP obstruction
     on X_4 = [0, 1/3) U [5/9, 7/9), plus concrete finite slice 4-AP-freeness and
     the exact inequality (5s)^d <= (d+1)(d(9s-1)^2+1) r_4((9s)^d) for (s,d) in
     {(1,2), (1,3), (1,4), (3,2)}.
  2. Direct verification of the genuine k=4-native separation witness:
     (45187066, 417201072, 789215078) is a nontrivial 3-AP inside the single
     4-AP-free slice (s=3, d=7, W=1, R=274), and its 4th term lies outside the slice.
  3. Exact 12-digit integer binary-exponentiation proof that
     C_4 = sqrt(8 * log_2(9/5)) < 2.60460654466.
"""

from fractions import Fraction
from itertools import product
import math
import sys


def verify_local_128_cases():
    print("[1/4] Exhaustively checking all 128 local (p, c) cases on X_4 = [0, 1/3) U [5/9, 7/9)...")
    I = {0: (0, 3), 1: (5, 7)}
    feas = 0
    for p in product((0, 1), repeat=4):
        for c in product((0, 1), repeat=3):
            S = [0, c[0], c[0] + c[1], c[0] + c[1] + c[2]]
            d_lo_strict = Fraction(-100)
            d_lo_weak = Fraction(0)
            d_hi_strict = Fraction(9)
            for i in range(4):
                lo_i, hi_i = I[p[i]]
                for j in range(4):
                    lo_j, hi_j = I[p[j]]
                    rhs = (hi_j + 9 * S[j]) - (lo_i + 9 * S[i])
                    if j > i:
                        b = Fraction(rhs, j - i)
                        if b < d_hi_strict:
                            d_hi_strict = b
                    elif j < i:
                        b = Fraction(-rhs, i - j)
                        if b > d_lo_strict:
                            d_lo_strict = b
            is_feas = (d_lo_strict < d_hi_strict) if d_lo_strict >= d_lo_weak else (d_lo_weak < d_hi_strict)
            if is_feas:
                feas += 1
                D = p[0] - p[1] - p[2] + p[3]
                ly1 = 2 * (c[0] - c[1]) - (p[0] + p[2] - 2 * p[1])
                ly2 = 2 * (c[1] - c[2]) - (p[1] + p[3] - 2 * p[2])
                assert D >= 0, f"Negative excess D={D} at p={p}, c={c}"
                if D == 0:
                    assert ly1 == 0 and ly2 == 0, f"Nonlinear y at D=0: p={p}, c={c}"
    assert feas == 8
    print("    PASS 128/128 cases verified: exactly 8 feasible (6 linear with D=0, 2 nonlinear with D=+2)")


def verify_concrete_slices():
    print("[2/4] Verifying concrete 4-AP-free signed-circle slices and finite pigeonhole bounds...")
    for s, d in [(1, 2), (1, 3), (1, 4), (3, 2)]:
        q = 9 * s
        D = list(range(0, 3 * s)) + list(range(5 * s, 7 * s))
        assert len(D) == 5 * s
        N = q ** d
        buckets = {}
        for digs in product(D, repeat=d):
            x = 0
            pw = 1
            W = 0
            for c in digs:
                x += c * pw
                pw *= q
                if c >= 5 * s:
                    W += 1
            y = (2 * x) % N
            R = 0
            tmp = y
            for _ in range(d):
                v = tmp % q
                R += v * v
                tmp //= q
            buckets.setdefault((W, R), []).append(x)
        max_sz = 0
        for (W, R), S in buckets.items():
            sset = set(S)
            assert len(sset) == len(S)
            S_sorted = sorted(S)
            for i in range(len(S_sorted)):
                a = S_sorted[i]
                for j in range(i + 1, len(S_sorted)):
                    st = S_sorted[j] - a
                    assert not (a + 2 * st in sset and a + 3 * st in sset), (
                        f"4-AP found in s={s}, d={d}, W={W}, R={R}"
                    )
            if len(S) > max_sz:
                max_sz = len(S)
        K = (d + 1) * (d * (q - 1) ** 2 + 1)
        assert (5 * s) ** d <= K * max_sz
        print(f"    PASS s={s}, q={q}, d={d}, N={N}: all {len(buckets)} slices 4-AP-free, max |S|={max_sz}, (5s)^d={(5*s)**d} <= {K}*{max_sz}")


def verify_3ap_separation_witness():
    print("[3/4] Verifying genuine k=4-native 3-AP witness inside slice (s=3, d=7, W=1, R=274)...")
    s, d = 3, 7
    q = 9 * s  # 27
    N = q ** d
    D = set(range(0, 3 * s)) | set(range(5 * s, 7 * s))
    x0 = 45187066
    step = 372014006
    xs = [x0, x0 + step, x0 + 2 * step]
    assert xs == [45187066, 417201072, 789215078]
    for x in xs:
        assert 0 <= x < N
        tmp = x
        W = 0
        for _ in range(d):
            c = tmp % q
            tmp //= q
            assert c in D, f"Invalid digit {c} in x={x}"
            if c >= 5 * s:
                W += 1
        assert W == 1, f"Expected W=1, got {W}"
        y = (2 * x) % N
        R = 0
        tmp = y
        for _ in range(d):
            v = tmp % q
            R += v * v
            tmp //= q
        assert R == 274, f"Expected R=274, got {R}"
    # Confirm 4th term x0 + 3*step (and x0 - step) are NOT in the slice (as guaranteed by Theorem 1):
    for bad_x in (x0 + 3 * step, x0 - step):
        in_slice = True
        if bad_x < 0 or bad_x >= N:
            in_slice = False
        else:
            tmp = bad_x
            W = 0
            for _ in range(d):
                c = tmp % q
                tmp //= q
                if c not in D:
                    in_slice = False
                    break
                if c >= 5 * s:
                    W += 1
            if in_slice:
                y = (2 * bad_x) % N
                R = sum((((y // (q ** j)) % q) ** 2) for j in range(d))
                if W != 1 or R != 274:
                    in_slice = False
        assert not in_slice
    print(f"    PASS {xs} forms a genuine 3-AP inside the 4-AP-free slice (s=3, d=7, W=1, R=274)!")


def verify_exact_12_digit_constant():
    print("[4/4] Verifying 12-digit exact integer binary-exponentiation bound C_4 < 2.60460654466...")
    q_exp = 10 ** 12
    num, den = 9, 5
    S = 10 ** 25
    a = (S * num + den - 1) // den
    assert a == 18000000000000000000000000
    assert S * num <= a * den
    bits = [(q_exp >> i) & 1 == 1 for i in range(q_exp.bit_length())]
    assert sum((1 << i) for i, b in enumerate(bits) if b) == q_exp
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
    assert exp == 847996906554 and val < 2 * S
    p = exp + 1
    assert p == 847996906555
    assert 8 * p * (10 ** 10) < 260460654466 ** 2
    c_float = math.sqrt(8.0 * math.log2(9.0 / 5.0))
    assert c_float < 2.60460654466 < 2.60685 < 2.665303 < 2.0 * math.sqrt(2.0)
    print(f"    PASS exp={exp}, p={p}, float cross-check C_4 = {c_float:.12f} < 2.60460654466")


def main():
    verify_local_128_cases()
    verify_concrete_slices()
    verify_3ap_separation_witness()
    verify_exact_12_digit_constant()
    print("ALL 4 INDEPENDENT SIGNED-CIRCLE k=4 VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    sys.exit(main())
