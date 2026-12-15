#!/usr/bin/env python3
"""
Independent exact-rational & finite-progression verification oracle for
Multi-Band Constant-Weight Prefix Lifts (k = 5, 7, 8).
Standard library only. Zero Lean dependency.
Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
"""
from fractions import Fraction as F
import itertools
import math


def verify_circle_farkas(bands, k, C_matrix, name):
    """Exhaustively enumerate ALL realizable (tau, w) for half-open [l, u) on R/Z
    using exact Fraction arithmetic and check the Farkas matrix C_matrix."""
    M = len(bands)
    p = [int(l * 2) for l, u in bands]
    for b, (l, u) in enumerate(bands):
        assert F(p[b], 2) <= l < u <= F(p[b] + 1, 2)
    measure = sum(u - l for l, u in bands)
    # Column sums must vanish
    for b in range(M):
        assert sum(C_matrix[i][b] for i in range(k)) == 0, f"{name}: col {b} sum != 0"
    realizable = []
    bad = []
    for tau in itertools.product(range(M), repeat=k):
        ls = [bands[t][0] for t in tau]
        us = [bands[t][1] for t in tau]
        ps = [p[t] for t in tau]
        for dws in itertools.product((0, 1), repeat=k - 1):
            w = [0]
            for dw in dws:
                w.append(w[-1] + dw)
            blo, bhi = F(0), F(1)
            ok = True
            for i in range(k):
                for j in range(i):
                    d = i - j
                    vlo = (w[i] + ls[i] - (w[j] + us[j])) / d
                    vhi = (w[i] + us[i] - (w[j] + ls[j])) / d
                    if vlo > blo:
                        blo = vlo
                    if vhi < bhi:
                        bhi = vhi
                    if blo >= bhi:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            seq = [2 * w[i] + ps[i] for i in range(k)]
            is_lin = all(seq[i + 2] - 2 * seq[i + 1] + seq[i] == 0 for i in range(k - 2))
            val = sum(C_matrix[i][tau[i]] for i in range(k))
            assert val >= 0, f"{name}: negative excess {val} at tau={tau}, w={w}"
            if not is_lin:
                assert val >= 1, f"{name}: non-linear tuple has excess {val} at tau={tau}, w={w}"
                bad.append((tau, w, blo, bhi, val))
            realizable.append((tau, w, blo, bhi, is_lin, val))
    C_k = 6.0 * (math.log2(1.0 / float(measure))) ** (1.0 / 3.0)
    print(f"[PASS] {name}: measure={measure} ({float(measure):.10f}), C_{k}={C_k:.10f}, "
          f"realizable_rows={len(realizable)}, bad_rows={len(bad)}")
    return measure, C_k, realizable, bad


def check_concrete_ap5(s=1, d=2):
    """Enumerate ALL concrete 5-APs in the base-(84s+1) 3-band family with equal (w0, w1)
    and verify every single one lifts to digitwise 5-APs!"""
    q = 84 * s + 1
    digits_ok = (
        list(range(18 * s + 1, 39 * s))
        + list(range(40 * s + 1, 42 * s))
        + list(range(54 * s + 1, 82 * s))
    )
    assert len(digits_ok) == 51 * s - 3

    def band_of_prefix(x, j):
        mod = q ** (j + 1)
        r = x % mod
        if 18 * mod <= 84 * r < 39 * mod:
            return 0
        if 40 * mod <= 84 * r < 42 * mod:
            return 1
        assert 54 * mod <= 84 * r < 82 * mod
        return 2

    by_w = {}
    for tup in itertools.product(digits_ok, repeat=d):
        x = sum(tup[j] * (q ** j) for j in range(d))
        bs = [band_of_prefix(x, j) for j in range(d)]
        key = (bs.count(0), bs.count(1))
        by_w.setdefault(key, set()).add(x)

    checked = 0
    for key, S in by_w.items():
        lst = sorted(S)
        for idx, a in enumerate(lst):
            for b in lst[idx + 1:]:
                step = b - a
                c, dd, e = b + step, b + 2 * step, b + 3 * step
                if c in S and dd in S and e in S:
                    checked += 1
                    for j in range(d):
                        digs = [((2 * u) // (q ** j)) % q for u in (a, b, c, dd, e)]
                        assert digs[0] + digs[2] == 2 * digs[1]
                        assert digs[1] + digs[3] == 2 * digs[2]
                        assert digs[2] + digs[4] == 2 * digs[3]
    print(f"[PASS] Concrete base-{q} (d={d}, |A|={(51*s-3)**d}): verified {checked} positive-step "
          f"constant-histogram 5-APs all lift digitwise!")


def check_concrete_ap78(s=1, d=2):
    q = 48 * s + 1
    digits_ok = list(range(4 * s + 1, 19 * s)) + list(range(24 * s + 1, 40 * s))
    assert len(digits_ok) == 31 * s - 2
    all_x = set()
    by_w = {}
    for tup in itertools.product(digits_ok, repeat=d):
        x = sum(tup[j] * (q ** j) for j in range(d))
        all_x.add(x)
        w = sum(1 for j in range(d) if 2 * (x % (q ** (j + 1))) >= q ** (j + 1))
        by_w.setdefault(w, set()).add(x)
    # 7-AP constant weight
    c7 = 0
    for w, S in by_w.items():
        lst = sorted(S)
        for idx, a in enumerate(lst):
            for b in lst[idx + 1:]:
                st = b - a
                if all(a + k * st in S for k in range(2, 7)):
                    c7 += 1
                    for j in range(d):
                        digs = [((2 * (a + k * st)) // (q ** j)) % q for k in range(7)]
                        for k in range(5):
                            assert digs[k] + digs[k + 2] == 2 * digs[k + 1]
    # 8-AP UNCONDITIONAL (no weight filter!)
    c8 = 0
    lst = sorted(all_x)
    for idx, a in enumerate(lst):
        for b in lst[idx + 1:]:
            st = b - a
            if all(a + k * st in all_x for k in range(2, 8)):
                c8 += 1
                for j in range(d):
                    digs = [((2 * (a + k * st)) // (q ** j)) % q for k in range(8)]
                    for k in range(6):
                        assert digs[k] + digs[k + 2] == 2 * digs[k + 1]
    print(f"[PASS] Concrete base-{q} (d={d}, |A|={(31*s-2)**d}): verified {c7} constant-weight 7-APs "
          f"and {c8} UNCONDITIONAL 8-APs all lift digitwise!")


if __name__ == "__main__":
    # 1. Three-band AP5 (17/28 -> C_5 = 5.3774169993)
    verify_circle_farkas(
        [(F(3, 14), F(13, 28)), (F(10, 21), F(1, 2)), (F(9, 14), F(41, 42))],
        5,
        [[-1, 1, 0], [0, 2, 0], [1, -7, 0], [0, 2, 0], [0, 2, 0]],
        "Three-band AP5 (17/28)",
    )
    # 2. Two-band AP7 (31/48 -> C_7 = 5.1456556)
    verify_circle_farkas(
        [(F(1, 12), F(19, 48)), (F(1, 2), F(5, 6))],
        7,
        [[0, 0], [0, -1], [0, 0], [0, 2], [0, 0], [0, -1], [0, 0]],
        "Two-band AP7 (31/48)",
    )
    # 3. Two-band AP8 (31/48, ZERO weights!)
    verify_circle_farkas(
        [(F(1, 12), F(19, 48)), (F(1, 2), F(5, 6))],
        8,
        [[0, 0]] * 8,
        "Two-band AP8 unconditional (31/48)",
    )
    check_concrete_ap5(s=1, d=2)
    check_concrete_ap78(s=1, d=2)
    print("ALL INDEPENDENT MULTI-BAND ORACLE CHECKS PASSED!")
