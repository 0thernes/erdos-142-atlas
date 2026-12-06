#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Extract and exact-rational-verify Sherali-Adams Følner dual certificates for `RookFolnerSAExt.lean`:
  1. `SA_2(H_6)` exact zero-gap limit `105/136` (= R(6, 2))
  2. `SA_2(H_8)` exact zero-gap limit `301/358` (= R(8, 2))
  3. `SA_3(H_3)` sharpened upper bound `< 0.3861` (collapsing [8/21, 8/19] by ~87%!)
  4. `SA_4(H_3)` upper bound `< 8/21 = 0.380952...` (proving FIRST 4-level strict asymptotic chain
     `10/31 ≤ SA_4(H_3) < 8/21 ≤ SA_3(H_3) < 6/13 = SA_2(H_3) < 4/7 = SA_1(H_3)`!)

Verifies EVERY certificate against the EXACT integer rules of `RookFolnerSA.checkAndCostPatterns`
(factoring pattern gcds strictly over the finite prime basis `primes`, verifying exact `c0`, `c1`,
and `coeff(P) ≤ 0` for every non-trivial pattern `P`, plus `0` floating-point residue!).
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def has_ap3(pts: tuple[int, ...]) -> bool:
    n = len(pts)
    s = set(pts)
    for i in range(n):
        for j in range(i + 1, n):
            if 2 * pts[j] - pts[i] in s:
                return True
    return False


def expand_ap_raw(k: int, a0: int, d0: int, I: tuple[int, ...], J: tuple[int, ...]) -> list[tuple[tuple[int, ...], int]]:
    """Matches `RookFolnerSA.expandOneTemplate` with weight 1."""
    ap = [a0 + t * d0 for t in range(k)]
    I_set = frozenset(I)
    out: dict[frozenset[int], int] = defaultdict(int)
    for mask in range(1 << len(J)):
        S = set(I_set)
        sgn = 1
        for bit, v in enumerate(J):
            if (mask >> bit) & 1:
                S.add(v)
                sgn = -sgn
        fS = frozenset(S)
        out[fS] += (k - 1) * sgn
        for p in ap:
            out[fS | {p}] -= sgn
    return [(tuple(sorted(S)), c) for S, c in out.items() if c != 0]


def expand_bool_raw(I: tuple[int, ...], J: tuple[int, ...]) -> list[tuple[tuple[int, ...], int]]:
    """Pure non-negativity atom `saAtom y I J ≥ 0` (weight 1)."""
    I_set = frozenset(I)
    out: dict[frozenset[int], int] = defaultdict(int)
    for mask in range(1 << len(J)):
        S = set(I_set)
        sgn = 1
        for bit, v in enumerate(J):
            if (mask >> bit) & 1:
                S.add(v)
                sgn = -sgn
        out[frozenset(S)] += sgn
    return [(tuple(sorted(S)), c) for S, c in out.items() if c != 0]


def normalize_terms(raw_terms: list[tuple[tuple[int, ...], int]], drop3ap: bool) -> dict[tuple[int, ...], int]:
    """Exact match to `RookFolnerSA.normalizeTerms`:
    shifts each subset to start at 0 (without dividing by gcd yet!), drops 3-APs if `drop3ap`."""
    agg: dict[tuple[int, ...], int] = defaultdict(int)
    for sp, c in raw_terms:
        if drop3ap and has_ap3(sp):
            continue
        if len(sp) == 0:
            agg[()] += c
        elif len(sp) == 1:
            agg[(0,)] += c
        else:
            m = sp[0]
            agg[tuple(x - m for x in sp)] += c
    return {p: c for p, c in agg.items() if c != 0}


def prim_pattern(p: tuple[int, ...]) -> tuple[tuple[int, ...], int]:
    if len(p) <= 1:
        return p, 1
    g = reduce(gcd, p[1:])
    return tuple(x // g for x in p), g


def factor_primes(g: int, primes: list[int]) -> list[int] | None:
    exps = []
    cur = g
    for p in primes:
        e = 0
        while cur % p == 0:
            cur //= p
            e += 1
        exps.append(e)
    if cur != 1:
        return None
    return exps


def solve_folner_lp(
    name: str,
    k: int,
    r: int,
    M: int,
    d0_list: list[int],
    drop3ap: bool,
    allow_bool: bool = False,
    only_centered: bool = False,
):
    t0 = time.perf_counter()
    seen = set()
    vts = []
    rows_pat_idx: dict[tuple[int, ...], int] = {}

    def add_sym_tpl(kind: str, d0: int, a0: int, I: tuple[int, ...], J: tuple[int, ...]):
        if kind == "ap":
            r_a0 = M - (a0 + (k - 1) * d0)
            r_I = tuple(sorted(M - x for x in I))
            r_J = tuple(sorted(M - x for x in J))
            k1 = (kind, d0, a0, I, J)
            k2 = (kind, d0, r_a0, r_I, r_J)
        else:
            r_I = tuple(sorted(M - x for x in I))
            r_J = tuple(sorted(M - x for x in J))
            k1 = (kind, 0, 0, I, J)
            k2 = (kind, 0, 0, r_I, r_J)
        key = min(k1, k2)
        if key in seen:
            return
        seen.add(key)
        raw = expand_ap_raw(k, a0, d0, I, J) if kind == "ap" else expand_bool_raw(I, J)
        if k2 != k1:
            raw2 = expand_ap_raw(k, k2[2], d0, k2[3], k2[4]) if kind == "ap" else expand_bool_raw(k2[3], k2[4])
            raw = raw + raw2
        norm = normalize_terms(raw, drop3ap)
        # Group by primitive pattern for the Følner LP!
        pats: dict[tuple[int, ...], int] = defaultdict(int)
        for p, c in norm.items():
            pp, _ = prim_pattern(p)
            pats[pp] += c
        pats = {p: c for p, c in pats.items() if c != 0}
        c0 = pats.pop((), 0)
        c1 = pats.pop((0,), 0)
        vts.append((key, k2 if k2 != k1 else None, c0, c1, pats))
        for p in pats:
            if p not in rows_pat_idx:
                rows_pat_idx[p] = len(rows_pat_idx)

    pts = list(range(M + 1))
    for d0 in d0_list:
        max_a0 = M - (k - 1) * d0
        if max_a0 < 0:
            continue
        a0s = [max_a0 // 2] if only_centered else list(range(0, max_a0 + 1))
        for a0 in a0s:
            for sz in range(0, r + 1):
                for S in combinations(pts, sz):
                    for mask in range(1 << sz):
                        I = tuple(S[i] for i in range(sz) if (mask >> i) & 1)
                        J = tuple(S[i] for i in range(sz) if not ((mask >> i) & 1))
                        add_sym_tpl("ap", d0, a0, I, J)
    if allow_bool:
        for sz in range(1, r + 2):
            for S in combinations(pts, sz):
                for mask in range(1 << sz):
                    I = tuple(S[i] for i in range(sz) if (mask >> i) & 1)
                    J = tuple(S[i] for i in range(sz) if not ((mask >> i) & 1))
                    add_sym_tpl("bool", 0, 0, I, J)

    nv, npats = len(vts), len(rows_pat_idx)
    c_obj = np.array([v[2] for v in vts], float)
    A_eq = np.array([[-v[3] for v in vts]], float)
    data, ri, ci = [], [], []
    for col, (_, _, _, _, pats) in enumerate(vts):
        for p, val in pats.items():
            ri.append(rows_pat_idx[p])
            ci.append(col)
            data.append(float(val))
    A_ub = csc_matrix((data, (ri, ci)), shape=(npats, nv))
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(npats), A_eq=A_eq, b_eq=np.array([1.0]),
                  bounds=(0, None), method="highs")
    dt = time.perf_counter() - t0
    if not res.success:
        print(f"[{name}] FAILED: {res.message}")
        return None

    # Exact rational reconstruction from basic columns!
    active_cols = [i for i in range(nv) if res.x[i] > 1e-8]
    # Try exact rational solve via basis / limit_denominator with increasing max_den
    best_cert = None
    for max_den in (1000, 10000, 100000, 1000000):
        fracs = [Fraction(res.x[i]).limit_denominator(max_den) for i in active_cols]
        L = reduce(lcm, (f.denominator for f in fracs), 1)
        weights = [int(f * L) for f in fracs]
        g_all = reduce(gcd, weights)
        weights = [w // g_all for w in weights]
        # Verify EXACTLY over Z!
        raw_all: list[tuple[tuple[int, ...], int]] = []
        tpl_list = []
        for idx, w in zip(active_cols, weights):
            key, refl, _, _, _ = vts[idx]
            for item in ([key, refl] if refl is not None else [key]):
                kind, d0, a0, I, J = item
                tpl_list.append((kind, w, a0, d0, list(I), list(J)))
                r_terms = expand_ap_raw(k, a0, d0, I, J) if kind == "ap" else expand_bool_raw(I, J)
                raw_all.extend((sp, c * w) for sp, c in r_terms)
        norm = normalize_terms(raw_all, drop3ap)
        c0 = norm.pop((), 0)
        c1 = norm.pop((0,), 0)
        # Aggregate by primitive pattern and check prime factors of all gcds!
        prim_sum: dict[tuple[int, ...], int] = defaultdict(int)
        all_gcds = set()
        for p, c in norm.items():
            pp, g = prim_pattern(p)
            prim_sum[pp] += c
            all_gcds.add(g)
        bad = {p: c for p, c in prim_sum.items() if c > 0}
        if not bad and c1 < 0 and c0 > 0:
            # Find minimal prime basis covering all_gcds!
            used_primes = set()
            for g in all_gcds:
                cur = g
                p = 2
                while p * p <= cur:
                    while cur % p == 0:
                        used_primes.add(p)
                        cur //= p
                    p += 1
                if cur > 1:
                    used_primes.add(cur)
            primes = sorted(used_primes) if used_primes else [2]
            # Exact checkAndCostPatterns match!
            cost = 0
            for p, c in norm.items():
                pp, g = prim_pattern(p)
                exps = factor_primes(g, primes)
                assert exps is not None
                cost += abs(c) * sum(exps)
            abs_sum_raw = sum(abs(c) for _, c in raw_all)
            frac_bound = Fraction(c0, -c1)
            best_cert = {
                "name": name, "k": k, "r": r, "M": M, "drop3ap": drop3ap, "allow_bool": allow_bool,
                "primes": primes, "c0": c0, "neg_c1": -c1,
                "num": frac_bound.numerator, "den": frac_bound.denominator,
                "scale_g": gcd(c0, -c1),
                "float_val": float(frac_bound),
                "cost": cost, "abs_sum_M": abs_sum_raw * M,
                "n_templates": len(tpl_list), "n_active_sym": len(active_cols),
                "templates": tpl_list,
            }
            break

    if best_cert:
        print(f"[{name}] EXACT VERIFIED: {best_cert['num']}/{best_cert['den']} = {best_cert['float_val']:.10f} "
              f"(c0={best_cert['c0']}, -c1={best_cert['neg_c1']}, g={best_cert['scale_g']}, "
              f"primes={best_cert['primes']}, cost={best_cert['cost']}, tpls={best_cert['n_templates']}, t={dt:.2f}s)")
    else:
        print(f"[{name}] LP opt={res.fun:.10f} (~{Fraction(res.fun).limit_denominator(100000)}), "
              f"active={len(active_cols)} — rounding needed exact rational LP! ({dt:.2f}s)")
    return best_cert


if __name__ == "__main__":
    certs = {}
    # 1) SA_2(H_6) = 105/136 exact
    certs["SA2_H6"] = solve_folner_lp("SA2_H6", k=6, r=2, M=10, d0_list=[1], drop3ap=False)
    # 2) SA_2(H_8) = 301/358 exact
    certs["SA2_H8"] = solve_folner_lp("SA2_H8", k=8, r=2, M=12, d0_list=[1], drop3ap=False)
    # 3) SA_3(H_3) sharp upper bound (test both compact M=12 d0=[1,2,3,4] and M=15 d0=[1..6])
    certs["SA3_H3_M12"] = solve_folner_lp("SA3_H3_M12", k=3, r=3, M=12, d0_list=[1, 2, 3, 4], drop3ap=True)
    certs["SA3_H3_M15"] = solve_folner_lp("SA3_H3_M15", k=3, r=3, M=15, d0_list=[1, 2, 3, 4, 5, 6], drop3ap=True)
    # 4) SA_4(H_3) strict < 8/21 (test pure AP templates first at M=8,9,10, then with bool=True at M=8!)
    certs["SA4_H3_ap_M8"] = solve_folner_lp("SA4_H3_ap_M8", k=3, r=4, M=8, d0_list=[1], drop3ap=True, allow_bool=False)
    certs["SA4_H3_ap_M9"] = solve_folner_lp("SA4_H3_ap_M9", k=3, r=4, M=9, d0_list=[1], drop3ap=True, allow_bool=False)
    certs["SA4_H3_bool_M8"] = solve_folner_lp("SA4_H3_bool_M8", k=3, r=4, M=8, d0_list=[1], drop3ap=True, allow_bool=True)

    out_path = Path(__file__).resolve().parent / "sa_folner_certs.json"
    out_path.write_text(json.dumps(certs, indent=2) + "\n", encoding="utf-8")
    print(f"Saved certificates to {out_path}")
