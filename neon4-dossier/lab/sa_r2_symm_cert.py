#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Reflection-symmetry-reduced Round-2 Sherali-Adams (SA_R2) solver & exact rational dual certifier.

Exploits exact reflection symmetry rho(i) = N - 1 - i on H_3(N) to halve LP variables and
constraints (~4x speedup, ~2x lower RAM), then expands the symmetrized dual back to an
unconditional, standard-format integer dual certificate checked by exact zero-float
rational arithmetic (zero trust in symmetry code required!).
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, eye

DEN = 10**7


def reflect_tuple(t: tuple[int, ...], N: int) -> tuple[int, ...]:
    return tuple(sorted(N - 1 - x for x in t))


def reflect_tag(tag: list, N: int) -> list:
    if tag[0] == "atom":
        T = tag[1]
        m = tag[2]
        # T is sorted ascending (t0 < t1 < t2); reflected sorted is (N-1-t2, N-1-t1, N-1-t0)
        # Bit b in m corresponds to T[b], so bit 0 <-> bit 2, bit 1 stays bit 1!
        T_ref = [N - 1 - T[2], N - 1 - T[1], N - 1 - T[0]]
        m_ref = ((m & 1) << 2) | (m & 2) | ((m >> 2) & 1)
        return ["atom", T_ref, m_ref]
    elif tag[0] == "ap2":
        ap = tag[1]
        uv = tag[2]
        kd = tag[3]
        # ap = [a, b, c] -> [N-1-c, N-1-b, N-1-a]
        # uv = [u, v] with u < v -> [N-1-v, N-1-u]; swaps u and v!
        # Neon kind order: 0=(1,1), 1=(1,0), 2=(0,1), 3=(0,0) -> swapping u,v swaps 1 <-> 2!
        ap_ref = [N - 1 - ap[2], N - 1 - ap[1], N - 1 - ap[0]]
        uv_ref = [N - 1 - uv[1], N - 1 - uv[0]]
        kd_ref = {0: 0, 1: 2, 2: 1, 3: 3}[kd]
        return ["ap2", ap_ref, uv_ref, kd_ref]
    raise ValueError(f"Unknown tag {tag}")


def tag_key(tag: list) -> tuple:
    if tag[0] == "atom":
        return (0, tuple(tag[1]), tag[2])
    return (1, tuple(tag[1]), tuple(tag[2]), tag[3])


def mul_poly(p: dict, q: dict) -> dict:
    out: dict = {}
    for s1, c1 in p.items():
        for s2, c2 in q.items():
            u = tuple(sorted(set(s1) | set(s2)))
            out[u] = out.get(u, 0) + c1 * c2
    return out


def lit_poly(v: int, pos: int) -> dict:
    return {(v,): 1} if pos else {(): 1, (v,): -1}


def build_symm_lp(N: int):
    aps = [(a, a + d, a + 2 * d) for d in range(1, N) for a in range(N - 2 * d)]
    apset = set(aps)

    # Canonical variable map: S -> min(S, rho(S))
    canon_idx: dict[tuple[int, ...], int] = {}
    orig_to_canon: dict[tuple[int, ...], int] = {}
    obj_weights: list[float] = []

    for k in (1, 2, 3):
        for S in itertools.combinations(range(N), k):
            if k == 3 and S in apset:
                continue
            S_ref = reflect_tuple(S, N)
            rep = S if S <= S_ref else S_ref
            if rep not in canon_idx:
                canon_idx[rep] = len(canon_idx)
                # Objective is sum_{i=0}^{N-1} x_i
                if k == 1:
                    obj_weights.append(-1.0 if S == S_ref else -2.0)
                else:
                    obj_weights.append(0.0)
            orig_to_canon[S] = canon_idx[rep]

    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    rhs: list[float] = []
    tags: list[list] = []
    is_self_mirror: list[bool] = []

    def add_row(poly: dict, tag: list):
        rtag = reflect_tag(tag, N)
        k1, k2 = tag_key(tag), tag_key(rtag)
        if k1 > k2:
            return  # keep only canonical half of mirror pairs
        r = len(rhs)
        accum: dict[int, int] = {}
        for S, c in poly.items():
            if S == () or c == 0 or (len(S) == 3 and S in apset):
                continue
            ci = orig_to_canon[S]
            accum[ci] = accum.get(ci, 0) + c
        for ci, c in accum.items():
            if c != 0:
                rows.append(r)
                cols.append(ci)
                vals.append(float(-c))
        rhs.append(float(poly.get((), 0)))
        tags.append(tag)
        is_self_mirror.append(k1 == k2)

    for T in itertools.combinations(range(N), 3):
        for m in range(8):
            tag = ["atom", list(T), m]
            if tag_key(tag) > tag_key(reflect_tag(tag, N)):
                continue
            p = {(): 1}
            for b, v in enumerate(T):
                p = mul_poly(p, lit_poly(v, (m >> b) & 1))
            add_row(p, tag)

    kinds = {0: (1, 1), 1: (1, 0), 2: (0, 1), 3: (0, 0)}
    for (a, b, c) in aps:
        apc = {(): 2, (a,): -1, (b,): -1, (c,): -1}
        for u, v in itertools.combinations(range(N), 2):
            for kd, (pu, pv) in kinds.items():
                tag = ["ap2", [a, b, c], [u, v], kd]
                if tag_key(tag) > tag_key(reflect_tag(tag, N)):
                    continue
                add_row(mul_poly(apc, mul_poly(lit_poly(u, pu), lit_poly(v, pv))), tag)

    A = coo_matrix((vals, (rows, cols)), shape=(len(rhs), len(canon_idx))).tocsr()
    return A, np.array(rhs, dtype=np.float64), np.array(obj_weights, dtype=np.float64), tags, is_self_mirror


def verify_exact_cert(cert: dict) -> tuple[Fraction, Fraction, int, int]:
    """Independent zero-float exact rational dual certificate verifier."""
    N = cert["n"]
    den = cert["denominator"]
    aps = {(a, a + d, a + 2 * d) for d in range(1, N) for a in range(N - 2 * d)}
    kinds = {0: (1, 1), 1: (1, 0), 2: (0, 1), 3: (0, 0)}

    col_sum: dict[tuple[int, ...], int] = {}
    rhs_sum = 0
    for term in cert["terms"]:
        w = int(term["w"])
        assert w > 0, "nonpositive weight"
        tag = term["tag"]
        if tag[0] == "atom":
            T, m = tag[1], tag[2]
            assert len(T) == 3 and 0 <= T[0] < T[1] < T[2] < N and 0 <= m < 8
            p = {(): 1}
            for b, v in enumerate(T):
                p = mul_poly(p, lit_poly(v, (m >> b) & 1))
        elif tag[0] == "ap2":
            ap, uv, kd = tag[1], tag[2], tag[3]
            a, b, c = ap
            u, v = uv
            assert (a, b, c) in aps and 0 <= u < v < N and kd in kinds
            pu, pv = kinds[kd]
            apc = {(): 2, (a,): -1, (b,): -1, (c,): -1}
            p = mul_poly(apc, mul_poly(lit_poly(u, pu), lit_poly(v, pv)))
        else:
            raise ValueError(f"bad tag {tag}")
        rhs_sum += w * p.get((), 0)
        for S, coef in p.items():
            if S == () or coef == 0 or (len(S) == 3 and S in aps):
                continue
            col_sum[S] = col_sum.get(S, 0) + w * (-coef)

    slack_sum = 0
    all_vars = set(col_sum.keys()) | {(i,) for i in range(N)}
    for S in all_vars:
        target = den if len(S) == 1 else 0
        got = col_sum.get(S, 0)
        if got < target:
            slack_sum += target - got
    bound = Fraction(rhs_sum + slack_sum, den)
    return bound, bound / N, rhs_sum, slack_sum


def solve_and_certify(N: int, out_dir: Path):
    t0 = time.perf_counter()
    print(f"Building reflection-symmetrized SA_R2 LP for N={N}...", flush=True)
    A, b, cvec, tags, is_self = build_symm_lp(N)
    t_build = time.perf_counter() - t0
    print(f"  Symm LP N={N}: vars={A.shape[1]}, rows={A.shape[0]}, nnz={A.nnz} (built in {t_build:.1f}s)", flush=True)

    t1 = time.perf_counter()
    # Solve the EXPLICIT DUAL LP: min b^T y + 1^T z  s.t.  -A^T y - I z <= cvec (= -c_obj), y >= 0, z >= 0.
    # Here the constraint matrix has ONLY n_vars (~1400..2500) rows, so highs-ipm uses a tiny ~20 MB Cholesky!
    m_rows, n_cols = A.shape
    c_dual = np.concatenate([b, np.ones(n_cols, dtype=np.float64)])
    A_dual = hstack([-A.T.tocsc(), -eye(n_cols, format="csc")], format="csc")
    b_dual = cvec  # -c_obj
    res = linprog(c_dual, A_ub=A_dual, b_ub=b_dual, bounds=(0, None), method="highs-ipm", options={"disp": False})
    t_solve = time.perf_counter() - t1
    if not res.success:
        raise RuntimeError(f"HiGHS dual IPM failed at N={N}: {res.message}")
    lp_val = float(res.fun)
    print(f"  HiGHS dual-IPM solved N={N}: LP={lp_val:.9f}, per_site={lp_val/N:.9f} in {t_solve:.2f}s", flush=True)

    duals = res.x[:m_rows]
    terms = []
    for i, y in enumerate(duals):
        if y <= 0:
            continue
        if is_self[i]:
            w = int(round(y * DEN))
            if w > 0:
                terms.append({"w": w, "tag": tags[i]})
        else:
            w = int(round((y * 0.5) * DEN))
            if w > 0:
                terms.append({"w": w, "tag": tags[i]})
                terms.append({"w": w, "tag": reflect_tag(tags[i], N)})

    cert = {
        "n": N,
        "denominator": DEN,
        "active_terms": len(terms),
        "total_symm_rows": len(tags),
        "lp_float": lp_val,
        "solver": "scipy-highs " + __import__("scipy").__version__,
        "producer": "Neon 4 reflection-symmetry SA_R2 solver (neon4-dossier/lab/sa_r2_symm_cert.py)",
        "terms": terms,
    }
    bound, per_site, rhs_sum, slack_sum = verify_exact_cert(cert)
    cert["rhs_numerator"] = rhs_sum
    cert["slack_numerator"] = slack_sum
    cert["upper_numerator"] = bound.numerator
    cert["upper_denominator"] = bound.denominator
    cert["exact_upper_num"] = bound.numerator
    cert["exact_upper_den"] = bound.denominator
    cert["exact_per_site_num"] = per_site.numerator
    cert["exact_per_site_den"] = per_site.denominator
    out_path = out_dir / f"sa_round2_cert_neon_N{N}.json"
    out_path.write_text(json.dumps(cert), encoding="utf-8")
    print(f"  CERTIFIED N={N}: U({N}) <= {bound} ({float(bound):.9f}), U({N})/{N} <= {per_site} ({float(per_site):.9f}), active={len(terms)}, saved={out_path.name}", flush=True)


def main():
    out_dir = Path("neon4-dossier/lab/results")
    out_dir.mkdir(parents=True, exist_ok=True)
    ns = [int(x) for x in sys.argv[1:]] if len(sys.argv) > 1 else [26, 27, 28]
    for N in ns:
        solve_and_certify(N, out_dir)


if __name__ == "__main__":
    main()
