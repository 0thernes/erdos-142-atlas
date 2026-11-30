#!/usr/bin/env python3
"""
Exact FULL Round-1 Sherali-Adams (`SA_2^full`, including ALL outside-variable multipliers j not in E!)
on the 3-AP hypergraph H_3(N) for N = 3..20.

Directly addresses Astra's semantic audit NE1/NE2 (`seats/astra-claim-review.md`):
  - Reproduces Astra's exact N = 7 optimum `4.0` (vs local-only `14/3`),
  - Confirms `SA_2^full(H_3(N)) >= N/2` for ALL N = 3..20 (matching our upgraded Lean
    `SoSBarrier.lean` theorem certifying `x_i = 1/2, y_{ij} = 1/4` against ALL local AND
    outside-multiplier SA_2 inequalities + PSD!).
"""
from __future__ import annotations

import json
import pathlib
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

ROOT = pathlib.Path(__file__).resolve().parents[2]
RES = ROOT / "neon4-dossier" / "lab" / "results"


def load_oeis3() -> Dict[int, int]:
    out = {}
    for line in (ROOT / "opus-dossier" / "data" / "b003002.txt").read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if s and not s.startswith("#"):
            a, b = s.split()
            out[int(a)] = int(b)
    return out


def solve_full_sa2(n: int) -> dict:
    pair_idx: Dict[Tuple[int, int], int] = {}
    idx = n
    for i in range(n):
        for j in range(i + 1, n):
            pair_idx[(i, j)] = idx
            idx += 1
    nvars = idx

    def y_id(u: int, v: int) -> int:
        return pair_idx[(u, v)] if u < v else pair_idx[(v, u)]

    c = np.zeros(nvars, dtype=float)
    c[:n] = -1.0

    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    rhs: List[float] = []
    r_id = 0

    def add_ineq(terms: List[Tuple[int, float]], bound: float) -> None:
        nonlocal r_id
        for col, val in terms:
            rows.append(r_id)
            cols.append(col)
            vals.append(val)
        rhs.append(bound)
        r_id += 1

    # Pairwise RLT bounds
    for i in range(n):
        for j in range(i + 1, n):
            yij = pair_idx[(i, j)]
            add_ineq([(yij, 1.0), (i, -1.0)], 0.0)
            add_ineq([(yij, 1.0), (j, -1.0)], 0.0)
            add_ineq([(i, 1.0), (j, 1.0), (yij, -1.0)], 1.0)

    # All 3-APs E = (a, b, c) multiplied by BOTH x_j AND (1 - x_j) for EVERY j in [0, n)!
    ap_cnt = 0
    for d in range(1, (n - 1) // 2 + 1):
        for a in range(n - 2 * d):
            b = a + d
            cc = a + 2 * d
            ap_cnt += 1
            yab, yac, ybc = y_id(a, b), y_id(a, cc), y_id(b, cc)
            add_ineq([(a, 1.0), (b, 1.0), (cc, 1.0)], 2.0)
            # Local multipliers j in {a, b, c}
            add_ineq([(yab, 1.0), (yac, 1.0), (a, -1.0)], 0.0)
            add_ineq([(yab, 1.0), (ybc, 1.0), (b, -1.0)], 0.0)
            add_ineq([(yac, 1.0), (ybc, 1.0), (cc, -1.0)], 0.0)
            add_ineq([(a, 2.0), (b, 1.0), (cc, 1.0), (yab, -1.0), (yac, -1.0)], 2.0)
            add_ineq([(a, 1.0), (b, 2.0), (cc, 1.0), (yab, -1.0), (ybc, -1.0)], 2.0)
            add_ineq([(a, 1.0), (b, 1.0), (cc, 2.0), (yac, -1.0), (ybc, -1.0)], 2.0)
            # Outside multipliers j not in {a, b, c} (Astra NE2!)
            for j in range(n):
                if j == a or j == b or j == cc:
                    continue
                yja, yjb, yjc = y_id(j, a), y_id(j, b), y_id(j, cc)
                # x_j * (2 - x_a - x_b - x_c) >= 0  <=>  y_ja + y_jb + y_jc - 2*x_j <= 0
                add_ineq([(yja, 1.0), (yjb, 1.0), (yjc, 1.0), (j, -2.0)], 0.0)
                # (1 - x_j) * (2 - x_a - x_b - x_c) >= 0
                # <=> 2*x_j + x_a + x_b + x_c - y_ja - y_jb - y_jc <= 2
                add_ineq([(j, 2.0), (a, 1.0), (b, 1.0), (cc, 1.0), (yja, -1.0), (yjb, -1.0), (yjc, -1.0)], 2.0)

    A_ub = csc_matrix((vals, (rows, cols)), shape=(r_id, nvars))
    res = linprog(c, A_ub=A_ub, b_ub=np.array(rhs, dtype=float), bounds=[(0.0, 1.0)] * nvars, method="highs")
    assert res.success, f"Full SA2 failed at n={n}: {res.message}"
    val = float(-res.fun)
    assert val >= 0.5 * n - 1e-7, f"SA2_full below proven N/2 floor at n={n}!"
    return {
        "n": n,
        "ap_count": ap_cnt,
        "constraints": r_id,
        "sa2_full_val": round(val, 6),
        "sa2_full_density": round(val / n, 6),
        "sos2_full_proven_lb": round(0.5 * n, 6),
    }


def main() -> None:
    oeis3 = load_oeis3()
    rows = []
    for n in range(3, 21):
        r = solve_full_sa2(n)
        r["r3_exact"] = oeis3[n]
        r["gap_ratio"] = round(r["sa2_full_val"] / oeis3[n], 6)
        rows.append(r)
        print(f"N={n:2d}: SA2_full={r['sa2_full_val']:8.4f} (dens={r['sa2_full_density']:.4f})  N/2={r['sos2_full_proven_lb']:6.2f}  r3={r['r3_exact']:2d}  gap={r['gap_ratio']:.4f}")
    assert abs(rows[4]["sa2_full_val"] - 4.0) < 1e-6, "Expected Astra NE2 exact value 4.0 at N=7!"
    out = {
        "note": "Exact FULL Round-1 Sherali-Adams SA_2^full(H_3(N)) with ALL local + outside-variable multipliers (fixes Wave 2 local-only omission NE1/NE2).",
        "lean_floor": "SoSBarrier.lean proves x_i=1/2, y_{ij}=1/4 satisfies ALL local + outside-multiplier SA_2^full constraints + PSD => SA_2^full(H_3(N)) >= SoS_2(H_3(N)) >= N/2 for all N >= 1.",
        "rows_N3_20": rows,
    }
    out_path = RES / "probe_wave3_full_sa2.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Saved {out_path.name} (Astra NE2 N=7=4.0 verified!)")


if __name__ == "__main__":
    main()
