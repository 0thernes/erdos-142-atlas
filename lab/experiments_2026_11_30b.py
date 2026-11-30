#!/usr/bin/env python3
"""Second experiment batch: corrected twin sets, local-window LP, extended sphere scan."""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lab" / "out"
r3 = {}
for line in (ROOT / "opus-dossier" / "data" / "b003002.txt").read_text(encoding="utf-8").splitlines():
    p = line.split()
    if len(p) >= 2 and p[0].isdigit() and p[1].isdigit():
        r3[int(p[0])] = int(p[1])


def aps(n, k):
    out, d = [], 1
    while (k - 1) * d <= n - 1:
        for a in range(1, n - (k - 1) * d + 1):
            out.append(tuple(a + i * d for i in range(k)))
        d += 1
    return out


# E2b — disjoint twin sets --------------------------------------------------
def twin_disjoint(n):
    pairs = [(i, j) for i in range(1, n + 1) for j in range(i + 1, n + 1) if (i + j) % 2 == 0]
    P = aps(n, 3)
    rows, rhs = [], []
    for ap in P:
        row = np.zeros(2 * n)
        for x in ap: row[x - 1] = 1
        rows.append(row); rhs.append(2)
        row = np.zeros(2 * n)
        for x in ap: row[n + x - 1] = 1
        rows.append(row); rhs.append(2)
    for i, j in pairs:
        m = (i + j) // 2
        row = np.zeros(2 * n); row[i - 1] = 1; row[j - 1] = 1; row[n + m - 1] = 1
        rows.append(row); rhs.append(2)
        row = np.zeros(2 * n); row[n + i - 1] = 1; row[n + j - 1] = 1; row[m - 1] = 1
        rows.append(row); rhs.append(2)
    for i in range(1, n + 1):
        row = np.zeros(2 * n); row[i - 1] = 1; row[n + i - 1] = 1
        rows.append(row); rhs.append(1)
    A = np.array(rows); b = np.array(rhs)
    res = milp(c=-np.ones(2 * n), constraints=LinearConstraint(A, -np.inf, b),
               integrality=np.ones(2 * n), bounds=Bounds(0, 1), options={"time_limit": 60})
    return int(round(-res.fun)) if res.fun is not None else None

e2b = [{"N": n, "twin_disjoint": twin_disjoint(n), "r3": r3.get(n)} for n in range(3, 25)]

# E3b — local-window LP (excluding the full interval) -----------------------
def lp_local(n, max_frac):
    P = aps(n, 3)
    rows, rhs = [], []
    for ap in P:
        row = np.zeros(n)
        for x in ap: row[x - 1] = 1
        rows.append(row); rhs.append(2)
    Lmax = n if max_frac >= 1 else int(n * max_frac)
    for L in range(2, min(Lmax, n - 1) + 1):
        for a in range(1, n - L + 2):
            row = np.zeros(n); row[a - 1:a - 1 + L] = 1
            rows.append(row); rhs.append(r3.get(L, L))
    res = linprog(c=-np.ones(n), A_ub=np.array(rows), b_ub=np.array(rhs), bounds=[(0, 1)] * n, method="highs")
    return float(-res.fun) if res.fun is not None else None

e3b = [{"N": n, "lp_all_local": lp_local(n, 1.0), "lp_half_local": lp_local(n, 0.5), "r3": r3.get(n)}
       for n in range(8, 31)]

# E4b — extended sphere scan ------------------------------------------------
def sphere_max(d, m):
    poly = [1]
    sq = [a * a for a in range(m)]
    for _ in range(d):
        new = [0] * (len(poly) + sq[-1])
        for i, c in enumerate(poly):
            if c:
                for s in sq:
                    new[i + s] += c
        poly = new
    return max(poly)

e4b = []
for m in [2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32, 40, 48, 56, 64]:
    d = 1
    while m ** d <= 10 ** 14:
        d += 1
    for dd in range(max(2, d - 4), d):
        N = m ** dd
        if N > 10 ** 14:
            continue
        size = sphere_max(dd, m)
        G = math.log(N / size)
        e4b.append({"d": dd, "m": m, "N": N, "size": size, "density": size / N,
                    "G": G, "c": G / math.sqrt(math.log(N))})

data = {"e2b_twin_disjoint": e2b, "e3b_local_window_lp": e3b, "e4b_sphere_scan": e4b}
(OUT / "experiments_b.json").write_text(json.dumps(data, indent=2), encoding="utf-8")

lines = ["# Experiments 2026-11-30 — batch B", "",
         "## E2b — Disjoint twin sets", "| N | twin (disjoint) | r3 | 2r3 | gap to 2r3 |", "|---:|---:|---:|---:|---:|"]
for r in e2b:
    gap = (2 * r["r3"] - r["twin_disjoint"]) if r["twin_disjoint"] is not None and r["r3"] is not None else "—"
    lines.append(f"| {r['N']} | {r['twin_disjoint']} | {r['r3']} | {2*r['r3'] if r['r3'] is not None else '—'} | {gap} |")
lines += ["", "## E3b — LP with local windows (full interval excluded)", "| N | LP all local | LP half local | r3 | gap all | gap half |", "|---:|---:|---:|---:|---:|---:|"]
for r in e3b:
    ga = (r["lp_all_local"] - r["r3"]) if r["r3"] is not None and r["lp_all_local"] is not None else None
    gh = (r["lp_half_local"] - r["r3"]) if r["r3"] is not None and r["lp_half_local"] is not None else None
    lines.append(f"| {r['N']} | {r['lp_all_local']:.3f} | {r['lp_half_local']:.3f} | {r['r3']} | {ga:+.3f} | {gh:+.3f} |")
lines += ["", "## E4b — Extended sphere scan (best c = G/sqrt(ln N))", "", "| d | m | N | density | G | c |", "|---:|---:|---:|---:|---:|---:|"]
for r in sorted(e4b, key=lambda x: x["c"])[:15]:
    lines.append(f"| {r['d']} | {r['m']} | {r['N']} | {r['density']:.4g} | {r['G']:.4f} | {r['c']:.4f} |")
(OUT / "experiments_b.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(json.dumps({"e2b": len(e2b), "e3b": len(e3b), "e4b": len(e4b),
                  "twin24": e2b[-1], "lp30": e3b[-1],
                  "best_c": min(e4b, key=lambda x: x["c"]) if e4b else None,
                  "maxN_c": max(e4b, key=lambda x: x["N"])["c"] if e4b else None}, indent=2))
