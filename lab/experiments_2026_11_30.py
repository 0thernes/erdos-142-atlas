#!/usr/bin/env python3
"""2026-11-30 experiment batch.

E1 opposite regime: exact r_k(N) for k close to N (Q3 / white-whale page).
E2 twin sets: max |A|+|B| with A,B 3-AP-free and mutually blind (Google idea #6).
E3 LP + sliding-window constraints vs r_3 (monster-hybrid first rung, GA09).
E4 Behrend digit-sphere scan: the ripple residual and the variational constant (GA06/GA07).

Outputs: lab/out/experiments.json, lab/out/experiments.md
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lab" / "out"
OUT.mkdir(exist_ok=True)
r3 = {}
for line in (ROOT / "opus-dossier" / "data" / "b003002.txt").read_text(encoding="utf-8").splitlines():
    p = line.split()
    if len(p) >= 2 and p[0].isdigit() and p[1].isdigit():
        r3[int(p[0])] = int(p[1])


def aps(n: int, k: int) -> list[tuple[int, ...]]:
    out = []
    d = 1
    while (k - 1) * d <= n - 1:
        for a in range(1, n - (k - 1) * d + 1):
            out.append(tuple(a + i * d for i in range(k)))
        d += 1
    return out


def max_ap_free(n: int, k: int) -> int:
    if k > n:
        return n
    P = aps(n, k)
    if not P:
        return n
    A = np.zeros((len(P), n))
    for r, ap in enumerate(P):
        for x in ap:
            A[r, x - 1] = 1
    res = milp(c=-np.ones(n), constraints=LinearConstraint(A, -np.inf, k - 1),
               integrality=np.ones(n), bounds=Bounds(0, 1), options={"time_limit": 30})
    return int(round(-res.fun)) if res.fun is not None else None


# E1 -----------------------------------------------------------------------
e1 = []
for n in range(3, 21):
    row = {"N": n, "r3": r3.get(n)}
    for k in range(max(3, n - 6), n + 1):
        row[f"k={k}"] = max_ap_free(n, k)
    e1.append(row)

# E2 -----------------------------------------------------------------------
def twin(n: int):
    pairs = [(i, j) for i in range(1, n + 1) for j in range(i + 1, n + 1) if (i + j) % 2 == 0]
    P = aps(n, 3)
    rows = []
    rhs = []
    for ap in P:
        row = np.zeros(2 * n)
        for x in ap:
            row[x - 1] = 1
        rows.append(row); rhs.append(2)
        row = np.zeros(2 * n)
        for x in ap:
            row[n + x - 1] = 1
        rows.append(row); rhs.append(2)
    for i, j in pairs:
        m = (i + j) // 2
        row = np.zeros(2 * n); row[i - 1] = 1; row[j - 1] = 1; row[n + m - 1] = 1
        rows.append(row); rhs.append(2)
        row = np.zeros(2 * n); row[n + i - 1] = 1; row[n + j - 1] = 1; row[m - 1] = 1
        rows.append(row); rhs.append(2)
    A = np.array(rows) if rows else np.zeros((0, 2 * n))
    res = milp(c=-np.ones(2 * n), constraints=LinearConstraint(A, -np.inf, np.array(rhs)),
               integrality=np.ones(2 * n), bounds=Bounds(0, 1), options={"time_limit": 60})
    return int(round(-res.fun)) if res.fun is not None else None

e2 = [{"N": n, "twin": twin(n), "2r3": 2 * r3[n] if n in r3 else None} for n in range(3, 25)]

# E3 -----------------------------------------------------------------------
def lp_window(n: int):
    P = aps(n, 3)
    rows, rhs = [], []
    for ap in P:
        row = np.zeros(n)
        for x in ap:
            row[x - 1] = 1
        rows.append(row); rhs.append(2)
    for L in range(2, n + 1):
        for a in range(1, n - L + 2):
            row = np.zeros(n)
            row[a - 1:a - 1 + L] = 1
            rows.append(row); rhs.append(r3.get(L, L))
    A = np.array(rows); b = np.array(rhs)
    res = linprog(c=-np.ones(n), A_ub=A, b_ub=b, bounds=[(0, 1)] * n, method="highs")
    return res.fun and -res.fun

e3 = [{"N": n, "lp_window": lp_window(n), "r3": r3.get(n)} for n in range(6, 31)]

# E4 -----------------------------------------------------------------------
def sphere_counts(d: int, m: int) -> tuple[int, int]:
    base = [0] * (m * m)
    for a in range(m):
        base[a * a] += 1
    poly = [1]
    for _ in range(d):
        new = [0] * (len(poly) + m * m - 1)
        for i, c in enumerate(poly):
            if c:
                for a in range(m):
                    new[i + a * a] += c
        poly = new
    best = max(poly)
    return best, d * (m - 1) * (m - 1)

e4 = []
for d in range(2, 15):
    for m in range(2, 25):
        N = m ** d
        if N > 10 ** 14:
            continue
        size, _ = sphere_counts(d, m)
        if size <= 0:
            continue
        G = math.log(N / size)
        e4.append({"d": d, "m": m, "N": N, "size": size, "density": size / N,
                   "G": G, "c": G / math.sqrt(math.log(N))})

data = {"e1_opposite_regime": e1, "e2_twin_sets": e2, "e3_lp_window": e3,
        "e4_sphere_scan": e4}
(OUT / "experiments.json").write_text(json.dumps(data, indent=2), encoding="utf-8")

lines = ["# Experiments 2026-11-30", "",
         "## E1 — Opposite regime (N bounded by k)", "",
         "| N | r3 | " + " | ".join(f"k={k}" for k in range(max(3, 3), 21)) + " |", "|---|---|"]
# compact: print only k=N-3..N
lines = ["# Experiments 2026-11-30", "", "## E1 — Opposite regime (k close to N)", "",
         "| N | r3(N) | r_{N-3}(N) | r_{N-2}(N) | r_{N-1}(N) | r_N(N) |", "|---:|---:|---:|---:|---:|---:|"]
for row in e1:
    n = row["N"]
    def g(k):
        return row.get(f"k={k}", "—")
    lines.append(f"| {n} | {row['r3']} | {g(n-3)} | {g(n-2)} | {g(n-1)} | {g(n)} |")
lines += ["", "## E2 — Twin sets (mutual blindness)", "", "| N | twin | 2·r3 | gap |", "|---:|---:|---:|---:|"]
for row in e2:
    gap = (row["2r3"] - row["twin"]) if row["twin"] is not None and row["2r3"] is not None else "—"
    lines.append(f"| {row['N']} | {row['twin']} | {row['2r3']} | {gap} |")
lines += ["", "## E3 — LP + sliding-window constraints", "", "| N | LP+window | r3 | gap |", "|---:|---:|---:|---:|"]
for row in e3:
    gap = (row["lp_window"] - row["r3"]) if row["r3"] is not None else "—"
    lines.append(f"| {row['N']} | {row['lp_window']:.3f} | {row['r3']} | {gap} |")
lines += ["", "## E4 — Behrend sphere scan (ripple / variational constant)", "",
          "Lowest c = G/sqrt(ln N) rows:", "", "| d | m | N | size | density | G | c |", "|---:|---:|---:|---:|---:|---:|---:|"]
for row in sorted(e4, key=lambda r: r["c"])[:20]:
    lines.append(f"| {row['d']} | {row['m']} | {row['N']} | {row['size']} | {row['density']:.4g} | {row['G']:.4f} | {row['c']:.4f} |")
(OUT / "experiments.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(json.dumps({"e1": len(e1), "e2": len(e2), "e3": len(e3), "e4": len(e4),
                  "twin_24": e2[-1], "lp_30": e3[-1],
                  "best_c": min(e4, key=lambda r: r["c"]) if e4 else None}, indent=2))
