#!/usr/bin/env python3
"""Two experiments fitted from the tsotchke stack.

1. Classical simulated annealing for max 3-AP-free subsets (the Moonlab /
   quantum-quake annealing pattern; independent Python reimplementation,
   not the Moonlab binary).
2. Lee-Yang zero scaling from Neon's exact partition-function rows
   (the spin_based_neural_network / PIMC statistical-mechanics pattern).

Both are finite experiments. Neither claims an asymptotic.
"""
from __future__ import annotations

import json
import math
import random
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
OUT = ROOT / "lab" / "out"
OUT.mkdir(parents=True, exist_ok=True)
random.seed(20261201)


def aps(n: int) -> list[tuple[int, int, int]]:
    return [(a, (a + c) // 2, c) for a in range(n) for c in range(a + 2, n, 2)
            if (a + c) % 2 == 0 and a < (a + c) // 2 < c]


def anneal(n: int, restarts: int = 40, steps: int = 30000, lam: float = 2.5) -> dict:
    ap_list = aps(n)
    by_site: list[list[tuple[int, int, int]]] = [[] for _ in range(n)]
    for t in ap_list:
        for v in t:
            by_site[v].append(t)
    best = 0
    best_set: list[int] = []
    for _ in range(restarts):
        x = [1 if random.random() < 0.30 else 0 for _ in range(n)]
        # repair any violation by dropping a random site of the triple
        for t in ap_list:
            if all(x[v] for v in t):
                x[random.choice(t)] = 0
        size = sum(x)
        for step in range(steps):
            temp = 2.0 * (0.01 / 2.0) ** (step / steps)
            i = random.randrange(n)
            delta = -1 if x[i] == 0 else 1
            pen = 0
            for (a, b, c) in by_site[i]:
                others = [v for v in (a, b, c) if v != i]
                if x[others[0]] and x[others[1]]:
                    pen += lam if x[i] == 0 else -lam
            delta_e = delta + pen
            if delta_e <= 0 or random.random() < math.exp(-delta_e / temp):
                x[i] ^= 1
                size += delta
        # greedy repair, then greedy fill
        for t in ap_list:
            if all(x[v] for v in t):
                x[random.choice(t)] = 0
        size = sum(x)
        for i in range(n):
            if x[i]:
                continue
            if not any(all(x[v] for v in t if v != i) for t in by_site[i]):
                x[i] = 1
                size += 1
        if size > best:
            best = size
            best_set = [i for i, v in enumerate(x) if v]
    return {"n": n, "best": best, "witness": best_set,
            "ap_free": all(not all(v in best_set for v in t) for t in ap_list)}


def known_r3() -> dict[int, int]:
    d = json.loads((ROOT / "lab" / "out" / "results.json").read_text(encoding="utf-8"))
    rec = sorted((r["N"], r["value"]) for r in d["exact"]["3"]["records"])
    ns = [n for n, _ in rec]
    vs = [v for _, v in rec]
    import bisect
    return {n: vs[bisect.bisect_right(ns, n) - 1] for n in range(1, 213)}


def lee_yang() -> list[dict]:
    d = json.loads((ROOT / "neon4-dossier" / "lab" / "results" /
                    "probe_spinglass_fourier_games.json").read_text(encoding="utf-8"))
    rows = d["P2A_partition_lee_yang"]["rows"]
    return [{"n": r["n"], "min_dist": r["min_dist_pos_real_numerical"],
             "max_cv": r["max_specific_heat_numerical"], "beta_cv": r["beta_at_max_cv_numerical"]}
            for r in rows if r["n"] >= 4]


def fit_loglog(xs: list[float], ys: list[float]) -> dict:
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    n = len(lx)
    mx = sum(lx) / n
    my = sum(ly) / n
    sxx = sum((x - mx) ** 2 for x in lx)
    sxy = sum((x - mx) * (y - my) for x, y in zip(lx, ly))
    a = sxy / sxx
    b = my - a * mx
    ss = sum((y - my) ** 2 for y in ly)
    sr = sum((y - (b + a * x)) ** 2 for x, y in zip(lx, ly))
    return {"slope": a, "intercept": b, "r2": 1 - sr / ss}


if __name__ == "__main__":
    r3 = known_r3()
    anneal_rows = []
    for n in range(20, 41):
        row = anneal(n)
        row["known_r3"] = r3[n]
        row["match"] = row["best"] == r3[n]
        anneal_rows.append(row)
        print(f"N={n:2d} anneal={row['best']:2d} r3={r3[n]:2d} match={row['match']} ap_free={row['ap_free']}")

    ly = lee_yang()
    ly_fit = fit_loglog([r["n"] for r in ly], [r["min_dist"] for r in ly])
    print("Lee-Yang min-dist log-log fit:", {k: round(v, 4) for k, v in ly_fit.items()})

    out = {"anneal": anneal_rows, "lee_yang": ly, "lee_yang_fit": ly_fit,
           "note": "Annealer is an independent Python reimplementation of the Moonlab/quantum-quake annealing pattern, not the Moonlab binary. Lee-Yang rows are Neon's exact partition-function probes (N<=24)."}
    (OUT / "tsotchke_fit.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("wrote lab/out/tsotchke_fit.json")
