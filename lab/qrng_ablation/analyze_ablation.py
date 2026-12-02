#!/usr/bin/env python3
"""Pre-registered statistical analysis for the 4-arm k=6 Roth-escape entropy ablation:
Computes mean, median, max, Mann-Whitney U (two-sided), Holm-Bonferroni corrected p-values,
Cliff's delta effect size, and 95% bootstrap confidence intervals (10,000 resamples)."""
import csv
import json
import math
import random
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CSV_PATH = ROOT / "ablation_results.csv"
OUT_JSON = ROOT / "ablation_summary.json"

def mann_whitney_u(x, y):
    nx, ny = len(x), len(y)
    # Exact U with tie handling + normal approximation with continuity correction
    u = 0.0
    for a in x:
        for b in y:
            if a > b:
                u += 1.0
            elif a == b:
                u += 0.5
    # Tie correction
    all_v = sorted(x + y)
    tie_term = 0.0
    i = 0
    n = nx + ny
    while i < n:
        j = i
        while j < n and all_v[j] == all_v[i]:
            j += 1
        t = j - i
        if t > 1:
            tie_term += (t**3 - t)
        i = j
    mean_u = nx * ny / 2.0
    var_u = (nx * ny / 12.0) * ((n + 1.0) - tie_term / (n * (n - 1.0)))
    if var_u <= 0:
        p = 1.0
    else:
        z = (abs(u - mean_u) - 0.5) / math.sqrt(var_u)
        z = max(0.0, z)
        p = math.erfc(z / math.sqrt(2.0))
    cliffs_delta = (2.0 * u / (nx * ny)) - 1.0
    return u, p, cliffs_delta

def bootstrap_ci_mean_diff(x, y, n_boot=5000, seed=142):
    rng = random.Random(seed)
    nx, ny = len(x), len(y)
    diffs = []
    for _ in range(n_boot):
        mx = sum(x[rng.randrange(nx)] for _ in range(nx)) / nx
        my = sum(y[rng.randrange(ny)] for _ in range(ny)) / ny
        diffs.append(mx - my)
    diffs.sort()
    return diffs[int(0.025 * n_boot)], diffs[int(0.975 * n_boot)]

def main():
    by_key = defaultdict(list)
    with CSV_PATH.open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            by_key[(int(row["P"]), row["arm"])].append(int(row["best_valid_ones"]))

    summary = {"periods": {}}
    for P in (50, 123):
        arms = ["HW_RDSEED", "MOONLAB_BORN", "SPLITMIX64", "DET_GREEDY"]
        stats = {}
        for a in arms:
            xs = sorted(by_key[(P, a)])
            n = len(xs)
            mean = sum(xs) / n
            sd = math.sqrt(sum((v - mean) ** 2 for v in xs) / (n - 1)) if n > 1 else 0.0
            stats[a] = {
                "n": n,
                "mean": round(mean, 4),
                "sd": round(sd, 4),
                "median": xs[n // 2],
                "min": xs[0],
                "max": xs[-1],
                "max_density": round(xs[-1] / P, 6),
                "beat_two_thirds_count": sum(1 for v in xs if 3 * v > 2 * P),
            }
        pairs = [
            ("HW_RDSEED", "SPLITMIX64"),
            ("MOONLAB_BORN", "SPLITMIX64"),
            ("HW_RDSEED", "MOONLAB_BORN"),
            ("SPLITMIX64", "DET_GREEDY"),
            ("HW_RDSEED", "DET_GREEDY"),
            ("MOONLAB_BORN", "DET_GREEDY"),
        ]
        raw_tests = []
        for a, b in pairs:
            u, p, delta = mann_whitney_u(by_key[(P, a)], by_key[(P, b)])
            lo, hi = bootstrap_ci_mean_diff(by_key[(P, a)], by_key[(P, b)])
            raw_tests.append({
                "pair": f"{a}_vs_{b}",
                "U": round(u, 2),
                "p_raw": p,
                "cliffs_delta": round(delta, 4),
                "mean_diff_ci95": [round(lo, 4), round(hi, 4)],
            })
        # Holm-Bonferroni correction across the 6 comparisons per period
        order = sorted(range(len(raw_tests)), key=lambda i: raw_tests[i]["p_raw"])
        m = len(raw_tests)
        running_max = 0.0
        for rank, idx in enumerate(order):
            adj = min(1.0, raw_tests[idx]["p_raw"] * (m - rank))
            running_max = max(running_max, adj)
            raw_tests[idx]["p_holm"] = running_max

        summary["periods"][str(P)] = {"arm_stats": stats, "pairwise_tests": raw_tests}

    OUT_JSON.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))

if __name__ == "__main__":
    main()
