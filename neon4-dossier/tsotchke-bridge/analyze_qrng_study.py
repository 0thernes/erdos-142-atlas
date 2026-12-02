#!/usr/bin/env python3
"""Pre-registered statistical analysis (Kruskal-Wallis, pairwise Mann-Whitney U with Holm-Bonferroni,
Cliff's delta effect size, 10,000-resample bootstrap 95% CIs) for the controlled QRNG vs PRNG study."""
from __future__ import annotations

import csv
import json
from itertools import combinations
from pathlib import Path
import numpy as np
from scipy import stats

ROOT = Path(__file__).resolve().parents[2]
CSV_PATH = ROOT / "neon4-dossier/tsotchke-bridge/results/qrng_controlled_study.csv"
OUT_PATH = ROOT / "neon4-dossier/tsotchke-bridge/results/qrng_controlled_study_summary.json"


def cliffs_delta(x: np.ndarray, y: np.ndarray) -> float:
    gt = np.sum(x[:, None] > y[None, :])
    lt = np.sum(x[:, None] < y[None, :])
    return float((gt - lt) / (len(x) * len(y)))


def bootstrap_mean_ci(x: np.ndarray, n_boot: int = 10000, seed: int = 20261202) -> tuple[float, float]:
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(x), size=(n_boot, len(x)))
    means = np.mean(x[idx], axis=1)
    lo, hi = np.percentile(means, [2.5, 97.5])
    return float(lo), float(hi)


def analyze_metric(by_src: dict[str, np.ndarray], metric_name: str, exact_opt: int) -> dict:
    sources = list(by_src.keys())
    kw_stat, kw_p = stats.kruskal(*[by_src[s] for s in sources])
    summary = {}
    for s in sources:
        arr = by_src[s]
        lo, hi = bootstrap_mean_ci(arr)
        summary[s] = {
            "n": int(len(arr)),
            "mean": float(np.mean(arr)),
            "std": float(np.std(arr, ddof=1)),
            "median": float(np.median(arr)),
            "min": int(np.min(arr)),
            "max": int(np.max(arr)),
            "hit_exact_opt": int(np.sum(arr == exact_opt)),
            "bootstrap_95ci": [lo, hi],
        }
    pairs = []
    raw_ps = []
    for a, b in combinations(sources, 2):
        u_stat, p_val = stats.mannwhitneyu(by_src[a], by_src[b], alternative="two-sided")
        pairs.append({
            "pair": f"{a}_vs_{b}",
            "U": float(u_stat),
            "p_raw": float(p_val),
            "cliffs_delta": cliffs_delta(by_src[a], by_src[b]),
        })
        raw_ps.append(p_val)
    # Holm-Bonferroni FWER correction
    order = np.argsort(raw_ps)
    m = len(raw_ps)
    prev_adj = 0.0
    for rank, idx in enumerate(order):
        adj = min(1.0, max(prev_adj, raw_ps[idx] * (m - rank)))
        pairs[idx]["p_holm"] = float(adj)
        pairs[idx]["reject_alpha_0p05"] = bool(adj < 0.05)
        prev_adj = adj
    any_sig = any(p["reject_alpha_0p05"] for p in pairs)
    return {
        "metric": metric_name,
        "exact_optimum": exact_opt,
        "kruskal_wallis_H": float(kw_stat),
        "kruskal_wallis_p": float(kw_p),
        "any_holm_significant_0p05": any_sig,
        "verdict": "NULL_HELD_NO_ENTROPY_ADVANTAGE" if not any_sig else "SIGNIFICANT_DIFFERENCE_DETECTED",
        "sources": summary,
        "pairwise_mann_whitney_holm": pairs,
    }


def main() -> int:
    rows = list(csv.DictReader(CSV_PATH.open(encoding="utf-8")))
    sources = ["HW_RDSEED", "MOONLAB_BORN", "SPLITMIX64", "XOSHIRO256PP"]
    ap3 = {s: np.array([int(r["ap3_N64_best"]) for r in rows if r["source"] == s]) for s in sources}
    ag35 = {s: np.array([int(r["ag35_best"]) for r in rows if r["source"] == s]) for s in sources}
    retries = sum(int(r["rdseed_retries"]) for r in rows if r["source"] == "HW_RDSEED")
    res = {
        "study": "TS-12 Pre-Registered Controlled Hardware RDSEED & Moonlab Born-Rule vs Classical PRNG Study",
        "trials_per_source": len(ap3["HW_RDSEED"]),
        "steps_per_trial": 8000,
        "total_hw_rdseed_retries": retries,
        "epistemic_tag": "numerical_approximation (statistical hypothesis test; exact integer scores)",
        "ap3_N64": analyze_metric(ap3, "3-AP-free on [0, 64)", 20),
        "ag35_4ap": analyze_metric(ag35, "4-AP-free cap in AG(3, 5)", 42),
    }
    OUT_PATH.write_text(json.dumps(res, indent=2), encoding="utf-8")
    for k in ("ap3_N64", "ag35_4ap"):
        m = res[k]
        print(f"=== {m['metric']} (exact={m['exact_optimum']}) | KW H={m['kruskal_wallis_H']:.4f}, p={m['kruskal_wallis_p']:.4f} | {m['verdict']} ===")
        for s, st in m["sources"].items():
            print(f"  {s:14s}: mean={st['mean']:.3f} +/- {st['std']:.3f}  95%CI=[{st['bootstrap_95ci'][0]:.3f}, {st['bootstrap_95ci'][1]:.3f}]  max={st['max']} (hits={st['hit_exact_opt']})")
        for p in m["pairwise_mann_whitney_holm"]:
            print(f"    {p['pair']:28s}: p_raw={p['p_raw']:.4f} p_holm={p['p_holm']:.4f} delta={p['cliffs_delta']:+.4f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
