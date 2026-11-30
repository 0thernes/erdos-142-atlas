"""Full-range seed sweep for the 3-AP annealer baseline.

Runs 3 fixed seeds per length N=20..40 with the unchanged annealer settings
(40 restarts, 30,000 updates, penalty 2.5), checks every witness directly,
and writes lab/tsotchke_fit/seed_sweep_full.json.
"""
from __future__ import annotations

import json
import platform
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import run_fit

SEEDS = (20261201, 20261202, 20261203)
N_RANGE = range(20, 41)
RESTARTS = 40
STEPS = 30_000
PENALTY = 2.5


def direct_check(n: int, witness: list[int]) -> bool:
    sites = set(witness)
    return (len(witness) == len(sites)
            and all(isinstance(x, int) and 0 <= x < n for x in sites)
            and all(a + d not in sites or a + 2 * d not in sites
                    for a in sites for d in range(1, (n - 1 - a) // 2 + 1)))


def trial(args: tuple[int, int]) -> dict:
    n, seed = args
    run_fit.random.seed(seed)
    result = run_fit.anneal(n, restarts=RESTARTS, steps=STEPS, lam=PENALTY)
    size, witness = result["best"], result["witness"]
    return {"n": n, "seed": seed, "size": size,
            "ap_free": direct_check(n, witness), "witness": witness}


def main() -> None:
    known = run_fit.known_r3()
    tasks = [(n, seed) for n in N_RANGE for seed in SEEDS]
    with ProcessPoolExecutor(max_workers=8) as pool:
        rows = list(pool.map(trial, tasks))
    summary = []
    for n in N_RANGE:
        sizes = [r["size"] for r in rows if r["n"] == n]
        summary.append({"n": n, "known_optimum": known[n], "trial_sizes": sizes,
                        "exact_hits": sizes.count(known[n]), "trial_count": len(sizes),
                        "all_ap_free": all(r["ap_free"] for r in rows if r["n"] == n)})
    out = {
        "python": platform.python_version(),
        "parameters_per_trial": {"restarts": RESTARTS, "steps_per_restart": STEPS,
                                 "penalty": PENALTY, "seeds": list(SEEDS)},
        "summary": summary,
        "trials": rows,
        "note": "3 seeds per N, N=20..40; every witness checked directly.",
    }
    path = Path(__file__).with_name("seed_sweep_full.json")
    path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    hits = sum(s["exact_hits"] for s in summary)
    total = sum(s["trial_count"] for s in summary)
    print(f"{hits}/{total} exact hits over {len(summary)} lengths; wrote {path.name}")


if __name__ == "__main__":
    main()
