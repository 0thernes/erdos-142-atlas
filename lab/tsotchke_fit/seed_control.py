"""Eight full-budget, separately seeded trials of run_fit's existing 3-AP annealer.

Run from the repository root with `python -B lab/tsotchke_fit/seed_control.py`.
Each process reseeds the original module's RNG immediately before each call.
For each of N=36,37 the four explicit seeds below are fixed before execution.
Each trial uses the unchanged 40 restarts, 30,000 updates and penalty 2.5.
The witness check tests differences directly without the annealer's AP generator.
A separate increasing-set search proves both exact benchmarks locally.
These eight outcomes measure seed sensitivity at two lengths only.
"""
import hashlib
import json
import platform
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import run_fit


SEEDS = {36: (36001, 36002, 36003, 36004), 37: (37001, 37002, 37003, 37004)}
RESTARTS = 40
STEPS = 30_000
PENALTY = 2.5


def direct_check(n, witness):
    sites = set(witness)
    return (len(witness) == len(sites)
            and all(isinstance(x, int) and 0 <= x < n for x in sites)
            and all(a+d not in sites or a+2*d not in sites
                    for a in sites for d in range(1, (n-1-a)//2+1)))


def first_witness(n, target):
    """Select increasing sites. Adding b after a forbids the future site 2b-a."""
    def search(chosen, available, reflected):
        needed = target-len(chosen)
        if needed == 0:
            return chosen
        while available.bit_count() >= needed:
            bit = available & -available
            available ^= bit
            b = bit.bit_length()-1
            # Bit n-1-a in reflected moves to bit 2*b-a.
            shift = 2*b-(n-1)
            forbidden = reflected << shift if shift >= 0 else reflected >> -shift
            witness = search(chosen+[b], available & ~forbidden,
                             reflected | (1 << (n-1-b)))
            if witness is not None:
                return witness
        return None
    return search([], (1 << n)-1, 0)


def trial(args):
    n, seed = args
    run_fit.random.seed(seed)
    result = run_fit.anneal(n, restarts=RESTARTS, steps=STEPS, lam=PENALTY)
    size, witness = result["best"], result["witness"]
    if size != len(witness) or not direct_check(n, witness):
        raise ValueError(f"Invalid annealing witness at {n=} {seed=}")
    return {"n": n, "seed": seed, "size": size, "witness_zero_based": witness,
            "independent_3ap_check": True}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    root = run_fit.ROOT
    baseline_source = root / "lab/tsotchke_fit/run_fit.py"
    data_file = root / "lab/out/results.json"
    baseline_file = root / "lab/out/tsotchke_fit.json"
    baseline_rows = json.loads(baseline_file.read_text(encoding="utf-8"))["anneal"]
    known = run_fit.known_r3()
    tasks = [(n, seed) for n, seeds in SEEDS.items() for seed in seeds]
    with ProcessPoolExecutor(max_workers=4) as pool:
        rows = list(pool.map(trial, tasks))

    # The N=36 witness also works at 37. Nonexistence at 37 implies
    # nonexistence at 36, since [36] is contained in [37].
    exact_witness = first_witness(36, 14)
    if (exact_witness is None or not direct_check(36, exact_witness)
            or first_witness(37, 15) is not None or known[36] != 14 or known[37] != 14):
        raise ValueError("Independent exact benchmark disagrees with the stored one")
    summary = []
    for n in SEEDS:
        baseline = next(r for r in baseline_rows if r["n"] == n)
        if not direct_check(n, baseline["witness"]) or len(baseline["witness"]) != baseline["best"]:
            raise ValueError("Baseline witness failed independent check")
        sizes = [row["size"] for row in rows if row["n"] == n]
        summary.append({"n": n, "known_optimum": known[n], "baseline_size": baseline["best"],
                        "trial_sizes": sizes, "exact_hits": sizes.count(known[n]),
                        "trial_count": len(sizes)})
    report = {
        "python": platform.python_version(),
        "sha256": {str(path.relative_to(root).as_posix()): sha256(path) for path in
                   (Path(__file__).resolve(), baseline_source, data_file, baseline_file)},
        "parameters_per_trial": {"restarts": RESTARTS, "steps_per_restart": STEPS,
                                 "penalty": PENALTY, "update_proposals": RESTARTS*STEPS},
        "benchmark_check": {"witness_at_36_zero_based": exact_witness,
                            "size_15_absent_at_37": True},
        "summary": summary, "trials": rows,
    }
    out = Path(__file__).with_name("seed_control.json")
    out.write_bytes((json.dumps(report, indent=2)+"\n").encode("utf-8"))
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
