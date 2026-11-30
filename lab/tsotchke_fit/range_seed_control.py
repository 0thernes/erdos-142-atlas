"""Compare full-budget annealer outputs against exact 3-AP maxima on [20] through [40].

Run `python -B lab/tsotchke_fit/range_seed_control.py` from the repository root.
Seeds for length n are 1000*n + 1 through 1000*n + 4. The original generator
is reset before every run. Each trial has 40 restarts of 30,000 proposals at
penalty 2.5. The existing eight trials at 36 and 37 are rerun, not pooled as
extra samples. Witnesses use positions 0 through n-1.

In the P6 saturation experiment, direct progression checks test both the
returned set and each one-point extension. The independent increasing-set
search proves each benchmark by providing a witness at the target and ruling
out the next cardinality. Outcomes describe these seeds and lengths only.
"""
import json
import platform
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from seed_control import PENALTY, RESTARTS, STEPS, direct_check, first_witness, sha256, trial
import run_fit


LENGTHS = range(20, 41)
REPLICATES = range(1, 5)
OUTPUT = Path(__file__).with_name("range_seed_control.json")


def verify_maximal(n, witness):
    if not direct_check(n, witness):
        raise ValueError(f"Invalid independent set for n={n}")
    occupied = set(witness)
    for site in range(n):
        if site not in occupied and direct_check(n, [*witness, site]):
            raise ValueError(f"Set for n={n} can be extended at site {site}")


def verify_optimum(n, expected):
    witness = first_witness(n, expected)
    if witness is None or not direct_check(n, witness):
        raise ValueError(f"No valid benchmark witness at n={n}")
    if first_witness(n, expected + 1) is not None:
        raise ValueError(f"Benchmark {expected} at n={n} is too small")
    return witness


def main():
    root = run_fit.ROOT
    historical = Path(__file__).with_name("seed_control.json")
    original = root / "lab/out/tsotchke_fit.json"
    baseline = {r["n"]: r for r in json.loads(original.read_bytes())["anneal"]}
    old_trials = {(r["n"], r["seed"]): r for r in json.loads(historical.read_bytes())["trials"]}
    tasks = [(n, 1000 * n + i) for n in LENGTHS for i in REPLICATES]
    with ProcessPoolExecutor(max_workers=4) as pool:
        rows = list(pool.map(trial, tasks))

    by_length = {n: [] for n in LENGTHS}
    for row in rows:
        n, seed = row["n"], row["seed"]
        if (n, seed) in old_trials and row != old_trials[n, seed]:
            raise ValueError(f"Historical trial failed reproduction at n={n}, seed={seed}")
        verify_maximal(n, row["witness_zero_based"])
        row["inclusion_maximal"] = True
        by_length[n].append(row["size"])
    known = run_fit.known_r3()
    summary = []
    for n in LENGTHS:
        ref = baseline[n]
        if ref["best"] != len(ref["witness"]) or ref["known_r3"] != known[n]:
            raise ValueError(f"Baseline metadata disagree at n={n}")
        verify_maximal(n, ref["witness"])
        exact_witness = verify_optimum(n, known[n])
        sizes = by_length[n]
        if any(size > known[n] for size in [ref["best"], *sizes]):
            raise ValueError(f"Recorded maximum exceeded at n={n}")
        summary.append({"n": n, "exact_optimum": known[n], "exact_witness": exact_witness,
                        "baseline": ref["best"], "trial_sizes": sizes, "hits": sizes.count(known[n])})

    inputs = [Path(__file__), historical, Path(__file__).with_name("seed_control.py"),
              Path(run_fit.__file__), root / "lab/out/results.json", original]
    report = {
        "python": platform.python_version(),
        "input_sha256": {p.resolve().relative_to(root).as_posix(): sha256(p) for p in inputs},
        "parameters": {"seed_rule": "1000*n+i, i=1..4", "restarts": RESTARTS,
                       "steps_per_restart": STEPS, "penalty": PENALTY},
        "total_trials": len(rows), "total_proposals": len(rows) * RESTARTS * STEPS,
        "exact_hits": sum(entry["hits"] for entry in summary),
        "historical_trials_reproduced": len(old_trials),
        "summary": summary, "trials": rows,
    }
    # Use an adjacent temporary file so an interrupted write preserves the prior result.
    temp = OUTPUT.with_suffix(".json.tmp")
    temp.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    temp.replace(OUTPUT)
    print(f"{report['exact_hits']} / {len(rows)} exact; {len(old_trials)} earlier trials reproduced")
    for entry in summary:
        print(entry["n"], entry["exact_optimum"], entry["trial_sizes"])


if __name__ == "__main__":
    main()

