"""Exercise a compiled anneal_ap3 executable linked to Moonlab.

Usage: python check_anneal.py path/to/anneal_ap3[.exe]
"""

import argparse
import json
import math
from itertools import combinations
from pathlib import Path
import subprocess


def extremizers(n):
    """Enumerate subsets directly from equal spacing of triples."""
    triples = [
        (1 << a) | (1 << b) | (1 << c)
        for a, b, c in combinations(range(n), 3)
        if b - a == c - b
    ]
    legal = [
        mask for mask in range(1 << n)
        if all(mask & triple != triple for triple in triples)
    ]
    optimum = max(mask.bit_count() for mask in legal)
    return len(triples), optimum, {mask for mask in legal if mask.bit_count() == optimum}


def check(executable):
    cases = [
        (), ("5",), ("5", "50"), ("5", "50", "2", "extra"),
        ("0", "1", "1"), ("-1", "1", "1"), ("3.1", "1", "1"), ("11", "1", "1"),
        ("33", "1", "1"), ("9999999999999999999999999", "1", "1"),
        ("3", "", "1"), ("3", "nan", "1"), ("3", "inf", "1"),
        ("3", "1e9000", "1"), ("3", "1.2x", "1"), ("3", "0", "1"), ("3", "-1", "1"),
        ("3", "1", "0"), ("3", "1", "-1"), ("3", "1", "2x"), ("3", "1", "10000001"),
    ]
    for case in cases:
        result = subprocess.run([executable, *case], capture_output=True, text=True, timeout=15)
        if result.returncode != 2 or result.stdout or not result.stderr.strip():
            raise ValueError(f"invalid input {case}: exit {result.returncode}, {result.stdout!r}, {result.stderr!r}")

    # Use a short evolution at each size and replay the archived nine-qubit setting.
    schedules = [(n, 1, 2) for n in range(1, 8)] + [(5, 50, 2000)]
    for n, time, steps in schedules:
        result = subprocess.run(
            [executable, str(n), str(time), str(steps)],
            capture_output=True, text=True, timeout=120, check=True,
        )
        row = json.loads(result.stdout)
        aps, optimum, masks = extremizers(n)
        qubits = n + aps
        expected = {
            "N": n, "aps": aps, "qubits": qubits, "T": time, "steps": steps,
            "ground_energy": -optimum, "ground_degeneracy": len(masks),
            "uniform_baseline": float(format(len(masks) / 2**qubits, ".3g")),
        }
        for field, value in expected.items():
            if row[field] != value:
                raise ValueError(f"N={n} {field}: got {row[field]}, expected {value}")
        best, energy, prob = row["best_sample_energy"], row["expected_energy"], row["success_probability"]
        if not (math.isfinite(best) and best >= -optimum and math.isfinite(energy)
                and energy >= -optimum - 1e-6 and 0 <= prob <= 1):
            raise ValueError(f"N={n}: invalid sample or expectation {row}")
        if best == -optimum and row["best_bits_low"] not in masks:
            raise ValueError(f"N={n}: reported ground sample is not an extremizer: {row}")
        if (n, time, steps) == (5, 50, 2000):
            if best != -4 or not math.isclose(prob, 0.934274, rel_tol=0, abs_tol=1e-6):
                raise ValueError(f"nine-qubit archived replay differs: {row}")
    print(f"Passed {len(cases)} invalid-input checks and {len(schedules)} native simulations.")


def check_archive(executable):
    archive = Path(__file__).resolve().parents[1] / "results" / "moonlab_anneal.out"
    rows = [
        json.loads(line) for line in archive.read_text(encoding="utf-8").splitlines()
        if line.startswith("{")
    ]
    schedules = [(row["N"], row["T"], row["steps"]) for row in rows]
    if schedules != [(5, 50, 2000), (6, 50, 2000), (7, 50, 2000), (8, 10, 1000), (8, 50, 2000)]:
        raise ValueError(f"unexpected archived schedule list: {schedules}")
    for schedule, expected in zip(schedules, rows):
        result = subprocess.run(
            [executable, *map(str, schedule)],
            capture_output=True, text=True, check=True,
        )
        row = json.loads(result.stdout)
        if row != expected:
            raise ValueError(f"archive replay {schedule}: got {row}, expected {expected}")
        print(f"Reproduced archived N={schedule[0]}, T={schedule[1]}, steps={schedule[2]}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--archive", action="store_true", help="also replay the five archived runs")
    args = parser.parse_args()
    check(args.executable.resolve())
    if args.archive:
        check_archive(args.executable.resolve())
