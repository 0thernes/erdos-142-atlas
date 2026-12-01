"""Replay the one-layer Moonlab WASM comparison in the Tsotchke appendix."""
import argparse
import cmath
import hashlib
import itertools
import json
import math
import subprocess
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = "cd3b2347e3739327548708073d7e4ac710cc6a6c"
HASHES = {
    "moonlab.js": "40d9ba95c0de395c43dbeaf4ee88e44f48abd4020d0cbe0bbd42aff9074e528a",
    "moonlab.wasm": "96eadbd927e77dbb6d2d6155c43f6440a8030a226b91c5b17d90ff890cfd0950",
}


def costs(n):
    triples = [set(row) for row in itertools.combinations(range(1, n + 1), 3)
               if row[1] - row[0] == row[2] - row[1]]
    values = []
    best = -1
    maximizers = []
    for mask in range(2 ** n):
        sites = {j + 1 for j in range(n) if mask & (1 << j)}
        violations = sum(edge <= sites for edge in triples)
        values.append(len(sites) - 2 * violations)
        if violations == 0 and len(sites) >= best:
            if len(sites) > best:
                maximizers.clear()
            maximizers.append(mask)
            best = len(sites)
    if best != max(values) or set(maximizers) != {mask for mask, score in enumerate(values) if score == best}:
        raise ValueError(f"Score maximizers differ from extremal progression-free subsets at N={n}")
    return values, maximizers


def state_reference(values, gamma, beta):
    size = len(values)
    state = [cmath.exp(-1j * gamma * score) / math.sqrt(size) for score in values]
    c, s = math.cos(beta), -1j * math.sin(beta)
    stride = 1
    while stride < size:
        for start in range(0, size, 2 * stride):
            for i in range(start, start + stride):
                a, b = state[i], state[i + stride]
                state[i], state[i + stride] = c * a + s * b, s * a + c * b
        stride *= 2
    return state


def moon(bundle, n, gamma, beta, mode):
    raw = subprocess.check_output(["node", str(HERE / "circuit.cjs"), str(bundle),
                                   str(n), str(gamma), str(beta), mode], timeout=45)
    parsed = json.loads(raw)
    entries = parsed["amplitudes"]
    if len(entries) != 2 * (2 ** n) or not all(math.isfinite(value) for value in entries):
        raise ValueError(f"Invalid statevector at N={n}")
    return [complex(re, im) for re, im in zip(entries[::2], entries[1::2])], parsed["counts"]


def law(state):
    return [abs(x) ** 2 for x in state]


def mean(values, probabilities):
    return sum(x * p for x, p in zip(values, probabilities))


def greedy_control(n, opt):
    """Exact distribution for random insertion order and accepting feasible additions."""
    probability = {0: Fraction(1)}
    best_probability = Fraction(0)
    expected_size = Fraction(0)
    terminal_mass = Fraction(0)
    for mask in range(2 ** n):
        if mask not in probability:
            continue
        occupied = {q for q in range(n) if mask & (1 << q)}
        choices = []
        for q in set(range(n)) - occupied:
            # q can occupy the middle or either end of a forbidden progression.
            forbidden = any(2 * q == a + b or q == 2 * a - b or q == 2 * b - a
                            for a, b in itertools.combinations(occupied, 2))
            if not forbidden:
                choices.append(mask | (1 << q))
        mass = probability[mask]
        if choices:
            for successor in choices:
                probability[successor] = probability.get(successor, Fraction(0)) + mass / len(choices)
        else:
            terminal_mass += mass
            expected_size += len(occupied) * mass
            if len(occupied) == opt:
                best_probability += mass
    if terminal_mass != 1:
        raise ValueError(f"Greedy distribution has total mass {terminal_mass}")
    return {"opt_probability": float(best_probability), "exact_probability": str(best_probability),
            "mean_size": float(expected_size), "exact_mean_size": str(expected_size)}


def run(bundle):
    hashes = {name: hashlib.sha256((bundle / name).read_bytes()).hexdigest() for name in HASHES}
    if hashes != HASHES:
        raise ValueError(f"Moonlab artifact digests differ from revision {BASE}: {hashes}")
    training_cost, _ = costs(8)
    angles = [(i * math.pi / 16, j * math.pi / 16)
              for i in range(1, 17) for j in range(1, 16)]
    scores = [mean(training_cost, law(state_reference(training_cost, *pair))) for pair in angles]
    highest = max(scores)
    # The first and fifteenth gamma grid points attain the same training optimum
    # to floating precision. Use the earliest grid pair within the stated tolerance.
    gamma, beta = next(pair for pair, score in zip(angles, scores) if highest - score <= 1e-12)
    rows = []
    for n in (8, 9, 10):
        values, solutions = costs(n)
        reference = state_reference(values, gamma, beta)
        actual, counts = moon(bundle, n, gamma, beta, "full")
        probabilities = law(actual)
        diff = max(abs(a - b) for a, b in zip(law(reference), probabilities))
        fidelity = abs(sum(a.conjugate() * b for a, b in zip(reference, actual))) ** 2
        if abs(sum(probabilities) - 1) >= 1e-11 or diff >= 1e-12 or abs(fidelity - 1) >= 1e-10:
            raise ValueError(f"Circuit and independent statevector differ at N={n}")
        row = {"N": n, "exact_r3": max(values), "n_optima": len(solutions),
               "uniform_opt_probability": len(solutions) / 2 ** n,
               "circuit_opt_probability": sum(probabilities[j] for j in solutions),
               "uniform_mean_score": sum(values) / len(values),
               "circuit_mean_score": mean(values, probabilities), "fidelity": fidelity,
               "max_probability_error": diff, "gates": counts}
        row["random_order_greedy"] = greedy_control(n, max(values))
        if n == 8:
            altered, _ = moon(bundle, n, gamma, beta, "omit-first")
            error = max(abs(a - b) for a, b in zip(law(reference), law(altered)))
            if error <= 1e-5:
                raise ValueError("Negative control failed to detect an omitted triple")
            row["omit_first_triple_probability_error"] = error
        rows.append(row)
    return {"upstream": BASE, "hashes": hashes, "angle_grid_n8": len(angles),
            "gamma": gamma, "beta": beta, "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="directory containing the pinned moonlab.js and moonlab.wasm")
    print(json.dumps(run(parser.parse_args().bundle.resolve()), indent=2, allow_nan=False))
