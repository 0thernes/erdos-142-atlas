"""Exact density of binary words avoiding k-APs with step at most D."""

import argparse
import json
from fractions import Fraction
from pathlib import Path


DEFAULT_CASES = {3: 13, 4: 6, 5: 5}
RESULTS = Path(__file__).with_name("certificates.json")


def build_graph(k, steps):
    width = (k - 1) * max(steps)
    mask = (1 << width) - 1
    forbidden = [
        sum(1 << (j * d - 1) for j in range(1, k))
        for d in steps
    ]
    states = [0]
    indices = {0: 0}
    incoming = [[]]
    for source, state in enumerate(states):
        for bit in (0, 1):
            if bit and any(state & f == f for f in forbidden):
                continue
            next_state = ((state << 1) | bit) & mask
            if next_state not in indices:
                indices[next_state] = len(states)
                states.append(next_state)
                incoming.append([])
            incoming[indices[next_state]].append(source)
    return states, incoming


def best_incoming(scores, predecessors):
    if len(predecessors) == 1:
        return scores[predecessors[0]]
    return max(scores[predecessors[0]], scores[predecessors[1]])


def find_density(states, incoming):
    # F_t(v) is the best weight of a walk of exactly t steps ending at v
    # with arbitrary initial vertex. A normalized repeat gives an exact rate.
    scores = [0] * len(states)
    seen = {}
    step = 0
    while True:
        baseline = min(scores)
        spread = max(scores) - baseline
        normalized = (s - baseline for s in scores)
        signature = bytes(normalized) if spread < 256 else tuple(normalized)
        if signature in seen:
            last_step, last_baseline = seen[signature]
            return Fraction(baseline - last_baseline, step - last_step)
        seen[signature] = (step, baseline)
        scores = [
            best_incoming(scores, preds) + (state & 1)
            for state, preds in zip(states, incoming)
        ]
        step += 1


def get_potential(states, incoming, ratio):
    # Longest walk with arbitrary endpoints after subtracting the candidate
    # cycle mean. The zero-length walk is always permitted.
    scores = [0] * len(states)
    p, q = ratio.numerator, ratio.denominator
    for iteration in range(len(states) + 1):
        next_scores = [
            max(0, best_incoming(scores, preds) + q * (state & 1) - p)
            for state, preds in zip(states, incoming)
        ]
        if next_scores == scores:
            return scores, iteration
        scores = next_scores
    raise ValueError("positive cycle at the proposed density")


def tight_cycle(states, incoming, potential, ratio):
    # A directed cycle in the tight subgraph attains equality. Strip
    # vertices with no tight successor to leave paths that can reach cycles.
    tight = [[] for _ in states]
    back = [[] for _ in states]
    for target, preds in enumerate(incoming):
        weight = ratio.denominator * (states[target] & 1) - ratio.numerator
        for source in preds:
            if potential[source] + weight == potential[target]:
                tight[source].append(target)
                back[target].append(source)
    live_degree = list(map(len, tight))
    sinks = [u for u, degree in enumerate(live_degree) if degree == 0]
    for target in sinks:
        for source in back[target]:
            live_degree[source] -= 1
            if live_degree[source] == 0:
                sinks.append(source)
    current = next(u for u, degree in enumerate(live_degree) if degree)
    seen = {}
    path = []
    while current not in seen:
        seen[current] = len(path)
        path.append(current)
        current = next(v for v in tight[current] if live_degree[v])
    word = "".join(str(states[i] & 1) for i in path[seen[current]:])
    return min(word[i:] + word[:i] for i in range(len(word)))


def first_progression(word, k):
    # Complete search over the period. A nonempty periodic word always
    # has a k-AP of step equal to its period.
    for d in range(1, len(word) + 1):
        for start in range(len(word)):
            if all(word[(start + j * d) % len(word)] == "1" for j in range(k)):
                return start, d
    raise ValueError("witness is empty")


def word_avoids(word, k, steps):
    return all(
        any(word[(start + j * d) % len(word)] == "0" for j in range(k))
        for d in steps for start in range(len(word))
    )


def compute(k, cutoff, steps=None):
    steps = tuple(range(1, cutoff + 1)) if steps is None else steps
    states, incoming = build_graph(k, steps)
    ratio = find_density(states, incoming)
    potential, iterations = get_potential(states, incoming, ratio)
    word = tight_cycle(states, incoming, potential, ratio)
    start, step = first_progression(word, k)
    if not word_avoids(word, k, steps) or Fraction(word.count("1"), len(word)) != ratio:
        raise ValueError("invalid periodic witness")
    return {
        "k": k,
        "cutoff": cutoff,
        "vertices": len(states),
        "edges": sum(map(len, incoming)),
        "density": str(ratio),
        "periodic_word": word,
        "first_progression": {"start_mod_period": start, "positive_step": step},
        "potential_iterations": iterations,
        "prefix_excess_numerator": max(potential) - potential[0],
    }


def check(record, steps=None):
    # Independent graph implementation: grow actual binary strings and test
    # the last k letters at each candidate spacing. Potentials are recomputed
    # by forward edge relaxation, without using the maximization routines.
    k, cutoff = record["k"], record["cutoff"]
    steps = tuple(range(1, cutoff + 1)) if steps is None else steps
    width = (k - 1) * cutoff
    zero = "0" * width
    states = [zero]
    edges = []
    indices = {zero: 0}
    for source, history in enumerate(states):
        for bit in "01":
            extended = history + bit
            invalid = any(
                all(extended[-1 - i * d] == "1" for i in range(k))
                for d in steps
            )
            if invalid:
                continue
            dest = extended[1:]
            if dest not in indices:
                indices[dest] = len(states)
                states.append(dest)
            edges.append((source, indices[dest], int(bit)))
    ratio = Fraction(record["density"])
    p, q = ratio.numerator, ratio.denominator
    h = [0] * len(states)
    for _ in range(record["potential_iterations"]):
        fresh = h.copy()
        for u, v, b in edges:
            fresh[v] = max(fresh[v], h[u] + q * b - p)
        h = fresh
    word = record["periodic_word"]
    start, step = first_progression(word, k)
    valid = (
        len(states) == record["vertices"]
        and len(edges) == record["edges"]
        and all(h[v] >= h[u] + q * b - p for u, v, b in edges)
        and max(h) - h[0] == record["prefix_excess_numerator"]
        and Fraction(word.count("1"), len(word)) == ratio
        and word_avoids(word, k, steps)
        and record["first_progression"] == {"start_mod_period": start, "positive_step": step}
    )
    if not valid:
        raise ValueError(f"invalid certificate for k={k}, cutoff={cutoff}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("generate", "verify", "case"))
    parser.add_argument("--k", type=int)
    parser.add_argument("--cutoff", type=int)
    options = parser.parse_args()
    if options.operation == "case":
        if options.k is None or options.k < 3 or options.cutoff is None or options.cutoff < 1:
            parser.error("case requires --k >= 3 and --cutoff >= 1")
        record = compute(options.k, options.cutoff)
        check(record)
        print(json.dumps(record, indent=2))
        return
    if options.operation == "generate":
        records = []
        for k, largest in DEFAULT_CASES.items():
            for cutoff in range(1, largest + 1):
                record = compute(k, cutoff)
                records.append(record)
                print(k, cutoff, record["density"], record["vertices"], flush=True)
        RESULTS.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
    else:
        records = json.loads(RESULTS.read_text(encoding="utf-8"))
        expected = [(k, d) for k, largest in DEFAULT_CASES.items() for d in range(1, largest + 1)]
        if [(r["k"], r["cutoff"]) for r in records] != expected:
            raise ValueError("unexpected set of cases")
        for record in records:
            check(record)
        print(f"Verified all {len(records)} certificates.")


if __name__ == "__main__":
    main()
