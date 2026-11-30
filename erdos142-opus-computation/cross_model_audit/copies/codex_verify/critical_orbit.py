"""Verify all critical orbits at cutoffs 12 and 13 and a density loss at 19."""

import json
from fractions import Fraction
from itertools import groupby

from finite_range import RESULTS, build_graph, get_potential


def verify_cycles(cutoff, ratio, visit_limits):
    states, incoming = build_graph(3, tuple(range(1, cutoff + 1)))
    potential, _ = get_potential(states, incoming, ratio)
    index = {state: i for i, state in enumerate(states)}
    width = 2 * cutoff
    representative = list(range(len(states)))
    component_vertices = set()
    root_limits = {}
    cycle_edges = set()
    for word, max_visit in visit_limits.items():
        if Fraction(word.count("1"), len(word)) != ratio:
            raise ValueError("incorrect candidate density")
        cycle = [
            index[int("".join(word[(i - j) % len(word)] for j in range(width-1, -1, -1)), 2)]
            for i in range(len(word))
        ]
        for i, v in enumerate(cycle):
            if v in component_vertices:
                raise ValueError("candidate orbits are not disjoint simple cycles")
            component_vertices.add(v)
            cycle_edges.add((cycle[i-1], v))
            representative[v] = cycle[0]
        root_limits[cycle[0]] = max_visit
    # Collapse the proposed cycles. Every other tight directed cycle would
    # leave a loop or a directed cycle in the quotient, including an
    # excursion that leaves one proposed cycle and later rejoins it.
    quotient = {v: [] for v in set(representative)}
    degree = {v: 0 for v in quotient}
    weight_limit = {v: root_limits.get(v, 1) for v in quotient}
    seen_cycle_edges = set()
    tight_count = 0
    for v, sources in enumerate(incoming):
        weight = ratio.denominator * (states[v] & 1) - ratio.numerator
        for u in sources:
            slack = potential[v] - potential[u] - weight
            if slack < 0:
                raise ValueError("potential violates an upper inequality")
            if slack:
                continue
            tight_count += 1
            if (u, v) in cycle_edges:
                seen_cycle_edges.add((u, v))
                continue
            source, target = representative[u], representative[v]
            quotient[source].append(target)
            degree[target] += 1
    if seen_cycle_edges != cycle_edges:
        raise ValueError("proposed cycle uses a missing or nontight edge")
    ordered = [v for v in quotient if degree[v] == 0]
    longest = weight_limit.copy()
    for u in ordered:
        for v in quotient[u]:
            degree[v] -= 1
            longest[v] = max(longest[v], longest[u] + weight_limit[v])
            if degree[v] == 0:
                ordered.append(v)
    if len(ordered) != len(quotient):
        raise ValueError("another optimal directed cycle exists")
    print(f"At D={cutoff}, critical cycle lengths are {[len(w) for w in visit_limits]}.")
    print(f"Tight edges: {tight_count}. Acyclic quotient vertices: {len(ordered)}.")
    return max(longest.values())


def main():
    records = json.loads(RESULTS.read_text())
    word = next(r["periodic_word"] for r in records if (r["k"], r["cutoff"]) == (3, 12))
    if len(word) != 177:
        raise ValueError("incorrect (3,12) witness length")
    verify_cycles(12, Fraction(56, 177), {word: 1})
    # Step 13 permutes the 177 residues in one cycle. Start at a zero
    # to avoid cutting an occupied run across the ordering boundary.
    zero = word.index("0")
    by_step = [word[(zero + 13*i) % len(word)] for i in range(len(word))]
    runs = [len(list(group)) for bit, group in groupby(by_step) if bit == "1"]
    long_runs = sorted(n for n in runs if n >= 3)
    starts = sum(n - 2 for n in long_runs)
    deletions = sum(n // 3 for n in runs)
    if (long_runs, starts, deletions) != ([3]*6 + [4]*2, 10, 8):
        raise ValueError("incorrect step-13 repair statistics")
    print(f"Step 13 has {starts} AP starts. The minimum periodic deletion repair costs {deletions} ones.")
    # Raff and Zeilberger's 2024 output supplies the three words below.
    words = ["0000000010110001101", "0000010100000110011", "0000000101001100101"]
    visit_limits = {}
    for candidate in words:
        if len(candidate) != 19 or candidate.count("1") == 0:
            raise ValueError("invalid period-19 orbit")
        # A segment of length 38 + g + 1 has g + 1 candidate starts
        # for step 19. At least one is occupied when g is the largest
        # cyclic zero run. The doubled word includes the entire wrap.
        longest_zero_run = max(len(z) for z in (candidate + candidate).split("1"))
        visit_limits[candidate] = 38 + longest_zero_run
    length = verify_cycles(13, Fraction(6, 19), visit_limits)
    upper = Fraction(6,19) - Fraction(1, 19*(length + 1))
    print(f"At cutoff 19 a tight run has at most {length} emitted bits.")
    print(f"Each {length + 1} edges cost at least one integer slack unit. Density <= {upper}.")


if __name__ == "__main__":
    main()
