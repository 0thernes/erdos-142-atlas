"""Exact finite boundary experiment for Erdos #142. Run with Python 3.10+."""

import argparse
import json
from collections import Counter
from pathlib import Path


def predecessor_masks(k, n):
    """For each last term x, list the earlier bits that would complete an AP."""
    return [
        [sum(1 << (x - i * d) for i in range(1, k))
         for d in range(1, x // (k - 1) + 1)]
        for x in range(n)
    ]


def maximum_completions(prefix, start, stop, predecessors, caps, collect_all=False):
    """Optimize with fixed bits before start. Each suffix of length t has cap r_k(t)."""
    best_size = -1
    answers = []

    def search(mask, x, size):
        nonlocal best_size, answers
        if size > best_size:
            best_size, answers = size, [mask]
        elif size == best_size and collect_all:
            answers.append(mask)
        # Each visited mask is first seen when its final selected site is appended.
        # Visit possible next selected sites, leaving earlier skipped sites empty.
        for site in range(x, stop):
            length = stop - site
            capacity = caps.get(length, length)
            bound = size + capacity
            if bound < best_size or (bound == best_size and not collect_all):
                break
            if all(mask & prev != prev for prev in predecessors[site]):
                search(mask | (1 << site), site + 1, size + 1)

    search(prefix, start, prefix.bit_count())
    return best_size, answers


def sites(mask):
    return [i + 1 for i in range(mask.bit_length()) if mask & (1 << i)]


def direct_free(mask, k, n):
    """Independent whole-word verifier, using simultaneous shifted-bit intersections."""
    for d in range(1, (n - 1) // (k - 1) + 1):
        starts = mask
        for i in range(1, k):
            starts &= mask >> (i * d)
        if starts:
            return False
    return True


def maximum_from_local_templates(k, m):
    """Exhaust both local maximum templates and all their subsets, even after deletion."""
    legal = [mask for mask in range(1 << m) if direct_free(mask, k, m)]
    peak = max(mask.bit_count() for mask in legal)
    templates = [mask for mask in legal if mask.bit_count() == peak]
    candidates = sorted((mask for mask in legal if any(mask & t == mask for t in templates)),
                        key=int.bit_count, reverse=True)
    best = 0
    witness = 0
    for left in candidates:
        if left.bit_count() + peak <= best:
            break
        for right in candidates:
            total = left.bit_count() + right.bit_count()
            if total <= best:
                break
            joined = left | (right << m)
            if direct_free(joined, k, 2 * m):
                best, witness = total, joined
                break
    return {"best_from_two_templates_after_any_deletions": best,
            "witness": sites(witness)}


def run_case(k, m, caps, predecessors):
    n = 2 * m
    best_half, prefixes = maximum_completions(0, 0, m, predecessors, caps, True)
    assert len(prefixes) == len(set(prefixes))
    whole, (full_witness,) = maximum_completions(0, 0, n, predecessors, caps)
    outcomes = Counter()
    examples = {}
    for prefix in prefixes:
        total, (extended,) = maximum_completions(prefix, m, n, predecessors, caps)
        assert direct_free(extended, k, n) and extended.bit_count() == total
        assert extended & ((1 << m) - 1) == prefix
        outcomes[total] += 1
        examples.setdefault(total, {"left": sites(prefix), "full": sites(extended)})
    assert direct_free(full_witness, k, n)
    assert max(outcomes) <= whole <= 2 * best_half
    if n <= 16:
        # Enumerate every full word, optimize separately for every fixed left half.
        by_prefix = {}
        for mask in range(1 << n):
            if direct_free(mask, k, n):
                key = mask & ((1 << m) - 1)
                by_prefix[key] = max(by_prefix.get(key, 0), mask.bit_count())
        assert max(by_prefix.values()) == whole
        assert max(left.bit_count() for left in by_prefix) == best_half
        assert set(prefixes) == {left for left in by_prefix if left.bit_count() == best_half}
        assert outcomes == Counter(by_prefix[left] for left in prefixes)
    return {"k": k, "m": m, "half_optimum": best_half, "full_optimum": whole,
            "full_witness": sites(full_witness), "optimal_left_count": len(prefixes),
            "completion_histogram": dict(sorted(outcomes.items())),
            "witness_per_total": dict(sorted(examples.items()))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write full JSON evidence to this path")
    args = parser.parse_args()
    rows = []
    for k, largest_half in [(3, 20), (4, 16), (5, 14)]:
        predecessors = predecessor_masks(k, 2 * largest_half)
        caps = {0: 0}
        for length in range(1, 2 * largest_half + 1):
            # Each cap depends strictly on earlier lengths, except for the trivial
            # length upper bound at the root, so there is no circular pruning.
            caps[length] = maximum_completions(0, 0, length, predecessors, caps)[0]
        for m in range(1, largest_half + 1):
            row = run_case(k, m, caps, predecessors)
            if (k, m) in {(3, 12), (5, 8)}:
                row["template_test"] = maximum_from_local_templates(k, m)
            rows.append(row)
    evidence = json.dumps(rows, indent=2) + "\n"
    if args.output:
        args.output.write_text(evidence, encoding="utf-8")
    else:
        print(evidence, end="")


if __name__ == "__main__":
    main()
