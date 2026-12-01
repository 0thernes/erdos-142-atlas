"""Check the archived deletion census by visiting every deletion set directly."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path


def completions(a, b):
    yield 2 * a - b
    yield 2 * b - a
    if (a + b) % 2 == 0:
        yield (a + b) // 2


def main():
    seed = [1]
    for exponent in range(6):
        seed += [site + 3 ** exponent for site in seed]
    n = max(seed)
    assert len(set(seed)) == 64 and n == 365
    seed_set = set(seed)
    incident = {site: 0 for site in seed}
    blockers = {site: 0 for site in range(1, n + 1) if site not in seed_set}
    for index, (a, b) in enumerate(combinations(seed, 2)):
        bit = 1 << index
        incident[a] |= bit
        incident[b] |= bit
        for site in completions(a, b):
            if 1 <= site <= n:
                assert site not in seed_set
                blockers[site] |= bit

    receipt = json.loads(Path(__file__).with_name("results.json").read_text(encoding="utf-8"))
    reference = receipt["neighborhood"]
    complete = solutions = total = 0
    for count in range(5):
        distribution = Counter()
        for deleted in combinations(seed, count):
            removed_pairs = 0
            for site in deleted:
                removed_pairs |= incident[site]
            # Each remaining pair excludes all its completions. Interactions
            # among newly inserted sites can only reduce this candidate pool.
            remaining_pairs = ~removed_pairs
            candidates = [x for x, mask in blockers.items() if not mask & remaining_pairs]
            distribution[len(candidates)] += 1
            for additions in combinations(candidates, count + 1):
                support = seed_set.difference(deleted).union(additions)
                complete += 1
                if not any(2 * b - a in support for a in support for b in support if a < b):
                    solutions += 1
        recorded = reference["eligible_outsiders_by_deletion_count"][count]
        if distribution != {int(k): v for k, v in recorded.items()}:
            raise ValueError(f"Candidate counts disagree for {count} deletions: {distribution}")
        total += sum(distribution.values())
    actual = (total, complete, solutions)
    expected = (reference["deletion_masks"], reference["complete_65_site_candidates_checked"],
                reference["65_site_solutions_retaining_at_least_60_control_sites"])
    if actual != expected:
        raise ValueError(f"Found {actual}, expected {expected}")
    print(f"{total} deletion sets, {complete} candidates, {solutions} solutions")


if __name__ == "__main__":
    main()
