"""Recount four-one outsiders by common endpoints and independent edge branching."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json


def points():
    values = [0]
    for i in range(6):
        values.extend([v + 3**i for v in values])
    return frozenset(values)


SEED = points()


def free(sites):
    return all(2 * y - x not in sites for x, y in combinations(sorted(sites), 2))


def conflicts(sites):
    """Enumerate progressions by their middle point, returning deletion masks."""
    occupied = SEED.union(sites)
    edges = set()
    for mid in occupied:
        for x in occupied:
            if x >= mid:
                continue
            y = 2 * mid - x
            if y in occupied:
                edges.add(sum(1 << i for i in (x, mid, y) if i in SEED))
    return edges


@lru_cache(maxsize=32768)
def cover_number(edges, budget):
    """Exact through budget. Return a value above budget for infeasible cases."""
    if not edges:
        return 0
    # Each edge in this disjoint family needs its own seed deletion.
    used = 0
    for e in edges:
        if not (e & used):
            used |= e
    if used.bit_count() > 2 * budget:
        return budget + 1
    edge = edges[0]
    left = edge & -edge
    right = edge ^ left
    first = 1 + cover_number(tuple(e for e in edges if not e & left), budget - 1)
    if first == used.bit_count() // 2:
        return first
    second = 1 + cover_number(tuple(e for e in edges if not e & right), budget - 1)
    return min(first, second)


def minimum(sites):
    edges = conflicts(sites)
    if 0 in edges:
        return 65
    required = sum(e for e in edges if e.bit_count() == 1)
    remaining = tuple(sorted(e for e in edges if not e & required))
    if required.bit_count() > 15:
        return 16
    return required.bit_count() + cover_number(remaining, 15 - required.bit_count())


def main():
    # Common-endpoint theorem: every feasible selection at cost <= 15
    # occurs among one of these 64 sets of 15 possible centers.
    decisions = {}
    counts = {}
    for i, a in enumerate(sorted(SEED)):
        mids = sorted((a + b) // 2 for b in SEED if (a + b) % 2 == 0
                      and (sum(x != y for x, y in zip(digits(a), digits(b))) == 4))
        if len(mids) != 15 or len(set(mids)) != 15:
            raise ValueError("invalid center list")
        stack = [()]
        while stack:
            key = stack.pop()
            for x in mids:
                if key and x <= key[-1]:
                    continue
                child = key + (x,)
                if child not in decisions:
                    cost = minimum(child)
                    decisions[child] = cost <= 15
                    if decisions[child]:
                        counts.setdefault(len(child), Counter())[cost] += 1
                if decisions[child]:
                    stack.append(child)
        if (i + 1) % 8 == 0:
            print(f"{i+1} common endpoints, {len(decisions)} distinct candidates", flush=True)

    result = json.loads(Path(__file__).with_name("heavy.json").read_text(encoding="utf-8"))
    if json.loads(json.dumps(counts)) != result["minimum_deletions_by_subset_size"]:
        raise ValueError("minimum costs differ")
    for d in range(8, 16):
        optimum = max(size for size, costs in counts.items() if min(costs) <= d)
        record = result["extremizers_by_budget"][str(d)]
        added, deleted = set(record["add"]), set(record["delete"])
        if (len(added) != optimum or len(deleted) > d or not deleted <= SEED or
                not all(sum(i == 1 for i in digits(2*x)) == 4 and 0 <= x < 365 for x in added)
                or not free((SEED - deleted) | added)):
            raise ValueError(f"invalid extremizer at budget {d}")
    print("Verified all minimum-cost cells and all eight extremizers.")
    print({size: sum(costs.values()) for size, costs in counts.items()})


def digits(n):
    return tuple((n // 3**j) % 3 for j in range(6))


if __name__ == "__main__":
    main()
