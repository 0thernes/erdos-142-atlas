"""Exact obstruction for large midpoint matchings of the six-digit ternary set."""
from collections import Counter
from itertools import combinations
import json


def triples(x, y, z):
    return x + y == 2*z or y + z == 2*x or x + z == 2*y


def blockers(seed, site):
    return tuple((a, b) for a, b in combinations(seed, 2) if triples(a, b, site))


def minimum_cover(edges, limit):
    """Return any minimum vertex cover through limit, or None if none exists."""
    if not edges:
        return frozenset()
    if limit <= 0:
        return None
    used = set()
    for x, y in edges:
        if x not in used and y not in used:
            used.update((x, y))
    if len(used) > 2 * limit:
        return None
    degree = Counter(v for edge in edges for v in edge)
    pivot = max(degree, key=degree.get)
    neighbors = {b if a == pivot else a for a, b in edges if pivot in (a, b)}
    best = None
    for selected in ({pivot}, neighbors):
        if len(selected) > limit:
            continue
        reduced = [edge for edge in edges if selected.isdisjoint(edge)]
        child = minimum_cover(reduced, limit - len(selected))
        if child is not None:
            best = child.union(selected)
            limit = len(best) - 1
            if len(best) == len(used) // 2:
                break
    return best


seed = tuple(int(format(i, "b"), 3) for i in range(64))
outsiders = sorted(set(range(365)) - set(seed))
high = [x for x in outsiders if sum(a+b == 2*x for a,b in combinations(seed, 2)) == 8]
edges = {x: blockers(seed, x) for x in high}


def extendable(points, budget):
    if any(triples(*t) for t in combinations(points, 3)):
        return None
    forced = {s for s in seed if any(triples(s, x, y) for x,y in combinations(points, 2))}
    if len(forced) > budget:
        return None
    graph = sorted({e for x in points for e in edges[x] if forced.isdisjoint(e)})
    cover = minimum_cover(graph, budget - len(forced))
    return None if cover is None else sorted(forced.union(cover))

def enumerate_layers(budget):
    """Grow the downward-closed family by retaining every feasible prefix."""
    level = {(): []}
    while level:
        parents = level
        level = {}
        for key in sorted(parents):
            for x in high:
                if key and x <= key[-1]:
                    continue
                new = key + (x,)
                if any(t not in parents for t in combinations(new, len(key))):
                    continue
                removed = extendable(new, budget)
                if removed is not None:
                    level[new] = removed
        if level:
            yield level


def report():
    histogram = Counter(sum(a+b == 2*x for a,b in combinations(seed, 2)) for x in outsiders)
    if histogram != {2: 240, 8: 60, 32: 1}:
        raise ValueError("wrong midpoint distribution")
    counts = {}
    examples = {}
    for level in enumerate_layers(15):
        size = len(next(iter(level)))
        counts[size] = dict(sorted(Counter(map(len, level.values())).items()))
        for sites, deleted in level.items():
            endpoints = [a for a in seed if all(2*x-a in seed for x in sites)]
            if not endpoints:
                raise ValueError("violated common endpoint property")
            kept = sorted(set(seed).difference(deleted).union(sites))
            occupied = sum(1 << x for x in kept)
            if any(occupied & (occupied >> d) & (occupied >> (2*d)) for d in range(1,183)):
                raise ValueError("invalid attaining set")
            for budget in range(len(deleted), 16):
                if budget not in examples or len(examples[budget]["add"]) < size:
                    examples[budget] = {"add": sites, "delete": deleted}
    return {"coordinates": "zero-based", "minimum_deletions_by_subset_size": counts,
            "extremizers_by_budget": dict(sorted(examples.items()))}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
