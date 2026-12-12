"""Check One.lean with exact enumeration at and above the length thresholds."""
from collections import Counter

from flexible_test import thin_stages
from saturation_test import bits, check, edges, minimal_hits


def visit(n, k, totals):
    rows = edges(n, k)
    seen = set()
    for holes in minimal_hits(rows):
        check(holes not in seen, (n, k, holes))
        seen.add(holes)
        m = n - holes.bit_count()
        private = {edge & holes: row for edge, row in rows.items()}
        check(0 not in private and all(v in private for v in bits(holes)), (n, k, holes))
        for radius, offsets, e, f in thin_stages(k):
            if k < 4 * radius:
                continue
            check(radius in offsets and n**e <= m**f, (n, k, m, radius))
            totals["inequalities"] += 1
            for v in bits(holes):
                x = v.bit_length() - 1
                a, d = private[v]
                j = 1 + (x - a) // d
                step = -d if j <= 2 * radius else d
                pivot = x - radius * step
                for i in range(-radius, radius):
                    u = pivot + i * step
                    check(0 <= u < n and not (holes & (1 << u)), (n, k, x, radius, i))
                totals["witnesses"] += 1
        totals["sets"] += 1
    check(seen, (n, k))
    totals["instances"] += 1


def main():
    totals = Counter()
    for k in (20, 21, 44, 45, 92, 188, 380):
        before = totals["sets"]
        sizes = [0, 1, k - 1, k, k + 1]
        if k <= 45:
            sizes.extend([2 * k - 1, 2 * k])
        for n in sizes:
            visit(n, k, totals)
        print(f"k={k}, lengths={sizes}, maximal sets={totals['sets'] - before}")
    check(dict(totals) == {"inequalities": 57516, "instances": 43,
                           "sets": 28501, "witnesses": 154251}, totals)
    print(dict(sorted(totals.items())))


if __name__ == "__main__":
    main()
