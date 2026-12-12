"""Check the residue classes of Thin.lean and two offsets of Two.lean.

Run alongside saturation_test.py with Python 3.10+. All arithmetic is exact.
The two test scripts share only enumerators, checks and integer powers.
"""
from collections import Counter
from functools import lru_cache
from itertools import chain

from saturation_test import bits, brute_force, check, edges, minimal_hits, powers


@lru_cache(None)
def thin_stages(k):
    r, e, f = 2, 4, 7
    out = []
    while 6 * r <= k:
        radius = 3 * r - 1
        offsets = frozenset(i for i in range(1, radius + 1) if i % 3)
        check(offsets == {i + (i - 1) // 2 for i in range(1, 2 * r + 1)}, r)
        # Do not depend on which missing slots occur in the enumerated sets.
        # Check the narrow and wide pivot rules for every admissible slot.
        for j in range(1, 2 * radius + 2):
            if j % 3:
                check(abs(3 * r - j) in offsets, (r, j))
        for j in range(1, k + 1):
            pivot = j - radius if j > 6 * r else 3 * r + int(j % 3 == 0)
            check(1 <= pivot - radius and pivot + radius <= k and
                  abs(pivot - j) in offsets, (r, j, pivot))
            if k >= 8 * r - 2:
                pivot = (j + radius if j <= 2 * r else j + r if j < 4 * r else
                         j - r if j <= k - 2 * r else j - radius)
                check(1 <= pivot - radius and pivot + radius <= k and
                      abs(pivot - j) in (r, radius), (r, j, pivot))
        e, f = 2 * f, 4 * f - e
        out.append((radius, offsets, e, f))
        r *= 2
    return out


def test(n, k, counts, positions, steps, direct=False):
    rows = edges(n, k)
    full = (1 << n) - 1
    seen = set()
    sizes = Counter()
    for holes in minimal_hits(rows):
        check(holes not in seen, (n, k, holes, "duplicate"))
        seen.add(holes)
        m = n - holes.bit_count()
        sizes[m] += 1
        occupied = full ^ holes
        # Reconstruct all APs created by single insertions. Check maximality
        # separately from the branching and pruning logic above.
        witnesses = {}
        for edge, (a, d) in rows.items():
            missing = edge & ~occupied
            check(missing, (n, k, holes, "progression"))
            if missing.bit_count() == 1:
                x = missing.bit_length() - 1
                j = (x - a) // d
                positions[k].add(j)
                steps[k].add(d)
                witnesses.setdefault(x, []).append((a, d, j))
        check(set(witnesses) == {v.bit_length() - 1 for v in bits(holes)},
              (n, k, holes, "missing insertion"))
        counts["sets"] += 1
        counts["omissions"] += len(witnesses)
        counts["multiple omissions"] += int(len(witnesses) >= 2)
        for radius, offsets, e, f in thin_stages(k):
            L = len(offsets)
            limit = powers(n, m, L, e, f)
            counts["stage inequalities"] += 1
            # Check each realizable strip offset at each omitted point for
            # every witness. Count the point once in each possible class.
            sizes_at_h = dict.fromkeys(offsets, m)
            for x, choices in witnesses.items():
                realized = set()
                for a, d, j in choices:
                    found = False
                    for pivot in range(max(radius, j - radius), min(k - radius, j + radius + 1)):
                        if abs(j - pivot) not in offsets:
                            continue
                        h = abs(j - pivot)
                        base = a + pivot * d
                        step = d if j > pivot else -d
                        check(1 <= h <= radius and h % 3 != 0 and base + h * step == x, (base, step, h, x))
                        check(all(occupied & (1 << (base + i * step))
                                  for i in range(-radius, radius + 1) if i != h), (x, a, d, pivot))
                        realized.add(h)
                        found = True
                    check(found, (k, L, j))
                for h in realized:
                    sizes_at_h[h] += 1
            check(sum(sizes_at_h.values()) >= n + (L - 1) * m, (n, k, m, L))
            check(max(sizes_at_h.values())**e <= limit, (n, k, m, L, sizes_at_h))
            counts["offset inequalities"] += L
            r = (radius + 1) // 3
            if k >= 8 * r - 2:
                check(sizes_at_h[r] + sizes_at_h[radius] >= n + m, (n, k, r))
                check((n + m)**e <= 2**e * limit, (n, k, r, m))
                counts["two-offset inequalities"] += 1
    if direct:
        check(seen == brute_force(n, k), (n, k, "transversal mismatch"))
        counts["brute masks"] += 1 << n
    check(seen, (n, k, "no maximal set"))
    counts["instances"] += 1
    return sorted(sizes.items())


def main():
    cases = {k: set(range(19)) for k in range(12, 17)}
    cases[12].update(chain(range(19, 26), (34,)))
    cases[24] = set(range(23, 49))
    for k in (30, 48, 62, 96, 126, 192, 254):
        cases[k] = {k - 1, k, k + 1}
    cases[1536] = {0, 1, 2}
    counts = Counter()
    positions = {k: set() for k in cases}
    steps = {k: set() for k in cases}
    for k, ns in cases.items():
        before = counts["sets"]
        distributions = {}
        for n in sorted(ns):
            distributions[n] = test(n, k, counts, positions, steps, 12 <= k <= 16 and n <= 18)
        if max(ns) >= k:
            check(positions[k] == set(range(k)), ("unseen slot", k))
            check(distributions[k] == [(k - 1, k)], ("k-point interval", k))
        print(f"k={k}, intervals={len(ns)}, maximal sets={counts['sets'] - before}, "
              f"slots={len(positions[k])}, steps={sorted(steps[k])}, "
              f"N={max(ns)} size histogram={distributions[max(ns)]}")
    expected = {"brute masks": 2621435, "instances": 153, "multiple omissions": 8695,
                "offset inequalities": 221644, "omissions": 30489, "sets": 10983,
                "stage inequalities": 20997, "two-offset inequalities": 11200}
    check(dict(counts) == expected, dict(counts))
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
