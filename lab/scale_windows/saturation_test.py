"""Independent exact checks of the maximal-set and fixed-strip inequalities.

Run with Python 3.10+ and no dependencies. Every test uses unbounded integers.
The complement of a maximal progression-free set is a minimal transversal.
We enumerate such complements without iterating 2^N masks on the larger inputs.
"""
from collections import Counter
from functools import lru_cache
from itertools import chain


def check(value, message):
    if not value:
        raise ArithmeticError(message)


def bits(mask):
    while mask:
        point = mask & -mask
        yield point
        mask ^= point


def edges(n, k):
    return {
        sum(1 << (a + i * d) for i in range(k)): (a, d)
        for d in range(1, (n - 1) // (k - 1) + 1)
        for a in range(n - (k - 1) * d)
    }


def brute_force(n, k):
    # Build all independent sets directly using element-wise positions.
    terms = [range(a, a + k * d, d) for a in range(n)
             for d in range(1, n) if a + (k - 1) * d < n]
    free = {s for s in range(1 << n)
            if not any(all(s & (1 << i) for i in row) for row in terms)}
    full = (1 << n) - 1
    return {full ^ s for s in free
            if not any((s | v) in free for v in bits(full ^ s))}


def minimal_hits(rows, holes=0, forbidden=0):
    # Every hole must retain a private edge. Lost privacy cannot be restored
    # by adding holes. A minimal completion can therefore never be pruned.
    private = 0
    pending = None
    for row in rows:
        hit = row & holes
        if not hit:
            choices = row & ~forbidden
            if not choices:
                return
            if pending is None or choices.bit_count() < pending.bit_count():
                pending = choices
        elif hit & (hit - 1) == 0:
            private |= hit
    if private != holes:
        return
    if pending is None:
        yield holes
        return
    # Partition all completions by their least chosen vertex of this edge.
    for x in bits(pending):
        yield from minimal_hits(rows, holes | x, forbidden)
        forbidden |= x


@lru_cache(None)
def stages(k):
    L, e, f = 6, 4, 7
    out = []
    while 2 * L + 2 <= k:
        new_e, new_f = 2 * f, 4 * f - e
        check(new_e * f - e * new_f == 2 ** (len(out) + 1), k)
        out.append((L, new_e, new_f))
        L, e, f = 2 * L + 2, new_e, new_f
    return out


@lru_cache(None)
def powers(n, m, L, e, f):
    value = m**f
    check((n + (L - 1) * m)**e <= L**e * value, (n, m, L, e, f))
    return value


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
        for L, e, f in stages(k):
            limit = powers(n, m, L, e, f)
            counts["stage inequalities"] += 1
            # Check each realizable strip offset at each omitted point for
            # every witness. Count the point once in each possible class.
            sizes_at_h = [m] * L
            for x, choices in witnesses.items():
                offsets = set()
                for a, d, j in choices:
                    found = False
                    for pivot in range(max(L, j - L), min(k - L, j + L + 1)):
                        if j == pivot:
                            continue
                        h = abs(j - pivot)
                        base = a + pivot * d
                        step = d if j > pivot else -d
                        check(1 <= h <= L and base + h * step == x, (base, step, h, x))
                        check(all(occupied & (1 << (base + i * step))
                                  for i in range(-L, L + 1) if i != h), (x, a, d, pivot))
                        offsets.add(h)
                        found = True
                    check(found, (k, L, j))
                for h in offsets:
                    sizes_at_h[h - 1] += 1
            check(sum(sizes_at_h) >= n + (L - 1) * m, (n, k, m, L))
            check(max(sizes_at_h)**e <= limit, (n, k, m, L, sizes_at_h))
            counts["offset inequalities"] += L
    if direct:
        check(seen == brute_force(n, k), (n, k, "transversal mismatch"))
        counts["brute masks"] += 1 << n
    check(seen, (n, k, "no maximal set"))
    counts["instances"] += 1
    return sorted(sizes.items())


def main():
    cases = {k: set(range(19)) for k in range(14, 19)}
    cases[14].update(chain(range(19, 30), (40,)))
    cases[30] = set(range(29, 61))
    for k in (62, 126, 254):
        cases[k] = {k - 1, k, k + 1}
    cases[2046] = {0, 1, 2}
    counts = Counter()
    positions = {k: set() for k in cases}
    steps = {k: set() for k in cases}
    for k, ns in cases.items():
        before = counts["sets"]
        distributions = {}
        for n in sorted(ns):
            distributions[n] = test(n, k, counts, positions, steps, 14 <= k <= 18 and n <= 18)
        if max(ns) >= k:
            check(positions[k] == set(range(k)), ("unseen slot", k))
            check(distributions[k] == [(k - 1, k)], ("k-point interval", k))
        print(f"k={k}, intervals={len(ns)}, maximal sets={counts['sets'] - before}, "
              f"slots={len(positions[k])}, steps={sorted(steps[k])}, "
              f"N={max(ns)} size histogram={distributions[max(ns)]}")
    expected = {"brute masks": 2621435, "instances": 151, "multiple omissions": 15716,
                "offset inequalities": 382812, "omissions": 52796, "sets": 17402,
                "stage inequalities": 29178}
    check(dict(counts) == expected, dict(counts))
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
