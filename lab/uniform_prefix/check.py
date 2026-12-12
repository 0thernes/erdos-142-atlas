"""Independent finite checks. Run with Python 3.10 or newer, without -O."""

from collections import Counter
from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def mask(n):
    return (1 << n) - 1


def is_free(bits, k):
    """Test selected sites directly by intersecting translated copies."""
    for d in range(1, (bits.bit_length() - 1) // (k - 1) + 1):
        common = bits
        for i in range(1, k):
            common &= bits >> (d * i)
            if not common:
                break
        if common:
            return False
    return True


def brute(n, k):
    """Enumerate every subset, retaining every largest admissible mask."""
    best = -1
    winners = set()
    for bits in range(1 << n):
        if is_free(bits, k):
            size = bits.bit_count()
            if size > best:
                best, winners = size, set()
            if size == best:
                winners.add(bits)
    return winners


def incidence(n, k):
    """List progressions by step and start, then invert the incidence map."""
    rows = [range(a, a + k*d, d)
            for d in range(1, (n - 1) // (k - 1) + 1)
            for a in range(n - (k - 1)*d)]
    hits = [0] * n
    for j, row in enumerate(rows):
        for x in row:
            hits[x] |= 1 << j
    return rows, hits


def optima(n, k):
    """Minimum hitting sets. At each node branch on one uncovered row."""
    rows, hits = incidence(n, k)
    winners = set()

    def visit(todo, holes, left):
        if not todo:
            winners.add(mask(n) ^ holes)
        elif left:
            row = rows[(todo & -todo).bit_length() - 1]
            # Step-one rows come first. Until these are all covered, each
            # hole chosen earlier is strictly before the next uncovered row.
            if row.step == 1 and (n - row.start) // k > left:
                return
            for x in row:
                visit(todo & ~hits[x], holes | (1 << x), left - 1)

    for budget in range(n + 1):
        visit(mask(len(rows)), 0, budget)
        if winners:
            return winners
    raise AssertionError((n, k))


def check_constructions(k, end, stats):
    powers = [1 << j for j in range(end.bit_length() - 1)]
    primes = [p for p in range(2, k + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    r, blocks = [], []
    for n in range(end + 1):
        choices = optima(n, k)
        if n <= 16 and k <= 16:
            assert choices == brute(n, k), (k, n)
            stats["subsets"] += 1 << n
        assert all(is_free(b, k) and b <= mask(n) for b in choices)
        sizes = {b.bit_count() for b in choices}
        assert len(sizes) == 1
        r.append(sizes.pop())
        stats["exact extrema"] += 1
        if n in powers:
            blocks.append(sorted(choices))
        for p in primes:
            for z in range(n + 1):
                assert (p-1)*(r[z] + r[n-z]) <= (p+1)*r[n]
                stats["split tests"] += 1
            if p < k:
                gap = max(0, 2*n - 1) // (k-1)
                assert (p-1)*r[gap] <= 2*r[n]
                stats["gap tests"] += 1

    for family in product(*blocks):
        f = 1
        for length, chosen in zip(powers, family):
            gap = (2*length - 1) // (k-1)
            f |= (chosen & ~mask(gap)) << length
        assert is_free(f, k) and f < 1 << end
        stats["block families"] += 1
        counts = [(f & mask(n)).bit_count() for n in range(end + 1)]
        assert all(c <= optimum for c, optimum in zip(counts, r))
        for j, length in enumerate(powers + [end]):
            assert counts[length] >= j + 1
        for p in primes:
            if p >= k:
                continue
            u = p-1
            for length in powers:
                base = counts[length]
                assert (p-3)*r[length] <= u*base
                assert u*base + (p-3)*r[length] <= u*counts[2*length]
                for x in range(length + 1):
                    tail = r[length-x]
                    assert u*(base + r[length]) <= u*(counts[length+x] + tail) + 2*r[length]
                    assert (p-3)*(r[x] + tail) <= u*base + 4*r[x]
                    stats["cut-back tests"] += 1
            if p >= 5:
                for n, optimum in enumerate(r):
                    assert u*u*(optimum - counts[n]) <= (4*u + 8)*optimum
                    stats["uniform prefix tests"] += 1
                    if n and u*u > 4*u + 8:
                        stats["positive prefix guarantees"] += 1
                        if optimum < n and counts[n] < optimum:
                            stats["positive with both losses"] += 1


def direct_covers(n, k, sites, budget, forced=()):
    """Enumerate hole tuples without using the branching search."""
    rows, hits = incidence(n, k)
    target = mask(len(rows))
    known = 0
    for x in forced:
        known |= hits[x]
    for size in range(budget + 1):
        for holes in combinations(sites, size):
            hit = known
            for x in holes:
                hit |= hits[x]
            if hit == target:
                yield holes


def obstruction(k):
    a, b = 2*k - 1, 3*k - 1
    short = list(direct_covers(a, k, range(a), 1))
    assert short == [(k-1,)]
    long = list(direct_covers(b, k, range(b), 3))
    assert (k-1, 2*k-3, 3*k-5) in long
    assert all(len(holes) == 3 and sum(x < a for x in holes) > 1 for holes in long)
    # Fix the unique short optimum, then test all suffixes with <=3 holes.
    extensions = set(direct_covers(b, k, range(a, b), 3, forced=(k-1,)))
    expected = {tuple(sorted((a, x, y)))
                for x in range(a+1, b, 3) for y in range(a+2, b, 3)}
    assert extensions == expected and len(extensions) == (k//3)**2
    assert is_free(mask(b) ^ sum(1 << x for x in (k-1, a, a+1, a+2)), k)
    print(k, a, a-1, b, b-3, len(long), b-4, len(extensions))


def main():
    stats = Counter()
    for k in range(6, 65):
        check_constructions(k, 32 if k < 20 else 64, stats)
    print("All subsets for 6 <= k <= 16, 0 <= n <= 16.")
    print("Exact cover search and every choice of dyadic block optima")
    print("through n = 32 for k = 6..19 and n = 64 for k = 20..64.")
    for key, value in stats.items():
        print(key, value)
    print("Positive means n > 0 and the guaranteed lower ratio exceeds zero.")
    print("Both losses means prefix count < r_k(n) < n.")
    print("Counts include separate prime tests and repeated cuts at dyadic endpoints.")
    print("k short r_short long r_long long_optima best_with_short best_extensions")
    for k in range(9, 40, 6):
        obstruction(k)
    print("PASS")


if __name__ == "__main__":
    main()
