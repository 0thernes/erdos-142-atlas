"""Exact tests for the SP-42 draft. Standard library only, Python >= 3.10."""
from fractions import Fraction
from itertools import combinations
from math import comb


def edges(n, k):
    return [sum(1 << (a + i*d) for i in range(k))
            for d in range(1, (n-1)//(k-1) + 1)
            for a in range(n-(k-1)*d)]


def interval(n, k):
    # Independent oracle using successive differences, without modular arithmetic.
    direct = [sum(1 << x for x in points) for points in combinations(range(n), k)
              if len({y-x for x, y in zip(points, points[1:])}) == 1]
    es = edges(n, k)
    assert sorted(es) == sorted(direct)
    size = 1 << n
    independent = [all(s & e != e for e in es) for s in range(size)]
    # Boolean-lattice transforms give the count and maximum in every host.
    counts = list(map(int, independent))
    ranks = [s.bit_count() if ok else 0 for s, ok in enumerate(independent)]
    for i in range(n):
        bit = 1 << i
        for s in range(size):
            if s & bit:
                counts[s] += counts[s ^ bit]
                ranks[s] = max(ranks[s], ranks[s ^ bit])
    for s in range(size):
        assert 1 << ranks[s] <= counts[s]
        assert ranks[s] >= s.bit_count() - sum(s & e == e for e in es)
    return independent, counts, ranks, es


def check(n, k):
    independent, counts, ranks, es = interval(n, k)
    rank = ranks[-1]
    by_size = [0]*(n+1)
    for s, ok in enumerate(independent):
        by_size[s.bit_count()] += int(ok)
    assert sum(by_size) == counts[-1]
    # Exact Bernoulli weights, including both endpoints of the m=1 regime.
    checks = 0
    for a, b in [(1, 16), (1, 4), (1, 2), (2, 3), (3, 4), (7, 8), (1, 1)]:
        m = max(1, n*a**(k-1)//b**(k-1))
        r = ranks[(1 << m)-1]
        W = Fraction(n*a*r, b*m)
        weights = [a**j*(b-a)**(n-j) for j in range(n+1)]
        assert sum(comb(n, j)*w for j, w in enumerate(weights)) == b**n
        z = sum(t*a**j*b**(n-j) for j, t in enumerate(by_size))
        assert z == sum(t*weights[s.bit_count()] for s, t in enumerate(counts))
        total = sum(t*weights[s.bit_count()] for s, t in enumerate(ranks))
        assert Fraction(total, b**n) >= 3*W/16
        for A in range(1 << m):
            if not independent[A] or A.bit_count() != r:
                continue
            U = sum(1 << i for i in range(n) if (A >> (i % (2*m))) & 1)
            T = U.bit_count()
            assert 4*T*m >= n*r
            inside = [e for e in es if U & e == e]
            for e in inside:
                assert len({i % (2*m) for i in range(n) if e >> i & 1}) == 1
            assert 4*len(inside)*a**(k-1) <= T*b**(k-1)
            checks += 1
    return rank, counts[-1], checks


def main():
    cases = hosts = profiles = 0
    for k in range(3, 7):
        for n in range(1, 17):
            r, count, checked = check(n, k)
            cases += 1
            hosts += 1 << n
            profiles += checked
        print(f"k={k}, n=16, r={r}, I={count}")
    # A smaller modulus can introduce a nonconstant wrapped progression.
    # {0,1,3} is free in [4], whereas 3,0,1 occurs modulo 4 in 3,4,5.
    assert all(e & 0b1011 != e for e in edges(4, 3))
    assert [i % 4 for i in (3, 4, 5)] == [3, 0, 1]
    # Even the correct modulus needs deletion within each class.
    assert [i % 8 for i in (0, 8, 16)] == [0, 0, 0]
    print(f"PASS intervals={cases} host/k/n triples={hosts} extremizer/p/k/n checks={profiles}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    main()
