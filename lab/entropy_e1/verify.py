# SPDX-License-Identifier: Apache-2.0
"""Exact regression for the two entropy penalties. Requires Python >= 3.10."""
import itertools
import math
from fractions import Fraction


def require(test, case):
    if not test:
        raise AssertionError(case)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def dp(n, edges):
    """Counts and independence numbers for every induced host by subset zeta transform."""
    counts = [1] * (1 << n)
    alpha = [v.bit_count() for v in range(1 << n)]
    for e in edges:
        counts[e] = alpha[e] = 0
    for i in range(n):
        b = 1 << i
        for v in range(1 << n):
            if v & b and counts[v ^ b] == 0:
                counts[v] = alpha[v] = 0
    for i in range(n):
        b = 1 << i
        for v in range(1 << n):
            if v & b:
                counts[v] += counts[v ^ b]
                alpha[v] = max(alpha[v], alpha[v ^ b])
    return counts, alpha


def gadgets(k, edges):
    return {e for e in edges if e.bit_count() < k} | {
        e | f for e, f in itertools.combinations(edges, 2)
        if e & f and e.bit_count() == f.bit_count() == k
    }


def packing_table(n, supports):
    by_low = {1 << i: [] for i in range(n)}
    for s in supports:
        by_low[s & -s].append(s)
    pack = [0] * (1 << n)
    for v in range(1, 1 << n):
        b = v & -v
        best = pack[v ^ b]
        for s in by_low[b]:
            if v & s == s:
                best = max(best, 1 + pack[v ^ s])
        pack[v] = best
    return pack


def factors(k):
    p = 1 - Fraction(1, 2**k)
    g = 1 - (1-p) * (2*p-1) / (2*p*p)
    for s in range(1, k):
        actual = 1 - (1-p)*(1-Fraction(1, 2**s))*(1-Fraction(1, 2**(k-s)))/(p*p)
        require(actual <= g, ("overlap", k, s))
    return p, g


def check_rank_three():
    # All 2^14 rank-at-most-three hypergraphs on four labelled vertices.
    choices = [s for s in range(1, 16) if s.bit_count() <= 3]
    p, g = factors(3)
    for mask in range(1 << len(choices)):
        edges = [choices[i] for i in range(len(choices)) if (mask >> i) & 1]
        sets = [s for s in range(16) if all(s & e != e for e in edges)]
        tau = 4 - max(s.bit_count() for s in sets)
        nu = packing_table(4, gadgets(3, edges))[-1]
        require(len(sets) <= 16 * p**tau * g**nu, ("rank", mask))
    print("Mixed rank on four vertices:", 1 << len(choices))


def sharpness():
    # All pairs of points are allowed as the first two terms of a candidate AP.
    for k in range(3, 65):
        u = set(range(k+1)) | {k*i for i in range(k)}
        found = {tuple(a+i*(b-a) for i in range(k))
                 for a in u for b in u if b > a
                 if all(a+i*(b-a) in u for i in range(k))}
        expected = {tuple(range(k)), tuple(range(1, k+1)), tuple(k*i for i in range(k))}
        require(found == expected, ("induced", k, found))
        for z in [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]:
            p = 1-z**k
            g = 1 - z**k*(1-z)*(1-z**(k-1))/(p*p)
            # Inclusion-exclusion over the actual induced edges.
            prob = sum((-1)**j*z**len(set().union(*sub))
                       for j in range(4) for sub in itertools.combinations(found, j))
            require(prob == p*p*g, ("bias", k, z))
            # Penalizing two disjoint edges would give a false bound.
            require(p*p > p*p*g, ("disjoint", k, z))
    print("Sharp induced hosts: k=3..64, three exact biases per k")


def check_ap(n, k):
    edges = [sum(1 << (a+i*d) for i in range(k))
             for d in range(1, n) for a in range(n-(k-1)*d)]
    counts, alpha = dp(n, edges)
    nu = packing_table(n, gadgets(k, edges))
    p, g = factors(k)
    # Exact integer comparisons after clearing denominators.
    ps = [p**i for i in range(n+1)]
    gs = [g**i for i in range(n+1)]
    best, witness, nonzero = 0, 0, 0
    for v, num in enumerate(counts):
        size = v.bit_count()
        tau = size - alpha[v]
        bound = ps[tau] * gs[nu[v]]
        require((num * bound.denominator <= (1 << size) * bound.numerator), (k, v))
        require((num * ps[tau].denominator == (1 << size) * ps[tau].numerator)
                == (nu[v] == 0), ("equality", k, v))
        nonzero += bool(nu[v])
        if not nu[v] and num > best:
            best, witness = num, v
    # Check the matching-host comparison and the crossing bound for parity and halves.
    for cut in [sum(1 << i for i in range(0, n, 2)), (1 << (n//2))-1]:
        crossing = [e for e in edges if e & cut and e & ~cut]
        for v, num in enumerate(counts):
            require(num <= best << ((2*k-1) * nu[v]), ("trim", k, v))
            # For each new edge choose one blocker in every other incident edge.
            # Repeated choices of the same vertex are counted just once.
            a = b = 1
            current = [f for f in edges if f & v == f and f not in crossing]
            for e in crossing:
                if v & e != e:
                    continue
                w = e
                for f in current:
                    if f & e:
                        w |= (f & ~e) & -(f & ~e)
                a *= 1 << w.bit_count()
                b *= (1 << w.bit_count())-1
                current.append(e)
            require(num*a <= counts[v & cut]*counts[v & ~cut]*b, ("cross", cut, k, v))
    if n <= 9:
        for v in range(1 << n):
            free = [w for w in range(1 << n) if w & v == w
                    and not any(e & w == e for e in edges)]
            require((len(free), max(map(int.bit_count, free))) == (counts[v], alpha[v]),
                    ("direct", k, v))
    if n == 16:
        print(k, n, alpha[-1], counts[-1], best, hex(witness), nonzero)
    return 1 << n


if __name__ == "__main__":
    for rank in range(2, 129):
        factors(rank)
    # Two intersecting edges are essential. Disjoint edges attain the cover bound.
    require(factors(3)[1] == Fraction(46, 49), "k=3 penalty")
    sharpness()
    check_rank_three()
    print("k n r I best_matching_count witness_mask hosts_with_overlap")
    total = sum(check_ap(n, k) for k in range(3, 7) for n in range(1, 17))
    print("Induced interval hosts:", total, "partition checks:", 2*total)
    # Smoke check for the separately archived N=60 row. No recount at 60.
    print("Archived log2(I_3(60))/19:", round(math.log2(14052658778)/19, 8))
