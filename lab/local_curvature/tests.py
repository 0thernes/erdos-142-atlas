# SPDX-License-Identifier: MIT OR Apache-2.0
"""Exact checks for adjacent ranks of independent sets. Python 3.10+, stdlib only.

All comparisons use integers or Fraction. The small tests count ordered
conflicts directly, independently of the two-extension identity. Large n
uses closed counting formulas or an explicit AP incidence argument.
For nonempty systems the logarithmic corollary is checked from a single
rank count using exact rational upper and lower bounds on its logarithm.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm, prod


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def aps(n, h):
    """All positive-step h-term progressions in {0,...,n-1}."""
    for d in range(1, (n-1)//(h-1) + 1):
        for a in range(n-(h-1)*d):
            yield tuple(range(a, a+h*d, d))


def mask(xs):
    return sum(1 << x for x in xs)


def codegree(edges):
    pairs = Counter(p for e in edges for p in combinations(e, 2))
    return max(pairs.values(), default=0)


def active_rows(v, edges):
    """Return T, sum D, sum D^2, sum B by rank on v active sites."""
    forbidden = [mask(edge) for edge in edges]
    legal = bytearray(all(s & e != e for e in forbidden) for s in range(1 << v))
    rows = [[0]*4 for _ in range(v+1)]
    bits = [1 << x for x in range(v)]
    for s, ok in enumerate(legal):
        if not ok:
            continue
        pool = [b for b in bits if not s & b and legal[s | b]]
        d = len(pool)
        b = 2*sum(not legal[s | x | y] for x, y in combinations(pool, 2))
        r = rows[s.bit_count()]
        r[0] += 1
        r[1] += d
        r[2] += d*d
        r[3] += b
    return rows


def add_isolates(rows, z, limit):
    """Adjoin z isolated sites. Each added legal site leaves B unchanged."""
    ans = [[0]*4 for _ in range(limit+1)]
    for i, (t, s, ss, b) in enumerate(rows):
        for j in range(min(z, limit-i)+1):
            w = comb(z, j)
            extra = z-j
            r = ans[i+j]
            r[0] += w*t
            r[1] += w*(s+extra*t)
            r[2] += w*(ss+2*extra*s+extra*extra*t)
            r[3] += w*b
    return ans


def identity(k, row, next_t, last_t):
    t, s, ss, b = row
    require(t > 0 and min(s, ss, b) >= 0, 'nonnegative counts')
    require(s == (k+1)*next_t, 'one extension')
    require(ss-s-b == (k+1)*(k+2)*last_t, 'two extensions')
    require(t*ss >= s*s, 'nonnegative variance')
    if next_t:
        a = Q(s, t)
        a1 = Q((k+2)*last_t, next_t)
        require(Q(ss-b, t)-a*a == a*(a1-a+1), 'variance identity')


def transfer(n, h, k, previous_b, b):
    c = comb(h, 2)
    m = n-(k-1)-c*comb(k-1, 2)
    ell = 1+c*(k-1)
    require(k*b >= (m-2*ell)*previous_b, 'conflict transfer')


def curvature(n, h, edges, delta, k, counts):
    """Second relative difference of p_k = t_k / binom(n,k)."""
    beta = Q(delta*k*k, n)
    require(h >= 3 and h-2 <= k <= n-2 and 16*beta <= 1, 'sparse range')
    require(all(0 < t <= comb(n, k+i) for i, t in enumerate(counts)), 'legal levels')
    p, q, r = [Q(t, comb(n, k+i)) for i, t in enumerate(counts)]
    gap = 1-p*r/(q*q)
    main = Q(h*(h-1)*edges*prod(k-i for i in range(h-2)), n**h)
    require(abs(gap-main) <= 7*beta*main, 'relative error')
    require((not edges and gap == 0) or (edges and gap > 0), 'strict sign')
    return (gap/main-1) if main else Q(0)


def log_interval(p, depth):
    """Enclose -log p with rationals by the positive series 2 atanh(z).

    z=(1-p)/(1+p). Bound the remainder after depth terms by replacing
    every unused odd denominator with 2*depth+1, then summing geometrically.
    """
    require(0 < p <= 1 and depth >= 1, 'log domain')
    z = (1-p)/(1+p)
    square = z*z
    term = 2*z
    lower = Q(0)
    for j in range(depth):
        lower += term/(2*j+1)
        term *= square
    return lower, lower+term/((2*depth+1)*(1-square))


def integrated(n, h, edges, delta, m, count):
    """Check the logarithmic estimate independently from the one rank count."""
    b = Q(delta*(m-2)**2, n)
    require(3 <= h <= m <= n and delta >= 1 and 16*b <= 1, 'log range')
    require(edges > 0 and 0 < count <= comb(n, m), 'log data')
    expected = Q(edges*comb(m, h), comb(n, h))
    probability = Q(count, comb(n, m))
    for depth in (1, 2, 4, 8, 16):
        lo, hi = log_interval(probability, depth)
        if lo >= (1-10*b)*expected and hi <= (1+10*b)*expected:
            return
        require(hi >= (1-10*b)*expected and lo <= (1+10*b)*expected,
                'integrated relative error')
    raise AssertionError('log enclosure inconclusive')


def probe(n, h, edges, delta, k, counts):
    signed = curvature(n, h, edges, delta, k, counts)
    if edges:
        integrated(n, h, edges, delta, k+2, counts[2])
        probe.logs += 1
        if 16*delta*k*k == n:
            probe.boundary += 1
    return signed


probe.logs = probe.boundary = 0


def growing_rank():
    """Three distinct edges, one common (h-1)-set, and three petals.

    An illegal j-set must contain the entire core and at least one petal.
    The closed count also cross-checks exhaustive enumeration for small h.
    """
    def count(n, h, j):
        extra = j-h+1
        bad = (comb(n-h+1, extra)-comb(n-h-2, extra)) if j >= h else 0
        return comb(n, j)-bad

    cases = 0
    for h in (3, 4, 6, 9, 16, 32, 64, 128, 256):
        if h <= 9:
            edges = [tuple(range(h-1))+(h-1+i,) for i in range(3)]
            rows = active_rows(h+2, edges)
            require(codegree(edges) == 3 and
                    all(t == count(h+2, h, j) for j, (t, *_) in enumerate(rows)),
                    'core and petals count')
        for k in (h-2, h-1, 2*h):
            for n in (48*k*k, 48*k*k+1, 480*k*k):
                probe(n, h, 3, 3, k, [count(n, h, k+j) for j in range(3)])
                cases += 1
    print(f'Growing edge size h=3 through 256, shared-core families: {cases} checks.')


def small():
    families = levels = transfers = 0
    for n in range(3, 15):
        for h in range(3, min(7, n)+1):
            rows = active_rows(n, list(aps(n, h)))
            rows.extend([[0]*4, [0]*4])
            families += 1
            for k, (t, s, ss, b) in enumerate(rows[:-2]):
                if not t:
                    continue
                identity(k, rows[k], rows[k+1][0], rows[k+2][0])
                levels += 1
                if k:
                    transfer(n, h, k, rows[k-1][3], b)
                    transfers += 1
    print(f'Direct AP enumeration through n=14, 3<=h<=min(n,7): '
          f'{families} families, {levels} moment checks, {transfers} transfers.')


def sparse_isolates():
    cases = []
    for h in range(3, 7):
        v = h+4
        complete = list(combinations(range(v), h))
        for edges in ([], complete[:1], complete[::3], list(aps(v, h)), complete):
            rows = active_rows(v, edges)
            delta = codegree(edges)
            require(add_isolates(rows, 2, v+2) == active_rows(v+2, edges),
                    'isolated-vertex summation')
            for k in range(h-2, h+5):
                for factor in (16, 16*h, 160*h):
                    n = factor*max(1, delta)*k*k
                    ex = add_isolates(rows, n-v, k+2)
                    identity(k, ex[k], ex[k+1][0], ex[k+2][0])
                    if delta <= comb(h, 2):
                        transfer(n, h, k, ex[k-1][3], ex[k][3])
                    cases.append(abs(probe(n, h, len(edges), delta, k,
                                               [r[0] for r in ex[k:]])))
    print(f'Isolated-vertex examples: {len(cases)} exact curvature checks, '
          f'maximum absolute relative error {max(cases)}.')


def boundary():
    for h in range(3, 10):
        k = h-2
        delta = comb(h, 2)
        step = lcm(*range(1, h))
        n = max(16*h*delta*k*k, 1+(2*h-3)*step)
        # Explicit pair with the maximum number of placements in an AP.
        x = (h-2)*step
        y = x+step
        witnesses = {(x-i*(step//(j-i)), step//(j-i))
                     for i, j in combinations(range(h), 2)}
        require(len(witnesses) == delta, 'distinct AP placements')
        for a, d in witnesses:
            progression = range(a, a+h*d, d)
            require(a >= 0 and progression[-1] < n and x in progression
                    and y in progression, 'placement witness')
        r = (n-1)//(h-1)
        e = r*n-(h-1)*r*(r+1)//2
        counts = [comb(n, k), comb(n, k+1), comb(n, h)-e]
        relative = probe(n, h, e, delta, k, counts)
        require(relative == Q(n**h, prod(n-i for i in range(h)))-1,
                'boundary factor')
    print('AP boundary k=h-2: 7 exact curvature checks, h=3 through 9.')


def sparse_triples(n=576):
    """Rank 2 on the full interval, including nonconstant extension counts.

    A progression together with one extra site gives a bad four-set. A
    four-set containing j progressions occurs j times in this count, and
    binom(j,2) times among pairs of APs sharing two sites. Correct these
    collisions using their common union. Separately count conflicts by
    placing one anchor a of the AP in the occupied pair {a,b}.
    """
    edges = list(aps(n, 3))
    ext = defaultdict(set)
    for a, b, c in edges:
        ext[a, b].add(c)
        ext[a, c].add(b)
        ext[b, c].add(a)
    delta = max(map(len, ext.values()))
    require(delta == 3, 'triple codegree')
    collisions = Counter()
    s = ss = 0
    for i, j in combinations(range(n), 2):
        extra = ext.get((i, j), ())
        d = n-2-len(extra)
        s += d
        ss += d*d
        for a, b in combinations(extra, 2):
            collisions[tuple(sorted((a, b, i, j)))] += 1
    excess = {comb(j, 2): j-1 for j in range(2, 5)}
    t4 = comb(n, 4)-len(edges)*(n-3)+sum(excess[c] for c in collisions.values())

    def completions(i, j):
        return ext[min(i, j), max(i, j)]

    ordered = 0
    for i, j, l in edges:
        for a, x, y in ((i, j, l), (j, i, l), (l, i, j)):
            # Both x and y must be legal when added separately to {a,b}.
            excluded = {a, x, y} | completions(a, x) | completions(a, y)
            # If b is also an anchor, each of the two orders appeared
            # twice. Charge one order to each choice of anchor.
            duplicates = len(completions(x, y) - excluded)
            ordered += 2*(n-len(excluded))-duplicates
    t2, t3 = comb(n, 2), comb(n, 3)-len(edges)
    identity(2, [t2, s, ss, ordered], t3, t4)
    require(t2*ss > s*s, 'positive variance')
    transfer(n, 3, 2, 6*len(edges), ordered)
    relative = probe(n, 3, len(edges), delta, 2, [t2, t3, t4])
    print(f'AP triples n={n}, k=2: |H|={len(edges)}, t2,t3,t4={t2},{t3},{t4}.')
    print(f'Sum D={s}, sum D^2={ss}, ordered conflicts={ordered}, '
          f'variance={Q(ss,t2)-Q(s,t2)**2}, signed relative error={relative}.')
    return t2, s, ss, ordered, t3, t4, len(edges)


def complement(n, h, first):
    """Compute three adjacent top coefficients by counting hitting sets."""
    covers = [0]*n
    target = 0
    for j, edge in enumerate(aps(n, h)):
        target |= 1 << j
        for x in edge:
            covers[x] |= 1 << j
    result = []
    for size in range(first+3):
        count = 0
        for subset in combinations(covers, size):
            hits = 0
            for included in subset:
                hits |= included
            count += hits == target
        result.append(count)
    require(not any(result[:first]) and result[first] > 0, 'top rank')
    return result[first:][::-1]


def tails():
    for n, h, m, expected in ((26, 6, 4, [602, 26, 1]),
                               (43, 11, 3, [3615, 60, 1])):
        r = n-m
        row = complement(n, h, m)
        require(row == expected, 'complement counts')
        minor = row[1]**2-row[0]*row[2]
        norm = (r-1)*(n-r+1)*row[1]**2-r*(n-r+2)*row[0]*row[2]
        require(norm < 0 and (minor < 0) == (h == 11), 'tail signs')
        print(f'Outside sparse range, h={h}, n={n}, r={r}: '
              f't_(r-2),t_(r-1),t_r={row}, minor={minor}, '
              f'cleared normalized minor={norm}.')


def mutations(record):
    t, s, ss, b, u, v, e = record
    corrupt = [
        ('one extension', lambda: identity(2, [t, s-1, ss, b], u, v)),
        ('two extensions', lambda: identity(2, [t, s, ss, b//2], u, v)),
        ('two extensions', lambda: identity(2, [t, s, ss+1, b], u, v)),
        ('conflict transfer', lambda: transfer(576, 3, 2, 6*e, 0)),
        ('relative error', lambda: curvature(576, 3, e, 3, 2, [t, u, v//2])),
        ('legal levels', lambda: curvature(575, 3, e, 3, 2, [t, u, v])),
        ('sparse range', lambda: curvature(191, 3, e, 3, 2, [t, u, v])),
        ('integrated relative error', lambda: integrated(576, 3, e, 3, 4, comb(576,4))),
    ]
    for label, test in corrupt:
        try:
            test()
        except AssertionError as exc:
            require(str(exc) == label, 'wrong mutation caught')
        else:
            raise AssertionError('mutation missed '+label)
    print(f'Mutations rejected for the expected reason: {len(corrupt)} of {len(corrupt)}.')


if __name__ == '__main__':
    small()
    sparse_isolates()
    boundary()
    lo, hi = log_interval(Q(1, 2), 16)
    require(Q(693147180559945, 10**15) < lo < hi < Q(693147180559946, 10**15),
            'interval for log two')
    growing_rank()
    sparse_triples(192)
    mutations(sparse_triples())
    print(f'Nonempty systems: {probe.logs} curvature and rational log checks, '
          f'{probe.boundary} at beta=1/16. Error factors 7 and 10 respectively.')
    tails()
    print('PASS')
