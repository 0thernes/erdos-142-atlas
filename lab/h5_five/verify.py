"""Small exact checks for the AG(3,5) computation. Standard Python 3.10+."""
from collections import Counter
from itertools import combinations_with_replacement, product

F = range(5)
POINTS = list(product(F, repeat=3))
K = (0, 6, 9, 7, 0, -7)
# Elsholtz et al., arXiv:2310.03382v2 Fig. 4. Bit x+5*y, y increases upwards.
MASKS = (4415744, 32209826, 16686040, 12450520, 32209826)


def require(cond, context):
    if not cond:
        raise ValueError(context)


def weights(s):
    # The three incidence moments determine h1 and h2 once h3,h4,h5 are fixed.
    for h5 in range(31):
        for h4 in range(31 - h5):
            for h3 in range(31 - h4 - h5):
                h2 = s*(s-1)//2 - 3*h3 - 6*h4 - 10*h5
                h1 = 30 - h2 - h3 - h4 - h5
                if min(h2, h1) < 0 or h1 + 2*h2 + 3*h3 + 4*h4 + 5*h5 != 6*s:
                    continue
                if s == 8 and (h5 or h4 > 2):
                    continue
                if s >= 15 and h1:
                    continue
                q = h2 + h4
                if s % 2:
                    if q > 24 or 3*h2 + h4 < 25 - s:
                        continue
                elif q < 6 or 9*h2 + 13*h4 - 3*s > q*(q-1):
                    continue
                hist = (0, h1, h2, h3, h4, h5)
                yield sum(K[i]*n*(6*s - 54 - 5*i) for i, n in enumerate(hist))


def pencil():
    require(not list(weights(8)), "eight-point blocker")
    cost = {s: min(weights(s)) for s in range(9, 16)}
    require(list(cost.values()) == [-1650, -705, 261, 1233, 2121, 2835, 3770], cost)
    classes = [t for t in combinations_with_replacement(range(9, 19), 5) if sum(t) == 54]
    best = min(sum(cost[s] for s in t) for t in classes if t[-1] <= 15)
    large = [t for t in classes if t[-1] >= 16]
    require(best == 5 and len(classes) == 23, (best, classes))
    require(large == [(9,9,9,9,18), (9,9,9,10,17), (9,9,9,11,16), (9,9,10,10,16)], large)
    print("plane minima", cost, "class minimum", best)
    print("remaining parallel classes", large)


def mul(g, h):
    a, b, c = g
    x, y, z = h
    return ((a+x) % 5, (b+y) % 5, (c+z+a*y) % 5)


def chart(g):
    x, y, z = g
    return (x, y, (z - 3*x*y) % 5)


def lines_and_witness():
    lines = set()
    right = Counter()
    require(len(set(map(chart, POINTS))) == 125, "coordinate change")
    for a in POINTS:
        for d in POINTS[1:]:
            line = frozenset(tuple((x+i*y) % 5 for x, y in zip(a, d)) for i in F)
            lines.add(line)
            b = a
            orbit = set()
            for _ in F:
                orbit.add(chart(b))
                b = mul(b, d)
            require(b == a and len(orbit) == 5, (a, d))
            right[frozenset(orbit)] += 1
    require(len(lines) == 775 and lines == set(right) and set(right.values()) == {20}, "chart")
    S = {(x,y,z) for x,y,z in POINTS if MASKS[z] >> (x+5*y) & 1}
    require(len(S) == 70 and all(not l <= S for l in lines), "lower witness")
    require(all(0 <= m < 2**25 for m in MASKS) and len(MASKS) == 5, "encoding")
    hist = Counter(len(l & S) for l in lines)
    require([hist[i] for i in range(6)] == [35,40,225,220,255,0], hist)
    print("right progressions", sum(right.values()), "distinct supports", len(lines))
    print("witness occupancy", sorted(hist.items()))


if __name__ == "__main__":
    pencil()
    lines_and_witness()
