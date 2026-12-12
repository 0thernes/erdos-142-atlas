"""Exact finite certificate for a cyclic 32-step cap-set construction.

Uses Lu's Table 2 lower rates (arXiv:2611.30110) and the gadget from
Jack Linge's G33 (github.com/Jacklinge12/capset-capacity-bound, 9e6632a).
The admissibility tests below are on whole walks. No external code or
artifacts, numerical library, solver, or network access are required.

The logical implication to cap-set growth additionally uses the two-color
gluing and deletion lemmas, grouped-node theorem, filling argument, and
spectral argument. This script checks only their finite hypotheses.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from itertools import combinations_with_replacement

ROWS = (209, 57, 85, 177, 29, 109, 205, 229, 233, 173, 99, 139, 39, 120,
        75, 135, 180, 216, 116, 236, 226, 18, 156, 198, 170, 46, 78)
N, EMB = 32, 16
SLOTS = (2, 3, 5, 6, 7)
UPPER, LOWER = 21, 33
ORDINARY = (1, 2, 3, 0, 1, 0)
SPECIAL = (1, 3, 5, 0, 2, 0)
GRID = 10**20


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bit(r, i):
    return (r >> i) & 1


def src(r):
    return bit(r, 0)


def dst(r):
    return 1 - bit(r, 1)


def output(r):
    return 1 - bit(r, 4)


def row_type(r):
    return src(r), dst(r), sum(bit(r, i) for i in SLOTS), output(r)


def structure(rows=ROWS, ordinary=ORDINARY, special=SPECIAL, upper=UPPER,
              lower=LOWER, n=N, te=EMB):
    """Compute cyclic port states from all multisets of three rows."""
    require(len(rows) == len(set(rows)) == 27 and
            all(type(r) is int and 0 <= r < 256 for r in rows), "bad rows")
    require(0 < te < n and upper >= 0 and lower >= 0, "bad dimensions or limits")
    require(all(type(x) is int and x >= 0 for x in ordinary+special), "bad scores")
    states = {1: [], 2: []}
    rank = (1, 0, 2, 1)
    for triple in combinations_with_replacement(rows, 3):
        if len(set(triple)) == 1:
            continue
        witnesses = [i for i in range(8) if sum(bit(r, i) for r in triple) == 2]
        require(witnesses, f"no witness on {triple}")
        if any(i >= 2 for i in witnesses):
            continue
        s, t = sum(map(src, triple)), sum(map(dst, triple))
        # Identical rows always have rank 1 at both ends. Thus on a cycle
        # every transition preserves rank, and a nonidentical step forces
        # the entire cycle to stay in state 1 or entirely in state 2.
        require(rank[s] >= rank[t], "port rank increases")
        if rank[s] == rank[t]:
            require(s == t and s in states, "unexpected cyclic state")
            states[s].append(triple)
    live = {r for ts in states.values() for triple in ts for r in triple}
    types = sorted(set(map(row_type, live)))
    require(len(types) == len(ordinary) == len(special), "bad score lengths")
    ids = {r: types.index(row_type(r)) for r in live}
    zero_min = min(sum(1-src(r) for r in tri) for tri in states[1])
    def maximum(scores):
        return max(sum(scores[ids[r]] for r in tri) for tri in states[2])
    normal_max, special_max = maximum(ordinary), maximum(special)
    require(3*upper < n*zero_min, "state 1 not excluded")
    require(3*lower > (n-1)*normal_max + special_max, "state 2 not excluded")
    return ids, (len(states[1]), len(states[2]), types, zero_min, normal_max, special_max)


def matrix(X, Y, up, rows=ROWS, ordinary=ORDINARY, special=SPECIAL,
           upper=UPPER, lower=LOWER, n=N, te=EMB):
    """Exact integer DP after one rounding per seven-slot price.

    The common denominator is GRID**(5*n-1). There are exactly 5*n-1
    slots other than the embedding, independently of the chosen walk.
    """
    ids, _ = structure(rows, ordinary, special, upper, lower, n, te)
    def rounded(x):
        return -(-x*GRID // 1) if up else x*GRID // 1
    price = rounded(64 + Y), rounded(X)
    require(min(price) > 0, "invalid slot price")

    def choices(first, placed):
        options = [defaultdict(int), defaultdict(int)]
        for r in rows:
            factor = 1 if first else 2**output(r)
            for i in SLOTS:
                if not (placed and i == 5):
                    factor *= price[bit(r, i)]
            a = output(r) if first else None
            b = bit(r, 5) if placed else None
            score = (special if first else ordinary)[ids[r]] if r in ids else -1
            options[src(r)][dst(r), a, b, score] += factor
        return options

    normal = choices(False, False)
    # The two ports, output and embedding colors, zero count, lower score.
    paths = {(u, u, None, None, 0, 0): 1 for u in (0, 1)}
    for pos in range(n):
        edges = choices(pos == 0, pos == te) if pos in (0, te) else normal
        nxt = defaultdict(int)
        for (start, u, a, b, zeros, total), count in paths.items():
            for (v, out, emb, score), weight in edges[u].items():
                if zeros < 0 or score < 0:
                    # A blocker at any position suffices.
                    z, g = -1, -1
                elif zeros + 1-u > upper:
                    # No live continuation can pass. Retain all weight
                    # since a later blocker can still admit the walk.
                    z, g = upper+1, 0
                else:
                    z, g = zeros + 1-u, min(lower, total + score)
                key = (start, v, out if pos == 0 else a, emb if pos == te else b, z, g)
                nxt[key] += count * weight
        paths = nxt
    K = [[0, 0], [0, 0]]
    for (start, end, a, b, zeros, total), count in paths.items():
        if start == end and (zeros == -1 or (zeros <= upper and total >= lower)):
            K[a][b] += count
    return K


def spectral(X, Y, target, rays=((137, 6), (9, 718)), t=F(1000001, 1000000)):
    """Return conservative integer Perron margins in units of 10^-18.

    The integer diagnostics are relative to target**D. A positive margin
    in all three tests proves strict main and both strict tail bounds.
    """
    X, Y, t, target = map(F, (X, Y, t, target))
    (u, v), (w, z) = rays
    require(min(u, v, w, z) > 0 and u*z > v*w, "rays out of order")
    require(min(X, Y) > 0 and min(t, target) > 1, "nonpositive or trivial parameter")
    dimension = 36*N-8
    den = GRID**(5*N-1)
    A = den * target.numerator**dimension
    B = target.denominator**dimension
    scale = 10**18
    margins = []
    for up, x, y in [(False, X, Y), (True, X/t**z, Y*t**w), (True, X*t**v, Y/t**u)]:
        (a, b), (left, right) = matrix(x, y, up)
        require(min(a, b, left, right) > 0, "nonpositive matrix")
        # Round normalized entries outwards onto a common grid. Then use the
        # exact quadratic formula with integer square root. A strict tail
        # comparison uses the ceiling, and a strict main test uses the floor.
        def normalize(value):
            k = value * B * scale
            return -(-k // A) if up else k // A
        a, b, left, right = map(normalize, (a, b, left, right))
        discr = (a-right)**2 + 4*b*left
        lo = (a + right + isqrt(discr)) // 2
        hi = lo if (lo-a)*(lo-right) == b*left else lo + 1
        margin = scale-hi if up else lo-scale
        require(margin > 0, f"{'tail' if up else 'main'} spectral margin {margin}")
        margins.append(margin)
    return margins


# Lu arXiv:2611.30110, Table 2. Use the printed *lower* rates directly in the
# node construction. For each symbol one may always discard surplus weight.
ETA = F(313436531305, 10**12)
ZERO = {b: F(n, 10**12) for b, n in
        [(144, 328092514121), (182, 328035264355), (183, 328032524173),
         (252, 327984670844), (641, 327904358794)]}


def prices(z, s, v, p, q):
    """Check all four strict price tests of Lu's Appendix A.2 exactly."""
    z, s, v, p, q = map(F, (z, s, v, p, q))
    require(z > 1 and min(s, v, p, q) > 0, "invalid witness")
    beta = z / 3
    fiber = 12 + 44*s
    price = 48 + 2*fiber*v
    x, y = (4 + 4*z)/price, F(1, 16)
    U = beta*ETA*(3*x + 180*y)
    R = beta*ZERO[183]/U
    for b, u, h in [(252, F(251, 22), s**251), (641, 640/fiber, v**640),
                    (144, 137*x + 6*y, p**137 * q**6),
                    (182, 3*R + 178*y, p**9 * q**718 / U**3)]:
        require(h*(h-beta*ETA*u) < beta**2*ETA*ZERO[b], f"price failure {b}")
    return price*p, 128*q


# Target, s, v, p, q. The initial lower bound 2 follows strictly from the
# nine-point cap in dimension 3. Only exact rational arithmetic is used.
STEPS = (
    ("2.229315", "1.00349905862158", "1.00136922663505", "1.00569128039270", "1.00481409256864"),
    ("2.22965637", "1.00393312456745", "1.00153855445246", "1.00697369698293", "1.00541204015176"),
    ("2.2296568634", "1.00393373699097", "1.00153879332550", "1.00697552143828", "1.00541288416084"),
    ("2.22965686416", "1.00393373787607", "1.00153879367073", "1.00697552407509", "1.00541288538064"),
    ("2.22965686417", "1.00393373787743", "1.00153879367126", "1.00697552407915", "1.00541288538252"),
)


def main():
    ids, stats = structure()
    print("Dimensions", 36*N - 8, "blocking rows", sorted(set(ROWS) - set(ids)))
    print("Triple counts, types, zero minimum, score maxima", stats)
    z = "2"
    for target, *witnesses in STEPS:
        require(F(target) > F(z), "nonincreasing target")
        x, y = prices(z, *witnesses)
        margins = spectral(x, y, target)
        print(z, "->", target, "margins in 1e-18", margins, flush=True)
        z = target
    print("All finite inequalities passed.")


if __name__ == "__main__":
    main()
