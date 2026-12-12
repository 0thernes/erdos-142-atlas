"""Finite challenges for the power-profile arguments. Standard library only."""
from fractions import Fraction
from itertools import product


def require(ok, case):
    if not ok:
        raise ValueError(case)


def extrema():
    # Test every subset of [0,16). A valid mask contributes to every interval
    # at least as large as its bit length, including shorter initial intervals.
    size = 16
    rows = {}
    backward = 0
    for k in range(3, 9):
        forbidden = [sum(1 << (a + d * i) for i in range(k))
                     for d in range(1, size) for a in range(size - (k - 1) * d)]
        row = [0] * (size + 1)
        for mask in range(1 << size):
            if all(mask & ap != ap for ap in forbidden):
                z = mask.bit_length()
                row[z] = max(row[z], mask.bit_count())
        for y in range(1, size + 1):
            row[y] = max(row[y], row[y - 1])
            require(row[y] == y if y < k else k - 1 <= row[y] < y, (k, y))
            if k > 3:
                require(rows[k - 1][y] <= row[y], ("nesting", k, y))
            for n in range(1, y + 1):
                require(row[n] <= row[y] <= row[n] + row[y - n], ("blocks", k, n, y))
                require(row[y] * n <= 2 * row[n] * y, ("density", k, n, y))
                for v in range(6):
                    if y < (1 << v) * row[y]:
                        require(n < (1 << (v + 1)) * row[n], ("low_back", k, n, y, v))
                        backward += 1
        rows[k] = row
    require(rows[3][1:11] == [1, 2, 2, 3, 4, 4, 4, 4, 5, 5], rows[3])
    # Synthetic block-compatible densities 1/2 and 2/3 require the extra bit.
    require(2 * 2 <= 2 * 1 * 3 and 3 < 2 * 2 and not 2 < 2 * 1, "bit loss")
    print("Exact subset checks passed for 96 interval optima and", backward, "backward transfers.")


def bridge():
    # Three synthetic lengths 2^9, 2^18, 2^27 and four nested densities
    # 2^(-e). The endpoint test reads 4 * 4^3 < 2^9 at all three lengths.
    # These are algebraic stress cases, with no claim that AP sets realize them.
    require(4 * 4**3 < 2**9, "separation")
    profiles = [(9, a, b, 0) for a in range(10) for b in range(a + 1)]
    tiny = {p: {i for i in range(3) if p[i] - p[i + 1] >= 2} for p in profiles}
    valid = {(p, q) for p, q in product(profiles, repeat=2)
             if all(a <= b + 1 for a, b in zip(p, q))}
    triples = hits = singles = 0
    cases = set()
    for x, n, y in product(profiles, repeat=3):
        if (x, n) not in valid or (n, y) not in valid or (x, y) not in valid:
            continue
        triples += 1
        l, c, r = tiny[x], tiny[n], tiny[y]
        require(l and c and r, (x, n, y))
        if len(l) == len(r) == 1:
            singles += 1
            require(min(l) <= min(r), ("order", x, n, y))
        for j in range(3):
            if min(l) >= j >= max(r):
                require(j in l & c & r, ("bridge", j, x, n, y))
                hits += 1
                cases.add(j)
    require(cases == {0, 1, 2} and 0 < singles < triples, "missing coverage")
    # Reverse labels become possible when the block inequality is dropped.
    p, q = (9, 9, 9, 0), (9, 0, 0, 0)
    require((p, q) not in valid and tiny[p] == {2} and tiny[q] == {0}, "reverse control")
    print("Synthetic checks passed for", triples, "admissible triples,",
          singles, "unique endpoint pairs and", hits, "bridge instances.")


def rates():
    for a, k, value in ((12, 4097, Fraction(7, 26611)), (6, 65, Fraction(4, 217))):
        b = (k - 1).bit_length()
        require(b == a + 1 and (k - 2).bit_length() == a, k)
        require((2 - Fraction(a, b)) / (k - 3) == value, ("weight", k))
    print("Both endpoint exponents and rational weight calculations passed.")


def staggered():
    # Independent monotone paths for F_4 and F_5. They can cross each other.
    paths = [p for p in product(range(9), repeat=3) if p[0] <= p[1] <= p[2]]
    trials = reverse = tied = 0
    for a, b in product(paths, repeat=2):
        scores = [(6, u, v, 0) for u, v in zip(a, b)]
        require(scores[0][0] >= scores[-1][-1] + 3 * 2, scores)
        tags = [{i for i in range(3) if row[i] >= row[i+1] + t}
                for row, t in zip(scores, (1, 2, 2))]
        require(all(tags), scores)
        trials += 1
        reverse += any(u < v for u, v in zip(a, b))
        l, c, r = tags
        for j in range(3):
            if min(l) >= j >= max(r):
                require(j in l & c & r, ("staggered order", j, scores))
                tied += 1
    require(0 < reverse < trials and tied > 0, (trials, reverse, tied))
    # Check geometric cells, including loss of reach from proportional radii.
    for m, beta in [(4094, Fraction(12, 13)), (62, Fraction(6, 7))]:
        eta = Fraction(1, 100 * m)
        p = (1 - eta) / (1 + eta)
        require(beta < p**m, ("reach", m))
        for h in [1, m // 2, m]:
            l, r = p**h, p**(h-1)
            mid = (l + r) / 2
            require(l == mid * (1 - eta) and r == mid * (1 + eta), ("cell", m, h))
    print("Integer score checks passed for", trials, "paths,",
          reverse, "with unordered scores and", tied, "forced labels. Geometric cells passed.")


if __name__ == "__main__":
    extrema()
    bridge()
    rates()
    staggered()
