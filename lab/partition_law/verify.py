"""Exhaustive small instances for the arithmetic partition law.

Run with Python 3.8 or newer. All bounds use fractions. The proof in
Lean is independent of these checks, which include a smaller carry built
from relative changes in place of logarithmic changes.
"""

from fractions import Fraction as F

LIMIT = 12
Q = 3
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def points(bits):
    return tuple(i for i in range(bits.bit_length()) if bits >> i & 1)


def blocks(n):
    """All nonempty AP cells, counting each singleton only once."""
    for start in range(n):
        yield 1 << start
        for step in range(1, n - start):
            bits = 1 << start
            for end in range(start + step, n, step):
                bits |= 1 << end
                yield bits


def partitions(n, cells):
    """The least remaining point forces the first cell of each partition."""
    def visit(left, room):
        if not left:
            yield ()
        elif room:
            point = left & -left
            for cell in cells:
                if cell & point and cell & left == cell:
                    for tail in visit(left ^ cell, room - 1):
                        yield (cell,) + tail

    return tuple(visit((1 << n) - 1, Q))


def maxima(n, k):
    """Enumerate all subsets against the forbidden APs of length exactly k."""
    banned = [sum(1 << (a + i * d) for i in range(k))
              for d in range(1, n) for a in range(n - (k - 1) * d)]
    best, winners = 0, []
    for s in range(1 << n):
        if pop(s) < best or any(s & e == e for e in banned):
            continue
        if pop(s) > best:
            best, winners = pop(s), []
        winners.append(s)
    return best, winners


def scales(r):
    """At j return (3**j, b_j, rational carry, scale_j)."""
    a, carry, previous = 1, F(0), None
    while a < len(r):
        b = F(2 * sum(r[:a + 1]), a * (a + 1))
        if previous is not None:
            require(0 < b <= previous, "decreasing majorant")
            carry = F(3, 4) * carry + 6 * (1 - b / previous)
        scale = F(r[a] ** 2, a)
        for m in range(1, len(r)):
            for x in range(r[m] + 1):
                require(F(x * x, m) <= x * b + carry * scale,
                        ("cell", a, m, x))
        yield a, b, carry, scale
        a, previous = 3 * a, b


def check_energy(n, mass, raw, q, levels):
    """raw is Energy.lean's energy. Return the normalized collision factor."""
    for a, b, carry, scale in levels:
        require(raw <= mass * b + q * carry * scale,
                ("aggregate", n, mass, raw, q, a))
        if q * a <= n:
            require(raw <= (1 + carry) * n * b ** 2,
                    ("weighted", n, mass, raw, q, a))
    return F(n, mass ** 2) * raw


def fractional_cover(s, levels):
    # The first three points form a triangle of pairs, each of weight 1/2.
    # No partition supported on these cells can cover that triangle.
    n = 9
    cells = ((0, 1), (1, 2), (0, 2), (3, 4, 5), (6, 7, 8), (3, 4, 5, 6, 7, 8))
    masks = tuple(sum(1 << i for i in c) for c in cells)
    require(set(masks) <= set(blocks(n)), "fractional AP cells")
    for i in range(n):
        require(sum((c >> i) & 1 for c in masks) == 2, "fractional coverage")
    raw = sum(F(pop(s & c) ** 2, 2 * pop(c)) for c in masks)
    value = check_energy(n, pop(s), raw, F(len(masks), 2), levels)
    print(f"overlapping fractional cover n=9 weights=1/2 Q=3 S={points(s)} Y={raw} factor={value}")


def verify(k):
    records = [maxima(n, k) for n in range(LIMIT + 1)]
    r = [item[0] for item in records]
    levels = tuple(scales(r))
    print(f"k={k}")
    print("n  r  extremizers  partitions  pairs  maximum")
    peak, witness, total = F(0), None, 0
    for n in range(1, LIMIT + 1):
        mass, winners = records[n]
        cells = tuple(blocks(n))
        # Cross-check the AP generator against all nonempty subsets.
        def constant_gap(mask):
            seq = points(mask)
            return len({b - a for a, b in zip(seq, seq[1:])}) <= 1

        require(set(cells) == {x for x in range(1, 1 << n) if constant_gap(x)},
                "AP cell completeness")
        parts = partitions(n, cells)
        require(len(set(parts)) == len(parts), "partition uniqueness")
        require(all(len(P) <= Q and sum(P) == (1 << n) - 1 for P in parts),
                "partition coverage")
        best = F(0)
        for s in winners:
            score = {c: F(pop(s & c) ** 2, pop(c)) for c in cells}
            for P in parts:
                raw = sum(score[c] for c in P)
                value = check_energy(n, mass, raw, len(P), levels)
                require(value >= 1, "Cauchy lower bound")
                best = max(best, value)
                if value > peak:
                    peak = value
                    witness = (n, points(s), tuple(map(points, P)))
        cases = len(parts) * len(winners)
        total += cases
        print(f"{n:2} {mass:2} {len(winners):11} {len(parts):11} {cases:6}  {best}")
    n, chosen, part = witness
    require(peak > 1, "equal-density prediction must fail")
    print(f"peak={peak} n={n} S={chosen} cells={part}")
    print(f"negative control rejected: exact equal densities would give {peak} <= 1")
    fractional_cover(records[9][1][0], levels)
    print(f"PASS {total} extremizer-partition pairs and a fractional cover")
    return total


if __name__ == "__main__":
    print("Y = sum w_i x_i^2/m_i. Maxima refer to the collision factor n Y/r^2.")
    print("Cells are nonempty arithmetic progressions of arbitrary length and step.")
    print("Scales 1, 3, 9 use relative drops 1 - b_(j+1)/b_j in the carry.")
    count = sum(verify(k) for k in (3, 4))
    print(f"PASS total pairs={count}")
