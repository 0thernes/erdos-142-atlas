"""Independent exact verification of the two-band five-term construction.

Run with Python 3.9 or later, no dependencies. The finite projection proves
the circle lemma for all real intercepts and steps. The word checks below
are additional finite tests of the transfer, independent of the Lean proofs.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import accumulate, product


def require(ok, data):
    if not ok:
        raise ValueError(data)


def linear(xs):
    return all(z - y == y - x for x, y, z in zip(xs, xs[1:], xs[2:]))


def circle():
    # In units of 1/30 write x_i = a + i*b - 30*w_i, 0 <= a,b < 30.
    # Thus w_0 = 0, and the four increments of w all belong to {0,1}.
    feasible = {}
    for p in product((0, 1), repeat=5):
        for bits in product((0, 1), repeat=4):
            w = tuple(accumulate((0,) + bits))
            lo = [30 * v + (4, 22)[c] for v, c in zip(w, p)]
            hi = [30 * v + (14, 30)[c] for v, c in zip(w, p)]
            # max_i (lo_i - i*b) < min_i (hi_i - i*b).
            # All resulting pair constraints on b are strict. If 0
            # satisfies them then so do sufficiently small positive b.
            left, right = Fraction(0), Fraction(30)
            for i in range(5):
                for j in range(i):
                    left = max(left, Fraction(lo[i] - hi[j], i - j))
                    right = min(right, Fraction(hi[i] - lo[j], i - j))
            if left >= right:
                continue
            b = (left + right) / 2
            a = max(lo[i] - i*b for i in range(5))
            require(all(lo[i] <= a+i*b < hi[i] for i in range(5)), (p, w))
            # Doubled coordinates have the form
            # 2*a + 2*i*b - 30*(2*w_i + p_i), so this test is exact.
            lift = linear([2*v+c for v, c in zip(w, p)])
            cost = p[0] + p[4] - 2*p[2]
            require(cost == int(not lift), (p, w, left, right, cost, lift))
            key = ("".join(map(str, p)), "".join(map(str, w)))
            feasible[key] = cost
            print(*key, left, right, cost)
    require(len(feasible) == 8 and
            {k for k in feasible if feasible[k]} ==
            {("11000", "00111"), ("00011", "01223")}, feasible)
    print("512 cases, 8 feasible, 6 ordinary lifts, 2 positive costs")


def words(q, d):
    # q is an odd multiple of 15. Every boundary is on the digit grid.
    require(q % 30 == 15, q)
    alphabet = [i for i in range(q)
                if 4*q <= 30*i < 14*q or 22*q <= 30*i < 30*q]
    require(5 * len(alphabet) == 3*q, alphabet)
    levels = defaultdict(dict)
    for ds in product(alphabet, repeat=d):
        x = sum(a*q**i for i, a in enumerate(ds))
        weight = 0
        for i, a in enumerate(ds):
            power = q**(i+1)
            prefix = x % power
            require(4*power <= 30*prefix < 14*power or
                    22*power <= 30*prefix < 30*power, (q, ds, i))
            require((2*prefix >= power) == (2*a >= q), (q, ds, i))
            weight += int(2*prefix >= power)
        levels[weight][x] = tuple(2*x // q**i % q for i in range(d))
    num_ap = 0
    for level in levels.values():
        require(len(set(level.values())) == len(level), "lost injectivity")
        for x in level:
            for y in level:
                if y <= x or 4*y - 3*x >= q**d:
                    continue
                line = [x+i*(y-x) for i in range(5)]
                if not all(z in level for z in line):
                    continue
                num_ap += 1
                require(all(linear(row) for row in zip(*(level[z] for z in line))),
                        (q, d, line))
    require(num_ap > 0, (q, d))
    print(f"q={q} d={d} words={len(alphabet)**d} constant-weight positive-step APs={num_ap}")
    return max(levels.values(), key=len)


def family():
    level = words(15, 3)
    # 8^3 <= 1+3*(15-1)^2 < 9^3. The inner digits lie in [0,8/4).
    inner = defaultdict(list)
    for ds in product(range(2), repeat=3):
        inner[sum(a*a for a in ds)].append(sum(a*8**i for i, a in enumerate(ds)))
    sphere = max(inner.values(), key=len)
    energies = {x: sum(a*a for a in ds) for x, ds in level.items()}
    shifts = Counter(e-b for e in energies.values() for b in sphere)
    shift, count = shifts.most_common(1)[0]
    chosen = {x for x, e in energies.items() if e-shift in sphere}
    require(len(chosen) == count and count * (2*(1+3*14**2)-1) >=
            len(level)*len(sphere), "averaging bound")
    require(all(4*y-3*x not in chosen or 3*y-2*x not in chosen or 2*y-x not in chosen
                for x in chosen for y in chosen if y > x), chosen)
    print(f"weight slice={len(level)} sphere={len(sphere)} shift={shift} retained={count}")


if __name__ == "__main__":
    circle()
    words(45, 2)
    family()
