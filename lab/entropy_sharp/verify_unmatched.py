# SPDX-License-Identifier: Apache-2.0
"""Direct rational enumeration of 13 local rows and three integer hosts."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

RATE = Q(501, 500)
X2 = Q(19, 28)


def fee(m, l, r):
    if m == 1:
        return 16 if l == r == 2 else 6 if 2 in (l, r) else 0
    return 14 if l == r == 1 else 5 if 1 in (l, r) else 0


def check(b, label):
    if not b:
        raise ValueError(label)


def bits(n):
    return product((0, 1), repeat=n)


def moment(m, l, r):
    # Integrate the common and biased sites privately before squaring.
    a, b = 3-m-l, 3-m-r
    value = 0
    for s in bits(a+b):
        w = 0
        for z in bits(m+l+r):
            u, v = z[m:m+l], z[m+l:]
            if all(z[:m]) and (all(s[:a]+u) or all(s[a:]+v)):
                continue
            prob = prod(Q(3 if y else 4, 7) for y in z[m:])
            w += Q(1, 2**m)*prob
        value += w*w
    return value / (2**(a+b))


def rows():
    table = {}
    for m in (1, 2):
        for l, r in product(range(4-m), repeat=2):
            z = moment(m, l, r)
            c = fee(m, l, r)
            check(z * RATE**4 < X2 * RATE**c, (m, l, r))
            if c == 0:
                check(z <= Q(43, 64), (m, l, r))
            table[m, l, r] = z
            print(f"m={m} l={l} r={r}  second moment {z}  charge {c}")
    check(len(table) == 13, len(table))
    return table


def host(points, expected, table):
    E = [frozenset((a, b, c)) for a, b, c in combinations(points, 3) if a+c == 2*b]
    edges = [(i, j) for i, j in combinations(range(len(E)), 2) if E[i] & E[j]]
    check(max(sum(x in e for e in E) for x in points) <= 2, points)
    count = 0
    tau = t = len(points)
    for v in bits(len(points)):
        hits = {x for x, y in zip(points, v) if y}
        alive = [e for e in E if not e & hits]
        if not alive:
            count += 1
            tau = min(tau, len(hits))
        if all(not a & b for a, b in combinations(alive, 2)):
            t = min(t, len(hits))
    best = (-1, -1)
    scores = []
    for k in range(len(E)//2+1):
        for M in combinations(edges, k):
            used = {v for pair in M for v in pair}
            if len(used) != 2*k:
                continue
            key = k, sum(len(E[i] & E[j]) == 2 for i, j in M)
            if key < best:
                continue
            if key > best:
                best, scores = key, []
            U = [e for i, e in enumerate(E) if i not in used]
            S = set().union(*U)
            codes = [(len(E[i] & E[j]), len(E[i] & S), len(E[j] & S)) for i, j in M]
            scores.append((sum(fee(*c) for c in codes), codes))
    p = Q(count, 2**len(points))
    check((len(E), count, tau, t, min(scores)[0]) == expected, points)
    for charge, codes in scores:
        check(p**2 <= Q(7, 8)**(2*(len(E)-2*best[0])) * prod(table[c] for c in codes), codes)
        if charge <= 4*best[0]:
            check(p**2 <= Q(7, 8)**(2*tau) * Q(304, 343)**t, points)
    print(f"{points}  I={count} tau={tau} t={t} charges={sorted(c for c, _ in scores)} limit={4*best[0]}")


if __name__ == "__main__":
    tab = rows()
    host([0, 1, 2, 10, 18, 100, 182], (3, 89, 2, 1, 0), tab)
    host([0, 1, 2, 10, 18, 26, 100, 174, 300, 426], (5, 581, 3, 2, 5), tab)
    host([0, 1, 2, 3, 7, 9, 11, 18], (5, 152, 3, 2, 10), tab)
    print("PASS all 13 local rows and three complete integer examples.")
