# SPDX-License-Identifier: Apache-2.0
"""Exact finite checks for the maximum-degree-two argument in Sharp.tex.

Python 3.10+, standard library only. No network or filesystem operations.
Use --table to display every local ordinary-pair check.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod

P, X2 = Q(7, 8), Q(19, 28)
FAIR = Q(1, 2)


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def assignments(means):
    """All assignments of independent bits, each with its probability."""
    for bits in product((0, 1), repeat=len(means)):
        yield bits, prod((q if i else 1-q for i, q in zip(bits, means)), start=Q(1))


def table(edges, outputs, nonfair=None):
    """Mass of each output vector after enforcing all triple constraints."""
    nonfair = nonfair or {}
    names = sorted(set(''.join(edges)))
    check(all(len(e) == len(set(e)) == 3 for e in edges), edges)
    check(set(nonfair).issubset(names), nonfair)
    masses = {bits: Q(0) for bits in product((0, 1), repeat=len(outputs))}
    for bits, mass in assignments([nonfair.get(x, FAIR) for x in names]):
        z = dict(zip(names, bits))
        if all(not all(z[x] for x in edge) for edge in edges):
            masses[tuple(z[x] for x in outputs)] += mass
    return masses


def source(name, edges, outputs, nonfair, mass, q, count_u, count_pairs):
    """Direct truth table, including every pattern of forced output zeros."""
    tab = table(edges, outputs, nonfair)
    check(sum(tab.values()) == mass, name, tab)
    check(mass**2 <= P**(2*count_u)*X2**count_pairs, name, mass)
    for mask in tab:
        forced = sum(v for z, v in tab.items() if not any(i*j for i, j in zip(z, mask)))
        check(forced <= mass*(1-q)**sum(mask), name, mask, forced)
    print(f'{name:9} mass {mass}, zero masks {len(tab)} passed')
    return tab


def check_sources():
    u = Q(3, 7)
    source('unmatched', ('abc',), 'abc', {}, P, u, 1, 0)
    tri = source('triangle', ('abz', 'acd', 'bcd'), 'z', {}, Q(23, 32), u, 1, 1)
    pent = source('pentagon', ('abz', 'acd', 'cdy', 'bef', 'efy'), 'z', {}, Q(19, 32), u, 1, 2)
    check(tri[(0,)]*2 == Q(13, 16) and tri[(1,)]*2 == Q(10, 16), tri)
    check(pent[(0,)]*2 == Q(85, 128) and pent[(1,)]*2 == Q(67, 128), pent)
    d, s = Q(23, 28), Q(79, 98)
    qd, qs = Q(21, 46), Q(69, 158)
    dt = source('D', ('acd', 'cdz'), 'z', {'a': u}, d, qd, 0, 1)
    st = source('S', ('abc', 'cyz'), 'yz', {'a': u, 'b': u}, s, qs, 0, 1)
    check(dt[(1,)] == d*qd and st[(1, 0)] + st[(1, 1)] == s*qs, dt, st)
    return {'F': FAIR, 'U': u, 'D': qd, 'S': qs}, d, s


def second_moment(m, left, right, means):
    """Average the two-copy conditional survival event by enumeration."""
    sides = left + right
    n = 3-m
    check(len(left) == len(right) == n)
    # Enumerate the fair external bits once and duplicate every other bit.
    # The two independent copies share only these fair external bits.
    fair = [i for i, c in enumerate(sides) if c == 'F']
    rest = [i for i, c in enumerate(sides) if c != 'F']
    inner = [means[sides[i]] for i in rest] + [FAIR]*m
    total = Q(0)
    for fixed, p in assignments([FAIR]*len(fair)):
        ok = Q(0)
        for other, weight in assignments(inner):
            z = dict(zip(fair, fixed))
            z.update(zip(rest, other))
            if all(other[-m:]) and (all(z[i] for i in range(n)) or all(z[i+n] for i in range(n))):
                continue
            ok += weight
        total += p*ok**2
    # Independent direct formula for h(i,j) from the paper.
    a, b = (prod((means[c] for c in side if c != 'F'), start=Q(1)) for side in (left, right))
    alpha, beta = (FAIR**side.count('F') for side in (left, right))
    direct = sum(w*(1 - FAIR**m*(i*a+j*b-i*j*a*b))**2
                 for (i, j), w in assignments((alpha, beta)))
    check(total == direct, left, right, total, direct)
    return total


def check_pairs(verbose):
    means, d, s = check_sources()
    weak = dict(means, D=Q(9, 20), S=Q(3, 7))
    md, ms = Q(201, 200), Q(51, 50)
    check(weak['D'] <= means['D'] and weak['S'] <= means['S'])
    check(d**2 * md < X2 and s**2 * ms**2 < X2)
    for m in (1, 2):
        sides = [''.join(t) for t in combinations_with_replacement(means, 3-m)
                 if t.count('U') <= 2-m]
        rows = []
        weaker_rows = []
        for a, b in combinations_with_replacement(sides, 2):
            e = second_moment(m, a, b, means)
            r, t = (a+b).count('D'), (a+b).count('S')
            lhs = e**2 * (d**2/X2)**(2*r) * (s**2/X2)**t
            slack = X2**2 - lhs
            check(slack > 0, m, a, b, slack)
            weaker_e = second_moment(m, a, b, weak)
            weaker_slack = X2 - weaker_e/(md**r * ms**t)
            check(weaker_slack > 0, m, a, b, weaker_slack)
            weaker_rows.append((weaker_slack, a, b))
            if verbose:
                print(f'{m} {a:2} {b:2}  E(h^2) {e}  fourth-power margin {slack}')
                print(f'          weaker E(h^2) {weaker_e}  adjusted second-moment margin {weaker_slack}')
            rows.append((slack, a, b))
        check(len(rows) == (45 if m == 1 else 6), rows)
        minimum, a, b = min(rows)
        print(f'm={m} checked {len(rows)} patterns, least fourth-power margin {minimum} at {a}/{b}')
        minimum, a, b = min(weaker_rows)
        print(f'm={m} weaker checked {len(weaker_rows)} patterns, least adjusted second-moment margin {minimum} at {a}/{b}')
    check(P**2 * X2**2 == Q(19, 32)**2)
    check(X2 / P**2 == Q(304, 343))


def check_witness():
    points = [0, 1, 2, 3, 7, 9, 11, 18]
    edges = [set((a, b, c)) for a, b, c in combinations(points, 3) if a+c == 2*b]
    check(edges == [{0, 1, 2}, {0, 9, 18}, {1, 2, 3}, {3, 7, 11}, {7, 9, 11}])
    order = [1, 0, 2, 3, 4]
    cycle = [edges[i] for i in order]
    check([cycle[i]&cycle[(i+1)%5] for i in range(5)] == [{0}, {1, 2}, {3}, {7, 11}, {9}])
    check(all(not (cycle[i]&cycle[(i+2)%5]) for i in range(5)))
    check([x for x in points if sum(x in f for f in edges) == 1] == [18])
    independent = 0
    tau = t = len(points)
    for n in range(len(points)+1):
        for subset in combinations(points, n):
            surviving = [f for f in edges if f.isdisjoint(subset)]
            if not surviving:
                independent += 1  # complements of covers
                tau = min(tau, n)
            if all(f.isdisjoint(h) for f, h in combinations(surviving, 2)):
                t = min(t, n)
    check((independent, tau, t) == (152, 3, 2))
    check(Q(independent, 2**len(points)) == P**(tau-t) * X2)
    print('Eight-point 3-AP witness verified, pentagon multiplicities 1 2 1 2 1, I=152, tau=3, t=2')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--table', action='store_true')
    check_pairs(parser.parse_args().table)
    check_witness()
    print('All local rational checks passed. Graph decomposition and induction are separate.')
