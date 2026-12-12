"""Exact finite checks independent of the Lean files. Run with Python 3.10+."""

from fractions import Fraction as Q
from itertools import accumulate, product


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def segments(n):
    """Represent every AP once. A singleton has its tightest bound at step one."""
    for a in range(n):
        yield 1 << a, 1, 1
        for d in range(1, n-a):
            mask = 1 << a
            for t, b in enumerate(range(a+d, n, d), 2):
                mask |= 1 << b
                yield mask, d, t


def finite(k):
    r, hosts, trials = [0], [[0]], 0
    for n in range(1, 17):
        edges = [p for p, _, t in segments(n) if t == k]
        free = [x for x in range(1 << n) if all(x & p != p for p in edges)]
        r.append(max(x.bit_count() for x in free))
        hosts.append([x for x in free if x.bit_count() >= r[n]-1])
    A = r[1], r[2], r[4], r[8], r[16]
    g = [2*a-b for a, b in zip(A, A[1:])]
    B = list(accumulate(g, initial=0))
    E = [Q(b, a) for a, b in zip(A, B)]
    for j, a in enumerate(A):
        check(0 <= B[j] <= 2*a)
        for n in range(1+(1 << j)):
            check(abs(r[n]*(1 << j) - n*a) <= B[j]*(1 << j), k, n, j)
    omega = []
    for j, loss in enumerate(g):
        m = 1 << j
        check(0 <= loss <= A[j])
        check(2*E[j+1] == E[j]+Q(loss, A[j])*(1+E[j+1]))
        ratios = [Q(r[n], n) for n in range(m, 2*m+1)]
        omega.append(max(ratios)/min(ratios)-1)
        check(Q(loss, A[j+1]) <= omega[-1] <= 8*E[j+1])
        for n in range(m, 2*m+1):
            R = r[n]
            for p, d, t in segments(n):
                # Multiply the discrepancy estimate by n R A[j+1].
                slack = 2*(d+2)*B[j+1]*R*n
                for x in hosts[n]:
                    c = (p & x).bit_count()
                    left = abs(c*n - R*t) - (R-x.bit_count())*n
                    check(c <= r[t] and left*A[j+1] <= slack, k, n, x, p)
                    trials += 1
    for j in range(4):
        for b in range(j+1, 5):
            # For each adjacent density ratio v >= 1 we have
            # 1 - 1/v <= log(v) <= v - 1. Use the stronger rational tests.
            lo = sum(Q(g[i], 2*A[i]) for i in range(j, b))
            hi = sum(Q(g[i], A[i+1]) for i in range(j, b))
            check(hi <= sum(omega[j:b]) <= 8*sum(E[j+1:b+1]) <= 16+48*lo)
            check(A[b] >= A[j]*A[b-j-1])
    counts = [sum(x.bit_count() == r[n] for x in hosts[n]) for n in range(1, 17)]
    print(f"k={k} r(1..16)={r[1:]} extremizers={counts}")
    print(f"g={g} B={B} AP checks={trials} (extremizers and one below)")


def maximal():
    # One unit is 1/3. Scale out the common denominator throughout.
    blocks = 0
    for x in product((0, 1, 4), repeat=6):
        for rate in (1, 2, 3):
            debt = [0]
            for j, value in enumerate(x):
                debt.append(max(0, debt[-1]+value-rate))
                check(debt[-1] == max(sum(x[i:j+1])-(j+1-i)*rate for i in range(j+2)))
            for h in range(1, 7):
                C = max(sum(x[i:i+h]) for i in range(7-h))
                for a in range(7-h):
                    bad = sum(t > 0 for t in debt[a+1:a+h+1])
                    check(rate*bad <= 2*C, x, rate, h, a)
                    blocks += 1
    print(f"Backward maximal recurrence passed for {blocks} blocks")


def curvature():
    # Finite four-term version, scaled by 1/3. Exhaust the integer grid
    # independently and check the rational optimum and a strict overshoot.
    cases = 0
    for e in product((0, 1, 3), repeat=3):
        P = list(accumulate(e, initial=0))
        for U in ((0, 3, 4, 5, 6), (0, 4, 4, 4, 4), (0, 2, 4, 5, 7)):
            def feasible(d):
                return (all(d[i]-d[i+1] <= e[i] for i in range(3))
                        and all(sum(d[i:i+h]) <= U[h] for h in range(1, 5)
                                for i in range(5-h)))

            M = min(Q(U[h]+sum(P[:h]), h) for h in range(1, 5))
            ramp = [max(0, M-p) for p in P]
            check(feasible(ramp))
            check(not feasible([max(0, M+Q(1, 120)-p) for p in P]))
            grid = [d for d in product(range(U[1]+1), repeat=4) if feasible(d)]
            check(max(d[0] for d in grid) == M.numerator // M.denominator)
            check(all(all(v >= max(0, d[0]-p) for v, p in zip(d, P)) for d in grid))
            cases += 1
    print(f"Curvature passed for {cases} profiles, {cases} strict overshoots rejected")


if __name__ == "__main__":
    for length in (3, 4, 5):
        finite(length)
    maximal()
    curvature()
