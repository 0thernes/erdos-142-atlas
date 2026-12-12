"""Finite checks for the triple potential. Run with Python 3.10+, no dependencies.

All subsets on 16 sites are classified for k=3,4,5. A separate exact search
computes every maximum through 32 sites for 3 <= k <= 33. Larger k have
the same values as k=33 throughout this range. All ratios use Fraction.
"""

from fractions import Fraction as Q
from itertools import accumulate

LIMIT = 32
BRUTE = 16


def check(ok, *why):
    if not ok:
        raise AssertionError(why)


def brute(k):
    """One mask gives a subset of every interval containing its support."""
    patterns = [sum(1 << (a + i * step) for i in range(k))
                for step in range(1, BRUTE)
                for a in range(BRUTE - (k - 1) * step)]
    best = [0] * (BRUTE + 1)
    for mask in range(1 << BRUTE):
        if all((mask & pattern) != pattern for pattern in patterns):
            n = mask.bit_length()
            best[n] = max(best[n], mask.bit_count())
    return list(accumulate(best, max))


def exact(k):
    """Exhaustive branch and bound, using only previously computed maxima.

    The optimum grows by zero or one. A set improving on r(n-1) must contain
    the first site. At position p>0, at most r(n-p) further sites can be used.
    Adding p can only create a progression ending there. Failure to achieve
    the target after these two pruning rules certifies the previous optimum.
    """
    forbidden = [[sum(1 << (p - i * step) for i in range(1, k))
                  for step in range(1, p // (k - 1) + 1)]
                 for p in range(LIMIT)]
    r = [0]

    def search(mask, p, need):
        if need == 0:
            return mask
        if r[n - p] < need:
            return None
        if all(mask & prev != prev for prev in forbidden[p]):
            found = search(mask | (1 << p), p + 1, need - 1)
            if found is not None:
                return found
        return search(mask, p + 1, need)

    witness = 0
    for n in range(1, LIMIT + 1):
        found = search(1, 1, r[-1])
        if found is not None:
            witness = found
        points = {i for i in range(n) if witness >> i & 1}
        check(len(points) == r[-1] + int(found is not None), "size", k, n)
        for a in points:
            for b in points:
                if a < b:
                    check(any(a + i * (b - a) not in points for i in range(2, k)),
                          "forbidden progression", k, n, a, b)
        r.append(len(points))
    if k <= 5:
        check(r[:BRUTE+1] == brute(k), "independent subset enumeration", k)
    return r


def potential(r, m):
    """Maximize over ordered triples, including zero parts.

    For q=2 a part x>m can be replaced by x-m with q=1, since
    r(x) <= r(x-m)+r(m). Thus restricting all parts to [0,m] preserves
    B. This also computes B at the terminal endpoint m=32 without r(64).
    We cross-check the unrestricted definition whenever 2m <= LIMIT.
    """
    def compute(cap):
        return max(r[x] + r[y] + r[q*m-x-y] - q*r[m]
                   for q in (1, 2)
                   for x in range(min(cap, q*m) + 1)
                   for y in range(max(0, q*m-x-cap), min(cap, q*m-x) + 1))
    B = compute(m)
    check(0 <= B <= r[m], "potential", m, B, r)
    if 2*m <= LIMIT:
        check(B == compute(2*m), "restriction", m, r)
    return B


def splits(k, r):
    scales = [1 << j for j in range(LIMIT.bit_length())]
    B = [potential(r, m) for m in scales]
    F = [r[m] for m in scales]
    L, lower = [], []
    for j, m in enumerate(scales[:-1]):
        D = 2*F[j] - F[j+1]
        check(0 <= D <= F[j] and B[j+1] <= B[j] + 2*D, "recurrence", k, j)
        b, c, d = Q(B[j], F[j]), Q(B[j+1], F[j+1]), Q(D, F[j])
        loss, x, y = max(((Q(r[x] + r[n-x], r[n]) - 1, x, n-x)
                          for n in range(m, 2*m+1) for x in range(n+1)),
                         key=lambda t: t[0])
        check(0 <= loss <= min(Q(4, 5), b+d), "cut", k, j, x, y)
        check(loss <= 2*(b-c) + 14*d/(4-d), "step", k, j)
        L.append(loss)
        # 2(t-1)/(t+1) <= log(t) for t=2/(2-d) >= 1.
        lower.append(2*d/(4-d))
        if k <= 5:
            print(f"k={k} j={j} F={F[j]} F_next={F[j+1]} B={B[j]} "
                  f"B_next={B[j+1]} D={D} L={loss} cut={x}+{y}")
        if (k, j) == (3, 3):
            check((F[j], F[j+1], x, y, r[5], r[10], loss, D)
                  == (4, 8, 5, 5, 4, 5, Q(3, 5), 0), "issue 2 witness")
    for a in range(len(scales)):
        for end in range(a, len(scales)):
            total = sum(L[a:end], Q(0))
            delta_lo = sum(lower[a:end], Q(0))
            tight = 2*(Q(B[a], F[a]) - Q(B[end], F[end])) + 7*delta_lo
            check(total <= tight <= 2 + 7*delta_lo, "block", k, a, end-a)
            check(total <= Q(9, 5) + 7*delta_lo, "endpoint", k, a, end-a)
            # Upper bounds for the two intercepts. Exact at zero log cost.
            yield k, a, end-a, total, delta_lo


def scalar_test():
    """Sharpness of the coefficient for this scalar potential step only.

    For b=1-d, c=(b+2d)/(2-d), L=1 and 0<d<=1/2, the residual
    R=L-2(b-c) equals d(7-2d)/(2-d). The bounds
      2d/(4-d) <= log(2/(2-d)) <= d/(2-d)
    trap R/log(2/(2-d)) between 7-2d and 7-d(1-2d)/(4-2d).
    Both converge to 7. No claim is made that interval maxima realize this.
    """
    for t in range(1, 101):
        d = Q(1, 2**t)
        b = 1-d
        c = (b+2*d)/(2-d)
        loss = min(1, b+d)
        R = loss - 2*(b-c)
        check(0 < b <= 1 and 0 < c <= 1 and loss == 1, "scalar range", t)
        check(R == d*(7-2*d)/(2-d), "residual", t)
        lo = R / (d/(2-d))
        hi = R / (2*d/(4-d))
        check(7-2*d == lo <= hi == 7-d*(1-2*d)/(4-2*d) <= 7, "squeeze", t)
    print("Scalar step passed for d=2^-t, t=1..100. Both coefficient bounds tend to 7.")


def main():
    blocks = []
    for k in range(3, LIMIT+2):
        r = exact(k)
        if k <= 5:
            print(f"k={k} r(0..{LIMIT})={','.join(map(str, r))}")
        blocks.extend(splits(k, r))
    check(len(blocks) == (LIMIT-1)*LIMIT.bit_length()*(LIMIT.bit_length()+1)//2,
          "incomplete blocks")
    print(f"Checked {3*(1 << BRUTE)} masks independently through {BRUTE} sites.")
    print(f"Checked {len(blocks)} blocks through {LIMIT} sites for k=3..{LIMIT+1}.")
    for cost in (14, 7):
        upper, k, a, H, delta = max((total-cost*lo, k, a, H, lo)
                                    for k, a, H, total, lo in blocks)
        check((upper, k, a, H, delta) == (Q(3, 5), 3, 3, 1, 0), "winner", cost)
        print(f"Cost {cost}, finite maximum {upper} at k={k}, a={a}, H={H}, "
              f"log lower bound {delta}.")
    scalar_test()


if __name__ == "__main__":
    main()
