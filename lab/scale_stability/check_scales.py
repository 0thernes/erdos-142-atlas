"""Exact small cases for the dyadic estimates, using only Python 3.9+.

Bit w of an integer indexes the subset of [0,n) with incidence mask w.
This represents every subset simultaneously. For each fixed word size and
cell union, only the maximal occupancy is needed for an upper bound.
Test every single AP and selected disjoint AP lists. The checks do not
exhaust all possible lists. Python arithmetic is integral or rational.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

K = range(3, 7)
TOP = 16
FRACTIONS = (0, 1, 2, 4, 8, 128)


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def words(k, n):
    """Enumerate admissible words by directly intersecting shifted copies."""
    data = bytearray(((1 << n) + 7) // 8)
    for w in range(1 << n):
        for step in range(1, (n-1)//(k-1) + 1):
            starts = w
            for i in range(1, k):
                starts &= w >> (i * step)
            if starts:
                break
        else:
            data[w >> 3] |= 1 << (w & 7)
    return int.from_bytes(data, "little")


def cells(n):
    """Distinct AP supports plus selected subunions of AP partitions."""
    for a in range(n):
        yield ((a,),)
        for d in range(1, n-a):
            progression = tuple(range(a, n, d))
            for length in range(2, len(progression)+1):
                yield (progression[:length],)
    partitions = [[tuple(range(a, n, d)) for a in range(d)] for d in (3, 4, 5)]
    partitions.append([tuple(range(a, n, d)) for a, d in
                       ((0, 2), (1, 4), (3, 8), (7, 8))])
    seen = set()
    for parts in partitions:
        pieces = [c for c in parts if c]
        for count in range(2, len(pieces)+1):
            for selection in combinations(pieces, count):
                key = tuple(sorted(selection))
                if key not in seen:
                    seen.add(key)
                    yield key


def histogram(n):
    """Return a memoized occupancy classifier for all 2^n words."""
    full = (1 << (1 << n)) - 1
    columns = [(full // ((1 << (1 << i)) + 1)) << (1 << i) for i in range(n)]

    @lru_cache(None)
    def hits(s):
        if not s:
            return (full,)
        low = s & -s
        column = columns[low.bit_length()-1]
        prev = hits(s ^ low)
        return tuple((a & ~column) | (b & column)
                     for a, b in zip(prev + (0,), (0,) + prev))

    return hits


def enumerate_cases():
    # best[k,n,h,m] = max over the tested lists and words of size m of
    # (population fraction - volume fraction), BEFORE subtracting the deficit.
    r = {k: [0] for k in K}
    admissible, witness, best = {}, {}, {}
    masks = valid = singles = unions = 0
    for n in range(1, TOP+1):
        hits = histogram(n)
        by_size = hits((1 << n)-1)
        groups, scores, counts = {}, {}, {}
        for k in K:
            good = admissible[k, n] = words(k, n)
            groups[k] = [g & good for g in by_size]
            maximum = max(m for m, g in enumerate(groups[k]) if g)
            r[k].append(maximum)
            opt = groups[k][maximum]
            witness[k, n] = (opt & -opt).bit_length()-1
            masks += 1 << n
            counts[k] = bin(good).count("1") - 1
            valid += counts[k]
            scores[k] = [[0]*(maximum+1) for _ in range(4)]
        for parts in cells(n):
            bits = [i for c in parts for i in c]
            check(len(set(bits)) == len(bits), ("overlap", n, parts))
            h = (len(parts)-1).bit_length()
            v = len(bits)
            by_x = hits(sum(1 << i for i in bits))
            for k in K:
                good = admissible[k, n]
                if h:
                    unions += counts[k]
                else:
                    singles += counts[k]
                cap = sum(r[k][len(c)] for c in parts)
                check(not any(good & row for row in by_x[cap+1:]), ("capacity", k, n, parts))
                score = scores[k][h]
                for m in range(1, r[k][n]+1):
                    # Scan from the highest feasible population. Subsequent
                    # rows at this m can only decrease the discrepancy.
                    row = groups[k][m]
                    x = min(m, cap)
                    while not (row & by_x[x]):
                        x -= 1
                        check(x >= 0, ("empty size class", k, n, parts, m))
                    score[m] = max(score[m], x*n - m*v)
        for k in K:
            for m in range(1, r[k][n]+1):
                peak = 0
                for h in range(4):
                    peak = max(peak, scores[k][h][m])
                    best[k, n, h, m] = F(peak, n*m)
        hits.cache_clear()
    print(f"{masks} words checked, {valid} nonempty admissible words")
    print(f"{singles} single-AP and {unions} selected multi-AP word/list pairs")
    return r, admissible, witness, best


def scales(k, r, admissible, witness, best):
    d = [F(r[1 << j], 1 << j) for j in range(5)]
    theta = [1-b/a for a, b in zip(d, d[1:])]
    u = [F(0)]
    for drop in theta:
        check(0 <= drop <= F(1, 2), (k, drop))
        u.append(min(F(1), u[-1]/2 + 2*drop))
    for j in range(5):
        for m in range(TOP+1):
            check(r[m] <= m*d[j] + u[j]*r[1 << j], ("block", k, j, m))

    def error(ell, h):
        return 2*sum(theta[ell:ell+h+1]) + 2*u[ell]

    for h in range(4):
        for start in range(4-h):
            for stop in range(start+1, 5-h):
                total = sum(error(ell, h) for ell in range(start, stop))
                budget = 4 + (2*h+10)*sum(theta[start:stop+h])
                check(total <= budget, ("budget", k, h, start, stop))

    tests = meshes = 0
    for j in range(4):
        t = 1 << j
        for h in range(j+1):
            upper = error(j-h, h)
            box = [F(r[n], n) for n in range(1 << (j-h), 2*t+1)]
            check(max(box) <= min(box)*(1+(1 << (2*h+2))*upper), ("box", k, j, h))
            for b in FRACTIONS:
                # Exact least nonnegative common error for this tested family.
                observed = F(0)
                for n in range(t, 2*t+1):
                    for m in range(1, r[n]+1):
                        if (b+1)*m >= b*r[n]:
                            observed = max(observed, best[k, n, h, m] - (1-F(m, r[n])))
                check(observed <= upper, ("upper", k, j, h, b, observed, upper))
                tests += 1
                for n in range(t, 2*t+1):
                    for m in range(t, n+1):
                        if b*n <= (b+1)*m:
                            w = witness[k, m]
                            check((admissible[k, n] >> w) & 1, ("padding", k, m, n))
                            check(F(r[m], r[n]) <= F(m, n)+observed,
                                  ("prefix", k, j, h, b, m, n))
                if b and t % b == 0:
                    check(theta[j] <= 2*b*observed, ("converse", k, j, h, b, observed))
                    meshes += 1
                    q = t//b
                    # Even just the prescribed supported prefixes suffice.
                    grid = max(F(r[m], r[m+q])-F(m, m+q) for m in range(t, 2*t, q))
                    check(theta[j] <= 2*b*max(0, grid), ("mesh", k, j, b, grid))
    print(f"k={k}: r(1,2,4,8,16)={[r[1 << i] for i in range(5)]}, "
          f"{tests} common-error tests, {meshes} reverse bounds")
    return theta, u


def controls(r, admissible, profiles):
    # No error at all fails on the length-2 prefix in [0,4).
    check((admissible[3, 4] >> 0b0011) & 1, "prefix witness")
    gap = F(r[3][2], r[3][4]) - F(2, 4)
    check(gap == F(1, 6) and profiles[3][0][1] == F(1, 4), "positive mesh gap")

    # Negative control: dropping u from the claimed upper bound fails
    # although the current dyadic drop is EXACTLY ZERO.
    w, cell = 0b10111, 0b10101  # A={0,1,2,4}, cell={0,2,4}, step 2.
    check((admissible[4, 5] >> w) & 1 and r[4][5] == bin(w).count("1"), "optimizer")
    excess = F(bin(w & cell).count("1"), r[4][5]) - F(bin(cell).count("1"), 5)
    theta, u = profiles[4]
    check(2*theta[2] == 0 < excess == F(3, 20) <= 2*theta[2]+2*u[2], "residual needed")

    # With k=6 and n=4 the error vanishes. A near-optimizer supported on
    # three initial sites attains the deficit term exactly.
    check((admissible[6, 4] >> 7) & 1 and 1-F(3, r[6][4]) == F(1, 4), "deficit")
    theta, u = profiles[6]
    check(theta[1] == u[1] == 0, "deficit needed")
    print("Negative controls passed: prefix excess 1/6, residual needed at 3/20, deficit tight at 1/4.")


def main():
    r, admissible, witness, best = enumerate_cases()
    profiles = {k: scales(k, r[k], admissible, witness, best) for k in K}
    controls(r, admissible, profiles)


if __name__ == "__main__":
    main()
