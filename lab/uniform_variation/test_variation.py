"""Exact, independent finite checks for UniformVariation.lean. Python 3.12, stdlib.

All intervals [0,n) with 3 <= k <= n <= 14. An AP cell is nonempty.
Singletons count once, independent of the (immaterial) positive step.
The search includes every unordered partition into AP cells of every size.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt

LIMIT = 14


def cells_by_start(n):
    """Masks of all nonempty APs, grouped by first term."""
    cells = [[1 << a] for a in range(n)]
    for a in range(n):
        for d in range(1, n - a):
            mask = 1 << a
            for b in range(a + d, n, d):
                mask |= 1 << b
                cells[a].append(mask)
    return cells


def extremizers(n, k):
    """Descending sizes, independent of the AP-cell generator."""
    forbidden = [sum(1 << (a + i*d) for i in range(k))
                 for d in range(1, (n-1)//(k-1) + 1)
                 for a in range(n - (k-1)*d)]
    for size in range(n, -1, -1):
        best = []
        for choice in combinations(range(n), size):
            mask = sum(1 << a for a in choice)
            if not any(mask & f == f for f in forbidden):
                best.append(mask)
        if best:
            return size, best
    raise AssertionError("empty set missing")


def partition_data(n, cells):
    """DP for exact partition counts, with no permutation duplicates."""
    full = (1 << n) - 1
    count = [[0]*(n+1) for _ in range(full+1)]
    count[0][0] = 1
    for mask in range(1, full+1):
        first = (mask & -mask).bit_length()-1
        row = count[mask]
        for cell in cells[first]:
            if cell & mask == cell:
                rest = mask ^ cell
                prev = count[rest]
                for h in range(rest.bit_count()+1):
                    row[h+1] += prev[h]
    # Any partition of a set into j APs may be refined to every larger
    # count up to its size, by splitting off singletons from endpoints.
    least = [next(i for i, x in enumerate(row) if x) for row in count]
    for mask, row in enumerate(count):
        assert all(row[least[mask]:mask.bit_count()+1])
    # TV is the largest signed excess of a union of cells. A subset U
    # occurs as such a union iff h >= least[U] + least[complement of U].
    # Complementary U have opposite signed excess, so use absolute values.
    unions = [(mask, mask.bit_count(), least[mask]+least[full ^ mask])
              for mask in range(1 << (n-1))]
    return count[full], unions


def maxima(n, r, a, unions):
    """Maximum numerator n*r*TV for each exact cell count h."""
    best = [0]*(n+1)
    for u, length, h in unions:
        score = abs(n*(u & a).bit_count() - r*length)
        if score > best[h]:
            best[h] = score
    for h in range(2, n+1):
        best[h] = max(best[h], best[h-1])
    assert best[1] == 0 and best[n] == r*(n-r)
    return best


def brute(n, r, a, cells):
    """Check the union method by explicitly walking small partitions."""
    count, best = [0]*(n+1), [0]*(n+1)

    def walk(mask, h, total):
        if not mask:
            count[h] += 1
            best[h] = max(total, best[h])
            return
        first = (mask & -mask).bit_length()-1
        for c in cells[first]:
            if c & mask == c:
                walk(mask ^ c, h+1, total+max(0, n*(a & c).bit_count()-r*c.bit_count()))

    walk((1 << n)-1, 0, 0)
    return count, best


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    stats = Counter()
    primes = [p for p in range(2, LIMIT+1)
              if all(p % j for j in range(2, isqrt(p)+1))]
    sizes = {k: list(range(LIMIT+1)) for k in range(3, LIMIT+1)}
    for n in range(3, LIMIT+1):
        cells = cells_by_start(n)
        counts, unions = partition_data(n, cells)
        peak = Fraction(0)
        num = 0
        for k in range(3, n+1):
            r, masks = extremizers(n, k)
            sizes[k][n] = r
            stats["(n,k) pairs"] += 1
            num += len(masks)
            for a in masks:
                best = maxima(n, r, a, unions)
                stats["extremizers"] += 1
                stats["extremizer-partition pairs covered"] += sum(counts)
                if n <= 8:
                    assert brute(n, r, a, cells) == (counts, best)
                    stats["pairs explicitly traversed"] += sum(counts)
                for p in primes:
                    if p > k:
                        break
                    peak = max(peak, Fraction(best[p], n*r))
                    # All h <= p^s, including h > p. Higher s only weakens
                    # the Lean inequality, so the smallest valid s suffices.
                    for h in range(1, n+1):
                        s = 0
                        while p**s < h:
                            s += 1
                        assert p*best[h] <= (s+2)*n*r, (n,k,a,p,h,s)
                        stats["variation checks"] += 1
                        for q in primes:
                            if q+2 <= p <= (p-q)**2:
                                assert (q-1)*p*best[h] <= (p+h*(p-q+1))*n*r
                                stats["sharpVariation checks"] += 1
                        # Retain the exact (n-1) rounding term, giving an
                        # even smaller RHS than replacing it by n.
                        for d in range(1, 7):
                            bound = (p**d-(p-1)**d)*n*r + h*(n-1)*r
                            assert (p-1)**d*best[h] <= bound, (n,k,a,p,h,d)
                            stats["refined checks"] += 1
        print(f"n={n:2d}  extremizers={num:4d}  AP partitions={sum(counts):10d}"
              f"  peak TV for h<=p over all k,p,A = {peak}")
    for k, row in sizes.items():
        for p in primes:
            if p > k:
                break
            for n in range(1, LIMIT+1):
                for m in range(LIMIT+1):
                    for q in primes:
                        if q+2 <= p <= (p-q)**2:
                            assert (q-1)*p*n*row[m] <= (p*q*m+(p-q+1)*n)*row[n]
                            branch = "short" if n > (p-q)*m else "mesh"
                            stats[f"pairControl checks ({branch})"] += 1
                    for s in range(7):
                        assert (p-1)**s*n*row[m] <= (p**s*m+n-1)*row[n], (p,k,n,s,m)
                        stats["densityControl checks"] += 1
    for key, count in stats.items():
        print(f"{key} = {count}")
    print("PASS")


def check_grids():
    from math import isqrt, prod
    for k in (64, 128, 512, 1024, 4096, 10000):
        primes = [p for p in range((3*k+3)//4,k+1)
                  if all(p%d for d in range(2,isqrt(p)+1))]
        bins = {}
        for i, p in enumerate(primes):
            for t in primes[:i]:
                bins.setdefault((p-t).bit_length()-1, (p,t))
        assert 2**len(bins) >= len(primes) >= 2
        P = k*prod(primes)
        q = min(primes)
        B = P//max(primes)
        A = 0
        layers = []
        errors = [B]
        for b in sorted(bins, reverse=True):
            p,t = bins[b]
            c = P//p
            E = P//t-c
            J = (B+E-1)//E
            A += J*c
            layers.append((J,c,E))
            errors.append(E)
            B = E
        F = max(q*B, (q*A+P+q-2)//(q-1))
        assert q*B <= F and q*A+P <= (q-1)*F
        u = k.bit_length()-len(bins)
        assert 2**u*len(primes) <= 2*k
        assert 9*sum(j for j,c,e in layers) <= 9*len(bins)+64*(len(bins)+2**u-1)
        assert B*k*k*9 < P*16*2**(u+1)
        tests = 0
        for n in (1, 17, k, k**2+1, 10**24+7):
            for i in range(97):
                T = A*n+(P*n*i//67)+(i*i)
                L = ((T-A*n)//(n*errors[0]))*errors[0]
                R = T-A*n-L*n
                for J,c,E in layers:
                    j, R = divmod(R,E*n)
                    assert 0 <= j <= J
                    L += (J-j)*c+j*(c+E)
                assert L*n <= T <= L*n+B*n and T-L*n == R
                tests += 1
        print(f"grid k={k}, primes={len(primes)}, bins={len(bins)}, targets={tests}")


if __name__ == "__main__":
    check_grids()
    main()
