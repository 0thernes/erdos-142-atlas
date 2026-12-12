"""Exact independent tests for the integer inequalities in Prime through Inverse."""
from itertools import combinations
from math import comb, prod
from pathlib import Path
import json

def up(n, p):
    return -(-max(0, n) // p)

def aps(k, n):
    return [(sum(1 << (a+i*d) for i in range(k)), d)
            for d in range(1, n) for a in range(n-(k-1)*d)]

def check():
    stats = dict(subsets=0, overlap=0, positive=0, tight=0, strict_improvements=0,
                 tilings=0, products=0, comparisons=0, triangular=0)
    for k in range(2, 7):
        r = []
        for n in range(15):
            edges = aps(k,n)
            r.append(max(a.bit_count() for a in range(1 << n)
                         if all(a & mask != mask for mask, _ in edges)))
            primes = [2,3,5,7,11,13]
            exact = {p: sum(r[up(n-i,p)] for i in range(p)) for p in primes}
            for p in primes:
                assert r[n] <= exact[p] <= p*r[up(n,p)]
                stats['strict_improvements'] += int(exact[p] < p*r[up(n,p)])
            families = []
            for d in range(1,4):
                for ps in combinations(primes,d):
                    b = next(i for i in range(len(ps)+1)
                             if all((k-1)*prod(z) >= n for z in combinations(ps,i+1)))
                    families.append((ps,b))
            for a in range(1 << n):
                steps = [d for mask,d in edges if a & mask == mask]
                m = a.bit_count()
                stats['subsets'] += 1
                for p in primes:
                    assert m <= exact[p] + sum(d%p == 0 for d in steps)
                for ps,b in families:
                    left = sum(max(0,m-exact[p]) for p in ps)
                    right = b*len(steps)
                    assert left <= right
                    stats['overlap'] += 1
                    stats['positive'] += int(left > 0)
                    stats['tight'] += int(left == right > 0)
        for n in range(15):
            for s in range(1,15):
                assert s*r[n] <= (n+s)*r[s]
                stats['tilings'] += 1
                if 2*n*s < 15 and n:
                    assert r[n]*r[s] <= r[2*n*s]
                    stats['products'] += 1
                for t in range(n,15):
                    for p in range(1,18):
                        assert s*(p*r[up(n,p)]+r[t]) <= s*r[n]+(t+(2*p+1)*s)*r[s]
                        stats['comparisons'] += 1
    # Triangular constant is attained for arithmetic slopes. Every smaller
    # penalty fails on the same examples whenever the step is positive.
    for h in range(1,100):
        for eta in range(10):
            D = [eta*(h-i) for i in range(h)]
            assert h*D[0] == sum(D)+comb(h,2)*eta
            stats['triangular'] += 1
    # Record positive equalities separately. No sharpness assumption.
    assert stats['positive'] > 0
    return stats

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    out = check()
    print(json.dumps(out, sort_keys=True, indent=2))
    path = Path(__file__).with_name('stress.json')
    if path.exists() and json.loads(path.read_text()) != out:
        raise SystemExit('Report mismatch')
