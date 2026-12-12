"""Ten-site input in Barrier.tex. Python 3.10+, standard library only."""
from itertools import combinations
from math import comb

def free(xs):
    return all(a+c != 2*b for a,b,c in combinations(xs,3))

def count(n):
    rows = list(combinations(range(10), n))
    assert len(rows) == comb(10,n)
    hits = [r for r in rows if free(r)]
    print(f"size {n}: {len(rows)} examined, {len(hits)} free, first {hits[:1]}")
    return len(hits)

if __name__ == "__main__":
    five, six = count(5), count(6)
    if five == 0 or six != 0:
        raise ValueError("unexpected r3(10)")
    print("r3(10) = 5. Every larger free set would have a free six-subset.")
