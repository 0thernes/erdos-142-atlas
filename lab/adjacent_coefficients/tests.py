"""Exact finite tests for the rank-three bounds. Run with Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def steps(M, R, k, t, u, j, b, poor):
    need(0 <= j <= k and 3*(k-j) <= k and 0 < 6*b <= R-k, "parameters")
    need(poor*comb(k,j) <= 5*M*comb(R,j)*comb(R-j-b,k-j), "poor count")
    need((R-k-6*b)*(t-poor) <= (k+1)*u, "adjacent count")

def averaged(M, R, k, t, degree_sum):
    # log(2) >= 2/3, log(x) >= 2(x-1)/(x+1) for x >= 1.
    a = F(M*comb(R,k), t)
    need(a >= 1, "container volume")
    lower = F(0)
    while a >= 2:
        a /= 2
        lower += F(2,3)
    lower += 2*(a-1)/(a+1)
    lam = sum(F(1,R-i) for i in range(k-k//3,k))
    need(lam*(R-k-F(degree_sum,t)) <= 3*lower, "averaged bound")

def assign(A, cover):
    for C in cover:
        if not A & ~C:
            return C
    raise ValueError("missing container")

def scan(n, edges, tag, omit=(0,1,2)):
    U = (1 << n)-1
    bits = [1 << x for x in range(n)]
    need(all(0 < e <= U and e.bit_count() <= 3 for e in edges), "edges")
    levels = [set() for _ in range(n+2)]
    levels[0].add(0)
    for A in range(1,U+1):
        k = A.bit_count()
        if A & (A-1) in levels[k-1] and all(A & e != e for e in edges):
            levels[k].add(A)
    ext = {A:sum(x for x in bits if A|x in levels[k+1])
           for k in range(n+1) for A in levels[k]}
    covers = [(U,)]
    if omit:
        covers.append(tuple(U ^ bits[x] for x in omit))
    tests = active = mixed = moments = 0
    for cover in covers:
        M, R = len(cover), cover[0].bit_count()
        C = {A:assign(A,cover) for A in ext}
        for k, row in enumerate(levels[:n+1]):
            if not row or not k:
                continue
            t, u = len(row), len(levels[k+1])
            need(sum(ext[A].bit_count() for A in row) == (k+1)*u, "incidence")
            if k >= 3:
                averaged(M,R,k,t,sum((ext[A] & C[A]).bit_count() for A in row))
                moments += 1
            for b in range(1,(R-k)//6+1):
                Q = [A for A in row if ext[A].bit_count() < R-k-6*b]
                for j in range(k-k//3,k+1):
                    steps(M,R,k,t,u,j,b,len(Q))
                    tests += 1
                    active += bool(Q)
                    mixed += 0 < len(Q) < t and j < k
                    for A in Q:
                        ys = combinations((x for x in bits if A & x),j)
                        good = sum((C[A] & ~(Y | ext[Y])).bit_count() >= b
                                   for Y in map(sum,ys))
                        need(5*good >= comb(k,j), "witness survival")
    print(f"{tag:12s} n={n:2} r={max(A.bit_count() for A in ext):2} legal={len(ext):5}",
          f"steps={tests:3} Q_nonempty={active:3} mixed_j_lt_k={mixed:3} averages={moments:2}")
    return mixed

def reject(msg, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        if str(exc) != msg:
            raise
        print("Rejected mutation:", msg)
        return
    raise ValueError("mutation survived: "+msg)

def large():
    # Forbidden triples {0,1,x} for 25 petal sites x. The other 303 sites
    # are free. Count by zero, one, or two anchors, using one full container.
    def row(k):
        return comb(328,k)+2*comb(328,k-1)+comb(303,k-2)
    t, u = row(300), row(301)
    # Both anchors give exactly five extensions; all other sets have >= 29.
    poor = comb(303,298)
    steps(1,330,300,t,u,200,4,poor)
    averaged(1,330,300,t,301*u)
    print("Symmetry count n=330 k=300 j=200 b=4", "poor=",poor,"total=",t)
    reject("poor count", steps, 1,330,300,t,u,200,4,t)
    reject("adjacent count", steps, 1,330,300,t,0,200,4,poor)
    reject("missing container", assign, 3, (6,5))
    reject("averaged bound", averaged, 1,330,300,t,0)

if __name__ == "__main__":
    mixed = 0
    for n in range(8,19):
        triples = [(1<<i)|(1<<(i+d))|(1<<(i+2*d))
                   for d in range(1,(n+1)//2) for i in range(n-2*d)]
        mixed += scan(n, triples, "AP3")
    need(mixed > 0, "AP3 mixed tests")
    scan(15,[3 | (1<<i) for i in range(2,12)],"sunflower")
    scan(14,[3],"pair",(0,1))
    scan(12,[],"simplex",())
    large()
    print("All exact checks passed.")
