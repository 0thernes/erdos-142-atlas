# SPDX-License-Identifier: MIT OR Apache-2.0
"""Exact finite checks of the block bound and the local gap criterion.
Alexander Stephen Donahue, 2026. Python 3.10+, standard library only.

The search does not use the offset, coprimality, or local gap theorems.
It enumerates increasing hitting sets, with pruning justified below.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def progressions(n, h):
    """All h-APs of positive step on 1 through n."""
    for d in range(1, (n-1)//(h-1)+1):
        for a in range(1, n-(h-1)*d+1):
            yield range(a, a+h*d, d)


def hits(n, h, choice):
    """Check an explicit list of sites independently of the search masks."""
    chosen=set(choice)
    return (len(choice)==len(chosen) and all(1 <= x <= n for x in choice)
            and all(not chosen.isdisjoint(e) for e in progressions(n,h)))


def transversals(n, h, q, limit=1):
    """Enumerate q-site hitting sets. Stop after limit answers, or exhaust.

    At each node all unhit progressions are represented by a bit set.
    We sort progressions by their last site. If the next selected point y
    exceeds the earliest deadline, that progression can no longer be hit.
    If k sites remain before y is selected, n-y must accommodate k-1 hits.
    The k gaps after y including the sentinel n+1 must each have length
    at most h to hit the unit-step intervals. Hence y >= n+1-k*h. Both
    pruning tests are necessary. All remaining choices are tried exactly
    once, in increasing order. An exhausted tree proves nonexistence.
    """
    require(h>=2 and 0<=q<=n and limit>=1, "domain")
    ends=[]
    cover=[0]*(n+1)
    for idx,e in enumerate(sorted(progressions(n,h),key=lambda e:e[-1])):
        ends.append(e[-1])
        for x in e:
            cover[x] |= 1<<idx
    found=[]
    nodes=0
    prefix=[]

    def visit(prev, k, unmet):
        nonlocal nodes
        nodes+=1
        if not k:
            if not unmet:
                found.append(tuple(prefix))
            return
        lo=max(prev+1,n+1-k*h)
        hi=n-k+1
        if unmet:
            hi=min(hi,ends[(unmet & -unmet).bit_length()-1])
        for y in range(lo,hi+1):
            prefix.append(y)
            visit(y,k-1,unmet & ~cover[y])
            prefix.pop()
            if len(found)>=limit:
                return
    visit(0,q,(1<<len(ends))-1)
    return found,nodes


@lru_cache(None)
def least(g):
    require(g>=2, "least factor")
    return next(d for d in range(2,g+1) if g%d==0)


@lru_cache(None)
def params(h,q):
    m=next(g for g in range(h,0,-1) if all(gcd(g,d)==1 for d in range(2,q+1)))
    j=h-m
    D=max((least(g) for g in range(m+1,h+1)),default=0)
    return m,j,D


def saturated(n,h):
    """Prediction based on the block criterion, separate from the DFS."""
    if n<h:
        return True
    if h==2:
        return n<=2
    q=n//h
    m,j,_=params(h,q)
    if j==0:
        return n<=(h-1)*least(h)
    if n>2*h+(q-1)*m-1:
        return False
    return (n-1)//(h-1)<=q or (j==1 and (h-1)%(q+1)==0)


def small():
    grids=endpoints=success=nodes=independent=initial=0
    for h in range(2,17):
        for n in range(65):
            q=n//h
            tail=n%h==h-1
            result,cost=transversals(n,h,q,2 if tail else 1)
            nodes+=cost
            if n<=13:
                all_sets=[s for s in combinations(range(1,n+1),q) if hits(n,h,s)]
                require(result==all_sets[:2 if tail else 1],"unpruned comparison")
                independent+=1
            require(bool(result)==saturated(n,h), ("classification",n,h,q,result))
            grid=tuple(range(h,n+1,h))
            easy=n<=(h-1)*least(h)
            require(hits(n,h,grid)==easy, ("grid",n,h))
            if easy:
                require(bool(result), "initial equality")
                initial+=1
            if tail:
                require(result==([grid] if easy else []), ("unique endpoint",n,h,result))
                endpoints+=1
            if result:
                require(hits(n,h,result[0]),"positive witness")
                success+=1
            grids+=1
    print(f"Direct saturation and grid checks h=2..16, n=0..64: {grids} cases, {success} saturated, {nodes} DFS nodes.")
    print(f"Exact initial range {initial}, endpoints {endpoints} (including h=2), independent unpruned comparisons {independent}.")


def threshold(h,q):
    m,j,D=params(h,q)
    require(h>=3 and q>=2 and j>=2 and h>=j*min(q-1,2*D),"gap hypothesis")
    return 2*h+(q-1)*m-1


def block_pattern(h,q):
    m,_,_=params(h,q)
    return tuple(h+i*m for i in range(q))


def gap_tests():
    checked=outside=direct=nodes=0
    for h in range(3,81):
        for q in range(2,25):
            m,j,D=params(h,q)
            if j<2 or h<j*min(q-1,2*D):
                continue
            N=threshold(h,q)
            require(hits(N,h,block_pattern(h,q)),"explicit construction")
            checked+=1
            outside+=h<j*(q-1)
            if (q<=6 and h<=40) or (h,q) in [(15,9),(15,10),(15,11),(15,12),(22,9),(22,10)]:
                positive,c1=transversals(N,h,q)
                negative,c2=transversals(N+1,h,q)
                require(positive and not negative, ("threshold",h,q,N,negative))
                direct+=1
                nodes+=c1+c2
                if h<j*(q-1):
                    print(f"h={h}, q={q}, m={m}, j={j}, D={D}: q hits suffice at {N}, fail at {N+1}. DFS nodes {c1}+{c2}.")
    print(f"Gap grid h=3..80, q=2..24: {checked} constructions checked directly, {outside} with h < j(q-1).")
    print(f"Exhaustive upper tests at N+1 with positive searches at N: {direct} pairs, {nodes} DFS nodes.")


def controls():
    require(not hits(134,15,block_pattern(15,9)),"one extra site")
    require(not hits(133,15,block_pattern(15,9)[:-1]),"deleted hit")
    require(not hits(133,15,block_pattern(15,9)[:-1]+(15,)),"repeated hit")
    require(not hits(133,15,block_pattern(15,9)[:-1]+(134,)),"out of bounds")
    require(not transversals(5,3,0)[0],"empty hit set")
    require(not transversals(7,4,1)[0],"first inadmissible step")
    try:
        threshold(11,9)
    except AssertionError as err:
        require(str(err)=="gap hypothesis","wrong control failure")
    else:
        raise AssertionError("out of scope")
    print("Seven negative controls rejected.")


if __name__=="__main__":
    small()
    gap_tests()
    controls()
    print("PASS")
