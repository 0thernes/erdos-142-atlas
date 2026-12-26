"""Independent CRT finite replay via direct conditional-state sets, no rotations."""
from itertools import product,combinations
from random import Random
from math import prod
import json
def profiles(g,q,A,D):
    m=g*q
    counts=tuple(sum(x%g==s for x in A) for s in range(g))
    w=tuple({x%g for x in A if (x+d)%m in A and (x+2*d)%m in A} for d in range(1,D+1))
    encoded=sum(1<<(g*i+s) for i,S in enumerate(w) for s in S)
    coarse=sum(1<<i for i,S in enumerate(w) if S)
    return counts,encoded,coarse,w
g=3;D=21
def factors(q):
    subsets=[list(combinations(range(q),k)) for k in (0,1,2)]
    subs=sum(subsets,[])
    for entries in product(subs,repeat=g):
        A={s+g*t for s,f in enumerate(entries) for t in f}
        if A:yield (A,)+profiles(g,q,A,D)[:3]
F=list(factors(3)); G=list(factors(5))
assert (len(F),len(G))==(342,4095)
n=0;actual={d:0 for d in range(18,22)};coarse=actual.copy()
for A,a,w,e in F:
    for B,b,v,z in G:
        size=sum(x*y for x,y in zip(a,b))
        if size<9:continue
        n+=1; bad=w&v; naive=e&z
        for d in actual:
            if bad&((1<<(g*d))-1)==0: actual[d]=max(actual[d],size)
            if naive&((1<<d)-1)==0: coarse[d]=max(coarse[d],size)
assert n==189000 and all(x==10 for x in actual.values()) and not any(coarse.values())
# Compare conditional-state intersection and occupancy formula for random multi-factor
# noncoprime g vs each factor; direct native integer AP starts for all d.
rng=Random(147); checks=0;density_checks=0
for g,qs in [(1,(2,3,5)),(2,(2,3,5)),(6,(2,3,5)),(5,(3,5,7)),(4,(5,7))]:
    Q=prod(qs);P=g*Q
    for trial in range(7):
        A=[{x for x in range(g*q) if rng.randrange(5)<3} for q in qs]
        S={x for x in range(P) if all(x%(g*q) in T for q,T in zip(qs,A))}
        prof=[profiles(g,q,T,P) for q,T in zip(qs,A)]
        counts=[p[0] for p in prof]
        assert len(S)==sum(prod(c[s] for c in counts) for s in range(g))
        density_checks+=1
        for d in range(1,P+1):
            actual_states={x%g for x in S if (x+d)%P in S and (x+2*d)%P in S}
            predicted=set.intersection(*(p[3][d-1] for p in prof))
            assert actual_states==predicted
            checks+=1
# Explicit witness tuples, profile collision, all local repeated-step conventions.
strongA={0,1,2,5,6};strongB={0,1,3,8,10,11}
strong={x for x in range(45) if x%9 in strongA and x%15 in strongB}
assert strong=={0,1,10,11,15,18,23,33,38,41}
assert profiles(3,3,strongA,22)[3][7]=={2}
assert profiles(3,5,strongB,22)[3][7]=={0,1}
assert all(x in strong for x in (1,23,0))
p1=({0,1,2},{0,1,2,5,6}); p2=({0,4,5},{2,4,7,8,9})
def explicit(pair):
    A,B=pair; S={x for x in range(30) if x%6 in A and x%10 in B}
    return len(S),next(d-1 for d in range(1,31) if any((x+d)%30 in S and (x+2*d)%30 in S for x in S))
assert explicit(p1)==(8,0) and explicit(p2)==(8,4)
assert all(profiles(2,q,A,30)[0::2]==profiles(2,q,B,30)[0::2] for q,A,B in zip((3,5),p1,p2))
print(json.dumps(dict(pairs=n,actual=actual,coarse_at_least9=coarse,multifactor_state_checks=checks,
                      density_checks=density_checks,status='PASS'),indent=2))
