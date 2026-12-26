# Independent direct start-mask + solve remaining digit method; no rotations/sumsets.
from itertools import product,combinations
import json
def factors(q):
    m=3*q
    subs=[()] + [(i,) for i in range(q)] + list(combinations(range(q),2))
    for B in product(subs,repeat=3):
        A={s+3*i for s,L in enumerate(B) for i in L}
        if not A:continue
        w=sum(1<<(3*(d-1)+s) for d in range(1,19)
               for s in {x%3 for x in A if (x+d)%m in A and (x+2*d)%m in A})
        yield tuple(map(len,B)),w,frozenset(x for x in range(45) if x%m in A)
sets=set();F=list(factors(3));G=list(factors(5))
for a,u,A in F:
 for b,v,B in G:
    if u&v or sum(i*j for i,j in zip(a,b))<7:continue
    sets.add(A&B)
assert len(sets)==36630
profiles=set();count=0
def rel(S,c):
    # For each candidate endpoint x, midpoint y, and carry r, solve unique z.
    out=set()
    for r in (-1,0,1):
        for x in S:
            for y in S:
                z=45*r+2*y-x-c
                if z in S and not(c==0 and x==y==z):
                    out.add(r);break
            if r in out:break
    return frozenset(out)
for S in sets:
    R={c:rel(S,c) for c in (-1,0,1)}
    profiles.add(tuple(R[c] for c in (-1,0,1)))
    for v in ((),(-1,),(1,),(-1,1)):
        out=R[0].union(*(R[c] for c in v))
        if 0 in out:continue
        assert len(S)*(4 if out else 5)<=8*(4 if v else 5)
        count+=1
assert len(profiles)==191
T=(0,1,10,11,15,18,23,33,38,41);U=(6,8,13,17,23,27,32,36,42)
A=[T,U]; nxt=lambda s,x:int(x in ({23,33} if s==0 else {23,27,32,36}))
# Direct enumerate all actual *possible congruent* z via solving modulo45 and lookup.
counts=[]
for s1,s2,s3,c in ((0,0,0,0),(1,1,1,0),(0,1,0,-1)):
    bad=0
    for x,y in product(A[s1],A[s2]):
        z=(2*y-x-c)%45
        if z not in A[s3]:continue
        if c==0 and x==y==z:assert nxt(s1,x)==nxt(s2,y)==nxt(s3,z)
        else:
            assert x+z-2*y+c==-45 and (nxt(s1,x),nxt(s2,y),nxt(s3,z))==(0,1,0)
            bad+=1
    counts.append(bad)
assert counts==[4,2,6]
# Actual n<=3 word decoding independent order; cyclic padding holds for all triples
# by span, and direct all d at n<=2 checked.
a=b=1; seq=[a]
for n in range(1,7):
    a,b=8*a+2*b,5*a+4*b;seq.append(a)
assert seq[:4]==[1,10,98,956]
for i in range(len(seq)-2):assert seq[i+2]==12*seq[i+1]-22*seq[i]
# Direct all-length prefixed states and n=2 size100 separate.
M=(0,1,5,8,13,23,28,31,35,36);E=(1,3,11,12,18,22,27,31,37,38)
S={x+45*y for x in T for y in (M if x in (23,33) else E)}
assert len(S)==100 and all((x+z)%2 or (x+z)//2 not in S for x,z in combinations(S,2))
print(json.dumps(dict(alphabets=len(sets),profiles=len(profiles),safe_potential_edges=count,
                      flagged_transitions=counts,first_counts=seq,size100_pairs=4950,status='PASS')))
