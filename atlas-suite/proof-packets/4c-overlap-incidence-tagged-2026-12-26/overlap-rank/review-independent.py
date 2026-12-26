from itertools import combinations,permutations
from collections import Counter
import json
def digits(a,B,n):return tuple(a//B**i%B for i in range(n))
def colm(words,B,n,r):
    F=[digits(a,B,n) for a in words]
    return [[int(v[i:i+r]==t) for v in F] for i in range(n-r+1) for t in set(v[i:i+r]for v in F)]
def det(A):
    n=len(A);v=0
    for p in permutations(range(n)):
        d=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        for i,j in enumerate(p):d*=A[i][j]
        v+=d
    return v
def unit_pivots(C,n):
    remaining=set(range(n));used=[]
    while remaining:
        c=next(c for c in C if sum(c[i] for i in remaining)==1)
        k=next(i for i in remaining if c[i])
        remaining.remove(k);used.append(c)
    assert abs(det(used))==1
cases=0; triples=0
for B,n in ((2,4),(3,3),(4,3)):
 N=B**n
 # Enumerate directly all four sets, test existence of contained ordinary AP.
 for W in combinations(range(N),4):
    if not any(x+z==2*y for x,y,z in combinations(W,3)):continue
    unit_pivots(colm(W,B,n,2),4);cases+=1
 for W in combinations(range(N),3):
    unit_pivots(colm(W,B,n,1),3);triples+=1
# Explicit relation and four-rank for overlap-one, many widths.
for B in (3,4,8,13):
 for r in range(1,9):
    v=B**r; w=(0,2+2*v,2,2*v,1+v)
    C=colm(w,B,r+1,r)
    assert all(c[0]+c[1]==c[2]+c[3]for c in C)
    unit_pivots([[c[i] for i in (0,1,2,4)] for c in C],4)
print(json.dumps(dict(ordinary_AP_plus_fourth_integral_det=cases,arbitrary_triples_unary_integral_det=triples,
                      overlap_one_width_counterexamples=32,status='PASS')))
