from collections import deque
from itertools import product,permutations
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json
# Independent exact graph search, no floating-point eigenvalues.
def carry_product(B,E,flag_kind='endpoint'):
    S={(0,0,0,0,False)};q=deque(S)
    while q:
        a,b,c,k,f=q.popleft()
        for (x,p),(y,r),(z,t) in product(E[a],E[b],E[c]):
            v=k+x+z-2*y
            if v%B:continue
            cp=v//B;assert cp in (-1,0,1)
            ff=f or (x!=z if flag_kind=='endpoint' else cp!=0)
            u=p,r,t,cp,ff
            if u not in S:S.add(u);q.append(u)
    return S
def close(E,start,rev=False):
    S=set(start)
    while True:
        V=S|({u for u in range(len(E)) if any(v in S for _,v in E[u])} if rev else {v for u in S for _,v in E[u]})
        if V==S:return S
        S=V
def canonical(A):
    n=len(A)
    return min(tuple(tuple(A[i][j] for j in p) for i in p) for p in permutations(range(n)))
def sccs(E,C):
    todo=set(C);out=[]
    while todo:
        i=min(todo);S=close(E,{i})&close(E,{i},True)&C
        todo-=S;C2=sorted(S)
        out.append(canonical([[sum(v==j for _,v in E[i]) for j in C2] for i in C2]))
    return out
def char3(A):
    a,b,c=A[0];d,e,f=A[1];g,h,i=A[2]
    tr=a+e+i
    minor=a*e-b*d+a*i-c*g+e*i-f*h
    det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    return (1,-tr,minor,-det)
def row_bound(A,p=15213,q=10000):
    v=[1]*len(A)
    for k in range(1,301):
        v=[sum(a*x for a,x in zip(row,v)) for row in A]
        if max(v)*q**k<=p**k:return k,max(v)
    raise AssertionError(A)
def exhaust():
    stats={};matrices=set()
    for s in (1,2,3):
        rec={'graphs':0,'reachable':0,'safe_F':0}
        for cells in product(range(-1,s),repeat=2*s):
            rec['graphs']+=1
            E=[[(d,cells[2*u+d]) for d in (0,1) if cells[2*u+d]>=0] for u in range(s)]
            if len(close(E,{0}))<s:continue
            rec['reachable']+=1
            S=carry_product(2,E)
            bad={frozenset((a,b,c)) for a,b,c,k,f in S if k==0 and f}
            for mask in range(1,1<<s):
                Fset={i for i in range(s) if mask>>i&1}
                if any(x<=Fset for x in bad):continue
                rec['safe_F']+=1
                C=close(E,Fset,True)
                assert 0 in C
                matrices.update(sccs(E,C))
        stats[str(s)]=rec
    bounds=[]
    for A in sorted(matrices):
        if len(A)==3 and char3(A)==(1,0,-1,-2):
            bounds.append({'matrix':A,'exact_charpoly':[1,0,-1,-2]})
        else:
            k,m=row_bound(A)
            bounds.append({'matrix':A,'power':k,'max_row_sum':m,'rational_bound':'15213/10000'})
    return stats,bounds
def apfree(S):
    return all((a+c)%2 or (a+c)//2 not in S for a in S for c in S if a<c)
def digit_words(E,n):
    R={(0,0)}
    for k in range(n):
        R={(v,word+(d<<k)) for u,word in R for d,v in E[u]}
    return {w for _,w in R}
E=[[(1,1)],[(0,2),(1,0)],[(0,0),(1,0)]]
S=carry_product(2,E)
assert len(S)==8 and not any(k==0 and f for _,_,_,k,f in S)
A=[[0,1,0],[1,0,1],[2,0,0]]
assert char3(A)==(1,0,-1,-2)
p,q=15213,10000
assert p**3-p*q*q-2*q**3<0
p2=15214
assert p2**3-p2*q*q-2*q**3>0
assert F(p,q)**2>2
counts=[];v=[1,0,0]
for n in range(25):
    counts.append(sum(v))
    if n<=13:assert len(digit_words(E,n))==sum(v) and apfree(digit_words(E,n))
    v=[sum(v[i]*A[i][j] for i in range(3)) for j in range(3)]
for n in range(3,len(counts)):assert counts[n]==counts[n-2]+2*counts[n-3]
st,bounds=exhaust()
# Exact full category transition iff including boundary L=2,3.
controls=0;realization_controls=0
def realize(L,target):
    for x,y,z in product(range(L),repeat=3):
        if x+z-2*y==target:return x,y,z
    return None
for q0 in range(2,9):
  for L in range(2,9):
    B=q0*L
    for a,b,d in product(range(q0),repeat=3):
      for c,cp in product((-1,0,1),repeat=2):
        t=L*(q0*cp-(a+d-2*b))-c
        ok=realize(L,t) is not None
        assert ok==(-2*(L-1)<=t<=2*(L-1))
        if L>=3:assert ok==(abs(q0*cp-(a+d-2*b))<=1)
        controls+=1
    # Construct actual carried AP from category near-half pair with terminal top equal.
    edge=(q0//2,q0//2 + q0//2) if q0%2 else (0,q0//2)
    # use canonical 0, floor(q/2) always valid near-half
    for W,V in [((0,0),(q0//2,0)),((q0-1,0),(q0-1-q0//2,0))]:
        if L<3:continue
        ca=0;xx=[];yy=[];zz=[]
        for a,b in zip(W,V):
            cp=0 if a==b else (1 if a>b else -1)
            t=L*(q0*cp-2*(a-b))-ca
            fine=realize(L,t);assert fine is not None
            x,y,z=fine;xx.append(a*L+x);yy.append(b*L+y);zz.append(a*L+z)
            ca=cp
        vls=[sum(d*B**i for i,d in enumerate(w)) for w in (xx,yy,zz)]
        assert vls[0]+vls[2]==2*vls[1] and vls[0]!=vls[2]
        realization_controls+=1
# Pair fractional cover, exact for even and odd q. Cycle when odd.
cover_controls=0
for q0 in range(2,32):
    if q0%2==0:edges=[(a,a+q0//2,F(1)) for a in range(q0//2)]
    else:edges=[(a,(a+q0//2)%q0,F(1,2)) for a in range(q0)]
    assert sum(w for a,b,w in edges)==F(q0,2)
    for a in range(q0):assert sum(w for x,y,w in edges if a in (x,y))==1
    # Product clique cover for 2 low places.
    for a,b in product(range(q0),repeat=2):
        assert sum(w*v for x,y,w in edges for r,t,v in edges if a in (x,y) and b in (r,t))==1
        cover_controls+=1
# Robust erosion witness: choose W away from endpoints, V near-half;
# explicit signed adjustment includes odd parity correction and incoming carry.
robust=0
for B in range(8,42):
  for W0 in range(2,B-2):
    for V0 in range(B):
      d=2*(W0-V0)
      for cp in (-1,1):
        e=d-B*cp
        if abs(e)>1:continue
        for W1 in range(2,B-2):
            W=[W0,W1];V=[V0,W1];cs=[0,cp,0]
            X=[W[i]-cs[i]-(2*(W[i]-V[i])-B*cs[i+1]) for i in range(2)]
            assert all(0<=x<B for x in X)
            val=lambda w:w[0]+B*w[1]
            assert val(X)+val(W)==2*val(V) and val(X)!=val(W)
            robust+=1
r={'binary_witness_reachable':sorted(S),'counts_all_final_n0_to24':counts,'exact_search':st,'canonical_SCC_certificates':bounds,'coarse_carry_controls':controls,'actual_carried_AP_realizations':realization_controls,'fractional_cover_controls':cover_controls,'robust_adjustment_controls':robust}
Path('verified.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
print('binary counts',counts)
print('exact search',st,'canonical SCCs',len(bounds),'lambda-charpoly matches',sum('exact_charpoly'in x for x in bounds))
print('coarse carry',controls,'realizations',realization_controls,'fractional cover',cover_controls,'robust adjustments',robust)
print('EXACT REPLAY PASS')
