"""Independent integer/Fraction replay. No NumPy, optimizer, or absolute paths."""
from fractions import Fraction as F
from pathlib import Path
from math import lcm
from bisect import bisect_right
from itertools import combinations_with_replacement
import json,hashlib
p=Path(__file__).parent
source=p/'lower-cert.json'; raw=source.read_bytes(); c=json.loads(raw)
q=json.loads((p/'seam-candidate.json').read_text())
assert hashlib.sha256(raw).hexdigest()==q['source_hash']=='9b773016f1684ee8f4f226c6607d028fab7c1b81c32e13a44572e9bf6a30d89c'
A,B,S=c['state_grid']; r=c['refinement']; N=(B-A)*r; L=F(A,S);U=F(B,S); dx=(U-L)/N
cap=list(map(F,c['B'])); ell=list(map(F,c['l'])); W=q['W']; g=F(c['g']);tau=F(c['tau'])
assert len(W)==len(ell)==len(q['index'])==len(q['slack'])==N
assert all(type(w)==int and w>0 for w in W)
assert all(0<=a<=1 for a in ell) and tau==F(1,2)
assert c['all_state_cells']==N and c['state_grid']==[-48,96,96] and r==32
# exact cap all unordered grid triples (independent direct three-coordinate iteration)
count=0
for i,j,k in combinations_with_replacement(range(A,B+1),3):
    if i+j+k:continue
    assert cap[i-A]+cap[j-A]+cap[k-A]<=1+tau;count+=1
assert count==1801
D=lcm(*(a.denominator for a in ell)); assert D==q['l_denominator']
a=[int(v*D) for v in ell]; assert max(a)<=D
# Pair minima by ordinary Python integer loops, symmetry i<=j.
d=[2*D+1]*(2*N-1)
for i,x in enumerate(a):
    for j in range(i,N):
        t=x+a[j];s=i+j
        if t<d[s]:d[s]=t
H=[]
for i in range(N):
    r0=max(0,N-3-i);r1=min(2*N-2,N-i)
    slack=a[i]+min(d[r0:r1+1]);assert slack==q['slack'][i]
    index=q['index'][i]; M=q['grid'];assert 0<=index<=M==128
    floor=max(F(0),tau-F(slack,D)); h=F(index,M)*tau+(1-F(index,M))*floor
    assert 0<h<=F(1,2) and h+F(slack,D)>=tau
    H.append(h)
# Calculate all boundary caps by exact linear interpolation; root endpoints included.
grid=[L+i*dx for i in range(N+1)]
coarse=[F(i,S) for i in range(A,B+1)]
def piece_cap(z):
    j=min(len(cap)-2,bisect_right(coarse,z)-1)
    t=(z-coarse[j])/(coarse[j+1]-coarse[j]); return cap[j]+t*(cap[j+1]-cap[j])
def intW(x,y):
    if x>=y:return F(0)
    assert L<=x<y<=U
    i=bisect_right(grid,x)-1;j=bisect_right(grid,y)-1
    if i==j:return W[i]*(y-x)
    left=W[i]*(grid[i+1]-x)
    mid=dx*sum(W[i+1:j])
    right=0 if j==N else W[j]*(y-grid[j])
    return left+mid+right
minimum=None;changed=0
for i,(lo,h) in enumerate(zip(ell,H)):
    lows=[]; highs=[]
    for z in grid[i:i+2]:
        seam=lo+h; u=min(piece_cap(z),lo+(1+h)/2,F(1))
        # Endpoint child-state intervals directly mapped from actual row intervals.
        f=lambda x:g*z+2*x-2*tau/3
        b=lambda x:-2*g*z-4*x+2+4*tau/3
        lows.append((max(L,f(lo)),min(U,f(min(seam,u)))))
        highs.append((max(L,b(u)),min(U,b(seam))))
    a,b=(max(x[0] for x in lows),min(x[1] for x in lows))
    x,y=(max(t[0] for t in highs),min(t[1] for t in highs))
    rate=(intW(a,b)/2+intW(x,y)/4)/W[i]
    minimum=rate if minimum is None else min(minimum,rate)
assert minimum==F(5549792534996209973,9562136146560000000)
lam=F(580392545131,10**12);assert minimum>=lam>F(c['min_ratio'])
assert len(set(H))==21 and sum(h!=tau for h in H)==20
# Negative controls: raising lambda above minimum invalid; lowering seam below required floor violates premise.
assert F(580392545134,10**12)>minimum
assert any(tau-F(s,D)>0 for s in q['slack'])
print(json.dumps(dict(exact_state_cells=N,diagonals=len(d),cap_triples=count,distinct_seams=len(set(H)),
                      changed_seams=sum(h!=tau for h in H), exact_min=str(minimum), lambda_cert=str(lam),
                      negative_controls=2,status='PASS'),indent=2))
