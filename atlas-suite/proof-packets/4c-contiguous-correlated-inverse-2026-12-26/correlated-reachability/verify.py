from fractions import Fraction as F
from pathlib import Path
import json,math,numpy as np
P=Path(__file__).parent;d=json.loads((P/'reachable-local.json').read_text());q=json.loads((P/'candidate-local.json').read_text())
N=d['N'];L=F(-1,2);U=F(1);dx=(U-L)/N;g=-F(1,6);tau=F(1,2);E=F(9,5)*dx
z=[L+(F(i)+F(1,2))*dx for i in range(N)]
l=list(map(F,d['l']));b=list(map(F,q['b']));W=q['W'];assert len(z)==len(l)==len(b)==len(W) and min(l)>=0 and min(W)>0
R={tuple(t) for t in d['R']};assert all(t==tuple(sorted(t)) and abs(sum(z[i] for i in t))<=E for t in R)
prev=list(map(F,json.loads((P/'candidate.json').read_text())['b']));assert all(v<=w+F(1,100) for v,w in zip(b,prev))
assert all(sum(b[i] for i in t)<=F(3,2) for t in R)
# Test the whole trust region, not just final candidate. R excludes exactly its complement among all tolerance triples.
Ucap=[min(l_i+F(3,4),F(1),p_i+F(1,100)) for l_i,p_i in zip(l,prev)]
def get(i,u):
 a=l[i];x=z[i];h=a+F(1,2)
 return max(L,g*x+2*a-2*tau/3),min(U,g*x+2*min(h,u)-2*tau/3),max(L,-2*g*x-4*u+2+4*tau/3),min(U,-2*g*x-4*h+2+4*tau/3)
rs=[get(i,u) for i,u in enumerate(Ucap)];bounds=[L+i*dx for i in range(N+1)];target=[g*x for x in z]
D=math.lcm(*(v.denominator for r in rs for v in r),*(v.denominator for v in bounds),*(v.denominator for v in target));assert max(abs(v*D) for r in rs for v in r)<10**15
ri=np.array([[int(v*D)for v in r]for r in rs],dtype=np.int64);bi=np.array([int(v*D)for v in bounds],dtype=np.int64);ti=np.array([int(v*D)for v in target],dtype=np.int64)
low=[(np.maximum(bi[:-1],r[0]),np.minimum(bi[1:],r[1])) for r in ri];high=[(np.maximum(bi[:-1],r[2]),np.minimum(bi[1:],r[3])) for r in ri]
# Independent closure: use OUTSIDE R ordered triples only and disprove all raw interval-sum intersections.
full={(i,j,k)for i in range(N)for j in range(i,N)for k in range(max(j,N-3-i-j),min(N-1,N-i-j)+1)}
from itertools import permutations
bad=np.array(sorted({u for t in full-R for u in permutations(t)}),dtype=np.int64).T
assert len(R)==2066 and len(full)==3168
x,y,zidx=bad
def no_outside(a,b,c,tar):
 # a,b,c are interval arrays on child bins
 a0,a1=a[0][x],a[1][x];b0,b1=b[0][y],b[1][y];c0,c1=c[0][zidx],c[1][zidx]
 assert not np.any((a0<=a1)&(b0<=b1)&(c0<=c1)&(a0+b0+c0<=tar)&(a1+b1+c1>=tar))
for i in range(N):no_outside(low[i],low[i],high[i],0)
for i,j,k in R:no_outside(low[i],low[j],low[k],ti[i]+ti[j]+ti[k])
# Outputs outside the full tolerance band are impossible by general rounding+contraction (analytic proof).
viol=[(sum(b[i] for i in t),t)for t in full-R if sum(b[i]for i in t)>F(3,2)]
assert len(viol)==15 and max(viol)==(F(150687431,100000000),(6,44,46))
# Exact weighted matrix action for candidate intervals.
Psum=[0]
for w in W:Psum.append(Psum[-1]+w)
def integral(lo,hi):
 if lo>=hi:return F(0)
 assert L<=lo<hi<=U
 def prim(x):
  t=(x-L)/dx;k=min(t.numerator//t.denominator,N-1)
  return dx*(Psum[k]+(t-k)*W[k])
 return prim(hi)-prim(lo)
rat=[]
for i in range(N):
 lo,hi,hlo,hhi=get(i,min(l[i]+F(3,4),F(1),b[i]))
 rat.append((integral(lo,hi)/2+integral(hlo,hhi)/4)/W[i])
m=min(rat);lam=F((m*10**9).__floor__(),10**9);assert lam>F(57,100)
out=dict(status='PASS',N=N,full_triples=len(full),closed_reachable_triples=len(R),outside_ordered_triples=len(x),seed_checks=N,low_closure_checks=len(R),outside_interval_tests=(N+len(R))*len(x),excluded_full_band_cap_violations=len(viol),max_excluded_cap_sum=str(max(viol)[0]),max_excluded_cap_triple=max(viol)[1],min_exact_ratio=str(m),lambda_=str(lam),lambda_decimal=float(lam),scope='finite correlated actual all-N construction, weaker than benchmark')
(P/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
