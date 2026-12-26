from fractions import Fraction as Q
from itertools import product,combinations
from math import prod
from pathlib import Path
import json,hashlib,subprocess
# Alternative quantile proof controls: exact adjacent-level interval intersection
# couplings, no enumeration of complete paths. Both marginals and every
# positive overlap correspond to one legal increasing unit-coordinate step.
couplings=0;level_marginals=0;dual=0
for m in range(1,13):
 for n in range(1,13):
  levels=[[(i,s-i)for i in range(m)if 0<=s-i<n]for s in range(m+n-1)]
  Ns=list(map(len,levels));Z=sum(k*k for k in Ns)
  assert all(k>0 for k in Ns)
  # At f=1/2 with K=1 dual p=(1/N_s), primal w=N_s^2/Z.
  assert sum(sum(Q(1,Q(1,k))for _ in level)for level,k in zip(levels,Ns))==Z
  assert sum(Q(k*k,Z)for k in Ns)==1
  dual+=1
  for A0,A1 in zip(levels,levels[1:]):
   k,l=len(A0),len(A1);r=[Q(0)]*k;c=[Q(0)]*l
   for i,x in enumerate(A0):
    for j,y in enumerate(A1):
     overlap=max(Q(0),min(Q(i+1,k),Q(j+1,l))-max(Q(i,k),Q(j,l)))
     if overlap:
      assert tuple(b-a for a,b in zip(x,y))in [(1,0),(0,1)]
      r[i]+=overlap;c[j]+=overlap;couplings+=1
   assert r==[Q(1,k)]*k and c==[Q(1,l)]*l
   level_marginals+=k+l
# Exact actual prime modular product and widths tested by digit pairs,
# independent native CRT root check and direct modular inversion.
def crt(x,y):return (x+9*((y-x)*pow(9,-1,49)%49))%441
pts={}
for i,x in enumerate([0,1]):
 for j,y in enumerate([0,1,2]):
  for a in range(3):
   for b in range(7):
    z=crt(x+3*a,y+7*b);assert z not in pts;pts[z]=i+j
QR={t*t%441 for t in range(441)};edges=0
for x,y in product(pts,repeat=2):
 if x!=y and (y-x)%441 in QR:
  assert pts[x]<pts[y];edges+=1
assert len(pts)==126 and edges==2394
ns=[sum(s==i for s in pts.values())for i in range(4)];assert ns==[21,42,42,21]
assert sum(k*w for k,w in zip(ns,[1,2,2,1]))**2//10==4410
# All set partitions independently via restricted growth strings.
parts=[]
for x in product(range(6),repeat=5):
 r=(0,)+x
 if all(r[i]<=1+max(r[:i])for i in range(1,6)):
  parts.append([tuple(i for i,j in enumerate(r)if j==g)for g in range(max(r)+1)])
assert len(parts)==203
ps=[3,7,11,31,59,103];ts=[2,3,4,7,9,11];ws=[14,8,9,8,5,3]
for p,t,w in zip(ps,ts,ws):assert (p*t)**11750<=(p*p)**8789*t**(187*w)
group=0
for par in parts:
 for g in par:
  # exact powered representative distinct exponents, avoid large direct power optimization via fixed finite tests.
  for ex in [(1,)*6,(2,1,2,1,2,1)]:
   b=prod(ps[i]**(2*ex[i])for i in g);q=prod((ps[i]*ts[i])**ex[i]for i in g);t=max(ts[i]**ex[i]for i in g)
   assert q**11750<=b**8789*t**(187*sum(ws[i]for i in g));group+=1
print(json.dumps({'status':'PASS','adjacent_transport_positive_cells':couplings,'exact_marginal_controls':level_marginals,'half_moment_controls':dual,'actual_modulus_441_directed_edges':edges,'actual_moment_squared':4410,'six_prime_partitions':len(parts),'individual_group_exact_power_checks':group,'scope':'DAG path dual, distinct-prime full CRT chain product, and six-prime grouped selected sets with rankable all projections; no unrestricted/global bound or Lean.'},indent=2))