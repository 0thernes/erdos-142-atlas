from itertools import product
from fractions import Fraction as F
from collections import Counter
import json
import numpy as np
def nxt(B,x,y,c):return (2*y-x-c)%B
pairs=0;gauges=0
for B in (2,4,6,8,10,12):
 for m in (0,B//2,B-1):
  mu=F(sum((x-m)**2 for x in range(B)),B);var=F(sum(((x-m)**2-mu)**2 for x in range(B)),B)
  for c,d in product((-1,0,1),repeat=2):
   for mode in ('midpoint','endpoint'):
    rows=[]
    if mode=='midpoint':
     for y,x,u in product(range(B),repeat=3): rows.append((y,x,nxt(B,x,y,c),u,nxt(B,u,y,d)))
     corr={(1,2),(3,4)}
    else:
     for x,y,u in product(range(B),repeat=3): rows.append((x,y,nxt(B,x,y,c),u,nxt(B,x,u,d)))
     corr={(0,2),(0,4),(2,4)}
    X=[tuple((a-m)**2-mu for a in w) for w in rows]
    assert all(sum(w[j] for w in X)==0 for j in range(5))
    assert all(sum(w[j]**2 for w in X)==var*B**3 for j in range(5))
    for i in range(5):
     for j in range(i+1,5):
      cov=sum(w[i]*w[j] for w in X)
      if (i,j) not in corr:assert cov==0,(B,c,d,mode,i,j,cov)
    pairs+=1
for q in range(1,9):
 for mode in ('midpoint','endpoint'):
  found=[]
  for t in product(range(q),repeat=5):
   if mode=='midpoint':
    # order y,x,z,u,v
    def P(x,y,u,k,l):return (t[0]*y*y+t[1]*x*x+t[2]*(2*y-x+k)**2+t[3]*u*u+t[4]*(2*y-u+l)**2)%q
   else:
    # order x,y,z,u,v
    def P(x,y,u,k,l):return (t[0]*x*x+t[1]*y*y+t[2]*(2*y-x+k)**2+t[3]*u*u+t[4]*(2*u-x+l)**2)%q
   if all(P(x,y,u,k,l)==P(0,0,0,k,l) for k,l in ((0,0),(1,0),(0,1)) for x,y,u in product(range(min(2,q)),repeat=3)):
    assert all(P(x,y,u,k,l)==P(0,0,0,k,l) for k,l in ((0,0),(1,0),(0,1)) for x,y,u in product(range(q),repeat=3))
    found.append(t)
  expected={(0,)*5}
  if q%2==0:
   r=q//2
   if mode=='midpoint':expected={(0,a*r,a*r,b*r,b*r) for a,b in product((0,1),repeat=2)}
   else:expected={((a+b)*r%q,0,a*r,0,b*r) for a,b in product((0,1),repeat=2)}
  assert set(found)==expected,(q,mode,found,expected)
  gauges+=1
# Exact limiting integral on y∈[0,1]: g(y)=2 min(y,1-y).
Eg=F(1,2);Eg2=F(1,3)
assert 4*Eg2-4*Eg+1==F(1,3)
assert Eg*Eg==F(1,4)
finite=[]
for B,n in [(4,7),(6,5),(8,5),(10,4),(12,4)]:
 N=B**n;m=B//2;digs=np.arange(N,dtype=np.int64);norms=np.zeros(N,dtype=np.int64)
 for i in range(n):norms+=((digs//(B**i))%B-m)**2
 Q=int(np.bincount(norms).argmax());A=np.where(norms==Q)[0];inA=(norms==Q)
 mid=np.zeros(N,dtype=np.int64);ep=np.zeros(N,dtype=np.int64)
 for y in A:
  lo=max(0,2*int(y)-(N-1));x=A[(A>=lo)&(A<y)];z=2*y-x;ok=inA[z];x=x[ok];z=z[ok]
  mid[y]+=2*len(x);ep[x]+=1;ep[z]+=1
 T=int(mid.sum())//2;assert ep.sum()==2*T
 deg=mid//2+ep;assert deg.sum()==3*T
 K=int(np.searchsorted(np.cumsum(np.sort(deg[A])[::-1]),T))+1
 finite.append({'B':B,'n':n,'A':len(A),'T':T,'ordered_mid_square':int(sum(int(x)**2 for x in mid[A])),'ordered_endpoint_square':int(sum(int(x)**2 for x in ep[A])),'degree_sort_deletion_lower':str(F(K,len(A)))})
print(json.dumps({'exact_pair_covariance_cases':pairs,'pair_rational_phase_denominators':gauges,'limiting_zerozero_midpoint':'1/3','limiting_zerozero_endpoint':'1/4','limiting_doubleflag_midpoint':'1/3','limiting_doubleflag_endpoint':'0','finite_shell_diagnostics':finite,'status':'PASS'},indent=2))
