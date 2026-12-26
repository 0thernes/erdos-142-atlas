from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction as F
from random import Random
from math import gcd
import json
import numpy as np
rng=Random(20261226)
def nxt(B,x,y,c):
 z=(2*y-x-c)%B;d=(x+z-2*y+c)//B
 assert x+z-2*y==B*d-c and abs(d)<=1
 return z,d
def trans(B,m,mode):
    k=1 if mode=='single' else 2
    states=list(product((-1,0,1),repeat=k));R={}
    for c in states:
      T=Counter()
      if mode=='single':
       for x,y in product(range(B),repeat=2):
        z,d=nxt(B,x,y,c[0]);T[((d,),tuple((v-m)**2 for v in (x,y,z)))]+=1
      elif mode=='midpoint':
       for y,x,u in product(range(B),repeat=3):
        z,d=nxt(B,x,y,c[0]);v,e=nxt(B,u,y,c[1]);T[((d,e),tuple((a-m)**2 for a in (y,x,z,u,v)))]+=1
      else:
       for x,y,u in product(range(B),repeat=3):
        z,d=nxt(B,x,y,c[0]);v,e=nxt(B,x,u,c[1]);T[((d,e),tuple((a-m)**2 for a in (x,y,z,u,v)))]+=1
      assert sum(T.values())==B**(2 if k==1 else 3)
      R[c]=T
    return R
def dp_count(B,n,m,mode):
 k=1 if mode=='single' else 2;p=3 if k==1 else 5
 root=(0,)*k;D={(root,(0,)*p):1};R=trans(B,m,mode)
 for _ in range(n):
  nxtD=defaultdict(int)
  for (s,a),q in D.items():
   for (z,b),mult in R[s].items():
    nxtD[z,tuple(i+j for i,j in zip(a,b))]+=q*mult
  D=nxtD
 out=Counter()
 for (s,a),q in D.items():
  if s==root and len(set(a))==1:out[a[0]]+=q
 return out
def direct(B,n,m):
 N=B**n
 Q=[]
 for x in range(N):
  Q.append(sum(((x//B**i)%B-m)**2 for i in range(n)))
 triple=Counter();cen=Counter();end=Counter()
 for y in range(N):
  for x in range(N):
   z=2*y-x
   if 0<=z<N and Q[x]==Q[y]==Q[z]:
    triple[Q[x]]+=1;cen[y]+=1;end[x]+=1
 mid=Counter();ep=Counter()
 for x in range(N):
  mid[Q[x]]+=cen[x]**2;ep[Q[x]]+=end[x]**2
 return triple,mid,ep
dpchecks=0
for B,n,m in [(2,4,0),(2,4,1),(4,2,1),(4,3,2),(6,2,0)]:
 directc=direct(B,n,m)
 for mode,ref in zip(('single','midpoint','endpoint'),directc):
  got=dp_count(B,n,m,mode)
  assert {k:v for k,v in ref.items() if v}==dict(got),(B,n,m,mode)
  dpchecks+=1
covchecks=0;gaugechecks=0;zerozero=0
for B in range(4,66,2):
 for m in (0,B//2,B-1):
  mu=F(sum((x-m)**2 for x in range(B)),B)
  var=F(sum(((x-m)**2-mu)**2 for x in range(B)),B)
  for c in (-1,0,1):
   rows=list((x,y,nxt(B,x,y,c)[0]) for x,y in product(range(B),repeat=2))
   C=Counter(z for x,y,z in rows);assert all(C[i]==B for i in range(B))
   assert len(set((y,z) for x,y,z in rows))==B*B
   X=[tuple((v-m)**2-mu for v in row) for row in rows]
   assert all(sum(t[j] for t in X)==0 for j in range(3))
   for j in range(3):assert sum(t[j]**2 for t in X)==var*B*B
   assert sum(t[0]*t[1] for t in X)==0 and sum(t[1]*t[2] for t in X)==0
   # exact conditional z-parity correlation
   paritymean=[F(sum((z-m)**2 for z in range(B) if z%2==p),B//2) for p in (0,1)]
   assert sum(t[0]*t[2] for t in X)==B*sum(((x-m)**2-mu)*(paritymean[(-x-c)%2]-mu) for x in range(B))
   covchecks+=1
 if B>=16:
  C=[x for x in range(B) if F(3*B,8)<=x<=F(5*B,8)]
  assert len(C)>=F(3*B,16)
  for c in (-1,0,1):
   assert all(nxt(B,x,y,c)[1]==0 for x,y in product(C,repeat=2))
   zerozero+=1
# Shared midpoint opposite pair exact empty for c1=c2=0.
for B in range(2,30,2):
 for y in range(B):
  outs={nxt(B,x,y,0)[1] for x in range(B)}
  assert not {1,-1}<=outs
# Rational constant phase checks: all residues for k=0,1; possible only origin or half gauge.
for q in range(1,13):
 out=[]
 for t in product(range(q),repeat=3):
  def phase(x,y,k):
   return (t[0]*x*x+t[1]*y*y+t[2]*(2*y-x+k)**2)%q
  if all(phase(x,y,k)==phase(0,0,k) for k in (0,1) for x,y in product(range(min(q,3)),repeat=2)):
   # independently all residues:
   assert all(phase(x,y,k)==phase(0,0,k) for k in (0,1) for x,y in product(range(q),repeat=2))
   out.append(t)
 assert set(out)==({(0,0,0),(q//2,0,q//2)} if q%2==0 else {(0,0,0)})
 gaugechecks+=1
# Nonzero half gauge: even B is nilpotent limit, odd B is conjugate stochastic.
states=(-1,0,1);pi=(F(1,4),F(1,2),F(1,4))
for B in (8,9):
 L=[[(-1)**(B*d-c)*pi[j] for j,d in enumerate(states)] for c in states]
 L2=[[sum(L[i][k]*L[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
 if B%2==0:assert all(v==0 for row in L2 for v in row)
 else:assert L2==L
# Finite central-shell hypergraph ratios, no asymptotic inference.
ratios=[]
for B,n in [(4,7),(6,5),(8,5),(10,4),(12,4)]:
 N=B**n;m=B//2
 digs=np.arange(N,dtype=np.int64);norms=np.zeros(N,dtype=np.int64)
 for i in range(n):norms+=((digs//(B**i))%B-m)**2
 Q=int(np.bincount(norms).argmax());A=np.where(norms==Q)[0];inA=(norms==Q);deg=np.zeros(N,dtype=np.int64);T=0
 for y in A:
  lo=max(0,2*int(y)-(N-1));x=A[(A>=lo)&(A<y)];z=2*y-x;ok=inA[z];x=x[ok];z=z[ok]
  T+=len(x);deg[y]+=len(x);deg[x]+=1;deg[z]+=1
 assert deg.sum()==3*T
 s2=int(sum(int(x)**2 for x in deg[A]))
 ratios.append({'B':B,'n':n,'Q':Q,'size':len(A),'proper_APs':T,'max_degree':int(deg.max()),'sum_degrees_squared':s2,'CS_deletion_lower':str(F(T*T,len(A)*s2)) if s2 else 'none'})
print(json.dumps({'transfer_vs_direct_score_count_checks':dpchecks,'exact_covariance_checks':covchecks,'zerozero_uniform_checks':zerozero,'rational_gauge_denominators':gaugechecks,'odd_B_gauge_negative_control':'PASS','midpoint_opposite_transition_negative_control':'PASS','finite_shells':ratios,'status':'PASS'},indent=2))
