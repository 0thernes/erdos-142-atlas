from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from pathlib import Path
from math import gcd
import random,json
A=((1,-1),(1,1));C=((1,1),(-1,1));E=((1,-1),(1,2))
I=((2,0),(0,2))
def mm(A,B):return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def mv(A,x):return tuple(sum(a*b for a,b in zip(row,x)) for row in A)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def mod(x,M=1):return tuple(a%M for a in x)
def det(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
assert mm(A,C)==mm(C,A)==I and det(A)==det(C)==2 and det(E)==3
assert det(E) not in (1,2,4) and 4%det(E)!=0
for M in (A,C,E):assert gcd(*[abs(x) for r in M for x in r])==1
r={'matrix_modular_fibres':0,'mixed_relation_checks':0,'naive_relation_negative_controls':0,'factorization_checks':0,'root_AP_checks':0,'ordinary_tail_checks':0,'root_sets':[]}
for p in range(2,33):
 for M in (A,C,E):
  counts={}
  for x in product(range(p),repeat=2):
   y=mod(mv(M,x),p);counts[y]=counts.get(y,0)+1
  assert len(set(counts.values()))==1
  assert len(counts)*next(iter(counts.values()))==p*p
  r['matrix_modular_fibres']+=1
rng=random.Random(142)
for _ in range(2000):
 X=tuple(F(rng.randrange(97),97) for _ in range(2));Y=tuple(F(rng.randrange(97),97) for _ in range(2))
 T=tuple(F(rng.randrange(97),97) for _ in range(2));U=tuple(F(rng.randrange(97),97) for _ in range(2))
 Z=mod(add(add(Y,Y),neg(X)))
 Yp=mod(add(T,neg(mv(A,Y))))
 assert mod(add(add(X,Z),mv(C,Yp)))==mod(mv(C,T))
 r['mixed_relation_checks']+=1
 naive=mod(add(add(X,Z),Yp))
 if naive!=mod(T):r['naive_relation_negative_controls']+=1
 Ypp=mod(add(U,mv(C,Yp)))
 assert Ypp==mod(add(add(U,mv(C,T)),neg(add(Y,Y))))
 assert mod(add(add(X,Z),Ypp))==mod(add(U,mv(C,T)))
 r['factorization_checks']+=1
# Actual finite-grid Gaussian stripe model with a=2/5.
a=F(2,5)
for p in (10,12,16,20):
 def tail(w,V):
  R=V if w<F(1,2) else mod(neg(add(V,V)))
  width=a if w<F(1,2) else 1-2*a
  return R if 0<R[0]<width and 0<R[1]<F(1,2) else None
 K={}
 for w,x,y in product(range(p),repeat=3):
  W=F(w,p)
  if not 0<W<F(3,4) or W==F(1,2):continue
  Z=tail(W,(F(x,p),F(y,p)))
  if Z is not None:K[w,x,y]=Z
 weight=F(1,100*p*p)
 scores={w:F(w[0],p)**2+weight*sum(v*v for v in T) for w,T in K.items()}
 cnt=0
 for x,z in combinations_with_replacement(K,2):
  opts=[[y for y in range(p) if (2*y-x[i]-z[i])%p==0] for i in range(3)]
  for y in product(*opts):
   if y not in K:continue
   carry=(x[0]+z[0]-2*y[0])//p
   assert carry in (0,1)
   if carry==0 and all((w[0]*2<p)==(x[0]*2<p) for w in (x,y,z)):
    assert all(a+c==2*b for a,b,c in zip(K[x],K[y],K[z]))
    r['ordinary_tail_checks']+=1
   assert scores[x]+scores[z]>=2*scores[y]
   cnt+=1
 r['root_AP_checks']+=cnt;r['root_sets'].append({'p':p,'count':len(K),'checked_APs':cnt})
assert 8*F(29,50)**3-F(3,2)==F(1903,31250)
assert F(1903,31250)/6==F(1903,187500)
r['torsion_budget_controls']=0
for nu in range(5):
 assert nu*(nu-1)>=2*max(0,nu-1)
 r['torsion_budget_controls']+=1
for m,dlt in product((F(k,100) for k in range(101)),(F(k,100) for k in range(0,301,10))):
 assert (m+dlt)/8+min(F(1,2),1-m)/4<=F(3,16)+dlt/8
 r['torsion_budget_controls']+=1
Path('verified.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r,indent=2));print('EXACT REPLAY PASS')
