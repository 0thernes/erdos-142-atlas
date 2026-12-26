from itertools import product
from fractions import Fraction as F
from collections import Counter,defaultdict
from math import comb
import random,json
p=7
def add(x,y,k):return tuple((a+k*b)%p for a,b in zip(x,y))
def conv(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
 return c
def coeff(poly,y,h,r):
 out=[0]*(r+1)
 for mon,c in poly:
  x=[c]
  for j,e in enumerate(mon):
   x=conv(x,[comb(e,k)*y[j]**(e-k)*h[j]**k%p for k in range(e+1)])
  for k,v in enumerate(x):out[k]=(out[k]+v)%p
 return tuple(out)
def evalpoly(poly,x):
 return sum(c*__import__('math').prod(v**e for v,e in zip(x,m)) for m,c in poly)%p
def rank(A):
 A=[list(x) for x in A];r=0
 for j in range(len(A[0])):
  pivot=next((i for i in range(r,len(A)) if A[i][j]%p),None)
  if pivot is None:continue
  A[r],A[pivot]=A[pivot],A[r];inv=pow(A[r][j]%p,-1,p);A[r]=[x*inv%p for x in A[r]]
  for i in range(r+1,len(A)):
   c=A[i][j]%p
   A[i]=[(u-c*v)%p for u,v in zip(A[i],A[r])]
  r+=1
 return r
checks=Counter()
# Coefficient interpolation and diagonal pivot monomials for all r, up to 3 legs.
for r,t in product(range(1,4),range(4)):
 M=[[1]+[comb(r,k)*v[j]**k%p for j in range(t) for k in range(1,r+1)] for v in product(range(p),repeat=t)]
 assert rank(M)==1+t*r;checks['diagonal_grid_rank']+=1
# Finite scalar and mixed-degree controls, direct 5 point computation vs coefficient constraints.
examples=[
(1,[(3,[((3,),1),((1,),2),((0,),3)])]),
(2,[(2,[((2,0),1),((1,1),2),((0,2),3)])]),
(2,[(1,[((1,0),1),((0,1),1)]),(2,[((2,0),1),((1,1),2),((0,2),3)]),(3,[((3,0),1),((1,2),2),((0,2),1),((0,0),1)])])]
for n,polys in examples:
 V=list(product(range(p),repeat=n))
 val={y:tuple(evalpoly(P,y) for _,P in polys) for y in V}
 deg={y:0 for y in V};role=Counter()
 for y,h in product(V,repeat=2):
  C=[coeff(P,y,h,r) for r,P in polys]
  for z in range(p):
   assert tuple(sum(v*z**k for k,v in enumerate(c))%p for c in C)==val[add(y,h,z)]
   checks['coefficient_eval']+=1
  flag=all(all(v==0 for v in c[1:]) for c in C)
  for i in range(5):
   actual=all(val[add(y,h,z)]==val[y] for z in range(-i,5-i))
   assert actual==flag;checks['anchored_role']+=1
   if actual:role[(i,val[y])]+=1
  deg[y]+=int(flag)
 # independent enumerate degree pairs from actual 5-evaluation test, then full stars on tiny n.
 admitted={y:[h for h in V if all(val[add(y,h,z)]==val[y] for z in range(5))] for y in V}
 star0=Counter(val.values());star1=Counter();star2=Counter()
 for y in V:
  assert len(admitted[y])==deg[y]
  for h in admitted[y]:star1[val[y]]+=1
  for h,k in product(V,repeat=2):
   if h in admitted[y] and k in admitted[y]:star2[val[y]]+=1
   checks['star2_pair']+=1
 for c,N in star0.items():
  ys=[y for y in V if val[y]==c]
  assert star1[c]==sum(deg[y] for y in ys)
  assert star2[c]==sum(deg[y]**2 for y in ys)
  assert all(role[(i,c)]==star1[c] for i in range(5))
  s=sum(r for r,_ in polys);tau=[F(a,len(V)**(k+1)) for k,a in enumerate([N,star1[c],star2[c]])]
  lhs=sum((p**s*F(deg[y],len(V))-1)**2 for y in ys)/N
  assert lhs==(p**(2*s)*tau[2]-2*p**s*tau[1]+tau[0])/tau[0]
  checks['atom_moments']+=1
# Independent finite multilinear contractions over 2D V and a random line H.
rng=random.Random(45);V=list(product(range(p),repeat=2))
basis=[(1,0),(0,1)]
def bias(T,r,W,U):
 n=0
 for xs in product(W,repeat=r-1):
  def evaluate(last):
   ww=xs+(last,)
   return sum(T[ii]*__import__('math').prod(w[j] for w,j in zip(ww,ii)) for ii in T)%p
  n+=all(evaluate(u)==0 for u in U)
 return F(n,len(W)**(r-1))
for r in (2,3):
 for _ in range(12):
  T={ii:rng.randrange(p) for ii in product(range(2),repeat=r)}
  u=rng.choice(V[1:]);H=[tuple(k*x%p for x in u) for k in range(p)]
  assert bias(T,r,H,[u])<=p**r*bias(T,r,V,basis);checks['rank_restriction']+=1
T={(0,1):1,(1,0):1}
assert bias(T,2,V,basis)==F(1,49)
assert bias(T,2,[(0,k) for k in range(p)],[(0,1)])==1
assert F(sum(a*b%p==0 for a,b in product(range(p),repeat=2)),p*p)==F(13,49)
assert F(13,49)**2<F(1,7)
# Empty contradictory duplicated factors, false independence of five cubic values, dimension failure.
assert not any(x**3%p==0 and x**3%p==1 for x in range(p))
assert all(tuple(sum(a[k]*z**k for k in range(4))%p for z in range(5))!=(0,0,0,0,1) for a in product(range(p),repeat=4))
assert all(not (h!=0 and all((0+z*h)%p==0 for z in range(5))) for h in range(p))
e=F(1,10000);b=F(1,10)
assert F(1,p**5)<e and 4*b*e/(1-e)<F(1,150)**2
margin=1-e-5*(1+e)*(b+F(1,150))
assert margin>F(2,5)>(1+e)/p
checks['terminal_constants']=4
print(json.dumps(dict(status='PASS',checks=checks,terminal_lower=str(margin),rank_cubic_per_coordinate='13/49',scope='Finite controls only; all-n theorem proved analytically in note.tex'),indent=2))
