from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import random,hashlib,json,subprocess
P=Path(__file__).resolve().parent
pins={'M03Effective/F5Vec.lean':'e689a9404cf28cf3914b967f258de641ed6991fef888064f8eebcbc612140d3d','M03Effective/DarbouxSymplecticTwirl.lean':'6eef4db68878e61372542c2eab6522b1eb5f7b04988d32fc8c8c55309b1f5c18','M03Effective/BSGAndRuzsaFreiman.lean':'103747d01d265b816c1a7c61656f745fe39e84b9ac3d36e562cba7252adaf28f'}
def need(c,s):
 if not c:raise ValueError(s)

delta=F(1,10)
loss=4*(delta*F(26,25)**2+F(26,15625))/F(24,25)
need(loss==F(286,625),'structured loss')
need(1-loss==F(339,625),'structured margin')
res=4*F(11,10)/120/F(24,25)
need(res==F(11,288) and 1-loss-res==F(90757,180000)>F(1,2),'final relative margin')
need(1-4*delta-F(4,40)==F(1,2),'empty margin')
# Exact rank and arbitrary quadratic participation checks in F5^n.
def rank(a):
 a=[list(r)for r in a];m=len(a);n=len(a[0])if a else 0;j=0
 for c in range(n):
  i=next((i for i in range(j,m)if a[i][c]%5),None)
  if i is None:continue
  a[i],a[j]=a[j],a[i];a[j]=[x*pow(a[j][c]%5,-1,5)%5 for x in a[j]]
  for i in range(j+1,m):
   d=a[i][c]%5;a[i]=[(v-d*w)%5 for v,w in zip(a[i],a[j])]
  j+=1
 return j
def quad(M,x):return sum(M[i][j]*x[i]*x[j]for i in range(len(x))for j in range(len(x)))%5
def dot(x,y):return sum(a*b for a,b in zip(x,y))%5
rng=random.Random(142159)
particip=0;maps=0;badcontrols=0
for n,d in product((1,2,3),(1,2)):
 V=list(product(range(5),repeat=n));N=len(V);nu=F(5)**(-d)
 for trial in range(6):
  Ms=[];ls=[]
  for j in range(d):
   z=[[rng.randrange(5)for _ in range(n)]for _ in range(n)]
   Ms.append([[(z[i][j]+z[j][i])%5 for j in range(n)]for i in range(n)])
   ls.append(tuple(rng.randrange(5)for _ in range(n)))
  Rs=[]
  for a in product(range(5),repeat=d):
   if any(a):Rs.append(rank([[sum(a[j]*Ms[j][u][v]for j in range(d))%5 for v in range(n)]for u in range(n)]))
  R0=min(Rs);bad=0
  def Q(x):return tuple((quad(M,x)+dot(l,x))%5 for M,l in zip(Ms,ls))
  for x in V:
   rows=[[ (2*sum(M[i][j]*x[j]for j in range(n))+l[i])%5 for i in range(n)]for M,l in zip(Ms,ls)]
   rr=rank(rows);bad+=rr<d;cnt=0;ker=0
   for y in V:
    linear=all(dot(l,y)==0 for l in rows);hom=all(quad(M,y)==0 for M in Ms)
    ker+=linear;cnt+=linear and hom
    # actual equality of all four quadratic labels with chosen slot x
    for i in range(4):
     ok=all(Q(tuple((a+(j-i)*b)%5 for a,b in zip(x,y)))==Q(x)for j in range(4))
     need(ok==(linear and hom),'all-slot polynomial equivalence')
     maps+=1
   need(ker==N//5**rr,'linear kernel')
   # squared Gauss additive bound (valid also when low rank makes bound weak)
   need((F(cnt,ker)-nu)**2<=F(5)**(-R0+2*rr),'participation Gauss')
   particip+=1
  need(F(bad,N)<=(5**d-1)*F(5)**(-R0),'exceptional gradient union')
  badcontrols+=1
# Exact energy identity on random finite indicator and nested arbitrary partitions.
ener=0
for N in (5,25,125):
 for j in range(50):
  A=[rng.randrange(2)for _ in range(N)]
  old=[rng.randrange(3)for _ in range(N)];new=[(a,rng.randrange(5))for a in old]
  def proj(lbl):
   sums=defaultdict(int);counts=defaultdict(int)
   for x,t in zip(A,lbl):sums[t]+=x;counts[t]+=1
   return [F(sums[t],counts[t])for t in lbl]
  f=proj(old);h=proj(new)
  need(sum(x*x-y*y for x,y in zip(h,f))==sum((x-y)**2 for x,y in zip(h,f)),'orthogonal energy')
  ener+=1
# Trial floor budget without evaluating astronomically large L(M): exact rational quantifier algebra.
energybudget=0
for alpha,mu,L in product([F(1,5),F(2,7),F(1)],[F(1,25),F(3,5),F(1)],(1,5,99,10**20)):
 v=delta*alpha*alpha*mu;w=v*L;m=w.numerator//w.denominator+1
 need(F(m-1,L)<=v<F(m,L),'strict energy increment budget')
 energybudget+=1
# Concrete relative base preserved through exact disjoint low-rank removal.
# Rank6 base on F5^6, two added q_j=Q0+x_j; R=1, C_R=1, m=2, rank6>=1+4.
X=list(product(range(5),repeat=6));base=lambda x:(x[0]*x[3]+x[1]*x[4]+x[2]*x[5])%5
q1=lambda x:(base(x)+x[0])%5
q2=lambda x:(base(x)+x[1])%5
atoms=defaultdict(int);leafatoms=defaultdict(int)
for x in X:
 atoms[(base(x),q1(x),q2(x))]+=1
 # low-rank combo q1-base = x0, q2-base=x1; make constant on affine slices.
 L=(x[0],x[1]);leafatoms[(base(x),(base(x)+L[0])%5,(base(x)+L[1])%5)]+=1
need(atoms==leafatoms and sum(leafatoms.values())==len(X),'exact atom partition')
# Restricted base after x0,x1 fixed retains one hyperbolic plane rank2.
M=[[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0]]
need(rank(M)==6 and rank([row[2:]for row in M[2:]])==2,'base rank retained')
print(json.dumps({'exact_structured_margin':str(1-loss),'exact_final_relative_margin':str(1-loss-res),'all_slot_polynomial_controls':maps,'participation_controls':particip,'exception_union_controls':badcontrols,'energy_identities':ener,'integer_budget_controls':energybudget,'disjoint_regularization_points':len(X),'atom_count':len(atoms),'source_pins_recorded_not_rechecked':pins,'scope':'actual constant spread relative half AP under huge adaptive probe budget; no polylog/global claim'},sort_keys=True))
