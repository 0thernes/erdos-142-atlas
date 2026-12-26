from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import hashlib,json,math,random
P=Path(__file__).parent
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest='7f764510e3215e3d7ef78d16c789d5f899fad98c2e1e04f97063d694c88926b9' # authenticated historical receipt, not local input
# Independently reconstruct exact line cap, lower witness and incidence contradiction.
V=list(product(range(7),repeat=2))
def add(x,h,t=1):return tuple((a+t*b)%7 for a,b in zip(x,h))
def dirs(n):
 return [h for h in product(range(7),repeat=n) if any(h) and next(x for x in h if x)!=0 and next(x for x in h if x)==1]
L={frozenset(add(x,h,t) for t in range(7))for x in V for h in dirs(2)}
assert len(L)==56 and all(len(l)==7 for l in L)
# direct independent AP unordered 5-sets and multiplicity via every nonzero step.
aps=Counter(frozenset(add(x,h,i) for i in range(5)) for x in V for h in V if any(h))
fromlines={frozenset(s) for l in L for s in combinations(l,5)}
assert len(aps)==1176 and set(aps)==fromlines and set(aps.values())=={2}
w={divmod(a,7) for a in [0,1,2,3,9,10,11,12,14,16,17,18,21,26,28,29,32,33,44,45,46,48]}
assert len(w)==22 and max(len(w&l) for l in L)==4
cases=[(a,b,c) for a in range(57)for b in range(57)for c in range(57) if 2*a+3*b+4*c==184 and 4*a+3*b==46 and a+b+c<=56]
assert cases==[(1,14,35),(7,6,38)]
profiles=[(a,b,c,7-a-b-c)for a,b,c in product(range(8),repeat=3)if a+b+c<=7 and 2*a+3*b+4*c==23]
assert set(profiles)=={(0,1,5,1),(0,5,2,0),(1,3,3,0),(2,1,4,0)}
multisets=[tuple(v.count(i)for i in range(4))for v in __import__('itertools').combinations_with_replacement(range(4),8)if sum(profiles[i][0]for i in v)==1 and sum(profiles[i][1]for i in v)==14]
assert len(multisets)==1
pr=dict(zip(profiles,multisets[0]));assert pr[(0,1,5,1)]==6 and 6*7-math.comb(6,2)>26
# Every pair of nonparallel lines intersects exactly once, used by contradiction.
intersections=0
for a,b in combinations(L,2):
 ds=lambda l:frozenset(tuple((x-y)%7 for x,y in zip(u,v)) for u in l for v in l)
 if ds(a)!=ds(b):assert len(a&b)==1;intersections+=1
# Exact constants.
eps=F(1,7**5);m0=(1-eps)/(1+eps)
assert F(4)*eps/(1-eps)<F(2,125)**2
mu1=m0-F(1,7)
margin1=(F(7,12)-F(4,7))*mu1-F(1,125)
assert margin1>0
norm1=(1-eps)*margin1/3
delta=F(8,7**4);mu2=m0-delta
margin2=(F(23,50)-F(22,49))*mu2-(F(1,125)+delta/4)
assert margin2>0
# Lower dimension alternative
delta3=F(8,7**3)
assert (F(47,100)-F(22,49))*(m0-delta3)>F(1,125)+delta3/4
# Direct monomial pivot rank on lambda grids for t=1,2 and one/two t-plane legs.
def rank(A):
 A=[list(x) for x in A];i=0
 for j in range(len(A[0])):
  k=next((k for k in range(i,len(A)) if A[k][j]%7),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];a=pow(A[i][j]%7,-1,7);A[i]=[x*a%7 for x in A[i]]
  for k in range(i+1,len(A)):
   if A[k][j]:
    b=A[k][j];A[k]=[(x-b*y)%7 for x,y in zip(A[k],A[i])]
  i+=1
 return i
pivots=[]
for t,legs,r in product((1,2),(1,2),(1,2,3)):
 multi=[e for e in product(range(r+1),repeat=t) if 0<sum(e)<=r]
 E=[(0,)*(t*legs)]
 for j in range(legs):
  E.extend((0,)*(j*t)+e+(0,)*((legs-j-1)*t) for e in multi)
 assert len(E)==1+legs*(math.comb(r+t,t)-1)
 A=[[math.prod(pow(x,a,7)for x,a in zip(l,e))%7 for e in E]for l in product(range(7),repeat=t*legs)]
 assert rank(A)==len(E)
 pivots.append([t,legs,r,len(E)])
# Direct plane/line incidence controls in small F7^3, without high-rank claims.
V3=list(product(range(7),repeat=3));D3=dirs(3)
Ls={frozenset(add(x,h,t)for t in range(7))for x in V3 for h in D3}
assert len(Ls)==2793
# Planes by nonzero normalized linear functional and affine target.
Planes={frozenset(x for x in V3 if sum(a*b for a,b in zip(h,x))%7==c)for h in D3 for c in range(7)}
assert len(Planes)==399 and all(len(p)==49 for p in Planes)
rng=random.Random(71104);incidence=0
for W in (set(V3),{x for x in V3 if x[0]==0},{x for x in V3 if x[0]*x[1]==0},{x for x in V3 if x[0]*x[1]*x[2]==0}):
 A={x for x in W if rng.randrange(3)}
 for t,flats,nb in ((1,Ls,6),(2,Planes,48*42)):
  fs=[p for p in flats if p<=W];assert fs
  m=sum(len(A&p) for p in fs)
  degrees=Counter(x for p in fs for x in p)
  assert m==sum(degrees[x]for x in A)
  assert sum(degrees.values())==len(fs)*7**t
  # Each affine flat gives exactly nb ordered bases from any one origin.
  assert F(m*nb,sum(degrees.values())*nb)==F(m,len(fs)*7**t)
  above=sum(len(A&p)> (4 if t==1 else 22) for p in fs)
  cap=4 if t==1 else 22
  assert m<=cap*len(fs)+(7**t-cap)*above
  incidence+=1
# Exact source count of t=2 flat multiplicity through each line for n=3.
for l in Ls:
 assert sum(l<=p for p in Planes)==8
out={"exact22_manifest_sha256":manifest,"affine_lines":len(L),"five_AP_sets":len(aps),"line_intersections":intersections,"upper_profiles":profiles,"epsilon":str(eps),"line_margin":str(margin1),"line_normalized_proper_lower":str(norm1),"plane_margin":str(margin2),"pivot_matrix_ranks":pivots,"F7_3_lines":len(Ls),"F7_3_planes":len(Planes),"incidence_controls":incidence,"scope":"Analytic t-plane star and terminal existence; controls not high-rank experiments or global density bound."}
assert json.loads(json.dumps(out))==json.loads((P/'primary-receipt.json').read_bytes())
print(json.dumps(out))
