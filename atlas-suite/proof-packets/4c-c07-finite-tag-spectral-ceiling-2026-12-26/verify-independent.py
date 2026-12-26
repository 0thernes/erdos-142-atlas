from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as F
from functools import lru_cache
import hashlib,json
# Exact primary manifest and member count are historical independent receipts.
primary_pin='72597cb2b7137af62fb14ebd53f3370d30ee88c543d2011f5f2030a5b07f4ba6'
members=4
# Integer pair a+b*sqrt(97), exact sign and determinant.
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def mul(a,b):return a[0]*b[0]+97*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sign(a):
 x,y=a
 if x==y==0:return 0
 if x>=0 and y>=0:return 1
 if x<=0 and y<=0:return -1
 return (1 if x*x>97*y*y else -1) if x>0 else (1 if 97*y*y>x*x else -1)
@lru_cache(None)
def perm_sign(n):
 return [(p,(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))) for p in permutations(range(n))]
def det(A):
 v=(0,0)
 for p,s in perm_sign(len(A)):
    w=(s,0)
    for i,j in enumerate(p):w=mul(w,A[i][j])
    v=add(v,w)
 return v
def matrix(L,H,w):
 q=len(L);rows=[]
 for i in range(q):
    # matrix scaled by4; actual clipped zero width for relaxed mutations.
    row=[0]*q;row[L[i]]+=max(0,min(4,w[i]));row[H[i]]+=max(0,w[i]-4);rows.append(tuple(row))
 return tuple(rows)
@lru_cache(None)
def minor_test(M):
 q=len(M);A=[[(7-4*M[i][j],1) if i==j else (-4*M[i][j],0) for j in range(q)] for i in range(q)]
 n=0
 for r in range(1,q+1):
    for ix in combinations(range(q),r):
       v=det([[A[i][j] for j in ix]for i in ix]);assert sign(v)>0,(M,ix,v);n+=1
 return n
def bad_det(M):
 q=len(M);return det([[(7-4*M[i][j],1) if i==j else (-4*M[i][j],0) for j in range(q)] for i in range(q)])
# Exhaustive quarter-width grid: w=0,1/4,...,3/2. Test actual PF
# ceiling via all positive principal minors of lambda0 I-M.
graphs=cases=minors=zero_width=negative_cases=negative_minors=0;relax_open=None;relax_negative=None;valid_matrices=set()
for q in range(1,4):
 for L,H in product(product(range(q),repeat=q),repeat=2):
  direct={(L[t],H[t]) for t in range(q)};R=set()
  for x,y in direct:
    while (x,y) not in R:R.add((x,y));x,y=L[x],L[y]
  assert direct<=R and all((L[x],L[y]) in R for x,y in R);graphs+=1
  for w in product(range(7),repeat=q):
    if any(2*w[i]+w[j]>12 for i,j in direct):continue
    A=matrix(L,H,w)
    if any(2*w[i]+w[j]>12 for i,j in R):
      if relax_open is None and sign(bad_det(A))<0:relax_open={'L':L,'H':H,'widths_quarters':w,'raw_relation':sorted(direct),'closed_relation':sorted(R),'matrix_times4':A,'det_scaled':bad_det(A)}
      continue
    minors+=minor_test(A);valid_matrices.add(A);cases+=1;zero_width+=0 in w
  if relax_negative is None:
    for w in product(range(-4,7),repeat=q):
      if min(w)>=0 or any(2*w[i]+w[j]>12 for i,j in R):continue
      A=matrix(L,H,w);d=bad_det(A)
      negative_cases+=1;negative_minors+=minor_test(A)
      if sign(d)<0:
        relax_negative={'L':L,'H':H,'raw_widths_quarters':w,'closed_relation':sorted(R),'matrix_times4':A,'det_scaled':d};break
# Exact bracket, including both endpoints K=2 and 3 and break value.
bracket=0
for i,j in product(range(121),repeat=2):
 K=F(2)+F(i,120);y=F(j,120)
 assert y/2+min(1,K-2*y)<=(K+3)/4
 assert (K-1)/4+1==(K+3)/4
 bracket+=1
assert F(249,25)**2>97 and (7+F(249,25))/32==F(53,100)
assert F(53,100)<F(580518528116805469013,10**21)
out={'primary_manifest':primary_pin,'primary_members_receipt':members,'tag_graphs':graphs,'valid_quarter_width_cases':cases,'valid_distinct_matrices':len(valid_matrices),'principal_minor_checks':minors,'zero_width_cases':zero_width,'bracket_controls':bracket,'without_low_closure_counterexample':relax_open,'negative_raw_width_counterexample':relax_negative,'negative_raw_width_cases':negative_cases,'negative_width_principal_minor_checks':negative_minors,'scope':'exact quarter-grid model controls; general theorem proof separate, no continuous-state/global ceiling'}
print(json.dumps(out,indent=2))
