from pathlib import Path
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
import json,hashlib,subprocess,math,sys
P=Path(__file__).resolve().parent
pins={'sources':[1,2,3,4]}
p=7;S={0,1,3};c=Counter((a+b)%p for a,b in product(S,repeat=2))
assert [c[i]for i in range(7)]==[1,2,1,2,2,0,1]
T=sum((a-4*b+6*c-4*d+e)%7==0 for a,b,c,d,e in product(S,repeat=5));assert T==sum(c[u]*c[v]*((u+3*v)%p in S)for u,v in product(range(p),repeat=2))==33
def vals(a):return tuple(sum(v*pow(t,h,p)for h,v in enumerate(a))%p for t in range(5))
coeff=list(product(range(p),repeat=4))
ev={vals(a)for a in coeff};assert len(ev)==p**4 and all(sum(a*b for a,b in zip(v,(1,-4,6,-4,1)))%p==0 for v in ev)
assert sum(all(t in S for t in v)for v in ev)==33
assert F(p*T,len(S)**5)==F(77,81)
assert 2*77**14<81**14 and 2*77**13>81**13
# Verify every scalar candidate S (not an optimal asymptotic claim).
subset_cases=0;minima={}
for k in range(1,p+1):
 best=None
 for B in combinations(range(p),k):
  z=sum((a-4*b+6*c-4*d+e)%p==0 for a,b,c,d,e in product(B,repeat=5));ratio=F(p*z,k**5)
  if best is None or ratio<best:best=ratio
  subset_cases+=1
 minima[str(k)]=str(best)
assert minima['3']=='77/81'
# Exact cubic third derivative and orthogonality (all coefficients, all steps and x).
third=0
for a,x,u,v,w in product(range(p),repeat=5):
 z=sum((-1)**(3-sum(bits))*a*(x+bits[0]*u+bits[1]*v+bits[2]*w)**3 for bits in product(range(2),repeat=3))%p
 assert z==6*a*u*v*w%p;third+=1
assert sum((u*v)%p==0 for u,v in product(range(p),repeat=2))==13
# Verify every nonzero cubic-character polynomial takes a nonzero value.
char_controls=0
raw=Counter((x**3%p,3*x*x*d%p,3*x*d*d%p,d**3%p)for x,d in product(range(p),repeat=2))
assert sum(raw.values())==49
for a in coeff[1:]:
 assert any(sum(x*y for x,y in zip(a,v))%p for v in raw)
 char_controls+=1
# Independent exact cyclic convolution of one polynomial coefficient vector L times.
law={(0,0,0,0):1};rows=[];q=F(1)-F(8,p**6)
finite_half=[]
for L in range(1,25):
 nextlaw=Counter()
 for a,n in law.items():
  for b,k in raw.items():nextlaw[tuple((x+y)%p for x,y in zip(a,b))]+=n*k
 law=nextlaw;den=49**L;assert sum(law.values())==den
 count=sum(n for a,n in law.items()if all(v in S for v in vals(a)))
 delta=F(count,den)
 actual_dev=max(abs(F(p**4*law.get(a,0),den)-1)for a in coeff)
 assert actual_dev<=(p**4-1)*q**L and abs(delta-F(33,p**4))<=(p**4-1)*q**L
 # independently count actual single-site density from coefficient law at t=0.
 alpha=F(sum(n for a,n in law.items()if a[0]in S),den)
 exact_count=delta
 if L<=4:
  assert (exact_count-alpha/F(p**L))/(1-F(1,p**L))>=0
 proper14=(delta**14-alpha**14/F(p**(14*L)))/(1-F(1,p**(14*L)))
 if 2*proper14<alpha**70:finite_half.append(L)
 rows.append({'L':L,'support':len(law),'alpha':str(alpha),'count_all':str(delta),'ratio':str(delta/alpha**5),'density_max_dev':str(actual_dev)})
# Minimum-support inequality (p-a)^6 >=p^(6-a), avoid logarithms.
assert all((p-a)**6>=p**(6-a) for a in range(7))
support_controls=0
for n in range(1,6):
 for aa in product(range(7),repeat=n):
  v=math.prod(p-a for a in aa)
  assert v**6>=p**(6*n-sum(aa));support_controls+=1
# Explicit nonempty quadratic fibers in 2-dimensional F7, enumerate all 7^6 polynomials.
P2=list(product(range(p),repeat=2));mon=[(1,x,y,x*x%p,x*y%p,y*y%p)for x,y in P2]
fiber_controls=0;minfiber=p**2
for a in product(range(p),repeat=6):
 C=Counter(sum(x*y for x,y in zip(a,v))%p for v in mon)
 assert sum(C.values())==p**2 and all(x>=1 for x in C.values())
 minfiber=min(minfiber,*C.values());fiber_controls+=len(C)
# Nonempty zero fiber of xÃ‚Â²+yÃ‚Â² over F7 is exactly one point; rank-independent support bound sharp n=2,r=1.
assert sum((x*x+y*y)%p==0 for x,y in P2)==1==minfiber
# Exact dimension-growing spread bound, raised to power16.
growing=0
for L in range(1,257):
 for r in range(L//32+1):
  assert 7**(32*r)*13**(2*L)<=7**L*13**(2*L)<49**(2*L)
  growing+=1
assert finite_half
out={'finite_m14_half_ratio_L':finite_half,'growing_r_controls':growing,'source_blobs':len(pins['sources']),'scalar_solutions':T,'scalar_ratio':str(F(77,81)),'pair_sum_counts':[c[i]for i in range(p)],'all_scalar_subsets':subset_cases,'minimum_by_size':minima,'cubic_evaluation_vectors':len(ev),'third_difference_controls':third,'nontrivial_character_controls':char_controls,'exact_convolution':rows,'support_inequality_controls':support_controls,'quadratic_fiber_controls':fiber_controls,'min_nonempty_fiber_n2':minfiber,'m14_ratio':str(F(77,81)**14),'scope':'arbitrarily low fixed-factor proper 5AP mixing despite U3 uniformity and bounded quadratic spread; positive limiting count, not AP-free/cubic U4/integers/Lean'}
if '--compare'in sys.argv:assert out==json.loads((P/'obstruction-primary-receipt.json').read_bytes())
print(json.dumps(out,indent=2))
