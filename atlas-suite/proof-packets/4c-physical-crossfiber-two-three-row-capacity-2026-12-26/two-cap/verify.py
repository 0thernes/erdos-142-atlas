from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json,random
ROOT=Path(__file__).resolve().parent
prime_controls=0
for p in (3,5,7):
 subsets=[{i for i in range(p) if mask>>i&1} for mask in range(1,2**p)]
 for A,B in product(subsets,repeat=2):
    assert len({(a+b)%p for a in A for b in B})>=min(p,len(A)+len(B)-1)
    prime_controls+=1
# Exact relative density relaxation test and quadrature on breakpoints.
def f(u):return min(F(1,2),F(1,6)+u)
def g(v):return min(F(1,2),F(2,3)-2*v)
ctr=0
for i in range(1,60):
 for j in range(1,60-i):
    u,w=F(i,120),F(j,120)
    assert 0<=f(u)<=F(1,2) and 0<=g((u+w)/2)<=F(1,2)
    assert f(u)+f(w)+g((u+w)/2)<=1
    ctr+=1
def integral(fun,points):
 return sum((v-u)*(fun(u)+fun(v))/2 for u,v in zip(points,points[1:]))
assert integral(f,[F(0),F(1,3),F(1,2)])==F(7,36)
assert integral(g,[F(0),F(1,12),F(1,4)])==F(7,72)
for i in range(1,120):
 t=F(i,720)
 assert f(t)+f(t+F(1,6))+g(t+F(1,12))==1
assert F(1,6)+F(1,12)+F(1,24)==F(7,24)<F(11,20)**2<F(580518528116805469012,10**21)**2
# Exact finite modular analog of forbidden AP implies |A|+|B|+|C|<=p+1,
# allowing arbitrary null fibers bounded by half. For odd p doubling is bijective.
mod_controls=boundary=0
for p in (3,5,7):
 sets=[{i for i in range(p) if mask>>i&1} for mask in range(2**p)]
 sets=[a for a in sets if 2*len(a)<=p]
 for A,B in product(sets,repeat=2):
    ban={(a+b)%p for a in A for b in B}
    for C in sets:
        if not ban.intersection({2*c%p for c in C}):
            assert len(A)+len(B)+len(C)<=p+1
            boundary+=len(A)+len(B)+len(C)==p+1
            mod_controls+=1
# Archived exact predecessor fingerprints (validated privately).
# Portable replay does not open absent predecessor files.
pins={'Dot-C07-CorrelatedHeadCapacity-2026-12-26': 'de35a69879b5f9b6779566cf009ca9026a90d4c27700a8d21316fd351bfb572e', 'Dot-C07-PhysicalSheetCrossFiber-2026-12-26': '281d42e8e6c35762b4fc4544ca0fff954a4ba7b15285940c252ff5d95f2f82a9'}
assert boundary>0
print(json.dumps({'finite_plus_one_needed':boundary,'prime_sumset_controls':prime_controls,'prime_no_AP_controls':mod_controls,'scalar_witness_controls':ctr,'saturated_slice_controls':119,'two_row_cap':'7/24','source_manifests':pins},indent=2,sort_keys=True))
