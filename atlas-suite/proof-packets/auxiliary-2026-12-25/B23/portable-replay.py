from fractions import Fraction as F
from itertools import combinations, product
import json

def assess(n,d,p,q):
    y=lambda a,b:p if a==b else q
    assert d>0 and 0<=p<=d
    for a,b in product(range(n),repeat=2):
        assert y(a,b)==y(b,a) and (a!=b or y(a,b)==p)
        assert 0<=y(a,b)<=p and 2*p<=d+y(a,b)
    aps=[tuple((a+j*s)%n for j in range(4)) for a in range(n) for s in range(1,n)]
    assert all(len(set(e))==4 for e in aps)
    checks=0
    for v,e in product(range(n),aps):
        assert sum(y(v,z) for z in e)<=3*p
        assert sum(p-y(v,z) for z in e)<=3*(d-p)
        checks+=2
    det=d*(n*q+p-q)-n*p*p
    assert det>=0 and p>=q
    edgemasks=sorted({sum(1<<v for v in e) for e in aps})
    maxsize=-1;wit=None;feas=0
    for a in range(1<<n):
        if all(a&e!=e for e in edgemasks):
            feas+=1
            if a.bit_count()>maxsize: maxsize=a.bit_count();wit=[v for v in range(n) if a>>v&1]
    # Distinguish exact finite numerical extrema from kernel-backed relaxation theorem.
    return dict(N=n,k=4,scale=d,one=p,offdiag=q,lift_checks=checks,ordered_aps=len(aps),edge_masks=len(edgemasks),
        determinant_slack=det,integer_objective=str(F(n*p,d)),sa2_objective=str(F(9*n,13)),
        psd_ceiling=str(F(2*n+1,3)),subsets_checked=1<<n,independent_subsets=feas,integral_max=maxsize,integral_witness=wit)
rows=[assess(13,13,9,6), assess(17,153,105,70)]
# Negative control: upstream SA2 symmetric optimum at N17 is not PSD, exact negative integer quadratic test.
n=17; d,p,q=13,9,6;c0=-n*p;c=d
bad=d*c0*c0+2*c0*n*c*p+c*c*(n*p+n*(n-1)*q)
assert bad<0
# Corrupt offdiag by -1: failed positive/negative feasibility or PSD, and determinant defect of 17 witness.
assert 153*(17*69+105-69)-17*105**2<0
assert F(9*17,13)-F(35,3)==F(4,39)
assert [r['integral_max'] for r in rows]==[6,8]
assert [r['lift_checks'] for r in rows]==[4056,9248]
assert sum(r['subsets_checked'] for r in rows)==139264
print(json.dumps(rows,indent=2))
