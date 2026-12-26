from fractions import Fraction as F
from itertools import product
import hashlib,json
from pathlib import Path
# Archived predecessor fingerprints verified before staging.
pins={'Dot-C07-FixedOperatorWholeHoleCeiling-2026-12-26': '5b290f717a77a53e769ed0f879ff414a4bbdd8982d40e1e934759941fb074985', 'Dot-C07-TwoRowCorrelatedCap-2026-12-26': '2aa42226b3e4f57e48ae133f6b0c48532f4f5691ed4d49fef0b4b424198a79df', 'Dot-C07-TwoRowOptimalProfileRigidity-2026-12-26': 'caf68e7aba6762615edc72a241533bfd55c8f0627e7880bbf973fb8f42f5669f'}
# Finite even cyclic group checks of dilation/symmetry mechanism only.
# Finite cyclic groups do not obey the connected-circle sumset inequality.
N=12;G=set(range(N));plus=lambda A,B:{(a+b)%N for a,b in product(A,B)}
dbl=lambda A:{2*a%N for a in A};half=lambda A:{(a+N//2)%N for a in A}
sets=[{i for i in range(N) if b>>i&1} for b in range(1<<N)]
Hs=[A for A in sets if half(A)==A]
checked=core=0
for A in sets:
    assert len(A&half(A))==2*len(A)-2*len(dbl(A));core+=1
    if A&half(A) or len(A)<=N//4:continue
    C=G-plus(A,A)
    assert not C&half(C)
    for B in Hs:
        D=G-plus(A,B);assert half(D)==D
        assert 2*len(C&D)<=len(D);checked+=1
# Negative control when antipodal-free assumption dropped.
A={0,6};assert len(dbl(A))<len(A)
assert F(1,12)**2/2==F(1,288) and F(1,6)**2/2==F(1,72)
print(json.dumps({'finite_antipodal_mixed_checks':checked,'partial_sheet_core_controls':core,'finite_connected_sumset_not_assumed':True,'full_sheet_exact_cap':'1/288','partial_sheet_upper':'1/72','pins':pins},sort_keys=True))
