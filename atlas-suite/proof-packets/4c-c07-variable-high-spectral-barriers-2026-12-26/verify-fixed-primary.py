from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json
pins={'Dot-C07-PartialReservoirSpectralBarrier-2026-12-26':'44bc3f2865ba81486e1f23a5b7576614224ca9d40e8e6d0eecae97d25177437e','Dot-C07-ShiftedReservoirFiniteRenewal-2026-12-26':'796792f2c1a153f29be382ed6bae64ce3f4c605cb6a56a2a192353ec98c9f3c8'}
H=lambda b:hashlib.sha256(b).hexdigest()
# Private predecessor manifests verified in the sealed original; this public replay checks arithmetic only.
# Every high w compatible with mixed first sum for new u<1/4.
roots=0
for u,w in product([F(i,120) for i in range(1,30)],repeat=2):
    s=F(1,2)-u-w
    assert 0<s<F(1,2) and s+F(1,2)+w==1-u;roots+=1
# Exact doubling section cardinality on an even finite aligned grid.
N=12;G=set(range(N));even=set(range(0,N,2));section=0
for mask in range(1<<len(even)):
    S={x for i,x in enumerate(sorted(even)) if mask>>i&1}
    for v in range(N//4):
        R={r for r in range(N//2) if (2*r+2*v)%N in S}
        assert len(R)==len(S)
        section+=1
# Actual inverse root targets separated by half: one has mixed range
# with chosen v, unless endpoints; exact finite boundary controls.
inverse=0;exceptions=0
for r,v in product([F(i,120) for i in range(1,60)],[F(i,120) for i in range(1,30)]):
    X=[r/2,r/2+F(1,2)]
    valid=[x for x in X if 0<(x-F(1,2)-v)%1<F(1,2)]
    if not valid:
        assert any((x-F(1,2)-v)%1 in (0,F(1,2)) for x in X);exceptions+=1
    else:assert len(valid)==1;inverse+=1
# Finite exact inequality elimination, arbitrary admissible deficit/masses.
checks=0
for q,q1,b,bp,d in product([F(i,8) for i in range(9)],repeat=5):
    if b>q or bp>q1 or d>q/2 or q1>q/2+b/4-d:continue
    t=max(F(0),bp+b/4-q/2)
    q2max=q1/2+bp/4-t/4+d/4
    assert q2max<=(q1+q)/4;checks+=1
assert 4*F(5,8)**2-F(5,8)-1<0<4*F(13,20)**2-F(13,20)-1
assert F(13,20)**2<F(1,2)
print(json.dumps({'all_high_mixed_root_controls':roots,'doubling_section_controls':section,'inverse_root_controls':inverse,'inverse_endpoint_cases':exceptions,'inequality_elimination_controls':checks,'spectral_root':'(1+sqrt(17))/8','pins':pins},sort_keys=True))
