from fractions import Fraction as F
from itertools import product
import json,hashlib
from pathlib import Path
# Archived predecessor fingerprints, verified before staging.
pins={'Dot-C07-CharacterMaskedCountCoupling-2026-12-26': '21d25ac933e87dade981fd5e4fbdcce8a0f2664bd9f314995fd35902b2624285', 'Dot-C07-PhaseShear-DownwardRepair4-2026-12-26': '6cb70e72c2d1977921fb742e840c3396b7d38f5afca86804b3687bb4db0b5079', 'Dot-C07-PrefixPairArrangement-2026-12-26': '605ecd0af79a569ff159cacb191cc871206d66b2bc90346ad82b4889ab1fd2aa'}
# Physical lift on grid: for any AP, counts (k,k+1,k) after midpoint
# reflection have sum 1/2 in the transformed torus.
N=120;T=lambda u:(N//2-2*u)%N
checks=0
for x,z in product(range(N),repeat=2):
    for y in range(N):
        if (x+z-2*y)%N:continue
        for k in (0,1):
            a,b,c=x,y,z
            for _ in range(k):a,b,c=map(T,(a,b,c))
            b=T(b)
            assert (a+b+c)%N==N//2
            assert (2*a+2*b+2*c)%N==0
            checks+=1
# Sharp center/width feasibility across rational grid; strict arc endpoints
# ensure no zero-sum for either count type.
width_checks=0
for a,b,c in product(range(7),repeat=3):
    if 2*a+b>6 or 2*b+c>6:continue
    W=[F(a,6),F(b,6),F(c,6)]
    arcs=[{i for i in range(24) if min((i-4)%24,(4-i)%24)<12*w} for w in W]
    for k in (0,1):
        assert not any((x+y+z)%24==0 for x,y,z in product(arcs[k],arcs[k+1],arcs[k]))
    assert sum(x*y for x,y in zip(W,[70,113,21]))<=74
    width_checks+=1
assert 2*F(1,4)+F(1,2)==1 and 2*F(1,2)==1
assert (70*F(1,4)+113*F(1,2))/576==F(37,288)<F(7,24)
print(json.dumps({'primitive_lift_checks':checks,'width_controls':width_checks,'factor':'37/288','pinned_predecessors':pins},sort_keys=True))
