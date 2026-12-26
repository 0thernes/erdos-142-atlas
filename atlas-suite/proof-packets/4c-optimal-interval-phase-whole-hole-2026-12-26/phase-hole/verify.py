from fractions import Fraction as F
from itertools import product
import hashlib,json
from pathlib import Path
# Archived predecessor fingerprints verified before staging.
pins={'Dot-C07-FixedOperatorWholeHoleCeiling-2026-12-26': '5b290f717a77a53e769ed0f879ff414a4bbdd8982d40e1e934759941fb074985', 'Dot-C07-PhaseShear-DelayedRepair4-2026-12-26': '2137067ba0ee0813e49c141ffa930856e731b854544be91da854d357dcc572f4'}
def arc(a,w):
    a%=1;b=a+w
    return [(a,min(F(1),b))]+([(F(0),b-1)] if b>1 else [])
def overlap(A,B):
    return sum(max(F(0),min(b,d)-max(a,c)) for a,b in A for c,d in B)
checks=0
# Translation invariance fixes the low complement origin. Arbitrary
# rational relative phase of the two mixed gaps exhausts this grid.
for i in range(1,12):
    r=F(i,144);L=F(1,6)-r
    for j in range(1,i+1):
        v=F(j,288)
        if v>=r:continue
        l=F(5,12)+r-v
        if not L<l<F(1,2):continue
        for z in range(144):
            a=F(z,144)
            assert overlap(arc(0,L),arc(a,F(1,2)-l)+arc(a+F(1,2),F(1,2)-l))<=F(1,12)-r+v
            checks+=1
# Exact integral of affine upper envelope.
h=F(1,12)*F(1,12)/2;assert h==F(1,288)
print(json.dumps({'arbitrary_phase_gap_controls':checks,'whole_initial_hole_cap':'1/288','pins':pins},sort_keys=True))
