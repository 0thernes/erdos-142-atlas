from fractions import Fraction as F
from itertools import product
import hashlib,json
from pathlib import Path
h='281d42e8e6c35762b4fc4544ca0fff954a4ba7b15285940c252ff5d95f2f82a9'
H=lambda b:hashlib.sha256(b).hexdigest()
# Historical predecessor manifest verified in original; arithmetic replay below.
checks=0;perm=0
for m in [-9,-7,-6,-5,-3,-2,-1,1,2,3,5,6,7,9]:
 N=abs(m)
 for h0 in range(N):
    assert len({(2*h0+1-j)%N for j in range(N)})==N;perm+=1
 for a,b in [(F(-1,7),F(2,5)),(F(3,8),F(-2,3))]:
    u,w=F(1,9),F(1,7);v=(u+w)/2
    for j,l,h0 in product(range(N),repeat=3):
        x=(a+u-b+j)/m%1;z=(a+w-b+l)/m%1;y=(a+F(1,2)+v-b+h0)/m%1
        assert ((x+z-2*y)%1==0)==((j+l-2*h0-1)%N==0);checks+=1
# Finite measure induction controls only: any prefix tree with local
# mass <=1/2 has total mass <=2^-d.
from random import Random
rng=Random(73);fibre=0
for d in range(1,8):
 for trial in range(50):
    layer=[F(1)]
    for _ in range(d):
        nextlayer=[]
        for mass in layer:
            parts=[rng.randrange(7) for k in range(3)]
            den=2*sum(parts) if sum(parts) else 1
            nextlayer.extend(mass*F(a,den) for a in parts)
        layer=nextlayer
    assert sum(layer)<=F(1,2)**d;fibre+=1
print(json.dumps({'arbitrary_signed_integer_lift_controls':checks,'sheet_permutation_controls':perm,'finite_projection_induction_controls':fibre,'cross_fibre_manifest':'281d42e8e6c35762b4fc4544ca0fff954a4ba7b15285940c252ff5d95f2f82a9','scope':'terminal-only local certificate, not actual later-head AP gate'},sort_keys=True))
