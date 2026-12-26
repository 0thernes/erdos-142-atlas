from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json,random
ROOT=Path(__file__).resolve().parent
# Exact lengths of finite unions of rational open intervals (boundaries null).
def measure(I):
    J=sorted((a,b) for a,b in I if a<b)
    if not J:return F(0)
    ans=F(0); a,b=J[0]
    for c,d in J[1:]:
        if c>b: ans+=b-a; a,b=c,d
        else:b=max(b,d)
    return ans+b-a
def sumlow(A,B):
    return [(max(F(0),a+c),min(F(1,2),b+d)) for a,b in A for c,d in B]
def cells(mask,M=5): return [(F(i,2*M),F(i+1,2*M)) for i in range(M) if mask>>i&1]
masks=[cells(i) for i in range(32)]
trunc=0
for A,B in product(masks,repeat=2):
    assert measure(sumlow(A,B))>=max(F(0),measure(A)+measure(B)-F(1,2))
    trunc+=1
# Physical lift phase independently tested with actual rational lifts.
phase=0
for k in range(7):
 N=2**k; m=(-2)**k; b=F(1-m,6)
 js=range(N)
 for a in (F(0),F(1,6),F(1,4)):
  for u,w in ((F(1,20),F(3,20)),(F(2,15),F(5,21)),(F(1,9),F(2,9))):
   v=(u+w)/2
   # For all endpoint sheets, derive actual physical midpoint lifts by solving 2y = x+z.
   for j,l in product(js,repeat=2):
    x=((a+u-b+j)/m)%1; z=((a+w-b+l)/m)%1
    possible=[((x+z)/2+t*F(1,2))%1 for t in (0,1)]
    actual={(a+F(1,2)+v-b+h)/m%1 for h in js if ((a+F(1,2)+v-b+h)/m)%1 in possible}
    pred={(a+F(1,2)+v-b+h)/m%1 for h in js if (j+l-2*h-1)%N==0}
    assert actual==pred
    phase+=1
# Random unequal endpoint selections, exact high forbidden measures in every sheet.
rng=random.Random(142)
cross=sheet=0
for k in range(6):
 N=2**k
 for unused in range(24):
    A=[masks[rng.randrange(32)] for j in range(N)]
    B=[masks[rng.randrange(32)] for j in range(N)]
    Lx=sum(map(measure,A))/N; Lz=sum(map(measure,B))/N
    H=F(0)
    for h in range(N):
        I=[]
        for j in range(N):
            l=(2*h+1-j)%N
            I.extend(sumlow(A[j],B[l]))
        allowed=F(1,4)-measure(I)/2
        assert allowed<=F(1,4)-max(F(0),Lx+Lz-F(1,2))/2
        H+=allowed/N; sheet+=1
    assert Lx+Lz+2*H<=1
    cross+=1
# Sharp interval controls incl null A/B, high deficit.
sharp=0
for i,j in product(range(21),repeat=2):
 x=F(i,40); z=F(j,40)
 A=[(F(1,2)-x,F(1,2))] if x else []
 B=[(F(1,2)-z,F(1,2))] if z else []
 assert measure(sumlow(A,B))==max(F(0),x+z-F(1,2))
 sharp+=1
# Archived exact predecessor fingerprints (validated privately).
# Portable replay does not open absent predecessor files.
pins={'Dot-C07-CorrelatedHeadCapacity-2026-12-26': 'de35a69879b5f9b6779566cf009ca9026a90d4c27700a8d21316fd351bfb572e', 'Dot-C07-PhysicalTerminalFubini-2026-12-26': 'c066a9e54a9ed7a64ad261ec000359175d6b8d309a83949f8597267825fb74be', 'Dot-C07-PrefixShift-ConstructiveBlock-2026-12-26': 'fd8732384e9019002975853cefc1fd9a7900bbe8319288bd3dfc46274478e7db'}
print(json.dumps({'truncated_sum_controls':trunc,'physical_lift_phase_cases':phase,'unequal_cross_configurations':cross,'random_high_sheets':sheet,'sharp_interval_cases':sharp,'source_manifests':pins},indent=2,sort_keys=True))
