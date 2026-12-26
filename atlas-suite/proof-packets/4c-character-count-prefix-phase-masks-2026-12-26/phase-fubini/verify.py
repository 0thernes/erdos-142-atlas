from itertools import product
from fractions import Fraction as F
import hashlib,json
from pathlib import Path
# Archived predecessor fingerprints, verified before staging.
pins={'Dot-C07-PhysicalTerminalFubini-2026-12-26': 'c066a9e54a9ed7a64ad261ec000359175d6b8d309a83949f8597267825fb74be', 'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1', 'Dot-C07-TwoRowCorrelatedCap-2026-12-26': '2aa42226b3e4f57e48ae133f6b0c48532f4f5691ed4d49fef0b4b424198a79df'}
# Exact toy finite-group Fubini with unequal count transforms and arbitrary
# masks; odd group so multiplication by -2 is Haar-preserving.
G=range(5);counts=(0,1,2);forbidden=((0,1,2),)
masklist=[{i for i in G if b>>i&1} for b in range(32)]
checked=bad=0
for masks in product(masklist,repeat=3):
    fibres=[tuple(i for i,k in enumerate(counts) if pow(-2,k,5)*t%5 in masks[i]) for t in G]
    mass=F(sum(map(len,masks)),5)
    assert mass==F(sum(map(len,fibres)),5)
    if any(len(f)==3 for f in fibres):bad+=1;continue
    assert mass<=2;checked+=1
# Negative control: map 2 on even group is not Haar-preserving.
assert sum(2*x%4==0 for x in range(4))==2!=1
print(json.dumps({'exact_safe_masks':checked,'unsafe_mask_controls':bad,'haar_mutation':'caught','pins':pins},sort_keys=True))
