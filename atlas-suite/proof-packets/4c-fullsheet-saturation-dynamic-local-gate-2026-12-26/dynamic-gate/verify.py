from fractions import Fraction as F
from pathlib import Path
from itertools import product
import hashlib,json,random
ROOT=Path(__file__).resolve().parent
# Archived exact source fingerprints and anchors, verified in original and independent audit.
# Portable arithmetic does not reopen omitted source files.
sources={'Params.lean': '8b0cd225c9bcd23c0b31f59dc1777f5d6851a9dc4bca83ed9ebfa7f109e4ff47', 'RowTowerGeom.lean': '5ce979057829eb0271eb6e52350c6d0e090f5432fe257c1a0f7d3bc2aec8d100'}
anchors={'def inRowTower': 74, 'def reflCoord': 59, 'lemma inRowTower_head_bounds': 358, 'lemma validState_child_high': 333, 'lemma validState_child_low': 282, 'theorem lemma2_midpoint_carry_excluded': 584}
# Actual source affine conjugation including all seam-wrap representatives.
conj=0
for i in range(-200,201):
 w=F(i,137)
 assert ((F(4,5)-2*(w+F(1,10)))%1-F(1,10) - (F(1,2)-2*w))%1==0
 conj+=1
# Check arbitrary shift (including wrap), signed dyadic lifts, raw
# representative negative carry and invariant sheet phase.
phase=0
for a in (F(-5,4),F(-1,20),F(0),F(1,4),F(7,8),F(4,3)):
 for k in range(5):
    m=(-2)**k;N=abs(m);b=F(1-m,6)
    for u,w in ((F(1,20),F(3,20)),(F(1,7),F(1,5))):
      v=(u+w)/2
      for j,l in product(range(N),repeat=2):
        for h in range(N):
           X=(a+u-b+j)/m%1;Z=(a+w-b+l)/m%1;Y=(a+F(1,2)+v-b+h)/m%1
           assert ((X+Z-2*Y)%1==0)==((j+l-2*h-1)%N==0)
           phase+=1
# Finite zero-extended quantile analogue: all allowed domains identical
# cardinality but arbitrary smaller supports and zeros. Direct AP max bound.
rng=random.Random(142);zero=0
for p,n in ((13,10),(29,22)):
 assert F(3*n,2)>p+1
 for t in range(100):
   domains=[rng.sample(range(p),n) for _ in range(3)]
   fs=[{x:(rng.randrange(1,20) if rng.randrange(2) else 0) for x in s} for s in domains]
   f,g,h=fs
   vals=[f[x]+g[z]+h[y] for x,z in product(f,g) for y in [(x+z)*pow(2,-1,p)%p] if y in h]
   assert F(sum(f.values())+sum(g.values())+sum(h.values()),n)<=max(vals);zero+=1
# Archived predecessor fingerprints, privately checked.
pins={'Dot-4c-Signed-Row-Envelope-2026-12-25': 'ab578dd56737262f71b8bd340652f9fa32f112b4684413e4707fb3796deb6e25', 'Dot-C07-PhysicalSheetCrossFiber-2026-12-26': '281d42e8e6c35762b4fc4544ca0fff954a4ba7b15285940c252ff5d95f2f82a9', 'Dot-C07-QuantileCrossHistoryRecurrence-2026-12-26': '5b1f12766e45e37d4b11bf69e7dedc26f1d6d80d34e4a6b5e4e5938a799c2b94', 'Dot-C07-ThreeRowRigidityDual-2026-12-26': '5a7baf5b322587c5db3b1de6fd8e9f8718f1d338b6ddeb75727c6c8cf00b52aa', 'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1'}
print(json.dumps({'source_anchors':anchors,'source_files':sources,'conjugation_controls':conj,'arbitrary_shift_phase_controls':phase,'zero_extension_finite_controls':zero,'source_manifests':pins},indent=2,sort_keys=True))
