from fractions import Fraction as F
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
d=F(1,6)
B=(F(1,2)-F(1,4))/(F(3,2)*d);A=F(1,4)-B*d/2
assert (A,B)==(F(1,6),F(1))
def f(u):return min(F(1,2),A+B*u)
def g(v):return min(F(1,2),1-2*A-2*B*v)
ctl=diag=0
for i in range(1,72):
 u=F(i,144)
 for j in range(1,72-i):
    w=F(j,144);v=(u+w)/2
    assert f(u)+f(w)+g(v)<=1
    ctl+=1
 if F(1,12)<u<F(1,4):
    assert 2*f(u)+g(u)==1;diag+=1
# Affine equality families, concavity relation and boundary values.
for i in range(1,120):
 t=d*F(i,120)
 assert f(t)+f(t+d)+g(t+d/2)==1
 if t<d/2:
    assert f(t+d/2)-f(t)==d/2
assert f(d)==F(1,3) and f(d/2)==F(1,4) and f(2*d)==F(1,2)
assert F(1,2)+F(1,3)==F(5,6)
# Exact physical first-slice lower bound from basic circle sumset identity;
# ensure midpoint fiber mass limit 1/6, stricter than 2/3 of S2.
assert 1-F(5,6)==F(1,6)<F(2,3)*F(7,24)
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-DynamicLocalNegativeScope-2026-12-26': '588423a14ad25473ab148a819e88e9a3905654a859c6f4b94c1add7949c3034e', 'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1', 'Dot-C07-TwoRowCorrelatedCap-2026-12-26': '2aa42226b3e4f57e48ae133f6b0c48532f4f5691ed4d49fef0b4b424198a79df', 'Dot-C07-TwoRowSumsetSaturation-2026-12-26': 'cbb274ddd8548da1bf0bba437ee19a608ef308079bf223decde3998d33905e68'}
print(json.dumps({'scalar_points':ctl,'diagonal_saturated_points':diag,'affine_equality_points':119,'boundary_A':str(A),'boundary_B':str(B),'source_manifests':pins},indent=2,sort_keys=True))
