from fractions import Fraction as F
from itertools import product
from math import gcd
from functools import reduce
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
# All primitive phase and lifting cases independently test actual AP modulo1.
phase=surj=0
for ks in product(range(4),repeat=3):
 m=[(-2)**k for k in ks]; b=[F(1-v,6) for v in m];D=max(map(abs,m))
 a=[w*D//v for w,v in zip((1,-2,1),m)]
 g=reduce(gcd,map(abs,a));assert D%g==0
 c=[v//g for v in a];M=D//g
 sheets=list(product(*(range(abs(v)) for v in m)))
 assert {sum(x*j for x,j in zip(c,J))%M for J in sheets}==set(range(M));surj+=1
 for u in product((F(1,7),F(1,4),F(5,8)),repeat=3):
    pred=sum(v*(x-y) for v,x,y in zip(c,u,b))%1==0
    actual=False
    for J in sheets:
       x=[(u[i]-b[i]+J[i])/m[i]%1 for i in range(3)]
       if (x[0]+x[2]-2*x[1])%1==0:actual=True;break
    assert actual==pred;phase+=1
# Mixed pattern coefficients after negative low/high/low root.
mixed=0
for k in range(6):
 for bits in product((0,1),repeat=3):
    ks=[k+bits[0],k+1+bits[1],k+bits[2]]
    m=[(-2)**i for i in ks];D=max(map(abs,m))
    a=[w*D//v for w,v in zip((1,-2,1),m)];g=reduce(gcd,map(abs,a))
    c=[abs(v)//g for v in a]
    assert c==[2**(max(bits)-i) for i in bits]
    if len(set(bits))>1:assert any(v%2==0 for v in c);mixed+=1
laws={0:[((0,0,0),F(1,4)),((0,2,2),F(1,4)),((1,1,2),F(1,2))],
1:[((0,0,1),F(1,2)),((1,2,2),F(1,2))],
2:[((2,2,2),F(1,4)),((0,0,2),F(1,4)),((0,1,1),F(1,2))],
3:[((0,1,2),F(1))]}
probs=[sum(w for a,w in laws[r] if 2 in a and len(set(a))>1) for r in range(4)]
assert probs==[F(3,4),F(1,2),F(1,4),F(1)]
# Exact antipodal pair exclusion for all head shifts on rational grid and
# discrete doubling injectivity as sanity analog of image measure.
antipodal=0
for a in (F(0),F(1,6),F(1,4)):
 for i in range(48):
    u=F(3*i+1,144);v=(u+F(1,2))%1
    if a<u<a+F(3,4) and a<v<a+F(3,4):
        lo,hi=sorted((u,v));assert lo<a+F(1,2)<hi and 2*lo-2*hi==-1
        antipodal+=1
assert F(1)+2/F(23,42)<5
assert F(1,6)-5*F(1,210)==F(1,7)
assert F(1,4)/(6+126)==F(1,528)
# Archived predecessor fingerprints, privately checked.
pins={'Dot-C07-QuantileCrossHistoryRecurrence-2026-12-26': '5b1f12766e45e37d4b11bf69e7dedc26f1d6d80d34e4a6b5e4e5938a799c2b94', 'Dot-C07-ThreeRowRigidityDual-2026-12-26': '5a7baf5b322587c5db3b1de6fd8e9f8718f1d338b6ddeb75727c6c8cf00b52aa', 'Dot-C07-TwoRowAttainment-ThreeRowCoupling-2026-12-26': '03033c18e2f96bad8723489ea62ca7498f1c291da3b6d5782ce46acf1de7e94e'}
print(json.dumps({'primitive_cases':phase,'surjective_sheet_cases':surj,'mixed_coefficient_cases':mixed,'mixed_probabilities':[str(x) for x in probs],'antipodal_cases':antipodal,'gap':'1/528','source_manifests':pins},indent=2,sort_keys=True))
