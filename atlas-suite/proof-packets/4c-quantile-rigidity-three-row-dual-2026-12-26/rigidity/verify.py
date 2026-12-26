from fractions import Fraction as F
from pathlib import Path
from copy import deepcopy
import hashlib,json
ROOT=Path(__file__).resolve().parent
D=json.loads((ROOT/'dual.json').read_text(encoding='utf-8'))
def check(cert):
 M=cert['M'];t=F(cert['penalty'])
 assert M==32 and t==F(23,42)
 objective=[F(1,2*M)]*M+[F(1,4*M)]*M
 cover=[F(0)]*(2*M);upper=F(0)
 seen=set()
 for i,j,mode,_w in cert['rows']:
    assert isinstance(i,int) and isinstance(j,int) and 0<=i<=j<M and i+j+2<=M
    assert mode in ('base','left','right','mid') and (i,j,mode) not in seen
    seen.add((i,j,mode));w=F(_w);assert w>0
    # Derive bin coefficients by exact interval integration:
    # u,w each cover one low bin; midpoint traverses two high bins.
    a=[F(0)]*(2*M)
    a[i]+=1;a[j]+=1;a[M+i+j]+=F(1,2);a[M+i+j+1]+=F(1,2)
    b=F(3,4)
    if mode!='base':
        b+=t/4
        if mode=='left':a[i]+=t
        elif mode=='right':a[j]+=t
        else:a[M+i+j]+=t/2;a[M+i+j+1]+=t/2
    assert all(v>=0 for v in a)
    for k,z in enumerate(a):cover[k]+=w*z
    upper+=w*b
 seen=set()
 for k,_w in cert['caps']:
    assert isinstance(k,int) and 0<=k<2*M and k not in seen
    seen.add(k);w=F(_w);assert w>0
    cover[k]+=w;upper+=w*F(7,24)
 assert all(a>=b for a,b in zip(cover,objective))
 r=F(580518528116805469012,10**21)
 assert upper==F(cert['bound']) and r**3-upper==F(cert['gap'])
 assert upper==F(98554357129183,504000000000000) and r**3-upper>F(9,10**5)
 return upper, min(a-b for a,b in zip(cover,objective))
upper,slack=check(D)
# Invalid sign, forbidden bin index, omitted most-weighted row are rejected.
mutations=[]
for typ in ('sign','index','omission','right_hand_side'):
 cert=deepcopy(D)
 if typ=='sign':cert['rows'][0][-1]='-1/1000'
 elif typ=='index':cert['rows'][0][0]=31
 elif typ=='omission':del cert['rows'][max(range(len(cert['rows'])),key=lambda k:F(cert['rows'][k][-1]))]
 else:cert['bound']='1/10'
 try:check(cert)
 except AssertionError:mutations.append(typ)
 else:raise AssertionError(typ)
# Exact geometric bin-cover, rank threshold, and rigidity coefficients.
M=32;h=F(1,2*M);bin_cases=0
for i in range(M):
 for j in range(i,M-1-i):
    u=[i*h,(i+1)*h];w=[j*h,(j+1)*h]
    v=[(a+b)/2 for a,b in zip(u,w)]
    assert v==[(i+j)*h/2,(i+j+2)*h/2] and u[-1]+w[-1]<=F(1,2)
    assert v[1]-v[0]==h
    bin_cases+=1
assert F(3,4)*(F(3,2)-F(1,6))==1
assert F(1,2)+F(1,6)*F(2,7)==F(23,42)
# Exact monotone quantile controls on finite rational piecewise constants
# with bottom two-thirds mean<=1/3, positive mean excess.
rng=__import__('random').Random(142);rank=0
for trial in range(4000):
 vals=sorted([F(rng.randrange(19),36) for _ in range(18)],reverse=True)
 phi=[v-F(1,3) for v in vals]
 if sum(phi[6:])>0:continue
 e=sum(phi)/18
 if e<=0:continue
 N=sum(max(0,-a) for a in phi)/18
 Dq=(sum(phi[:3])-sum(phi[-3:])/1)/18
 assert sum(phi[:3])/18>=e/2
 assert sum(phi[-3:])/18<=-N/6
 assert Dq>=e/2+N/6
 if N>=F(2,7)*e: assert Dq>=F(23,42)*e
 rank+=1
assert rank>0
# Archived predecessor fingerprints; portable replay does not reopen omitted predecessor files.
pins={'Dot-C07-PhysicalSheetCrossFiber-2026-12-26': '281d42e8e6c35762b4fc4544ca0fff954a4ba7b15285940c252ff5d95f2f82a9', 'Dot-C07-QuantileCrossHistoryRecurrence-2026-12-26': '5b1f12766e45e37d4b11bf69e7dedc26f1d6d80d34e4a6b5e4e5938a799c2b94', 'Dot-C07-TwoRowAttainment-2026-12-26': '22097f8eeacd34ab7d1222e132466de52f8a75d1b8b295cf7270b865362c9ba1', 'Dot-C07-TwoRowCorrelatedCap-2026-12-26': '2aa42226b3e4f57e48ae133f6b0c48532f4f5691ed4d49fef0b4b424198a79df'}
print(json.dumps({'bin_cases':bin_cases,'coverage_coordinates':64,'inequality_weights':len(D['rows']),'cap_weights':len(D['caps']),'upper':str(upper),'strict_gap':D['gap'],'min_coverage_slack':str(slack),'mutations_rejected':mutations,'rank_controls':rank,'source_manifests':pins},indent=2,sort_keys=True))
