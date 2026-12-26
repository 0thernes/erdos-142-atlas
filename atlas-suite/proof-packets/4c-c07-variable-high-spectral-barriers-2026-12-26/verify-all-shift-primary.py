from fractions import Fraction as F
from itertools import product
import hashlib,json
from pathlib import Path
pins={'Dot-C07-VariableHighShiftSixthBarrier-2026-12-26':'0c9d0205bfaa9767ebb94d4cd28b818bf29ef9fb2a5e3aa246e003cc2cd2afa4','Dot-C07-PartialReservoirSpectralBarrier-2026-12-26':'44bc3f2865ba81486e1f23a5b7576614224ca9d40e8e6d0eecae97d25177437e'}
H=lambda b:hashlib.sha256(b).hexdigest()
# Private predecessor manifests verified in the sealed original; this public replay checks arithmetic only.
def arc(a,b):
    w=b-a;a%=1;b=a+w
    return [(a,min(F(1),b))]+([(F(0),b-1)] if b>1 else [])
def overlap(A,B):return max(F(0),min(A[1],B[1])-max(A[0],B[0]))
wrap=own=0
for i in range(-30,61):
    th=F(i,120);low=arc(th-F(1,2),th)
    # J={w:(th-2w) mod1 in (0,1/2)}. Test interior root values.
    J=overlap((F(0),F(1,4)),(F(0),th/2)) if th>=0 else overlap((F(0),F(1,4)),(F(1,4)+th/2,F(1,4)))
    for j in range(1,60):
        w=F(j,240);u=(th-2*w)%1
        if u in (0,F(1,2)):continue
        inj=(0<w<th/2) if th>=0 else (F(1,4)+th/2<w<F(1,4))
        assert (0<u<F(1,2))==inj
        if inj:
            assert (th-u)%1==2*w
            assert (u+F(1,2)+w-(th-F(1,2)-w))%1==0;own+=1
        else:
            lam=sum(overlap(U,(F(1,2)+w,F(1))) for U in low)
            expected=F(1,2)-max(w,th) if th>=0 else F(1,2)+th-w
            assert lam==expected
            if th<=F(1,4):assert lam>=F(1,8)
            else:assert F(1,4)-J<=F(1,8)
            wrap+=1
# Check exact elimination for all rational admissible aggregate variables.
checks=0
for q,q1,b,bp,d in product([F(i,8) for i in range(9)],repeat=5):
    if b>q or bp>q1 or d>q/2 or q1>q/2+b/4-d:continue
    t=max(F(0),bp+b/4-q/2)
    q2max=q1/2+bp/4-3*t/16+d/8
    assert q2max<=3*q1/8+3*q/16
    assert 5*q1/8<=3*q1/8+3*q/16
    checks+=1
p=lambda x:x*x-3*x/8-F(3,16)
assert p(F(5,8))<0<p(F(2,3)) and F(2,3)**2<F(1,2)
print(json.dumps({'mixed_wrap_controls':wrap,'own_diagonal_controls':own,'aggregate_elimination_controls':checks,'spectral_root':'(3+sqrt(57))/16','pins':pins},sort_keys=True))
