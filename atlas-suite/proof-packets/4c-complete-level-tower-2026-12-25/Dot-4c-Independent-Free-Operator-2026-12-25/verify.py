from fractions import Fraction as F
from random import Random
import json,math
from pathlib import Path
P=Path(__file__).parent
rng=Random(142)
lam=F(17,28);lam2=F(641,1000)
def trial(N,monotone):
    q=N//4
    # Piecewise constant input profile b on [0,3/4).
    low=[F(rng.randrange(17),16) for _ in range(q)]
    high=[F(rng.randrange(33),16) for _ in range(2*q)]
    if monotone:high.sort(reverse=True)
    b=low+high
    a=sum(b)/N
    t=lam if monotone else lam2
    scale=min(F(1),t/a) if a else F(1)
    h=sum(high)/N
    if not monotone and h:scale=min(scale,F(1,2)/h)
    b=[v*scale for v in b]
    a=sum(b)/N;l=sum(b[:q])/N;h=a-l
    assert a<=t and max(b[:q])<=1
    if not monotone:assert h<=F(1,2)
    prefix=[F(0)]
    for x in b:prefix.append(prefix[-1]+x/N)
    def inte(i,j):return prefix[j]-prefix[i]
    out=F(0);pairchecks=0;lowmax=F(0)
    for w in range(q):
        U=rng.randrange(2*q+1)
        lo=rng.randrange(max(0,U-q),U+1)
        Hcut=rng.randrange(U,3*q+1)
        # row-dependent arbitrary free measure bounded by 1
        Lmass=2*(inte(lo,min(U,q)) if lo<q else F(0))
        Lmass+=2*sum((F(rng.randrange(17),16) for _ in range(max(q,lo),U)), F(0))/N
        Hmass=inte(Hcut,3*q)
        assert Lmass<=F(1,2)
        lowmax=max(lowmax,Lmass)
        assert Hmass+Lmass<=a+F(1,2)-l
        if monotone:assert Hmass+Lmass<=a+l+2*(1-h)*(F(1,4)-l)
        pairchecks+=1
        # other high quarter unconstrained except subset B
        C=rng.randrange(3*q+1)
        out+=(Hmass+Lmass+inte(C,3*q))/N
    bound=a/4+h/4+F(1,8)
    assert out<=bound
    if monotone:
        bnd=3*a/8+F(1,8)-l/8+a*l/2-l*l/2
        assert out<=bnd<=a*a/8+5*a/16+F(17,128)<=lam*lam
    else:assert bound<=t*t
    return pairchecks,out
stats=[]
for monotone in (False,True):
    for N in (8,16,32,64):
        checks=0;mx=F(0)
        for _ in range(400):
            c,v=trial(N,monotone);checks+=c;mx=max(mx,v)
        stats.append(dict(N=N,monotone=monotone,profiles=400,pair_checks=checks,max_output=str(mx)))
        print(stats[-1])
# Exact adversarial control dropping the paired C>=U constraint:
# low mass zero, high constant 2lambda on [1/4,3/4);
# all high slices full a=lambda, low windows free, measure 1/2.
drop_pair=lam/2+F(1,8)
assert drop_pair>lam*lam
# Exact control dropping monotone high input (paired guard retained):
# low suffix length l=3/28 with density1; high supported in [1/2,3/4)
# with density2. U=11/28, q=1/7, window=[q,U], low mass1/2;
# paired high cut removes l but no high mass; other high quarter full.
l=F(3,28);h=F(1,2);a=l+h;U=F(11,28);q=U-F(1,4)
assert q==F(1,7) and l+q==F(1,4)
drop_monotonic=(a+h+F(1,2))/4
assert drop_monotonic==F(45,112)>lam*lam
# Exact check polynomial bound at integer scaled grid:
checks=0
for M in range(1,100):
    for A in range(17*M//28+1):
        for L in range(M//4+1):
            f=48*A*M+16*M*M-16*L*M+64*A*L-64*L*L
            p=16*A*A+40*A*M+17*M*M
            assert p-f==(8*L-4*A+M)**2
            assert 289*128*M*M-784*p==(17*M-28*A)*(448*A+1392*M)>=0
            checks+=1
# Known initial ER E(gamma) all gamma have volume <=7/24
# and low slice <=1/2 ; 1D half interval similarly.
assert F(7,24)<=lam**2 and F(1,2)<=lam
out=dict(exact_lambda=str(lam),nonmonotone_rational_ceiling=str(lam2),
         nonmonotone_radical_ceiling=(1+math.sqrt(17))/8,
         architecture_floor_monotone=2*math.sqrt(2*math.log2(28/17)),
         architecture_floor_general=2*math.sqrt(2*math.log2(8/(1+math.sqrt(17)))),
         profile_trials=stats,scalar_grid_checks=checks,
         drop_pair_output=str(drop_pair),drop_monotonic_output=str(drop_monotonic),
         claimed_max_out=str(lam*lam),
         seed_E_max_volume="7/24", seed_E_max_low_slice="1/2")
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
print("PASS",checks,"scalar grid checks")
