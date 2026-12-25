from fractions import Fraction as F
from pathlib import Path
import json,hashlib,random,math
P=Path(__file__).parent
root=P.parents[1]
# Explicit source pins and exact constants from the local primary-source packets.
base=root/"01_Canonical_Repos"/"Research"/"erdos142-row-memory-behrend-2505332611"/"lean"/"RowMemoryBehrend"
sources=[base/"Params.lean",base/"RowTowerGeom.lean",base/"RowTowerVol.lean",
         P.parent/"Dot-4c-StageAdapter-2026-12-24"/"Lewis-interpolation-source.tex"]
pins={x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in sources}
assert pins=={
 "Params.lean":"8b0cd225c9bcd23c0b31f59dc1777f5d6851a9dc4bca83ed9ebfa7f109e4ff47",
 "RowTowerGeom.lean":"5ce979057829eb0271eb6e52350c6d0e090f5432fe257c1a0f7d3bc2aec8d100",
 "RowTowerVol.lean":"8630dc176523a37931db38ece769fe6fe4831b424b02210aee790417e27fdf64",
 "Lewis-interpolation-source.tex":"89978e7fd2bf5c610d15df242c08b042c016f3f329570d826127d93154646992"}
lam=F(13,20);bp=F(119,100);bm=F(113,100)
ap=F(17,25);am=F(129,200);ck=F(1,125);cv=F(11,1000)
lo=-F(1,2);hi=F(5,6)
def assert_env(x,k,v):
    assert lo<=x<=hi
    assert k<=(bp if x>=0 else bm)*x+ck
    assert v<=(ap if x>=0 else am)*x+cv
def canon(x,k,v,domain=True):
    A=k-2*v-F(1,3)
    L=max(F(0),min(F(1,2),F(1,2)+v))
    H=max(F(0),min(F(1,4),v))
    U=A+2*L;D=-2*A;E=D-4*H
    assert_env(x,k,v)
    if domain:
        if L:assert lo<=A<=U<=hi
        if H:assert lo<=E<=D<=hi
    # Direct integral of W, independent of scalar expansion
    r=(U-A)/2+(U*U-A*A)/4+(D-E)/4+(D*D-E*E)/8
    assert r==L+H+(L-2*H)*A+L*L-2*H*H
    if -F(1,2)<=v<=0:
        assert r==(F(1,2)+v)*(F(7,6)+k-v)
    elif 0<=v<=F(1,4):
        assert r==F(7,12)+k/2+(F(2,3)-2*k)*v+2*v*v
    elif v>=F(1,4):assert r==F(7,8)
    else:assert r==0
    assert r<=lam*(1+x)
    return r/(1+x)
# actual Gu source constants
B=F(768,647);g=-F(768,4529);T=F(55,5176);eps=F(67,10000)
bmin=B*(1-3*T)
assert bm<=bmin<=B<=bp and am<=(bmin-g)/2<=(B-g)/2<=ap
assert eps/2<=cv
# Endpoint domain bounds: A >= -5/12. For x<=2/5, t'=0,
# g*x−eps−1/3 >= -5/12; for x>=2/5, k>=bmin*(2/5)−T>5/12.
assert bp*F(2,5)<F(1,2)
assert g*F(2,5)-eps-F(1,3)>=-F(5,12)
assert bmin*F(2,5)-T>=F(5,12)
assert max(-g/2+eps,F(0))<F(1,6)
# For k>.5, min in p selects (t'−gx)/2; this dominates h/2
# since x> .5/B and x positive; A=−1/3 exactly.
assert -g/(2*B)>eps
rng=random.Random(142)
gu=0;mxG=F(0)
for i in range(20000):
    x=lo+(hi-lo)*F(rng.randrange(10001),10000)
    t=T*F(rng.randrange(1001),1000)
    h=eps*F(rng.randrange(-1000,1001),1000)
    # full validStateClosed box, stronger than validState
    b=B*(1-3*t);u=(b-g)*x/2
    tn=max(F(0),min(T,b*x-F(1,2)))
    p=max(h/2,min(u-F(1,4),(tn-g*x)/2))
    k=b*x-tn;v=u-p
    A=k-2*v-F(1,3)
    assert A==g*x+2*p-tn-F(1,3)
    mxG=max(mxG,canon(x,k,v));gu+=1
# Lewis primary manuscript source bounds; exact g derived, not rounded.
BL=F(98304,82808);gL=BL-F(98304,2*36217)
assert bm<=BL<=bp and am<=(bm-gL)/2<=(BL-gL)/2<=ap
assert gL*F(2,5)-F(14,1000)>=-F(1,12)
assert bm*F(2,5)-F(4,1000)>=F(5,12)
assert -gL/2+F(14,1000)<F(1,6)
xmark=(F(1,2)-ck)/bp
assert ap*xmark+cv>=F(1,4)
lew=0;mxL=F(0);marked=0
for i in range(20000):
    x=lo+(hi-lo)*F(rng.randrange(10001),10000)
    b=bm+(BL-bm)*F(rng.randrange(1001),1000)
    delta=F(2,1000)*F(rng.randrange(1001),1000)
    sigma=rng.choice([1,-2]);h=F(14,1000)*F(rng.randrange(-1000,1001),1000)
    z=b*x-2*sigma*delta;w=gL*x+h
    if z>F(1,2):
        k=F(1,2);v=F(1,4);marked+=1
    else:
        k=z;v=(z-max(w,z-F(1,2)))/2
    mxL=max(mxL,canon(x,k,v));lew+=1
# Envelope controls independent of source mapping, arbitrary k and v
# below ceilings (not necessarily admissible child geometry).
env=0
for i in range(10000):
    x=lo+(hi-lo)*F(rng.randrange(10001),10000)
    k=(bp if x>=0 else bm)*x+ck-F(rng.randrange(101),100)
    v=(ap if x>=0 else am)*x+cv-F(rng.randrange(101),100)
    canon(x,k,v,domain=False);env+=1
# Exact scalar certificate for all real positive partial states.
# D(x)=lambda(1+x)-P(kbar,Vbar)
# = (867/1250)x^2 − (58679/150000)x +82901/1500000.
a=F(867,1250);b=-F(58679,150000);c=F(82901,1500000)
assert b*b-4*a*c==-F(271319,900000000)
assert c-b*b/(4*a)==F(271319,2496960000)>0
checks=0
for i in range(10001):
    x=hi*F(i,10000);V=ap*x+cv;K=bp*x+ck
    Pmax=F(7,12)+K/2+(F(2,3)-2*K)*V+2*V*V
    assert lam*(1+x)-Pmax==a*x*x+b*x+c
    checks+=1
assert lam>F(7,12)+ck/2 and lam>bp/2
assert lam*(1+(F(1,4)-cv)/ap)-F(7,8)==F(47,13600)>0
assert lam>(F(1,2)+cv)*F(7,6)
assert lam*(1-cv/am) > F(7,12)+ck/2+F(2,3)*cv+2*cv*cv
assert 2*lam*lam<1
# Explicit escape controls: independent full branches at x=0 violate v ceiling;
# valid x-domain and positive weights nonetheless, so caps alone not enough
# for the .65 certificate.
assert F(7,8)>lam
out=dict(pins=pins,common_lambda=str(lam),Gu_rows=gu,Lewis_rows=lew,
         Lewis_marked=marked,arbitrary_relaxation_rows=env,
         sampled_Gu_max=str(mxG),sampled_Lewis_max=str(mxL),
         exact_scalar_grid_checks=checks,discriminant=str(b*b-4*a*c),
         min_deficit=str(c-b*b/(4*a)),
         full_branch_slack=str(lam*(1+(F(1,4)-cv)/ap)-F(7,8)),
         architecture_coefficient_floor=2*math.sqrt(2*math.log2(1/float(lam))))
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
print(json.dumps(out,indent=2))
