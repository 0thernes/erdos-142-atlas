"""Independent exact verifier; Python stdlib only, no LP/search dependency."""
from pathlib import Path
from hashlib import sha256
import json,copy
from itertools import product,combinations_with_replacement
from collections import Counter
P=Path(__file__).resolve().parent
b=(P.parent/"Dot-4c-Hill112-Lift-2026-12-25"/"hill112.matrix").read_bytes()
PIN="151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310"
def require(v,msg):
    if not v:raise ValueError(msg)
require(sha256(b).hexdigest()==PIN,"source matrix")
rows=[list(map(int,x))for x in b.decode("ascii").splitlines()]
require(len(rows)==7 and all(len(r)==112 for r in rows) and set(rows[-1])<={1,2},"matrix shape")
C={tuple(x if col[-1]==1 else (-x)%3 for x in col[:6])for col in zip(*rows)}
require(len(C)==112,"cap size")
def orient(o):
    if o["seed"]==-1:U=C
    else:
        p=o["permutation"];s=o["shift"];require(sorted(p)==list(range(6)) and len(s)==6,"orientation")
        U={tuple((w[j]+s[i])%3 for i,j in enumerate(p))for w in C}
        for i,j,q in o["shears"]:
            require(i!=j and i in range(6) and j in range(6) and q in (1,2),"invertible shear")
            U={tuple((x+q*w[j])%3 if k==i else x for k,x in enumerate(w))for w in U}
    require(len(U)==112 and all(tuple((-a-b)%3 for a,b in zip(x,y))not in U for x in U for y in U-{x}),"actual transformed cap")
    return U
def val(w,B):return sum(x*B**i for i,x in enumerate(w))
def transition(t,B,U):
    X,Y,Z,c,q=t
    require(c in (-1,0,1)and q in (-1,0,1),"carry endpoints")
    require(all(len(w)==6 and all(type(x)==int and 0<=x<B for x in w) and tuple(x%3 for x in w)in U for w in (X,Y,Z)),"word/tag")
    require(val(X,B)+val(Z,B)+c-2*val(Y,B)==B**6*q,"integer transition")
    a=c;cs=[a]
    for x,y,z in zip(X,Y,Z):
        d=x+z-2*y+a;require(d%B==0,"carry internal")
        a=d//B;require(a in (-1,0,1),"carry bound");cs.append(a)
    require(a==q,"carry output")
    return cs
def feats(t):
    X,Y,Z,c,q=t
    return [x**2+z**2-2*y**2 for x,y,z in zip(X,Y,Z)]+[int(c==-1)-int(q==-1),int(c==1)-int(q==1)]
def cycle(t,B,U):
    require(t[0][-2]==t[-1][-1]==0 and all(a[-1]==b[-2]for a,b in zip(t,t[1:])),"returning carry path")
    for x in t:transition(x,B,U)
    W=[[x for t0 in t for x in t0[i]]for i in range(3)]
    V=[val(w,B)for w in W]
    require(V[0]+V[2]==2*V[1] and len(set(V))==3,"proper global AP")
    require(all(sorted(w[i::6])==sorted(W[0][i::6])for w in W for i in range(6)),"each coordinate histogram")
    return V
def lift(t,S,B0,B):
    require(B>=B0 and (B-B0)%6==0,"base family")
    out=[]
    for t0 in t:
        W=[tuple(x+S[i][x]*(B-B0)//2 for i,x in enumerate(w))for w in t0[:3]]
        require(all(tuple(x%3 for x in w)==tuple(x%3 for x in v)for w,v in zip(W,t0[:3])),"stable tag")
        out.append([*W,*t0[3:]])
    return out
def symbolic(t,S,B0):
    require(len(S)==6 and all(len(r)==B0 and all(s in (0,1,2)for s in r)for r in S),"position-dependent slopes")
    for X,Y,Z,c,q in t:
        coeff=[0]*7;coeff[0]+=2*c;coeff[6]-=2*q
        for i,(x,y,z)in enumerate(zip(X,Y,Z)):
            a=2*(x+z-2*y);v=S[i][x]+S[i][z]-2*S[i][y]
            coeff[i]+=a-B0*v;coeff[i+1]+=v
        require(coeff==[0]*7,"nonzero formal AP polynomial")
    # The transformed digits preserve residues and bounds for every B=B0+6n.
    # A nonconstant base3 AP has differing tag coordinates, hence properness
    # remains true; per-position deterministic maps preserve histograms.
def replay_dual(r,U,live,signed):
    key="witnesses" if signed else "dual";a=r[key]
    require(a and all(type(x["multiplicity"])==int and x["multiplicity"]>0 for x in a),"dual multipliers")
    for x in a:
        t=x["witness"];transition(t,3,U)
        require(t[-2]in live and t[-1]in live,"dual edge not live")
        require(t[-2]!=0 or t[-1]!=0 or not(t[0]==t[1]==t[2]),"trivial edge")
        require(feats(t)==x["feature"],"feature")
    sm=[sum(x["multiplicity"]*x["feature"][i]for x in a)for i in range(8)]
    require(sm==(r["sum"] if signed else r["dual_sum"]),"sum")
    require(sm==[0]*8 if signed else (max(sm[:6])<=0 and sm[6:]==[0,0]),"not a dual obstruction")
def load(f):return {d["orientation"]["seed"]:d for d in json.loads((P/f).read_text())}
cycs=load("fiber-cycles-B3.json");pr=load("search-B3.json");si=load("signed-B3.json");li=load("liftable-fiber-cycles.json")
require(set(cycs)==set(pr)==set(si)=={-1,*range(32)} and set(li)<=set(cycs),"sample set")
records=[];control=[]
for seed,d in cycs.items():
    U=orient(d["orientation"]);t=d["cycle"]
    require(cycle(t,3,U)==d["integers"],"base-3 AP values")
    live={t0[-2]for t0 in t}|{t0[-1]for t0 in t}
    require(live=={-1,0,1},"actual returning path visits all carries")
    replay_dual(pr[seed],U,live,False);replay_dual(si[seed],U,live,True)
    # Exhaustive independent exact B3 midpoint census using unordered endpoint words.
    W={val(w,3):w for w in U};arcs=Counter();fs=set()
    for x,z in combinations_with_replacement(sorted(W),2):
        for c,q in product((-1,0,1),repeat=2):
            tot=x+z+c-q*3**6
            if tot%2 or tot//2 not in W:continue
            y=tot//2;arcs[c,q]+=1
            if (x,y,z,c,q)!=(x,x,x,0,0):fs.add(tuple(feats((W[x],W[y],W[z],c,q))))
    require(sum(arcs.values())==pr[seed]["stats"]["transition_count"] and len(fs)==pr[seed]["stats"]["distinct_live_nontrivial_features"],"transition census")
    r={"seed":seed,"B3_AP_blocks":len(t),"B3_transition_count":sum(arcs.values()),"B3_distinct_nontrivial_features":len(fs),"signed_dual":True,"positive_dual":True,"liftable":seed in li}
    if seed in li:
        v=li[seed];require(v["cycle"]==t,"lift witness binding");S=v["slope_by_position"];symbolic(t,S,3)
        for B in (3,9,15,63,603,60003):
            z=lift(t,S,3,B);cycle(z,B,U)
            require(all(transition(x,3,U)==transition(y,B,U)for x,y in zip(t,z)),"carry path not preserved")
        r["B_symbolic"]="B=3+6n, n>=0"
    records.append(r)
# Exact B9 bounded direct-search witness replay.
v=json.loads((P/"limited-B9.json").read_text());U=orient(cycs[-1]["orientation"])
require(cycle(v["cycle"],9,U)==v["integers"],"B9 limited direct witness")
# Deliberate mutation controls: wrong digit and slope corruption.
t=copy.deepcopy(cycs[-1]["cycle"]);t[0][0][0]=3
try:cycle(t,3,U)
except ValueError:control.append("out-of-range digit")
else:raise ValueError("mutation accepted")
S=copy.deepcopy(li[-1]["slope_by_position"]);S[0]=[(x+1)%3 for x in S[0]]
# Pick a mutation guaranteed to violate a nonzero position equation.
original=li[-1]["slope_by_position"]
caught=False
for i,j in product(range(6),range(3)):
    S=copy.deepcopy(original);S[i][j]=(S[i][j]+1)%3
    try:symbolic(cycs[-1]["cycle"],S,3)
    except ValueError:caught=True;break
require(caught,"no slope mutation caught");control.append("incorrect affine slope")
out={"source_matrix_sha256":PIN,"B3_orientations":len(records),"B3_proper_fiber_cycles":len(records),"parametric_lifts":len(li),
     "records":records,"limited_B9_replay":True,"negative_controls":control,
     "scope":"Actual finite B3 APs and parametric B=3+6n APs for 17 sampled orientations; fixed periodic score, full tensor lift only"}
(P/"verification.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps({k:v for k,v in out.items()if k!="records"},indent=2))
