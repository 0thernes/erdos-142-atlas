from itertools import product,combinations,combinations_with_replacement,permutations
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
import json,time,random

P=Path(__file__).parent
def req(b,m):
    if not b:raise AssertionError(m)
R=[tuple(map(int,r)) for r in (P/"hill112.matrix").read_text().splitlines()]
C={tuple(v[-1]*x%3 for x in v[:-1]) for v in zip(*R)}
I=json.loads((P/"input.json").read_text())
def enc(w,B):return sum(x*B**i for i,x in enumerate(w))
def cap(name):
    a=I["transforms"][name];U={tuple((v[q]+a["translation"][i])%3 for i,q in enumerate(a["permutation"])) for v in C}
    for x,y,s in a["shears"]:U={tuple((v[i]+s*v[y])%3 if i==x else v[i] for i in range(6)) for v in U}
    req(len(U)==112 and all(tuple((-x-y)%3 for x,y in zip(a,b)) not in U for a in U for b in U if a!=b),"cap")
    return U
def components(H):
    R=set(H)
    while R:
        e=min(R);R.remove(e);E={e};V=set(e)
        while True:
            F={f for f in R if V.intersection(f)}
            if not F:break
            R-=F;E|=F;V.update(v for f in F for v in f)
        yield sorted(V),sorted(E)
def cover(H):
    out=[];cert=[]
    for V,E in components(H):
        req(len(V)<=20,"exact component guard")
        x=next((S for k in range(len(V)+1) for S in combinations(V,k) if all(set(S).intersection(e) for e in E)))
        out.extend(x);cert.append([len(V),len(E),len(x)])
    req(all(set(out).intersection(e) for e in H),"cover")
    return out,cert
def make9(U):
    G=defaultdict(dict)
    B=9
    for a in sorted(U):
        for w in product(*(range(r,B,3) for r in a)):G[tuple(sorted(w))][enc(w,B)]=w
    H={};count=0
    for g in G.values():
        for x,z in combinations(sorted(g),2):
            if (x+z)%2 or (x+z)//2 not in g:continue
            w=g[x],g[(x+z)//2],g[z];count+=1
            e=tuple(sorted(set(tuple(v%3 for v in a) for a in w)));H.setdefault(e,w)
    req(count==sum(2*y-x in g for g in G.values() for y in g for x in g if x<y),"B9 count oracle")
    return H,count
previous={};all9={}
for name in ("0","5","9"):
    U=cap(name);H,count=make9(U);all9[name]=H;S,comps=cover(H)
    stable={tuple(map(tuple,e["tags"])) for e in I["prior_stable_supports"]["sample-"+name]}
    T,stable_comps=cover(stable)
    previous[name]={"APs_B9":count,"supports_B9":len(H),"min_delete_B9":len(S),"max_B9":112-len(S),"components_B9":comps,
                    "min_delete_prior_stable":len(T),"max_prior_stable":112-len(T),"stable_components":stable_comps,"stable_cover":T}
    print(name,previous[name]["max_B9"],previous[name]["max_prior_stable"],flush=True)
# Sample 0 (fewest old stable supports) and its exact maximum prior-stable
# repair. Enumerate B15 by multiset, not 15^6 full words.
U=cap("0")-set(map(tuple,previous["0"]["stable_cover"]))
residue_classes=defaultdict(list)
for a in sorted(U):
    K=tuple(sorted(a));positions=tuple(tuple(i for i,v in enumerate(a) if v==r) for r in range(3))
    residue_classes[K].append((a,positions))
def carry(w,B):
    c=0;path=[]
    for x,y,z in zip(*w):
        q=c+x+z-2*y;req(q%B==0,"carry");c=q//B;path.append(c)
    req(c==0,"final carry");return tuple(path)
@lru_cache(None)
def slope(pattern,cp,n):
    for t in product(range(3),repeat=n):
        if all(t[x]+t[z]-2*t[y]==2*c for (x,y,z),c in zip(pattern,cp)):return t
    return None
def lift(w,B):
    cp=carry(w,B);digits=sorted(set(v for a in w for v in a));lookup={v:i for i,v in enumerate(digits)}
    pattern=tuple(tuple(lookup[v] for v in a) for a in zip(*w));t=slope(pattern,cp,len(digits))
    if t is None:return None
    D=dict(zip(digits,t));tags=tuple(sorted(set(tuple(v%3 for v in a) for a in w)))
    for b in (15,21,27,1005):
        q=tuple(tuple(v+D[v]*(b-B)//2 for v in a) for a in w)
        req(sorted(q[0])==sorted(q[1])==sorted(q[2]),"lift multiset")
        req(all(0<=x<b for a in q for x in a),"lift range")
        req(tuple(sorted(set(tuple(v%3 for v in a) for a in q)))==tags,"lift tags")
        x,y,z=(enc(a,b) for a in q);req(x+z==2*y and x!=z and carry(q,b)==cp,"lift identity")
    return {"words_base15":w,"tags":tags,"slope_numerators":sorted(D.items()),"carry":cp}
def matching(H):
    E=sorted(H);best=[]
    for seed in range(100):
        order=E.copy();random.Random(seed).shuffle(order);S=set();M=[]
        for e in order:
            if not S.intersection(e):M.append(e);S.update(e)
        if len(M)>len(best):best=M
    req(len(set(v for e in best for v in e))==sum(map(len,best)),"matching")
    return best
t0=time.monotonic();B=15;seen=words=pairs=aps=liftaps=0;first=None;stable={};H15={};AP15=[];M=[];stop="complete multisets"
# Deterministic limit: <= 38,760 possible multisets and 30 seconds. Early
# stop once enough disjoint all-scale witnesses put this repair below 92.
for ms in combinations_with_replacement(range(B),6):
    if time.monotonic()-t0>30:stop="30-second guard";break
    seen+=1;K=tuple(sorted(v%3 for v in ms))
    if K not in residue_classes:continue
    permutations_by_residue=[sorted(set(permutations([v for v in ms if v%3==r]))) for r in range(3)]
    G={}
    for a,pos in residue_classes[K]:
        for vals in product(*permutations_by_residue):
            w=[0]*6
            for idx,ds in zip(pos,vals):
                for i,v in zip(idx,ds):w[i]=v
            w=tuple(w);req(tuple(v%3 for v in w)==a and sorted(w)==list(ms),"group assignment")
            G[enc(w,B)]=w
    words+=len(G)
    for x,z in combinations(sorted(G),2):
        pairs+=1
        if (x+z)%2 or (x+z)//2 not in G:continue
        aps+=1;w=(G[x],G[(x+z)//2],G[z])
        e=tuple(sorted(set(tuple(v%3 for v in a) for a in w)));H15.setdefault(e,w);AP15.append(w)
        if first is None:first=w
        L=lift(w,B)
        if L:
            liftaps+=1;stable.setdefault(L["tags"],L)
    if seen%100==0 and len(stable)>=len(U)-91:
        M=matching(stable)
        if len(U)-len(M)<92:stop="disjoint parametric support threshold";break
M=matching(stable)
S15,C15=cover(H15)
T15,D15=cover(stable)
req(stop=="complete multisets" and seen==38760 and words==len(U)*5**6,"incomplete B15 scan; no exact maximum")
survivor=U-set(T15)
req(len(survivor)==95 and all(not set(e)<=survivor for e in stable),"stable 95 repair")
bad9=next(w for e,w in all9["0"].items() if set(e)<=survivor)
bad15=next(w for e,w in H15.items() if set(e)<=survivor)
for B,w in ((9,bad9),(15,bad15)):
    x,y,z=(enc(a,B) for a in w);req(x+z==2*y and x!=z and sorted(w[0])==sorted(w[1])==sorted(w[2]) and all(tuple(v%3 for v in a) in survivor for a in w),"survivor counterexample")
req(first is not None,"no finite counterexample found")
out={"scope":"Finite exact B9 hypergraph minimum, bounded B15 multiset scan and all-scale affine lift; not global 4c exclusion","prior":previous,
     "B15":{"candidate":"sample-0 stable-only optimal repair","tags":len(U),"scanned_multisets":seen,"scanned_words":words,
            "endpoint_pairs":pairs,"APs":aps,"liftable_APs":liftaps,"first_word_AP":first,"stable_supports":len(stable),
            "stop":stop,"matching_size":len(M),"upper_survival_for_candidate":len(U)-len(M),"finite_B15_APs_complete":AP15,"finite_B15_supports":len(H15),"finite_B15_min_delete":len(S15),"finite_B15_max":len(U)-len(S15),"finite_B15_components":C15,"finite_B15_cover":S15,"stable_B15_min_delete":len(T15),"stable_B15_max":len(U)-len(T15),"stable_B15_components":D15,"stable_B15_cover":T15,"stable_95_survivor_tags":sorted(survivor),"stable_95_finite_bad_AP_base9":bad9,"stable_95_finite_bad_AP_base15":bad15,
            "matching":[stable[e] for e in M],"stable_witnesses":[stable[e] for e in sorted(stable)]}}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({k:v for k,v in out["B15"].items() if k not in ("matching","stable_witnesses")}),flush=True)