from pathlib import Path
from itertools import product,combinations
from collections import defaultdict
from functools import lru_cache
import random,json,hashlib

P=Path(__file__).parent
def req(cond,why):
    if not cond:raise AssertionError(why)
def enc(w,B):return sum(x*B**i for i,x in enumerate(w))
R=[tuple(map(int,r)) for r in (P/"hill112.matrix").read_text().splitlines()]
C={tuple(v[-1]*x%3 for x in v[:-1]) for v in zip(*R)}
src=json.loads((P/"candidates.json").read_text())
candidates=[("natural-112",C),("natural-106",C-set(map(tuple,src["repair_cover"])))]
for name,a in src["transforms"].items():
    U={tuple((v[q]+a["translation"][i])%3 for i,q in enumerate(a["permutation"])) for v in C}
    for x,y,s in a["shears"]:U={tuple((v[i]+s*v[y])%3 if i==x else v[i] for i in range(6)) for v in U}
    candidates.append(("sample-"+name,U))
for name,U in candidates:
    req(len(U)==(106 if name=="natural-106" else 112),"cap cardinality")
    req(all(tuple((-x-y)%3 for x,y in zip(a,b)) not in U for a in U for b in U if a!=b),"cap validity")
def carry(w,B):
    c=0;path=[]
    for a,b,d in zip(*w):
        q=c+a+d-2*b;req(q%B==0,"carry transition");c=q//B;path.append(c)
    req(c==0,"terminal carry");return tuple(path)
@lru_cache(None)
def slopes(pattern,carrypath,n):
    # d_j(B)=d_j(9)+t_j*(B-9)/2, t_j in {0,1,2}.
    # Hence t_x+t_z-2 t_y=2*c_next is the coefficient condition.
    for t in product(range(3),repeat=n):
        if all(t[a]+t[z]-2*t[b]==2*c for (a,b,z),c in zip(pattern,carrypath)):
            return t
    return None
def lift(w,cp):
    digits=sorted(set(v for a in w for v in a));I={v:i for i,v in enumerate(digits)}
    pattern=tuple(tuple(I[v] for v in a) for a in zip(*w))
    t=slopes(pattern,cp,len(digits))
    return None if t is None else {v:t[i] for i,v in enumerate(digits)}
def check_lift(w,t,tag,B):
    q=tuple(tuple(v+t[v]*((B-9)//2) for v in a) for a in w)
    req(all(0<=v<B for a in q for v in a),"lift bounds")
    req(sorted(q[0])==sorted(q[1])==sorted(q[2]),"lift multiset")
    req(tuple(sorted(set(tuple(v%3 for v in a) for a in q)))==tag,"lift tags")
    x,y,z=map(lambda a:enc(a,B),q);req(x+z==2*y and x!=z,"lift AP")
    req(carry(q,B)==carry(w,9),"stable carry")
def matching(H):
    A=sorted(H);best=[]
    for seed in range(200):
        order=A.copy();random.Random(seed).shuffle(order);used=set();M=[]
        for e in order:
            if not used.intersection(e):M.append(e);used.update(e)
        if len(M)>len(best):best=M
    req(len({v for e in best for v in e})==sum(map(len,best)),"matching disjoint")
    return best
out=[]
for name,U in candidates:
    B=9;G=defaultdict(dict)
    for a in sorted(U):
        for w in product(*(range(r,B,3) for r in a)):
            G[tuple(sorted(w))][enc(w,B)]=w
    req(sum(map(len,G.values()))==len(U)*3**6,"word count")
    all_edges={};stable={};total=0;total_lift=0;pair_checks=0
    for a in G.values():
        for x,z in combinations(sorted(a),2):
            pair_checks+=1
            if (x+z)%2:continue
            y=(x+z)//2
            if y not in a:continue
            w=(a[x],a[y],a[z]);tag=tuple(sorted(set(tuple(v%3 for v in q) for q in w)))
            cp=carry(w,9);total+=1;all_edges.setdefault(tag,w)
            t=lift(w,cp)
            if t is not None:
                total_lift+=1
                if tag not in stable:
                    for b in (9,15,21,1005):check_lift(w,t,tag,b)
                    stable[tag]={"words_base9":w,"slope_numerators":sorted(t.items()),"carry":cp}
    # Independent midpoint+endpoint enumeration, not using the endpoint-pair
    # loop. Checks full complete-multiset AP count not only sampled witnesses.
    ref=0
    for a in G.values():
        ref+=sum(2*y-x in a for y in a for x in a if x<y)
    req(ref==total,"independent AP total")
    M=matching(stable)
    exact_components=[]
    if name=="natural-112":
        # Exact minimum hitting set, no external solver. Split support
        # components, then DP over remaining-edge bitsets. Any cover has
        # to hit chosen edge e; selecting v covers precisely cov[v].
        R=set(stable)
        while R:
            e=min(R);R.remove(e);E={e};V=set(e)
            while True:
                F={f for f in R if V.intersection(f)}
                if not F:break
                R-=F;E|=F;V.update(v for f in F for v in f)
            V=sorted(V);E=sorted(E);idx={v:i for i,v in enumerate(V)}
            edges=[tuple(idx[v] for v in e) for e in E]
            cov=[sum(1<<i for i,e in enumerate(edges) if v in e) for v in range(len(V))]
            nodes=[0]
            @lru_cache(None)
            def f(F):
                nodes[0]+=1
                req(nodes[0]<=400000,"component node guard")
                if not F:return (0,())
                ss=[i for i in range(len(E)) if F>>i&1]
                i=max(ss,key=lambda i:sum((F&cov[v]).bit_count() for v in edges[i]))
                options=[]
                for v in edges[i]:
                    c,W=f(F&~cov[v]);options.append((c+1,(v,)+W))
                return min(options)
            k,S=f((1<<len(E))-1);cover=[V[v] for v in S]
            req(len(set(cover))==k and all(set(cover).intersection(e) for e in E),"minimum cover witness")
            exact_components.append({"vertices":len(V),"edges":len(E),"minimum_deletions":k,
                                     "states":nodes[0],"cover":cover})
            f.cache_clear()
        req(sum(x["minimum_deletions"] for x in exact_components)==27,"exact minimum")
    out.append({"candidate":name,"tags":len(U),"words":sum(map(len,G.values())),"endpoint_pairs":pair_checks,
                "exact_multiset_APs":total,"tag_supports":len(all_edges),"affine_liftable_APs":total_lift,
                "affine_liftable_supports":len(stable),"disjoint_liftable_support_matching":len(M),
                "remaining_tag_upper_bound_all_liftable_motifs":len(U)-len(M),
                "exact_hitting_components":exact_components,"matching":[{"tags":e,**stable[e]} for e in M],
                "lifted_witnesses":[{"tags":e,**stable[e]} for e in sorted(stable)]})
    print(json.dumps({k:v for k,v in out[-1].items() if k not in ("matching","lifted_witnesses")}),flush=True)
(P/"result.json").write_text(json.dumps({"scope":"Complete base9 equal-multiset AP enumeration, restricted affine-digit lift valid for all B=6k+3>=9, no exact max retained claim","candidates":out},indent=2)+"\n",encoding="utf8",newline="\n")