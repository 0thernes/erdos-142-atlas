from pathlib import Path
from itertools import product,combinations
from collections import Counter
import random,hashlib,json

P=Path(__file__).parent
def req(b,msg):
    if not b:raise AssertionError(msg)
rows=[tuple(map(int,w)) for w in (P/"hill112.matrix").read_text().splitlines()]
req(len(rows)==7 and all(len(r)==112 for r in rows),"source shape")
C={tuple((a*col[-1])%3 for a in col[:-1]) for col in zip(*rows)}
req(len(C)==112 and all(x in (1,2) for x in rows[-1]),"affine normalization")
req(all(tuple((-x-y)%3 for x,y in zip(a,b)) not in C for a in C for b in C if a!=b),"cap")
def enc(a,B):return sum(v*B**i for i,v in enumerate(a))
def motifs(B):
    k=B//2
    if B%2:return (((1,k+1,0),(k+1,0,1),(0,k+1,1)),)
    return (((0,1,k,0),(k,0,0,1),(0,0,k,1)),((k+1,1,0),(1,k+1,0),(k+1,0,1)))
def check(w,B,cap=C):
    req(all(len(x)==6 for x in w),"word length")
    req(all(0<=v<B for a in w for v in a),"digit bound")
    req(sorted(w[0])==sorted(w[1])==sorted(w[2]),"multiset")
    a,b,c=map(lambda a:enc(a,B),w)
    req(a+c==2*b and a!=c,"AP")
    req(all(tuple(v%3 for v in a) in cap for a in w),"tag membership")
    carry=0;path=[0]
    for x,y,z in zip(*w):
        delta=carry+x+z-2*y;req(delta%B==0,"carry transition")
        carry=delta//B;req(carry in (-1,0,1),"carry bound");path.append(carry)
    req(carry==0,"terminal carry")
    return path
# For B=4 may use first table valid even motif; B=3 handled separately.
table={
0:(0,1,0,(1,2)),
1:(0,1,0,(0,0,0)),
2:(0,0,0,(0,1)),
3:(0,1,1,(0,1,0)),
4:(0,0,0,(0,1)),
5:(0,0,0,(1,0,1))
}
def witness(B):
    if B==3:return ((2,0,0,2,0,1),(2,0,0,0,2,1),(2,0,0,1,0,2))
    j,s,i,v=table[B%6]
    return tuple(v[:i]+tuple(x+s for x in a)+v[i:] for a in motifs(B)[j])
count=0
for B in range(3,10003):
    check(witness(B),B);count+=1

# Enumerate ALL translated/reflected consecutive supported versions of these
# listed motifs at B>=12. Every residue s mod3 can be realized with digits
# in range; even/odd motif tags repeat every six bases.
def hyper(B,cap=C,verify=True):
    H={}
    for j,W in enumerate(motifs(B)):
        maxdigit=max(v for a in W for v in a)
        l=len(W[0])
        for sign,s,i in product((1,-1),range(3),range(7-l)):
            t=s if sign==1 else maxdigit+(s-maxdigit)%3
            for v in product(range(3),repeat=6-l):
                w=tuple(v[:i]+tuple(sign*x+t for x in a)+v[i:] for a in W)
                tags=tuple(sorted(set(tuple(x%3 for x in a) for a in w)))
                if not all(a in cap for a in tags):continue
                if verify:check(w,B,cap)
                H.setdefault(tags,w)
    return H
def components(H):
    remaining=set(H);out=[]
    while remaining:
        e=min(remaining);remaining.remove(e);E={e};V=set(e)
        while True:
            new={e for e in remaining if V.intersection(e)}
            if not new:break
            remaining-=new;E|=new;V.update(v for e in new for v in e)
        out.append((sorted(V),sorted(E)))
    return out
def minimum_cover(H):
    cover=[];cert=[]
    for V,E in components(H):
        for k in range(len(V)+1):
            trials=0;found=None
            for S in combinations(V,k):
                trials+=1
                if all(set(S).intersection(e) for e in E):found=S;break
            if found is not None:
                cover.extend(found)
                cert.append({"vertices":len(V),"edges":len(E),"min_delete":k,"winning_layer_trials":trials,
                             "chosen":found})
                break
    req(all(set(cover).intersection(e) for e in H),"cover")
    return cover,cert
summaries=[]
for B in range(12,18):
    H=hyper(B)
    # Independent tag-only enumeration using arithmetic mod3 and all common
    # outside coordinates; crosscheck support families.
    J=set()
    for W in motifs(B):
        for i in range(7-len(W[0])):
            for fixed in product(range(3),repeat=6-len(W[0])):
                for sign in (1,2):
                    for shift in range(3):
                        z=tuple(sorted(set(fixed[:i]+tuple((sign*x+shift)%3 for x in a)+fixed[i:] for a in W)))
                        if set(z)<=C:J.add(z)
    req(J==set(H),"independent hypergraph")
    req(set(H)==set(hyper(B+6)),"residue-class stability")
    cover,cert=minimum_cover(H)
    # Independent exact recurrence: choose a shortest remaining edge;
    # any hitting set meets it. Recurse after deleting incident edges.
    from functools import lru_cache
    def branch(E):
        @lru_cache(None)
        def f(F):
            if not F:return 0
            e=min(F,key=lambda e:(len(e),e))
            return 1+min(f(tuple(a for a in F if v not in a)) for v in e)
        return f(tuple(E))
    req(sum(branch(E) for V,E in components(H))==len(cover),"independent hitting-set minimum")
    # A reproducible disjoint matching gives an independently replayable lower
    # bound without trusting min-cover search.
    A=sorted(H);best=[]
    for seed in range(200):
        order=A.copy();random.Random(seed).shuffle(order);used=set();M=[]
        for e in order:
            if not used.intersection(e):M.append(e);used.update(e)
        if len(M)>len(best):best=M
    req(len(set(v for e in best for v in e))==sum(map(len,best)),"matching disjointness")
    witness_edges=[{"tags":e,"digits":H[e]} for e in sorted(H)]
    summaries.append({"residue":B%6,"representative_base":B,"edge_counts":dict(Counter(map(len,H))),
                      "minimum_deletions":len(cover),"max_surviving_listed_motifs":112-len(cover),
                      "minimum_cover":cover,"component_certificates":cert,
                      "disjoint_matching":best,"matching_size":len(best),"edges":witness_edges})

# Sample affine maps (not exhaustive): coordinate permutations, translations,
# and invertible elementary shears. No universal statement inferred.
rng=random.Random(112);samples=[]
for j in range(16):
    perm=list(range(6));rng.shuffle(perm);shift=tuple(rng.randrange(3) for _ in range(6))
    U={tuple((v[i]+shift[k])%3 for k,i in enumerate(perm)) for v in C}
    shears=[]
    if j>=8:
        for _ in range(4):
            i,k=rng.sample(range(6),2);s=rng.choice((1,2));shears.append((i,k,s))
            U={tuple((x+s*v[k])%3 if h==i else x for h,x in enumerate(v)) for v in U}
    req(len(U)==112 and all(tuple((-x-y)%3 for x,y in zip(a,b)) not in U for a in U for b in U if a!=b),"transformed cap")
    E=[len(hyper(B,U)) for B in range(12,18)]
    samples.append({"permutation":perm,"translation":shift,"shears":shears,"edge_counts_by_residue_0_to_5":E})
out={"matrix_normalized_sha256":hashlib.sha256((P/"hill112.matrix").read_bytes()).hexdigest(),
     "ordered_distinct_cap_pairs":112*111,"direct_base_checks":count,
     "six_case_table":{str(B%6):{"base":B,"words":witness(B),"carry":check(witness(B),B)} for B in range(12,18)},
     "base3":{"words":witness(3),"carry":check(witness(3),3)},
     "motif_hypergraphs":summaries,"affine_samples":samples,
     "scope":"Natural orientation, all additive position-independent digit scores; listed motifs only, no universal coefficient obstruction"}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({"bases":count,"matrix_hash":out["matrix_normalized_sha256"],"motifs":[[s["residue"],sum(s["edge_counts"].values()),s["minimum_deletions"],s["matching_size"],s["max_surviving_listed_motifs"]] for s in summaries],"affine_samples":len(samples),"sample_min":[min(s["edge_counts_by_residue_0_to_5"][i] for s in samples) for i in range(6)]}))