"""Exact base group enumeration, affine digit lifts, hitting lower bound.
Digits least significant first. Full-fiber only, natural fixed orientation.
"""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from hashlib import sha256
import json,time,sys,random
P=Path(__file__).resolve().parent
SOURCE=P.parent/"Dot-4c-Hill112-Lift-2026-12-25"/"hill112.matrix"
PIN="151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310"
def req(v,msg):
    if not v: raise ValueError(msg)
req(sha256(SOURCE.read_bytes()).hexdigest()==PIN,"matrix source pin")
rows=[tuple(map(int,x)) for x in SOURCE.read_text().splitlines()]
C=sorted({tuple(x*col[-1]%3 for x in col[:-1]) for col in zip(*rows)})
CP=set(C)
req(len(C)==112 and all(tuple((-x-y)%3 for x,y in zip(a,b)) not in CP for a in C for b in C if a!=b),"cap recheck")
ci={c:i for i,c in enumerate(C)}
def encode(word,B):return sum(v*B**i for i,v in enumerate(word))
def tags(words):
    return tuple(sorted({ci[tuple(x%3 for x in w)] for w in words}))
def carry(words,B):
    k=0;out=[0]
    for x,y,z in zip(*words):
        q=k+x+z-2*y
        req(q%B==0,"carry")
        k=q//B; req(k in (-1,0,1),"carry range");out.append(k)
    req(k==0,"terminal carry")
    return out
def slope_equations(words,t,B):
    # t maps digit VALUE to slope numerator in d(B)=d0+t*(B-B0)/2.
    eq=[t[x]+t[z]-2*t[y] for x,y,z in zip(*words)]
    d0=[x+z-2*y for x,y,z in zip(*words)]
    return eq[5]==0 and all(2*d0[i]-B*eq[i]+(eq[i-1] if i else 0)==0 for i in range(6))
def slope_solver(words,B):
    # The slopes of differences are uniquely fixed by coefficients.
    C0=carry(words,B)
    rhs=[2*k for k in C0[1:]]
    # Derive d0 + carry previous = B*carry next. tdiff = 2*carry next.
    ids=sorted(set(words[0])); index={v:i for i,v in enumerate(ids)}
    A=[]
    for x,y,z in zip(*words):
        row=[0]*len(ids);row[index[x]]+=1;row[index[z]]+=1;row[index[y]]-=2
        A.append(tuple(row))
    for tv in product(range(3),repeat=len(ids)):
        if all(sum(a*b for a,b in zip(row,tv))==r for row,r in zip(A,rhs)):
            t=dict(zip(ids,tv))
            req(slope_equations(words,t,B),"polynomial identity")
            return t
    return None
def lift(words,t,B0,B):
    req((B-B0)%6==0 and B>=B0,"lift domain")
    d=(B-B0)//2
    out=tuple(tuple(x+t[x]*d for x in w) for w in words)
    req(all(0<=x<B for w in out for x in w),"all digits")
    req(sorted(out[0])==sorted(out[1])==sorted(out[2]),"lift multiset")
    req(tags(out)==tags(words),"lift tags")
    a,b,c=map(lambda w:encode(w,B),out);req(a+c==2*b and a!=c,"lift AP")
    req(carry(out,B)==carry(words,B0),"same carry")
    return out
def read_groups(B):
    G=defaultdict(dict)
    digit_groups=[list(range(i,B,3)) for i in range(3)]
    for tag in C:
        for word in product(*(digit_groups[x] for x in tag)):
            n=encode(word,B)
            G[tuple(sorted(word))][n]=word
    return G
def edges_at(B):
    start=time.monotonic()
    G=read_groups(B); E={};allE=set();aps=0;yes=0;pairs=0
    for mult,vals in G.items():
        if len(vals)<3:continue
        ns=sorted(vals)
        for a,c in combinations(ns,2):
            if (a+c)%2:continue
            pairs+=1;b=(a+c)//2
            if b not in vals:continue
            w=(vals[a],vals[b],vals[c]);aps+=1
            tag=tags(w);allE.add(tag)
            if tag in E:continue
            t=slope_solver(w,B)
            if t is None:continue
            for B1 in (B,B+6,B+60,B+600):lift(w,t,B,B1)
            yes+=1;E[tag]={"words":w,"slope":t,"carries":carry(w,B)}
        req(time.monotonic()-start<85,"85 second base budget")
    print("base",B,"words",sum(map(len,G.values())),"groups",len(G),"pair checks",pairs,"APs",aps,"all edges",len(allE),"lifted edges",len(E),"elapsed",time.monotonic()-start,flush=True)
    return E,{"base":B,"words":sum(map(len,G.values())),"groups":len(G),"pari_even_endpoint_checks":pairs,"ordered_ap_count":aps,"all_tag_edge_count":len(allE),"lifted_edges":len(E)}
def matching(E):
    # A greedy matching certificate, lower bound only; prefer smaller edges.
    A=sorted(E,key=lambda e:(len(e),e));best=[]
    for seed in range(2000):
        rng=random.Random(seed);order=A.copy();rng.shuffle(order)
        if seed%3!=0:order.sort(key=len)
        used=set();M=[]
        for e in order:
            if not used.intersection(e):M.append(e);used.update(e)
        if len(M)>len(best):best=M
        if len(best)>=21:break
    req(sum(map(len,best))==len({v for e in best for v in e}),"matching disjointness")
    return best
if __name__=="__main__":
    B=int(sys.argv[1]);start=time.monotonic()
    E,s=edges_at(B);M=matching(E)
    s["matching_size"]=len(M);s["matching"]=[{"tags":[C[i] for i in e],**E[e]} for e in M]
    s["edges"]=[{"tags":[C[i] for i in e],**d} for e,d in sorted(E.items())]
    s["matrix_sha256"]=PIN
    s["scope"]="Natural Hill orientation, equal digit multiset full-fiber lifts, only B>=B0 same residue"
    (P/f"base-{B}.json").write_text(json.dumps(s,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print("matching",len(M),"total seconds",time.monotonic()-start,flush=True)
