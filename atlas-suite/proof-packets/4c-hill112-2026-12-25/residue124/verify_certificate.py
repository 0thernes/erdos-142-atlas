"""Independent checker for affine full-fiber obstruction certificates.
Replays actual source matrix, polynomial coefficient identities, exact base APs,
symbolic non-collapse condition, residue invariance and disjoint supports.
No dependency on search or matching algorithm.
"""
from pathlib import Path
import json,copy
from hashlib import sha256
from collections import Counter
P=Path(__file__).resolve().parent
matrix=(P.parent/"Dot-4c-Hill112-Lift-2026-12-25"/"hill112.matrix").read_bytes()
pin="151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310"
def demand(v,msg):
    if not v:raise ValueError(msg)
demand(sha256(matrix).hexdigest()==pin,"source matrix pin")
m=[list(map(int,x)) for x in matrix.decode("ascii").splitlines()]
demand(len(m)==7 and all(len(row)==112 for row in m) and set(m[-1])<={1,2},"source shape")
# Normalize by independent columnwise affine division.
tags={tuple((x if col[-1]==1 else -x)%3 for x in col[:6]) for col in zip(*m)}
demand(len(tags)==112,"112 tags")
for x in tags:
    for y in tags-{x}:
        demand(tuple((-a-b)%3 for a,b in zip(x,y)) not in tags,"cap violation")
def one(e,B0):
    ws=tuple(map(tuple,e["words"]));ss={int(k):v for k,v in e["slope"].items()}
    demand(len(ws)==3 and all(len(w)==6 for w in ws),"word shape")
    demand(all(type(x)==int and 0<=x<B0 for w in ws for x in w),"base digit")
    demand(all(sorted(w)==sorted(ws[0]) for w in ws),"multiset")
    demand(set(ss)==set(ws[0]) and all(type(s)==int and s in (0,1,2) for s in ss.values()),"common digit slopes")
    tagset={tuple(x%3 for x in w) for w in ws}
    demand(tagset<=tags and tagset==set(map(tuple,e["tags"])),"exact cap support")
    # At B=B0+6n, transformed digit = x+3n*ss[x]; automatically in
    # [0,B-1] for n>=0 and congruent mod3.
    # Evaluate polynomial in variable base B, with doubled digits.
    # Coefficients vanish identically iff this formal array is all zero.
    coeff=[0]*7
    for i,(a,b,c) in enumerate(zip(*ws)):
        constant=2*(a+c-2*b)
        slope=ss[a]+ss[c]-2*ss[b]
        coeff[i]+=constant-B0*slope
        coeff[i+1]+=slope
    demand(coeff==[0]*7,"integer polynomial nonzero")
    # A proper AP remains proper for all n>=0 if a coordinate of the
    # endpoint difference is nonzero with slope of the same sign or zero,
    # or there are two different tag residues (stable).
    proper=len(tagset)>=2 or any((a-c)!=0 and (a-c)*(ss[a]-ss[c])>=0
                               for a,c in zip(ws[0],ws[2]))
    demand(proper,"non-collapse condition not established")
    # Replay base and sample lifts, including full carry sequence for any B.
    for n in (0,1,2,10,100,10000):
        B=B0+6*n; W=[tuple(x+3*n*ss[x] for x in w) for w in ws]
        demand(all(0<=x<B for w in W for x in w),"digit bound sample")
        demand(all(sorted(w)==sorted(W[0]) for w in W),"multiset sample")
        demand({tuple(x%3 for x in w) for w in W}==tagset,"tag sample")
        V=[sum(x*B**i for i,x in enumerate(w)) for w in W]
        demand(V[0]+V[2]==2*V[1] and len(set(V))==3,"AP sample")
        k=0;c=[0]
        for x,y,z in zip(*W):
            q=k+x+z-2*y;demand(q%B==0,"carry sample");k=q//B;c.append(k)
        demand(c==e["carries"] and k==0,"carry sequence")
    return frozenset(tagset)
out=[]
control=[]
for B in (4,7,8,10):
    d=json.loads((P/f"base-{B}.json").read_text())
    demand(d["base"]==B and d["matrix_sha256"]==pin,"base receipt pin")
    E=[one(e,B) for e in d["edges"]]
    demand(len(E)==len(set(E))==d["lifted_edges"],"edge census")
    Eset=set(E)
    mutant=copy.deepcopy(d["edges"][0])
    mutant["words"][0][0]=B
    try: one(mutant,B)
    except ValueError: control.append(f"B{B}:out-of-range digit")
    else: raise ValueError("digit mutation accepted")
    M=[one(e,B) for e in d["matching"]]
    demand(len(M)==d["matching_size"] and all(e in Eset for e in M),"matching membership")
    demand(sum(map(len,M))==len(set().union(*M)),"matching not disjoint")
    demand(len(M)>20,"insufficient hitting lower bound")
    Mbad=M+[M[0]]
    demand(sum(map(len,Mbad))!=len(set().union(*Mbad)),"duplicate matching mutation not caught")
    control.append(f"B{B}:duplicate matching support")
    out.append({"base":B,"residue":B%6,"edges":len(E),"edge_size_histogram":dict(Counter(map(len,E))),
        "disjoint_matching":len(M),"matching_size_histogram":dict(Counter(map(len,M))),
        "deleted_at_least":len(M),"surviving_tags_at_most":112-len(M),"sub2_threshold":92,
        "symbolic_scope":f"B={B}+6n, n>=0, all position-independent additive digit scores"})
(P/"independent-check.json").write_text(json.dumps({"checks":out,"negative_controls":control},indent=2,sort_keys=True)+"\n",encoding="utf-8")
print(json.dumps(out,indent=2))
