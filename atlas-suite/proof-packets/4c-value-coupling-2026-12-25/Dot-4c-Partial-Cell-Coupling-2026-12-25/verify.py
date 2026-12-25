from pathlib import Path
from itertools import combinations,product
from fractions import Fraction
from collections import Counter
import hashlib,json
import numpy as np
P=Path(__file__).parent
src=P.parent/"Dot-4c-Complete-Histogram-2026-12-25"/"shells.json"
raw=src.read_bytes()
D=json.loads(raw); M=D["base"]**D["block_width"]
S={int(k):sorted(v) for k,v in D["shells"].items()}
assert len(set(sum(S.values(),[])))==sum(map(len,S.values()))
def packing(A,B):
    A=np.array(A,dtype=np.int64)
    Bset=set(B)
    present=np.zeros(M,dtype=bool)
    present[B]=True
    live=set(); out=[]; count=0
    for x in map(int,A):
        z=2*A-x
        js=np.flatnonzero((z>=0)&(z<M))
        js=js[present[z[js]]]
        count+=len(js)
        if x in live: continue
        for j in js:
            y=int(A[j]); w=int(z[j])
            if y not in live and w not in live:
                assert x!=y and y!=w and x!=w and w in Bset
                out.append((x,y,w));live.update((x,y,w))
                break
    assert len(live)==3*len(out)
    # independent verification of each output, not heuristic maximum.
    AA=set(A)
    assert all(x in AA and y in AA and z in Bset and x+z==2*y for x,y,z in out)
    return count,out
rows=[]
for i,j in combinations(sorted(S),2):
    a,b=S[i],S[j]
    n1,e1=packing(a,b);n2,e2=packing(b,a)
    assert e1 and e2
    # implicit product triple packing in both-order balanced two-block alphabet.
    # Each endpoint/midpoint coordinate pair determines unique local packing edges.
    p=Fraction(3*len(e1)*len(e2),2*len(a)*len(b))
    row=dict(labels=[i,j],sizes=[len(a),len(b)],AAB_count=n1,BBA_count=n2,
             AAB_packing=e1,BBA_packing=e2,triple_count=len(e1)*len(e2),
             p_num=p.numerator,p_den=p.denominator,p_float=float(p))
    rows.append(row)
    print(i,j,n1,n2,len(e1),len(e2),float(p),flush=True)
minp=min(Fraction(r['p_num'],r['p_den']) for r in rows)
out=dict(source_sha256=hashlib.sha256(raw).hexdigest(),modulus=M,minimum_p=str(minp),minimum_p_float=float(minp),rows=rows)
(P/"packing.json").write_text(json.dumps(out,separators=(",",":"))+"\n",encoding="utf8")
# Tiny exhaustive independent checks of both-order, product disjointness and
# integer 3AP direction under arbitrary block gaps.
checks=0
for r in rows:
    i,j=r['labels']
    aa,bb=set(S[i]),set(S[j]); seen=set()
    for e,f in product(r['AAB_packing'][:4],r['BBA_packing'][:4]):
        triples=list(zip(e,f))
        assert len(set(triples))==3
        for u,v in triples: assert ((u in aa and v in bb) or (u in bb and v in aa)) and (u,v) not in seen
        seen.update(triples)
        for gap in (1,2,5):
            x,y,z=(u+v*M**gap for u,v in triples)
            assert x+z==2*y and x!=z
            checks+=1
print('MINIMUM_P',minp,'sample gap checks',checks)
