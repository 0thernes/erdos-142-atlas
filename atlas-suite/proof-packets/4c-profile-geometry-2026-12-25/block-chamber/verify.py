"""Independent integer verifier for the finite B15 six-digit score-block witness."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import json

B=15
n=6
R=B**n
A=(5171,1719251,3433331)
B_=(5171,2668429,5331687)
EXPECTED=((367,367,355),(367,355,355))

def decode(v,n):
    out=[]
    for i in range(n):
        v,d=divmod(v,15)
        out.append(d)
    assert v==0
    return out

def enc(ds):
    out=0
    for d in reversed(ds):
        assert 0<=d<15
        out=out*15+d
    return out

def blockscore(v):
    ds=decode(v,n)
    assert enc(ds)==v
    return sum(i*i for i in ds)

def trace(values):
    x,y,z=[decode(v,n) for v in values]
    c=0
    out=[]
    for i,(a,b,d) in enumerate(zip(x,y,z)):
        defect=a+d-2*b
        q,r=divmod(defect+c,15)
        assert r==0,(i,defect,c)
        out.append({"i":i,"x":a,"y":b,"z":d,"defect":defect,"carry_in":c,"carry_out":q})
        c=q
    assert c==0
    return out

def assemble(blocks):
    columns=list(zip(*blocks))
    # Independent nested radix Horner calculation.
    values=[]
    for col in columns:
        v=0
        for z in reversed(col):
            v=v*R+z
        values.append(v)
    hists=[Counter(map(blockscore,col)) for col in columns]
    totals=[sum(k*v for k,v in h.items()) for h in hists]
    digit_hists=[Counter(decode(v,n*len(blocks))) for v in values]
    return {"words":values,"score_histograms":[dict(sorted(h.items())) for h in hists],"score_totals":totals,
            "digit_histograms":[dict(sorted(h.items())) for h in digit_hists],
            "proper_ap": values[0]+values[2]==2*values[1] and values[0]!=values[2],
            "equal_score_histograms":hists[0]==hists[1]==hists[2],
            "score_defect":totals[0]+totals[2]-2*totals[1],
            "gap":values[1]-values[0]}

blocks=[A,A[::-1],B_,B_[::-1]]
checks=[]
for block,scores in zip([A,B_],EXPECTED):
    assert block[0]+block[2]==2*block[1] and block[0]!=block[2]
    assert tuple(map(blockscore,block))==scores
    checked=trace(block)
    assert all(t["carry_out"] in (-1,0,1) for t in checked)
    checks.append({"words":block,"scores":scores,"delta":scores[0]+scores[2]-2*scores[1],"carry":checked})
assert checks[0]["delta"]==-12 and checks[1]["delta"]==12

count=0
for perm in permutations(blocks):
    for flip in [False, True]:
        q=tuple(v[::-1] for v in perm) if flip else perm
        v=assemble(q)
        assert v["proper_ap"] and v["equal_score_histograms"] and v["score_totals"]==[1444]*3
        assert v["score_defect"]==0
        for bb in q:
            assert trace(bb)[-1]["carry_out"]==0
        count+=1

balanced=assemble(blocks)
assert balanced["digit_histograms"][0]!=balanced["digit_histograms"][1]
pair=assemble([A,B_])
assert pair["proper_ap"] and pair["score_defect"]==0 and pair["score_totals"]==[734,722,710] and not pair["equal_score_histograms"]
assert not assemble(blocks[:-1])["equal_score_histograms"]
mutated=[(A[0]+1,A[1],A[2]),*blocks[1:]]
assert not assemble(mutated)["proper_ap"]
negatives=["A+B score defect zero but unequal score totals","remove last block breaks score histogram equality","add 1 to first endpoint breaks integer AP"]
result={"base":15,"block_width":6,"block_radix":R,"blocks":checks,"balanced":balanced,"pair":pair,"permutation_and_endpoint_swap_checks":count,"negative_controls":negatives,
        "scope":"Exact finite base-15 square-digit score histogram obstruction only; not a global bound, formal Lean result, or priority claim."}
out=Path(__file__).resolve().parent/"receipt.json"
out.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
print(f"PASS {count} permutation/endpoint-swap checks; {len(negatives)} negative controls; proper AP gap {balanced['gap']}")
print("Balanced words:",balanced["words"])
print("Score histograms:",balanced["score_histograms"])
print("Actual digit histograms:",balanced["digit_histograms"])
