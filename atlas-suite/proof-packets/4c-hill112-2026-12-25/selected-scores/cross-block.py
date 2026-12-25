import json
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import gcd
P=Path(__file__).parent
R=json.loads((P/"result.json").read_text())["rows"];I=json.loads((P/"improved-result.json").read_text())
S={r["score"]:r["selected_values"] for r in R if r["B"]==15}
S.update({r["score"]:r["selected_values"] for r in I if r["B"]==15})
B=15;M=B**6
def req(b,m):
    if not b:raise AssertionError(m)
def digits(x):
    a=[]
    for _ in range(6):x,r=divmod(x,B);a.append(r)
    return a
out=[]
for a,b in combinations(sorted(S),2):
    score=dict.fromkeys(S[a],a);score.update(dict.fromkeys(S[b],b));L=sorted(score);W={}
    for i,x in enumerate(L):
        for y in L[i+1:]:
            z=2*y-x
            if z not in score:continue
            d=score[x]+score[z]-2*score[y]
            if d:W.setdefault((d>0)-(d<0),(x,y,z,d))
            if -1 in W and 1 in W:break
        if -1 in W and 1 in W:break
    req(set(W)=={-1,1},"opposite-sign pair missing")
    negative=W[-1];positive=W[1];g=gcd(-negative[3],positive[3])
    nneg=positive[3]//g;npos=-negative[3]//g
    blocks=[]
    for w,k in ((negative,nneg),(positive,npos)):
        req(w[0]+w[2]==2*w[1] and w[0]!=w[2],"block AP")
        req(all(sum(v*v for v in digits(x))==score[x] for x in w[:3]),"block score")
        blocks.extend([w[:3],w[:3][::-1]]*k)
    X,Y,Z=tuple(zip(*blocks))
    ints=[sum(x*M**i for i,x in enumerate(w)) for w in (X,Y,Z)]
    req(ints[0]+ints[2]==2*ints[1] and ints[0]!=ints[2],"global AP")
    profiles=[Counter(score[x] for x in w) for w in (X,Y,Z)]
    req(profiles[0]==profiles[1]==profiles[2],"global label histogram")
    out.append({"shell_pair":[a,b],"negative":negative,"positive":positive,"blocks":[X,Y,Z],
                "global_integers":ints,"global_score":sum(score[x] for x in X),"block_count":len(X),"global_label_profile":dict(profiles[0])})
(P/"cross-block-result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({"all_pairs":len(out),"max_blocks":max(r["block_count"] for r in out),"global_APs_verified":len(out)}))