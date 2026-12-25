from pathlib import Path
from collections import Counter
import json,random
P=Path(__file__).resolve().parent
for B in (4,7,8,10):
    path=P/f"base-{B}.json";d=json.loads(path.read_text())
    keys={tuple(map(tuple,e["tags"])):e for e in d["edges"]}
    A=sorted(keys)
    best=[tuple(map(tuple,e["tags"])) for e in d["matching"]]
    for seed in range(5000):
        order=A.copy();random.Random(seed).shuffle(order)
        # Prefer smaller supports, which need fewer tags to delete a motif.
        if seed%3:order.sort(key=len)
        used=set();M=[]
        for e in order:
            if not used.intersection(e):M.append(e);used.update(e)
        if len(M)>len(best):best=M
    d["matching_size"]=len(best);d["matching"]=[keys[e] for e in sorted(best)]
    d["matching_search"]="Greedy randomized orders, seed 0..4999, two out of three prioritize edge length. Lower bound only."
    d["matching_tag_size_counts"]=dict(Counter(map(len,best)))
    path.write_text(json.dumps(d,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(B,"matching",len(best),"remaining upper",112-len(best))
