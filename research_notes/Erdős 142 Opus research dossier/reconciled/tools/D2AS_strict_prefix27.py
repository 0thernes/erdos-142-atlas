# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Own recount of the strict-positive-prefix language at cutoff 27 (lab/astra_cyclic27): a one weighs 5, a zero -2;
# a word is positive if every nonempty prefix has weight > 0; legal = no occupied triple x,x+d,x+2d, 1<=d<=27.
# Claim read from that README: 79,685 words including the empty word, levels 54..63 = 344,345,9,9,9,10,1,1,1,0,
# maximum weight 30, which gives 7 f_27(n) <= 2n + 30.
import json, sys
D = 27
level = [(0, 0)]       # (bits as int with bit i = site i, weight)
level = [("", 0)]
total = 1; maxw = 0; counts = {0: 1}
words = [""]
n = 0
def legal_append(w, b):
    if not b: return True
    L = len(w)
    for d in range(1, D + 1):
        if L - 2 * d >= 0 and w[L - d] == "1" and w[L - 2 * d] == "1":
            return False
    return True
cur = [("", 0)]
while cur:
    nxt = []
    for w, wt in cur:
        for b in (1, 0):
            nw = wt + (5 if b else -2)
            if nw <= 0: continue
            if legal_append(w, b):
                nxt.append((w + ("1" if b else "0"), nw))
    n += 1
    counts[n] = len(nxt)
    total += len(nxt)
    for w, wt in nxt: maxw = max(maxw, wt)
    cur = nxt
print("total words incl. empty:", total, "max weight:", maxw, "last nonempty level:", max(k for k, v in counts.items() if v), "levels 54..63:", [counts.get(k, 0) for k in range(54, 64)])
d = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else None
if d:
    theirs = d["level_counts"]
    mine = [counts[k] for k in sorted(counts)]
    # drop the trailing zero level of mine if theirs lacks it
    while mine and mine[-1] == 0 and len(mine) > len(theirs): mine.pop()
    print("level lists equal:", mine == theirs, len(mine), len(theirs))
