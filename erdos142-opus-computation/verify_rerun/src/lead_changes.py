"""lead_changes.py (verifier-written): resolve Behrend(2m-1) vs base-3 lead on [hi, 3e15]
by monotone bracketing. An interval [a,b] is 'B' (Behrend strictly ahead throughout) if
behrend(a) > base3(b), 'T' (base-3 >= Behrend throughout) if behrend(b) <= base3(a);
otherwise it is split (down to width 1e-6*a, then left 'U' = unresolved near-tie)."""
import json, math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import constructions as C
cache = {}
beh = lambda N: C.behrend_best(N, cache, "2m-1")[0]
b3 = C.base3_count
def classify(a, b, out, depth=0):
    if beh(a) > b3(b):
        out.append((a, b, "B")); return
    if beh(b) <= b3(a):
        out.append((a, b, "T")); return
    if b - a <= max(1, a // 10**6):
        out.append((a, b, "U")); return
    m = (a + b) // 2
    classify(a, m, out, depth + 1); classify(m, b, out, depth + 1)
segs = []
a = 174104791535814
grid = [a]
while grid[-1] < 3 * 10**15:
    grid.append(int(grid[-1] * 1.01) + 1)
for x, y in zip(grid[:-1], grid[1:]):
    classify(x, y, segs)
# merge
merged = []
for s in segs:
    if merged and merged[-1][2] == s[2] and merged[-1][1] == s[0]:
        merged[-1] = (merged[-1][0], s[1], s[2])
    else:
        merged.append(s)
labels = "".join(s[2] for s in merged)
res = {"range": [a, grid[-1]], "pattern": labels,
       "segments": [(s[0], s[1], s[2]) for s in merged if s[2] != "B" or True][:60],
       "n_T_runs": sum(1 for s in merged if s[2] == "T"), "n_U_runs": sum(1 for s in merged if s[2] == "U")}
check = {}
for name, N in (("3^31+3^30+3^29", 3**31 + 3**30 + 3**29), ("3^31+3^30", 3**31 + 3**30), ("3^32+3^31", 3**32 + 3**31),
                ("3^32+3^31+3^30", 3**32 + 3**31 + 3**30)):
    check[name] = {"N": N, "behrend": beh(N), "base3": b3(N), "ratio": round(beh(N) / b3(N), 4)}
res["subflat_end_checks"] = check
print(json.dumps(res, indent=1))
json.dump(res, open(os.path.join(os.path.dirname(HERE), "out", "lead_changes.json"), "w"), indent=1)
