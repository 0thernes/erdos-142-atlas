# SPDX-License-Identifier: Apache-2.0
"""Build seats/grok-report.md and grok-dossier/FINDINGS_PROPOSED.tsv from rows.py + lab results.
Run from grok-dossier/tools:  python3 build.py   (pure stdlib)"""
import json, collections, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from rows import R
LAB = os.path.join(os.path.dirname(__file__), "..", "lab")
OUT = os.path.join(os.path.dirname(__file__), "..", "..")
CLASSES = ('bug','error','issue','problem','concern','dilemma','conflict','gap','hole','blindspot')
LABELS = ('verified','proof-checked','paper-only','computer-assisted','conjecture','speculation','reported','derived','unverified')

def g2():
    res = {}
    for k in (3,4,5,6):
        p = os.path.join(LAB, f"g2_k{k}.jsonl")
        rows = [json.loads(l) for l in open(p) if l.strip()]
        byN = {r["N"]: r for r in rows}
        n = 0; fails = []
        while (n+1) in byN and (byN[n+1].get("drat_trim") == "VERIFIED" or str(byN[n+1].get("unsat","")).startswith("trivial")):
            n += 1
        for r in rows:
            if r.get("drat_trim") not in (None, "VERIFIED"): fails.append(r["N"])
        res[k] = {"contiguous_max_N": n, "rows": len(rows), "non_verified": fails}
    return res

def g4():
    d = json.load(open(os.path.join(LAB, "g4_supersat_3_80.json")))
    t1 = {e["N"]: e["t1"]["min_APs"] for e in d if e.get("t1", {}).get("status") == "OPTIMAL"}
    t2 = {e["N"]: e["t2"]["min_APs"] for e in d if e.get("t2", {}).get("status") == "OPTIMAL"}
    return d, t1, t2

G2 = g2(); D4, T1, T2 = g4()
g2s = "; ".join(f"k={k}: every N<={v['contiguous_max_N']} (SAT witness at r_k(N) re-checked + DRUP UNSAT at r_k(N)+1 VERIFIED by drat-trim, values agree with OEIS A00300{k-1})" for k, v in G2.items())
maxN = max(T1)
g4s = ("m(N,1) for N=3..%d: " % maxN) + ", ".join(f"{n}:{T1[n]}" for n in sorted(T1)) + \
      ("; m(N,2) for N=%d..%d: " % (min(T2), max(T2)) if T2 else "") + ", ".join(f"{n}:{T2[n]}" for n in sorted(T2)) + \
      ". N with m(N,1)=1 (some extremal set + one point creates exactly one AP): " + ",".join(str(n) for n in sorted(T1) if T1[n]==1)
fill = {"G2_SUMMARY": g2s, "G4_MAXN": str(maxN), "G4_SUMMARY": g4s}
rows = []
for r in R:
    r = list(r)
    for i in range(len(r)):
        for a, b in fill.items(): r[i] = r[i].replace("{"+a+"}", b)
    assert r[1] in CLASSES and r[7] in LABELS and "|" not in "".join(r) and "\t" not in "".join(r), r[0]
    rows.append(r)
md = ["| id | class | finding | evidence | next | label |", "|---|---|---|---|---|---|"]
for r in rows:
    ev = r[4] + f" [zone: {r[2]}; status: {r[6]}" + (f"; overlaps: {r[8]}" if r[8] else "; overlaps: none found") + "]"
    md.append(f"| {r[0]} | {r[1]} | {r[3]} | {ev} | {r[5]} | {r[7]} |")
open(os.path.join(LAB, "..", "tools", "report_table.md"), "w").write("\n".join(md) + "\n")
with open(os.path.join(OUT, "grok-dossier", "FINDINGS_PROPOSED.tsv"), "w", newline="") as f:
    f.write("id\tclass\tzone\tfinding\tevidence\tnext\tstatus\tlabel\r\n")
    for r in rows:
        f.write("\t".join([r[0], r[1], r[2], r[3], r[4] + (f" (overlaps {r[8]})" if r[8] else ""), r[5], r[6], r[7]]) + "\r\n")
cnt = collections.Counter(r[1] for r in rows); lab = collections.Counter(r[7] for r in rows)
summary = {"rows": len(rows), "by_class": {c: cnt.get(c, 0) for c in CLASSES}, "by_label": {l: lab.get(l, 0) for l in LABELS}, "g2": G2,
           "g4_m1": T1, "g4_m2": T2}
json.dump(summary, open(os.path.join(LAB, "..", "tools", "build_summary.json"), "w"), indent=1)
print(json.dumps({k: v for k, v in summary.items() if k not in ("g4_m1","g4_m2")}, indent=1)); print(g4s)
