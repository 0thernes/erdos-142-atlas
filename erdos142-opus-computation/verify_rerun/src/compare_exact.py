"""compare_exact.py (verifier-written): compare the rebuilt solver rerun and the independent
brute force with the original raw CSVs, the OEIS b-files and the max-set count table.
Usage: py -3.12 -I compare_exact.py  (run from verify_rerun/src)
"""
import csv
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
VR = os.path.dirname(HERE)
ROOT = os.path.dirname(VR)
OUT = os.path.join(VR, "out")
RES = os.path.join(ROOT, "results")
OEIS = os.path.join(ROOT, "data", "oeis")
BF = {3: "b003002.txt", 4: "b003003.txt", 5: "b003004.txt", 6: "b003005.txt"}


def bfile(fn):
    d = {}
    for line in open(os.path.join(OEIS, fn)):
        p = line.split()
        if len(p) == 2 and not line.startswith("#"):
            d[int(p[0])] = int(p[1])
    return d


def raw(path):
    rows = {}
    with open(path, newline="") as fh:
        for row in csv.DictReader(fh):
            rows[int(row["n"])] = row
    return rows


def kfree(el, k):
    s = set(el)
    el = sorted(s)
    for i in range(len(el)):
        for j in range(i + 1, len(el)):
            d = el[j] - el[i]
            if all(el[i] + t * d in s for t in range(2, k)):
                return False
    return True


report = {}
for k in (3, 4, 5):
    b = bfile(BF[k])
    orig = raw(os.path.join(RES, "k%d_exact_raw.csv" % k))
    new = raw(os.path.join(OUT, "k%d_dec_rerun.csv" % k))
    rep = {"rerun_rows": 0, "rerun_max_n_exact": 0, "value_mismatch_vs_orig": [], "value_mismatch_vs_oeis": [],
           "status_mismatch": [], "unsat_nodes_equal": 0, "unsat_nodes_differ": [], "sat_witness_bad": [],
           "rerun_timeout_at": None}
    for n, row in sorted(new.items()):
        st = row["status"]
        if st == "TIMEOUT":
            rep["rerun_timeout_at"] = n
            continue
        rep["rerun_rows"] += 1
        rep["rerun_max_n_exact"] = n
        v = int(row["r"])
        if n in orig and int(orig[n]["r"]) != v:
            rep["value_mismatch_vs_orig"].append((n, v, orig[n]["r"]))
        if b.get(n) != v:
            rep["value_mismatch_vs_oeis"].append((n, v, b.get(n)))
        if n in orig and orig[n]["status"] != st:
            rep["status_mismatch"].append((n, st, orig[n]["status"]))
        if st == "UNSAT" and n in orig and orig[n]["status"] == "UNSAT":
            if orig[n]["nodes"] == row["nodes"]:
                rep["unsat_nodes_equal"] += 1
            else:
                rep["unsat_nodes_differ"].append((n, row["nodes"], orig[n]["nodes"]))
        if st == "SAT":
            w = [int(t) for t in row["witness"].split()]
            if len(set(w)) != v or not kfree(w, k) or w[0] != 1 or w[-1] != n:
                rep["sat_witness_bad"].append(n)
    # brute force
    bpath = os.path.join(OUT, "brute_k%d%s.csv" % (k, "_long" if k == 3 else ""))
    brute = raw(bpath)
    rep["brute_max_n"] = max(brute)
    rep["brute_value_mismatch_vs_oeis"] = [(n, row["r"], b.get(n)) for n, row in brute.items() if int(row["r"]) != b.get(n)]
    rep["brute_value_mismatch_vs_solver_orig"] = [(n, row["r"], orig[n]["r"]) for n, row in brute.items()
                                                  if n in orig and int(row["r"]) != int(orig[n]["r"])]
    report[str(k)] = rep

# also re-verify every SAT witness of the ORIGINAL raw CSVs here (independent of verify_exact.py)
orig_witness_bad = {}
for k in (3, 4, 5):
    bad = []
    nsat = 0
    for n, row in raw(os.path.join(RES, "k%d_exact_raw.csv" % k)).items():
        if row["status"] == "SAT":
            nsat += 1
            w = [int(t) for t in row["witness"].split()]
            if len(set(w)) != int(row["r"]) or not kfree(w, k) or min(w) < 1 or max(w) > n:
                bad.append(n)
    orig_witness_bad[str(k)] = {"n_sat": nsat, "bad": bad}
report["original_sat_witness_recheck"] = orig_witness_bad

# max-set counts: brute (k=3) vs A262347 vs k3_maxsets.csv
a = bfile("b262347.txt")
ms = {int(r["n"]): r for r in csv.DictReader(open(os.path.join(RES, "k3_maxsets.csv")))}
brute3 = raw(os.path.join(OUT, "brute_k3_long.csv"))
cm = {"compared": 0, "mismatch_vs_A262347": [], "mismatch_vs_csv": []}
for n, row in brute3.items():
    ns = int(row["nsets"])
    if ns < 0:
        continue
    cm["compared"] += 1
    if a.get(n) != ns:
        cm["mismatch_vs_A262347"].append((n, ns, a.get(n)))
    if n in ms:
        t = (int(ms[n]["nsets"]), int(ms[n]["norbits"]), int(ms[n]["nselfsym"]))
        u = (ns, int(row["norbits"]), int(row["nselfsym"]))
        if t != u:
            cm["mismatch_vs_csv"].append((n, u, t))
cm["max_n"] = max(n for n, row in brute3.items() if int(row["nsets"]) >= 0)
report["maxset_counts_k3_brute"] = cm
# k=4,5 brute counts have no OEIS reference here; just record them
for k in (4, 5):
    br = raw(os.path.join(OUT, "brute_k%d.csv" % k))
    report["maxset_counts_k%d_brute_head" % k] = [(n, int(r["nsets"]), int(r["norbits"])) for n, r in sorted(br.items())
                                                  if int(r["nsets"]) >= 0][:50]
# internal consistency of the original count table: norbits == (nsets + nselfsym)/2
report["count_table_orbit_identity_fails"] = [n for n, r in ms.items()
                                               if int(r["nsets"]) >= 0 and 2 * int(r["norbits"]) != int(r["nsets"]) + int(r["nselfsym"])]
# k=6 increments (notes claim 'all four b-files')
b6 = bfile(BF[6])
report["k6_increments_ok"] = all(b6[n + 1] - b6[n] in (0, 1) for n in range(1, max(b6)))
b3 = bfile(BF[3])
report["k3_increments_ok_including_0"] = all(b3[n + 1] - b3[n] in (0, 1) for n in range(0, max(b3)))
json.dump(report, open(os.path.join(OUT, "compare_exact.json"), "w"), indent=1)
print(json.dumps(report, indent=1)[:6000])
