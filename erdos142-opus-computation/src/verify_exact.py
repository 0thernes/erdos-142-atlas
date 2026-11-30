"""verify_exact.py -- independent checks of the C solver output against OEIS.

Reads results/k{3,4,5}_exact_raw.csv written by rk_exact.exe, then
  * re-verifies every SAT witness in pure Python (size and k-AP-freeness),
  * checks r(n) - r(n-1) in {0,1} and r(n) = n for n < k,
  * compares every computed r_k(n) with the OEIS b-file (A003002/3/4),
  * re-derives each PRE shortcut (r(a)+r(n-a) < r(n-1)+1 for some a),
and writes results/exact_values.csv and results/exact_summary.json.
Usage: py -3.12 -I src/verify_exact.py   (run from the work folder)
"""
import csv
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RES = os.path.join(ROOT, "results")
OEIS = os.path.join(ROOT, "data", "oeis")
BFILE = {3: "b003002.txt", 4: "b003003.txt", 5: "b003004.txt", 6: "b003005.txt"}


def read_bfile(path):
    vals = {}
    with open(path, "r", encoding="ascii") as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            a, b = line.split()
            vals[int(a)] = int(b)
    return vals


def kfree(elems, k):
    s = set(elems)
    el = sorted(s)
    for i in range(len(el)):
        for j in range(i + 1, len(el)):
            d = el[j] - el[i]
            if all(el[i] + t * d in s for t in range(2, k)):
                return False
    return True


def main():
    summary = {"oeis_max_n": {}, "per_k": {}}
    for k, fn in BFILE.items():
        b = read_bfile(os.path.join(OEIS, fn))
        summary["oeis_max_n"]["A00300%d" % (k - 1)] = max(b)
    rows_out = []
    for k in (3, 4, 5):
        path = os.path.join(RES, "k%d_exact_raw.csv" % k)
        if not os.path.exists(path):
            continue
        b = read_bfile(os.path.join(OEIS, BFILE[k]))
        r = {0: 0}
        problems = []
        stats = {"BASE": 0, "PRE": 0, "SAT": 0, "UNSAT": 0, "TIMEOUT": 0}
        total_nodes = 0
        total_sec = 0.0
        hardest = (0, -1)
        with open(path, newline="") as fh:
            for row in csv.DictReader(fh):
                n = int(row["n"])
                st = row["status"]
                stats[st] = stats.get(st, 0) + 1
                if st == "TIMEOUT":
                    continue
                val = int(row["r"])
                nodes = int(row["nodes"])
                sec = float(row["seconds"])
                total_nodes += nodes
                total_sec += sec
                if sec > hardest[1]:
                    hardest = (n, sec)
                r[n] = val
                if n < k and val != n:
                    problems.append("n=%d base value wrong" % n)
                if n - 1 in r and val - r[n - 1] not in (0, 1):
                    problems.append("n=%d jump %d" % (n, val - r[n - 1]))
                if st == "SAT":
                    w = [int(t) for t in row["witness"].split()]
                    if len(w) != val or len(set(w)) != val or min(w) < 1 or max(w) > n:
                        problems.append("n=%d witness size/range" % n)
                    if not kfree(w, k):
                        problems.append("n=%d witness contains a %d-AP" % (n, k))
                    if w[0] != 1 or w[-1] != n:
                        problems.append("n=%d witness does not use both endpoints" % n)
                if st == "PRE":
                    T = r[n - 1] + 1
                    if not any(r[a] + r[n - a] < T for a in range(1, n)):
                        problems.append("n=%d PRE shortcut not reproducible" % n)
                oe = b.get(n)
                match = (oe == val) if oe is not None else None
                if match is False:
                    problems.append("n=%d mismatch: computed %d, OEIS %d" % (n, val, oe))
                rows_out.append({"k": k, "n": n, "r_computed": val, "status": st,
                                 "nodes": nodes, "seconds": sec,
                                 "r_oeis": "" if oe is None else oe,
                                 "matches_oeis": "" if match is None else int(match),
                                 "witness": row["witness"]})
        nmax = max(n for n in r if n > 0) if len(r) > 1 else 0
        # search-cost growth: least squares of ln(nodes) on n over UNSAT rows in the top half
        import math
        pts = [(row["n"], math.log(row["nodes"])) for row in rows_out
               if row["k"] == k and row["status"] == "UNSAT" and row["nodes"] > 0 and row["n"] >= nmax // 2]
        growth = None
        if len(pts) >= 5:
            mx = sum(p[0] for p in pts) / len(pts)
            my = sum(p[1] for p in pts) / len(pts)
            sxx = sum((p[0] - mx) ** 2 for p in pts)
            sxy = sum((p[0] - mx) * (p[1] - my) for p in pts)
            slope = sxy / sxx
            growth = {"n_from": min(p[0] for p in pts), "n_to": max(p[0] for p in pts), "points": len(pts),
                      "nodes_growth_factor_per_unit_n": math.exp(slope),
                      "nodes_doubling_every_n": math.log(2) / slope if slope > 0 else None}
        summary["per_k"].setdefault(str(k), {})
        summary["per_k"][str(k)] = {
            "unsat_cost_growth": growth,
            "max_n_computed": nmax,
            "status_counts": stats,
            "total_nodes": total_nodes,
            "total_seconds_reported": round(total_sec, 3),
            "hardest_n": hardest[0], "hardest_seconds": hardest[1],
            "oeis_max_n": max(b),
            "n_compared_with_oeis": sum(1 for n in r if n > 0 and n in b),
            "discrepancies": [p for p in problems if "mismatch" in p],
            "other_problems": [p for p in problems if "mismatch" not in p],
        }
    with open(os.path.join(RES, "exact_values.csv"), "w", newline="") as fh:
        wr = csv.DictWriter(fh, fieldnames=["k", "n", "r_computed", "status", "nodes", "seconds",
                                            "r_oeis", "matches_oeis", "witness"])
        wr.writeheader()
        for row in rows_out:
            wr.writerow(row)
    with open(os.path.join(RES, "exact_summary.json"), "w") as fh:
        json.dump(summary, fh, indent=2)
    print(json.dumps(summary, indent=2))
    bad = any(v["discrepancies"] or v["other_problems"] for v in summary["per_k"].values())
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
