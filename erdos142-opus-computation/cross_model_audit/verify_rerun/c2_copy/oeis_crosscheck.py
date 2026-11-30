"""Cross-check Codex outputs against OEIS b-files (downloaded 2026-11-29).

Run:  py -3.12 -I oeis_crosscheck.py --codex-half <half_extension.json>
          --codex-cert <certificates.json> --oeis <folder> --mine <results_half_extension_independent.json>
          --out results_oeis_crosscheck.json
Checks
  * r_k(m), r_k(2m) in half_extension.json  vs A003002 (k=3), A003003 (k=4), A003004 (k=5)
  * Codex optimal_left_count (k=3)          vs A262347 (number of maximum 3-AP-free subsets)
  * my global-optimum counts for [2m] (k=3) vs A262347
  * window-graph vertices/edges             vs A051013 (k=3), A066369 (k=4), own count (k=5)
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def load_bfile(path):
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0].isdigit():
            out[int(parts[0])] = int(parts[1])
    return out


def count_free(k, n):
    sys.setrecursionlimit(10000)
    c = [0]

    def rec(pos, mask):
        if pos == n:
            c[0] += 1
            return
        rec(pos + 1, mask)
        for d in range(1, pos // (k - 1) + 1):
            if all((mask >> (pos - j * d)) & 1 for j in range(1, k)):
                return
        rec(pos + 1, mask | (1 << pos))

    rec(0, 0)
    return c[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--codex-half", type=Path, required=True)
    ap.add_argument("--codex-cert", type=Path, required=True)
    ap.add_argument("--oeis", type=Path, required=True)
    ap.add_argument("--mine", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    a = ap.parse_args()
    r = {3: load_bfile(a.oeis / "b003002.txt"), 4: load_bfile(a.oeis / "b003003.txt"),
         5: load_bfile(a.oeis / "b003004.txt")}
    a262347 = load_bfile(a.oeis / "b262347.txt")
    I = {3: load_bfile(a.oeis / "b051013.txt"), 4: load_bfile(a.oeis / "b066369.txt")}
    half = json.loads(a.codex_half.read_text(encoding="utf-8"))
    mine = json.loads(a.mine.read_text(encoding="utf-8"))
    cert = json.loads(a.codex_cert.read_text(encoding="utf-8"))
    res = {"r_values_checked": 0, "r_mismatches": [], "A262347_codex_checked": 0,
           "A262347_codex_mismatches": [], "A262347_mine_checked": 0, "A262347_mine_mismatches": [],
           "graph_counts_checked": 0, "graph_count_mismatches": [], "k5_counts_source": "own enumeration (no OEIS entry found by search)"}
    for row in half:
        k, m = row["k"], row["m"]
        for n, val in ((m, row["half_optimum"]), (2 * m, row["full_optimum"])):
            res["r_values_checked"] += 1
            if r[k].get(n) != val:
                res["r_mismatches"].append((k, n, val, r[k].get(n)))
        if k == 3:
            res["A262347_codex_checked"] += 1
            if a262347.get(m) != row["optimal_left_count"]:
                res["A262347_codex_mismatches"].append((m, row["optimal_left_count"], a262347.get(m)))
    for row in mine:
        if row["k"] == 3:
            res["A262347_mine_checked"] += 1
            if a262347.get(2 * row["m"]) != row["global_optimum_count"]:
                res["A262347_mine_mismatches"].append((2 * row["m"], row["global_optimum_count"]))
    k5 = {}
    for c in cert:
        k, D = c["k"], c["cutoff"]
        W, L = (k - 1) * D, (k - 1) * D + 1
        if k in I:
            ref_v, ref_e = I[k].get(W), I[k].get(L)
        else:
            if W not in k5:
                k5[W] = count_free(5, W)
            if L not in k5:
                k5[L] = count_free(5, L)
            ref_v, ref_e = k5[W], k5[L]
        res["graph_counts_checked"] += 1
        if (c["vertices"], c["edges"]) != (ref_v, ref_e):
            res["graph_count_mismatches"].append((k, D, c["vertices"], c["edges"], ref_v, ref_e))
    print(json.dumps(res, indent=1))
    a.out.write_text(json.dumps(res, indent=1) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
