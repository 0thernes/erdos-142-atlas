"""structure.py -- structural checks on exact r_k(N) data (Task 5).

Uses the OEIS b-files (k=3: n<=211, k=4: n<=142, k=5: n<=115); the portion
re-derived independently by rk_exact.exe is stated in results/exact_summary.json.
Checks:
  * increments r(N+1)-r(N) in {0,1}; chain r_3 <= r_4 <= r_5 <= r_6
  * subadditivity r(m+n) <= r(m)+r(n) for ALL pairs; slack histogram; tight splits
  * r(2N) vs 2 r(N);   r(3N-1) >= 2 r(N) (two copies at distance 2N-1)
  * Szekeres values r((3^n+1)/2) vs 2^n
  * density r(N)/N: upticks, plateau structure, monotonicity of jump densities
  * number of maximum 3-AP-free sets and reflection orbits (from rk_exact count mode)
Usage: py -3.12 -I src/structure.py
"""
import csv
import json
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RES = os.path.join(ROOT, "results")
OEIS = os.path.join(ROOT, "data", "oeis")


def read_bfile(path):
    vals = {}
    with open(path) as fh:
        for line in fh:
            if line.strip():
                a, b = line.split()
                vals[int(a)] = int(b)
    vals[0] = 0
    return vals


def checks_for(k, r):
    nmax = max(r)
    out = {"k": k, "nmax": nmax}
    inc = [r[n + 1] - r[n] for n in range(0, nmax)]
    out["increments_in_{0,1}"] = all(d in (0, 1) for d in inc)
    # subadditivity
    viol = []
    slack = Counter()
    tight = {}
    for N in range(2, nmax + 1):
        t = []
        for m in range(1, N // 2 + 1):
            s = r[m] + r[N - m] - r[N]
            if s < 0:
                viol.append((m, N - m))
            slack[s] += 1
            if s == 0:
                t.append(m)
        tight[N] = t
    out["subadditivity_pairs_checked"] = sum(slack.values())
    out["subadditivity_violations"] = viol
    out["slack_histogram"] = dict(sorted(slack.items()))
    out["N_with_nontrivial_tight_split_(m>=2)"] = [N for N, t in tight.items() if any(m >= 2 for m in t)][:400]
    out["N_whose_only_tight_split_is_m=1"] = [N for N, t in tight.items() if t == [1]][:400]
    # PRE-decidable: r(N)=r(N-1) forced by subadditivity alone
    pre = []
    for N in range(2, nmax + 1):
        T = r[N - 1] + 1
        if any(r[a] + r[N - a] < T for a in range(1, N)):
            pre.append(N)
    out["N_where_subadditivity_alone_forces_r(N)=r(N-1)"] = pre
    # r(2N) vs 2 r(N)
    dbl = []
    for N in range(1, nmax // 2 + 1):
        dbl.append({"N": N, "r(N)": r[N], "r(2N)": r[2 * N], "2r(N)-r(2N)": 2 * r[N] - r[2 * N],
                    "ratio": r[2 * N] / (2 * r[N])})
    out["r(2N)_eq_2r(N)_at"] = [d["N"] for d in dbl if d["2r(N)-r(2N)"] == 0]
    out["max_2r(N)-r(2N)"] = max(d["2r(N)-r(2N)"] for d in dbl)
    out["doubling_table_head"] = dbl[:12]
    out["doubling_table_tail"] = dbl[-6:]
    if k == 3:
        trip = []
        for N in range(1, (nmax + 1) // 3 + 1):
            M = 3 * N - 1
            if M <= nmax:
                trip.append({"N": N, "r(3N-1)": r[M], "2r(N)": 2 * r[N], "excess": r[M] - 2 * r[N]})
        out["r(3N-1)>=2r(N)_holds"] = all(t["excess"] >= 0 for t in trip)
        out["r(3N-1)=2r(N)_at"] = [t["N"] for t in trip if t["excess"] == 0]
        sz = []
        n = 1
        while (3 ** n + 1) // 2 <= nmax:
            N = (3 ** n + 1) // 2
            sz.append({"n": n, "N": N, "r3(N)": r[N], "2^n": 2 ** n, "equal": r[N] == 2 ** n})
            n += 1
        out["szekeres_values"] = sz
        out["szekeres_next_unknown_N"] = (3 ** n + 1) // 2
    if k == 5:
        # prime k: integers whose base-k digits avoid k-1 form a k-AP-free set; in [0, (k-2)(k^n-1)/(k-1)]
        # it has (k-1)^n elements, i.e. N_n = (k-2)(k^n-1)/(k-1)+1 = (3*5^n+1)/4 for k=5.
        sz = []
        n = 1
        while (3 * 5 ** n + 1) // 4 <= nmax:
            N = (3 * 5 ** n + 1) // 4
            sz.append({"n": n, "N": N, "r5(N)": r[N], "4^n": 4 ** n, "equal": r[N] == 4 ** n})
            n += 1
        out["base5_digit_analogue_values"] = sz
        out["base5_digit_analogue_next_unknown_N"] = (3 * 5 ** n + 1) // 4
    # density structure
    dens = {N: r[N] / N for N in range(1, nmax + 1)}
    upt = [N for N in range(2, nmax + 1) if dens[N] > dens[N - 1]]
    jumps = [N for N in range(1, nmax + 1) if r[N] > r[N - 1]]
    jset = set(j for j in jumps if j >= 2)
    out["density_upticks_are_exactly_the_jump_points"] = set(upt) == jset
    out["jump_points_without_uptick"] = sorted(jset - set(upt))
    out["upticks_without_jump"] = sorted(set(upt) - jset)
    jd = [(j, r[j], r[j] / j) for j in jumps]
    nonmono = [(j, rr, round(d, 6)) for (j, rr, d), (j0, rr0, d0) in zip(jd[1:], jd[:-1]) if d > d0]
    out["jump_point_density_increases_(j, r, r/j)"] = nonmono
    plateaus = []
    start = 1
    for N in range(2, nmax + 2):
        if N > nmax or r[N] != r[start]:
            plateaus.append((start, N - 1, r[start]))
            start = N
    longest = sorted(plateaus, key=lambda p: p[1] - p[0], reverse=True)[:8]
    out["longest_plateaus_(start,end,r)"] = longest
    rec_lo = []
    m = 2.0
    for N in range(1, nmax + 1):
        if dens[N] < m:
            m = dens[N]
            rec_lo.append(N)
    out["n_density_record_lows"] = len(rec_lo)
    out["density_record_lows_tail"] = rec_lo[-10:]
    return out


def main():
    data = {}
    for k, fn in ((3, "b003002.txt"), (4, "b003003.txt"), (5, "b003004.txt"), (6, "b003005.txt")):
        data[k] = read_bfile(os.path.join(OEIS, fn))
    res = {}
    for k in (3, 4, 5):
        res[str(k)] = checks_for(k, data[k])
    # chain r3 <= r4 <= r5 <= r6 on the common range
    common = min(max(v) for v in data.values())
    chain = all(data[3][n] <= data[4][n] <= data[5][n] <= data[6][n] for n in range(1, common + 1))
    res["chain_r3<=r4<=r5<=r6_up_to"] = common if chain else "VIOLATED"
    ratios = []
    for n in (20, 40, 60, 80, 100, 115):
        ratios.append({"N": n, "r3/r4": data[3][n] / data[4][n], "r4/r5": data[4][n] / data[5][n],
                       "r5/r6": data[5][n] / data[6][n]})
    res["adjacent_ratios"] = ratios
    # maximum-set counts from rk_exact count mode
    cpaths = [os.path.join(RES, f) for f in ("k3_maxsets_raw.csv", "k3_maxsets_raw_part2.csv")]
    if os.path.exists(cpaths[0]):
        rows = []
        seen = set()
        for cpath in cpaths:
            if not os.path.exists(cpath):
                continue
            with open(cpath) as fh:
                for line in fh:
                    if line.startswith("COUNT,") and not line.startswith("COUNT,k"):
                        p = line.rstrip("\n").split(",", 10)
                        if p[7] == "TIMEOUT":
                            res.setdefault("maxsets_timeouts_at_n", []).append(int(p[2]))
                            continue
                        if int(p[2]) in seen:
                            continue
                        seen.add(int(p[2]))
                        rows.append({"n": int(p[2]), "r": int(p[3]), "nsets": int(p[4]), "norbits": int(p[5]),
                                     "nselfsym": int(p[6]), "status": p[7], "nodes": int(p[8]), "seconds": float(p[9]),
                                     "representatives": p[10] if len(p) > 10 else ""})
        rows.sort(key=lambda x: x["n"])
        ok = [x for x in rows if x["status"] == "OK"]
        a262347 = read_bfile(os.path.join(OEIS, "b262347.txt"))
        for x in rows:
            x["oeis_A262347"] = a262347.get(x["n"], "")
        mism = [(x["n"], x["nsets"], x["oeis_A262347"]) for x in ok
                if x["oeis_A262347"] != "" and x["nsets"] != x["oeis_A262347"]]
        res["maxsets_vs_A262347"] = {"compared": sum(1 for x in ok if x["oeis_A262347"] != ""),
                                     "mismatches": mism, "A262347_max_n": max(a262347)}
        res["maxsets"] = {
            "n_range": [ok[0]["n"], ok[-1]["n"]] if ok else None,
            "unique_up_to_reflection_(norbits==1)": [x["n"] for x in ok if x["norbits"] == 1],
            "unique_set_(nsets==1)": [x["n"] for x in ok if x["nsets"] == 1],
            "max_norbits": max((x["norbits"], x["n"]) for x in ok) if ok else None,
            "nsets_sequence": [x["nsets"] for x in ok],
            "norbits_sequence": [x["norbits"] for x in ok],
            "status_problems": [x for x in rows if x["status"] != "OK"],
        }
        with open(os.path.join(RES, "k3_maxsets.csv"), "w", newline="") as fh:
            w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
            w.writeheader()
            w.writerows(rows)
    with open(os.path.join(RES, "structure_checks.json"), "w") as fh:
        json.dump(res, fh, indent=1, default=str)
    print(json.dumps(res, indent=1, default=str)[:5000])


if __name__ == "__main__":
    main()
