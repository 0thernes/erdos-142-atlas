# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader lab-other), 2026-12-01 PT.
# Own code; pure standard library; no code of any other team is run. Paths are project-relative (root = parents[2]).
import os
# d2lo_checks.py - independent exact checks for the D2LO delta reader (written by claude-sonnet-5-5, 2026-12-01 PT)
# Pure standard library. Reads only OEIS b-files already stored in erdos142-opus-computation/data/oeis
# and the delta JSON data files of the other teams (read-only). Never runs another team's code.
import json, math, hashlib, sys, os
from fractions import Fraction
from math import ceil

import pathlib
R = str(pathlib.Path(__file__).resolve().parents[2])
OE = os.path.join(R, "erdos142-opus-computation", "data", "oeis")
out = {}


def bfile(name):
    d = {}
    for line in open(os.path.join(OE, name), encoding="utf-8"):
        p = line.split()
        if len(p) >= 2 and p[0].lstrip("-").isdigit():
            d[int(p[0])] = int(p[1])
    return d


r3, r4, r5 = bfile("b003002.txt"), bfile("b003003.txt"), bfile("b003004.txt")
out["bfile_ranges"] = {"r3": [min(r3), max(r3)], "r4": [min(r4), max(r4)], "r5": [min(r5), max(r5)]}
out["r3_100_123_150_211"] = [r3[100], r3[123], r3[150], r3[211]]
out["r5_94"] = r5[94]


# ---- C1: finite-range necessary checks (f_{k,D}(n) = r_k(n) when n <= (k-1)D+1) ----
def range_check(k, rtab, D, p, q, C, name):
    top = min((k - 1) * D + 1, max(rtab))
    bad = [(n, rtab[n]) for n in range(1, top + 1) if q * rtab[n] > p * n + C]
    eq = [n for n in range(1, top + 1) if q * rtab[n] == p * n + C]
    return {"name": name, "n_range": [1, top], "violations_upper": bad, "equality_n": eq[:6]}


chk = []
chk.append(range_check(3, r3, 12, 56, 177, 632, "k3 D12 177f<=56n+632"))
chk.append(range_check(3, r3, 13, 6, 19, 68, "k3 D13 19f<=6n+68"))
chk.append(range_check(3, r3, 19, 8, 27, 104, "k3 D19 27f<=8n+104"))
chk.append(range_check(3, r3, 27, 2, 7, 30, "k3 D27 7f<=2n+30"))
chk.append(range_check(3, r3, 28, 8, 29, 136, "k3 D28 29f<=8n+136"))
chk.append(range_check(3, r3, 29, 10, 37, 182, "k3 D29 37f<=10n+182"))
chk.append(range_check(3, r3, 37, 10, 39, 214, "k3 D37 39f<=10n+214"))
chk.append(range_check(3, r3, 39, 3, 13, 85, "k3 D39 13f<=3n+85"))
chk.append(range_check(3, r3, 51, 3, 13, 85, "k3 D51 13f<=3n+85"))
chk.append(range_check(3, r3, 52, 11, 48, 317, "k3 D52 48f<=11n+317"))
chk.append(range_check(4, r4, 22, 16, 39, 236, "k4 D22 39f<=16n+236"))
chk.append(range_check(4, r4, 22, 23, 55, 318, "k4 D22 55f<=23n+318"))
for D in (23, 26):
    chk.append(range_check(4, r4, D, 11, 27, 166, "k4 D%d 27f<=11n+166" % D))
chk.append(range_check(5, r5, 7, 16, 25, 96, "k5 D7 25f<=16n+96"))
chk.append(range_check(5, r5, 24, 16, 25, 96, "k5 D24 25f<=16n+96"))
chk.append(range_check(5, r5, 25, 5, 8, 42, "k5 D25 8f<=5n+42"))
out["range_checks"] = chk


def lower_check(k, rtab, D, p, q, name):
    top = min((k - 1) * D + 1, max(rtab))
    bad = [(n, rtab[n]) for n in range(1, top + 1) if rtab[n] < ceil(Fraction(p * n, q))]
    return {"name": name, "n_range": [1, top], "violations_lower": bad}


out["lower_checks"] = [lower_check(4, r4, 22, 16, 39, "k4 D22 ceil(16n/39)"),
                       lower_check(4, r4, 23, 11, 27, "k4 D23 ceil(11n/27)"),
                       lower_check(4, r4, 26, 11, 27, "k4 D26 ceil(11n/27)"),
                       lower_check(3, r3, 51, 3, 13, "k3 D51 ceil(3n/13)"),
                       lower_check(3, r3, 27, 2, 7, "k3 D27 ceil(2n/7)"),
                       lower_check(5, r5, 24, 16, 25, "k5 D24 ceil(16n/25)")]


# ---- C2: cyclic witnesses ----
def cyc_first_bad(occ, P, k, maxstep):
    S = set(x % P for x in occ)
    for d in range(1, maxstep + 1):
        for a in S:
            if all(((a + i * d) % P) in S for i in range(k)):
                return d
    return None


def word_occ(w):
    return [i for i, ch in enumerate(w) if ch == "1"]


wit = []


def addw(name, occ, P, k, ok_through, expect_first=None):
    S = sorted(set(occ))
    fb = cyc_first_bad(S, P, k, 3 * P)
    wit.append({"name": name, "period": P, "weight": len(S), "density": str(Fraction(len(S), P)),
                "first_bad_step": fb, "ok_through": ok_through,
                "pass": (fb is None or fb > ok_through) and (expect_first is None or fb == expect_first)})


addw("k3 D51 period52", [0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43], 52, 3, 51, 52)
addw("k3 D64 period65", [0, 3, 11, 12, 16, 23, 27, 28, 36, 39, 41, 47, 57, 63], 65, 3, 64, 65)
addw("k3 D28 period29", [0, 1, 3, 4, 9, 10, 12, 13], 29, 3, 28)
addw("k3 D27 period28", [0, 1, 3, 4, 9, 10, 12, 13], 28, 3, 27)
addw("k3 D26 period27", [5, 7, 8, 10, 14, 19, 25, 26], 27, 3, 26, 27)
addw("k5 D24 period25", word_occ("1110110101111011110001001"), 25, 5, 24, 25)
addw("k5 D26 period27", word_occ("011001010111001101100110110"), 27, 5, 26, 27)
addw("k4 D26 period27", word_occ("111011011100000101010000000"), 27, 4, 26, 27)
w78 = "110010110100101011001000001101100101001101100000100110101001011010011000000000"
addw("k4 D22 period78", word_occ(w78), 78, 4, 22, 23)
out["w78_len"] = len(w78)
out["witnesses"] = wit


# ---- C3/C4: short intervals, opposite regime, ECOSYSTEM rows ----
def maxfree(N, k):
    edges = []
    for d in range(1, (N - 1) // (k - 1) + 1):
        for a in range(0, N - (k - 1) * d):
            edges.append(sum(1 << (a + i * d) for i in range(k)))
    best, cnt, free = 0, 0, 0
    for m in range(1 << N):
        ok = True
        for e in edges:
            if m & e == e:
                ok = False
                break
        if ok:
            free += 1
            c = bin(m).count("1")
            if c > best:
                best, cnt = c, 1
            elif c == best:
                cnt += 1
    return best, cnt, free


rows = []
for (N, k) in [(7, 4), (9, 5), (11, 6), (15, 8)]:
    b, c, f = maxfree(N, k)
    rows.append({"N": N, "k": k, "all": 1 << N, "free": f, "max": b, "maximizers": c})
out["ecosystem_rows"] = rows
out["ecosystem_total_subsets"] = sum(r["all"] for r in rows)
fm = []
for k in range(3, 9):
    for N in range(k, min(2 * k - 1, 13) + 1):
        b, _, _ = maxfree(N, k)
        pred = N - 2 if (N == 2 * k - 1 and k % 2 == 0) else N - 1
        fm.append((k, N, b, pred, b == pred))
out["opposite_regime"] = {"all_match": all(x[4] for x in fm), "cases": len(fm),
                          "mismatch": [x for x in fm if not x[4]]}

# ---- C5: beta ladder fits, drops, doubling ----
beta = {}


def setb(a, b, v):
    for D in range(a, b + 1):
        beta[D] = v


setb(1, 2, Fraction(2, 3)); setb(3, 3, Fraction(1, 2)); setb(4, 8, Fraction(4, 9)); setb(9, 9, Fraction(2, 5))
setb(10, 10, Fraction(4, 11)); setb(11, 11, Fraction(1, 3)); setb(12, 12, Fraction(56, 177))
setb(13, 18, Fraction(6, 19)); setb(19, 26, Fraction(8, 27)); setb(27, 27, Fraction(2, 7))
setb(28, 28, Fraction(8, 29)); setb(29, 36, Fraction(10, 37)); setb(37, 38, Fraction(10, 39))
setb(39, 51, Fraction(3, 13))
Ds = list(range(2, 52))
G = [math.log(1 / float(beta[D])) for D in Ds]


def fit(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    b = sxy / sxx
    a = my - b * mx
    ss = sum((y - my) ** 2 for y in ys)
    res = sum((y - (a + b * x)) ** 2 for x, y in zip(xs, ys))
    return [round(b, 4), round(a, 4), round(1 - res / ss, 4)]


out["fits"] = {"G_vs_sqrt_logD": fit([math.sqrt(math.log(D)) for D in Ds], G),
               "G_vs_logD": fit([math.log(D) for D in Ds], G),
               "G_vs_loglogD": fit([math.log(math.log(D)) for D in Ds], G), "n": len(Ds)}
drops = [D for D in range(2, 52) if beta[D] < beta[D - 1]]
out["strict_drops_D2_51"] = drops
out["strict_drop_count"] = len(drops)
dd = {}
lo65, up52 = Fraction(14, 65), Fraction(11, 48)
for D in (19, 26, 27, 28, 29, 32):
    if 2 * D <= 51:
        dd[D] = [str(beta[2 * D] / beta[D])] * 2
    else:
        dd[D] = [str(lo65 / beta[D]), str(up52 / beta[D])]
out["doubling"] = dd

# ---- C6: delta JSON data internal checks ----
L = os.path.join(R, "lab")
wj = json.load(open(os.path.join(L, "atlas_review_20261130", "words-28-8-29.json"), encoding="utf-8"))
out["words28"] = {"sum_level_counts": sum(wj["level_counts"]), "total_claimed": wj["total"],
                  "levels": len(wj["level_counts"]), "last_nonempty_claimed": wj["last_nonempty"],
                  "max_score": wj["max_score"],
                  "witness_len": wj["witness_length_and_sites"][0],
                  "witness_ones": len(wj["witness_length_and_sites"][1]),
                  "witness_score": 29 * len(wj["witness_length_and_sites"][1]) - 8 * wj["witness_length_and_sites"][0]}
S = set(wj["witness_length_and_sites"][1])
bad = [(a, d) for d in range(1, 29) for a in S if a + d in S and a + 2 * d in S]
out["words28"]["witness_3ap_steps_le_28"] = bad
ck = json.load(open(os.path.join(L, "cutoff23-26", "certificates.json"), encoding="utf-8"))
out["cutoff23_26_totals"] = {"visits": sum(c["visits"] for c in ck), "leaves": sum(c["leaves"] for c in ck),
                              "checkpoints": [c["checkpoints"] for c in ck]}
neon = open(os.path.join(L, "cutoff22-23-55", "neon.txt"), "rb").read()
out["neon_txt_sha256_as_is"] = hashlib.sha256(neon).hexdigest()
out["neon_txt_sha256_lf"] = hashlib.sha256(neon.replace(b"\r\n", b"\n")).hexdigest()
out["neon_txt_sha256_lf_final_newline"] = hashlib.sha256(neon.replace(b"\r\n", b"\n").rstrip(b"\n") + b"\n").hexdigest()
w211 = json.load(open(os.path.join(L, "witness211", "N212_K43_witness.json"), encoding="utf-8"))
A = sorted(w211["A"])
Sset = set(A)
out["witness211"] = {"size": len(A), "min": A[0], "max": A[-1],
                     "three_aps": [(a, d) for d in range(1, 106) for a in A if a + d in Sset and a + 2 * d in Sset],
                     "r3_211_oeis": r3[211]}

# ---- C7: ratio-note exponent arithmetic ----
out["ratio_thresholds"] = {str(m): math.ceil(math.log2(m)) for m in (65, 513, 4097)}
out["ratio_density_inverse"] = {"m65": 65 - 3, "m4097": 4097 - 3}

json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "d2lo_checks_result.json"), "w"), indent=1, default=str)
print(json.dumps(out, indent=1, default=str)[:14000])
