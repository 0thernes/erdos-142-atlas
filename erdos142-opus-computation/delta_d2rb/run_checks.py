# AI-assisted working code, not peer-reviewed.
# Written for the user by claude-fable-5-2 (delta update, reader "registers-bounds-atlas"), 2026-11-30 PT.
#
# Independent checks of claims added to the other teams' bound register (BOUND_ZOO.csv) and core
# documents between commits d987d4dc2e and 53faf82ac1.  Nothing here runs any other team's code.
# Other teams' numbers and witness words appear below only as DATA to be tested (the source file
# of each is named next to it).  Every check asserts; results go to results.json.
#
# Run from anywhere:  py -3.12 -B run_checks.py [--skip-heavy]
# Needs: Python 3.12 standard library, g++ (already installed), read-only git.

import hashlib
import itertools
import json
import math
import os
import pathlib
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CUT = "53faf82ac127175390d4e1c64de14ea31bdd8516"
SKIP_HEAVY = "--skip-heavy" in sys.argv
RESULTS = {"script": "erdos142-opus-computation/delta_d2rb/run_checks.py", "cut_commit": CUT, "checks": []}
T0 = time.perf_counter()


def record(cid, claim, source, observed, ok, note=""):
    RESULTS["checks"].append({"id": cid, "claim_tested": claim, "claim_source": source,
                              "observed": observed, "pass": bool(ok), "note": note})
    print(("PASS " if ok else "FAIL ") + cid + " :: " + claim[:110])
    sys.stdout.flush()


def sha256_file(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()


# ----------------------------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------------------------
def periodic_hits(occ, period, k, step):
    """Number of starts a in [0, period) with a, a+step, ..., a+(k-1)step all occupied (mod period)."""
    s = set(occ)
    return sum(all(((a + j * step) % period) in s for j in range(k)) for a in range(period))


def first_forbidden_step(occ, period, k, upto):
    for d in range(1, upto + 1):
        if periodic_hits(occ, period, k, d):
            return d
    return None


def word_to_occ(word):
    return [i for i, c in enumerate(word) if c == "1"]


def finite_word_has_ap(word, k, maxstep=None):
    occ = set(word_to_occ(word))
    n = len(word)
    top = (n - 1) // (k - 1)
    if maxstep is not None:
        top = min(top, maxstep)
    for a in occ:
        for d in range(1, top + 1):
            if all((a + j * d) in occ for j in range(k)):
                return True
    return False


def load_bfile(p):
    d = {}
    for line in pathlib.Path(p).read_text(encoding="ascii", errors="replace").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        a, b = line.split()[:2]
        d[int(a)] = int(b)
    return d


def git_show(path):
    out = subprocess.run(["git", "-C", str(ROOT), "show", CUT + ":" + path], capture_output=True, check=True)
    return out.stdout.decode("utf-8")


# ----------------------------------------------------------------------------------------------
# build our own checker
# ----------------------------------------------------------------------------------------------
build = pathlib.Path(tempfile.mkdtemp(prefix="d2rb_build_"))
exe = build / "prefix_check.exe"
gxx = subprocess.run(["g++", "--version"], capture_output=True, text=True).stdout.splitlines()[0]
subprocess.run(["g++", "-O2", "-std=c++17", str(HERE / "prefix_check.cpp"), "-o", str(exe)], check=True)
RESULTS["toolchain"] = {"python": sys.version.split()[0], "gxx": gxx,
                        "prefix_check_cpp_sha256": sha256_file(HERE / "prefix_check.cpp")}


def prefix(k, D, p, q, mode, max_level=100000, max_states=12000000):
    t = time.perf_counter()
    out = subprocess.run([str(exe), str(k), str(D), str(p), str(q), mode, str(max_level), str(max_states)],
                         capture_output=True, text=True, check=True).stdout
    j = json.loads(out)
    j["wall_seconds"] = round(time.perf_counter() - t, 2)
    return j


def slim(j):
    r = {kk: vv for kk, vv in j.items() if kk != "level_counts"}
    r["level_counts_tail"] = j["level_counts"][-10:]
    r["levels"] = len(j["level_counts"]) - 1
    return r


# ----------------------------------------------------------------------------------------------
# K01-K02  beta_3(27) = 2/7   (register row ASB10; lab/astra_cyclic27/README.md)
# ----------------------------------------------------------------------------------------------
j = prefix(3, 27, 2, 7, "count")
ok = (j["status"] == "UPPER" and j["max_surplus"] == 30 and j["first_empty_level"] == 63
      and j["total_positive_legal_words_incl_empty"] == 79685
      and j["level_counts"][54:64] == [344, 345, 9, 9, 9, 10, 1, 1, 1, 0])
record("K01", "Every word with no 3-AP of step 1..27 has 7*ones - 2*length <= 30 (so beta_3(27) <= 2/7); "
       "79,685 positive legal words incl. the empty word; levels 54..63 = 344,345,9,9,9,10,1,1,1,0",
       "BOUND_ZOO ASB10; lab/astra_cyclic27/README.md", slim(j), ok,
       "own enumeration, exact multiplicities; reproduces the published level counts")

occ28 = [0, 1, 3, 4, 9, 10, 12, 13]
ffs = first_forbidden_step(occ28, 28, 3, 60)
w1 = "0000000000000011011000011011"
w2 = "0000010001100010000010100101"
o1, o2 = word_to_occ(w1), word_to_occ(w2)
ff1, ff2 = first_forbidden_step(o1, 28, 3, 60), first_forbidden_step(o2, 28, 3, 60)
img = sorted((23 * x) % 28 for x in o1)
is_translate = any(sorted((x + t) % 28 for x in img) == sorted(o2) for t in range(28))
same_orbit = any(sorted((x + t) % 28 for x in o1) == sorted(o2) for t in range(28))
ok = (ffs == 28 and ff1 == 28 and ff2 == 28 and len(o1) == 8 and len(o2) == 8 and is_translate and not same_orbit)
record("K02", "Residues {0,1,3,4,9,10,12,13} mod 28 avoid every step 1..27 (density 2/7); the two listed "
       "period-28 words are legal, lie in different translation orbits, and x -> 23x maps one orbit to the other",
       "BOUND_ZOO ASB10; ATLAS 3.3", {"first_forbidden_step": ffs, "word1_first": ff1, "word2_first": ff2,
                                      "mult23_maps_orbit1_to_orbit2": is_translate, "same_translation_orbit": same_orbit}, ok)

# ----------------------------------------------------------------------------------------------
# K03-K05  beta_3(28) = 8/29, beta_3(29..36) = 10/37, beta_3(37..38) = 10/39  (ASB11-ASB13)
# ----------------------------------------------------------------------------------------------
ladder = [
    ("K03", 28, 28, 8, 29, 136, "11000000000000000110110000110"),
    ("K04", 29, 36, 10, 37, 182, "0100010000000001000000110011000001011"),
    ("K05", 37, 38, 10, 39, 214, "000100000001100110000001011010001000000"),
]
for cid, d_lo, d_hi, p, q, hmax, word in ladder:
    j = prefix(3, d_lo, p, q, "dom")
    occ = word_to_occ(word)
    ff = first_forbidden_step(occ, len(word), 3, 3 * len(word))
    ok = (j["status"] == "UPPER" and j["max_surplus"] == hmax and len(word) == q and len(occ) == p and ff == d_hi + 1)
    record(cid, "beta_3(D) = %d/%d for %d <= D <= %d: upper %d*f(n) <= %d*n + %d at D=%d; the listed period-%d word "
           "avoids steps 1..%d" % (p, q, d_lo, d_hi, q, p, hmax, d_lo, q, d_hi),
           "BOUND_ZOO ASB11-ASB13; lab/astra_prefix_crosscheck/README.md, receipt.tsv",
           {"upper": slim(j), "witness_first_forbidden_step": ff, "witness_ones": len(occ)}, ok,
           "upper bound by our own level enumeration with dominance; lower bound by direct cyclic check")

# ----------------------------------------------------------------------------------------------
# K06  beta_3(39..51) = 3/13  (ASB14; lab/astra_prefix_crosscheck/cutoff39.md)
# ----------------------------------------------------------------------------------------------
occ52 = [0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43]
hits = [periodic_hits(occ52, 52, 3, d) for d in range(1, 53)]
sharp = "11011000011011000000000000011011000011011"
sharp_ok = (len(sharp) == 41 and sharp.count("1") == 16 and not finite_word_has_ap(sharp, 3)
            and 13 * 16 - 3 * 41 == 85 and 7 * 16 - 2 * 41 == 30)
if SKIP_HEAVY:
    record("K06", "beta_3(D) = 3/13 for 39 <= D <= 51 (upper part skipped: --skip-heavy)", "BOUND_ZOO ASB14",
           {"lower_hits": hits}, hits == [0] * 51 + [12] and sharp_ok, "upper certificate NOT replayed in this run")
else:
    j = prefix(3, 39, 3, 13, "dom", max_states=30000000)
    ok = (j["status"] == "UPPER" and j["max_surplus"] == 85 and j["first_empty_level"] == 243
          and hits == [0] * 51 + [12] and sharp_ok)
    record("K06", "beta_3(D) = 3/13 for 39 <= D <= 51: 13*f_39(n) <= 3n + 85 for all n (positive words die at "
           "length 243); the 12 residues mod 52 avoid steps 1..51 and fail at 52; the 41-site word attains 85",
           "BOUND_ZOO ASB14; lab/astra_prefix_crosscheck/cutoff39.md",
           {"upper": slim(j), "lower_hits_steps_1_to_52": hits, "sharpness_word_ok": sharp_ok}, ok,
           "own bit-level enumeration (states = last 78 bits, max surplus kept); a third implementation")

# ----------------------------------------------------------------------------------------------
# K07  14/65 <= beta_3(D) for 52 <= D <= 64  (RVB01, NW6B1)
# ----------------------------------------------------------------------------------------------
wa = [0, 1, 7, 8, 17, 18, 21, 22, 31, 32, 38, 39, 51, 53]
wb = [0, 3, 11, 12, 16, 23, 27, 28, 36, 39, 41, 47, 57, 63]
ha = [periodic_hits(wa, 65, 3, d) for d in range(1, 66)]
hb = [periodic_hits(wb, 65, 3, d) for d in range(1, 66)]
ok = ha == [0] * 64 + [14] and hb == [0] * 64 + [14] and F(11, 48) - F(14, 65) == F(43, 3120) and F(11, 48) < F(3, 13)
record("K07", "Two 14-point sets mod 65 avoid every step 1..64, so beta_3(D) >= 14/65 for D <= 64; "
       "11/48 - 14/65 = 43/3120 and 11/48 < 3/13 (the 11/48 upper bound itself is tested in K07U)",
       "BOUND_ZOO RVB01, NW6B1; lab/astra_prefix_crosscheck/cutoff52-lower.md; lab/atlas_review_20261130/cutoff52-witness.json",
       {"witness_a_ok": ha == [0] * 64 + [14], "witness_b_ok": hb == [0] * 64 + [14]}, ok)

# ----------------------------------------------------------------------------------------------
# K08  five-term cutoffs (K5B7, K5B25)
# ----------------------------------------------------------------------------------------------
j7 = prefix(5, 7, 16, 25, "closure")
w25 = "1110110101111011110001001"
o25 = word_to_occ(w25)
ff25 = first_forbidden_step(o25, 25, 5, 60)
sharp19 = "".join("0" if (i + 1) in (5, 10, 15) else "1" for i in range(19))
ok = (j7["status"] == "UPPER" and j7["max_surplus"] == 96 and j7["histories_incl_initial"] == 6110
      and j7["verified_transitions"] == 6174 and len(o25) == 16 and ff25 == 25
      and sharp19.count("1") == 16 and not finite_word_has_ap(sharp19, 5) and 25 * 16 - 16 * 19 == 96)
record("K08a", "beta_5(D) = 16/25 for 7 <= D <= 24: 25*f_{5,7}(n) <= 16n + 96; the period-25 word avoids 5-APs "
       "of steps 1..24; [1,19] minus {5,10,15} attains surplus 96",
       "BOUND_ZOO K5B7; lab/atlas_review_20261130/k5-cutoff7.md",
       {"upper": slim(j7), "witness_first_forbidden_step": ff25}, ok,
       "16/25 is attained, so positive words never die out; the bound comes from a verified label closure "
       "(6,110 histories incl. the initial one, 6,174 transitions, as published)")

j25 = prefix(5, 25, 5, 8, "count", max_states=12000000)
w27 = "011001010111001101100110110"
o27 = word_to_occ(w27)
ff27 = first_forbidden_step(o27, 27, 5, 60)
blk = "1111011110111101111"
w94 = "000000".join([blk] * 4)
ok = (j25["status"] == "UPPER" and j25["max_surplus"] == 42 and j25["first_empty_level"] == 103
      and j25["total_positive_legal_words_incl_empty"] == 1017956 and len(o27) == 15 and ff27 == 27
      and len(w94) == 94 and w94.count("1") == 64 and not finite_word_has_ap(w94, 5) and 8 * 64 - 5 * 94 == 42
      and F(5, 9) < F(5, 8) < F(16, 25) and F(16, 25) - F(5, 8) == F(3, 200))
record("K08b", "8*f_{5,25}(n) <= 5n + 42 (1,017,956 positive legal words incl. empty, first empty level 103); "
       "a period-27 word with 15 ones avoids 5-APs of steps 1..26; so 5/9 <= beta_5(25) <= 5/8 < 16/25",
       "BOUND_ZOO K5B25; lab/atlas_review_20261130/k5-cutoff25.md",
       {"upper": slim(j25), "witness_first_forbidden_step": ff27}, ok)

# ----------------------------------------------------------------------------------------------
# K09  four-term cutoffs 7..10 (MCB01, MCB02; Neon certificate lists 6/11 also for D = 9, 10)
# ----------------------------------------------------------------------------------------------
j4 = prefix(4, 7, 6, 11, "count")
res4 = {}
okw = True
for w in ("11101101000", "00010110111"):
    o = word_to_occ(w)
    ff = first_forbidden_step(o, 11, 4, 40)
    res4[w] = {"ones": len(o), "first_forbidden_step": ff}
    okw = okw and len(o) == 6 and ff == 11
ok = j4["status"] == "UPPER" and j4["max_surplus"] == 28 and okw
record("K09", "beta_4(D) = 6/11 for 7 <= D <= 10: 11*f_{4,7}(n) <= 6n + 28; both listed period-11 words avoid "
       "4-APs of steps 1..10",
       "BOUND_ZOO MCB01, MCB02; neon4-dossier/tsotchke-bridge/results/beta4_D11_22_exact_cert.txt; mcode-lab/results/extended_cutoffs.json",
       {"upper": slim(j4), "witnesses": res4}, ok,
       "values confirmed; Raff-Zeilberger's table (arXiv:0907.2831v2) already lists 6/11 at k=4, D=7 and D=8")

# ----------------------------------------------------------------------------------------------
# K10  beta_5(6) = 11/17 (MCB03)
# ----------------------------------------------------------------------------------------------
j56 = prefix(5, 6, 11, 17, "dom")
w34 = "0001011101101110100011110111101111"
o34 = word_to_occ(w34)
ff34 = first_forbidden_step(o34, 34, 5, 80)
ok = j56["status"] == "UPPER" and len(w34) == 34 and len(o34) == 22 and ff34 is not None and ff34 >= 7
record("K10", "beta_5(6) = 11/17: upper certificate at D=6 closes; the period-34 word with 22 ones avoids 5-APs "
       "of steps 1..6", "BOUND_ZOO MCB03; mcode-lab/results/extended_cutoffs.json",
       {"upper": slim(j56), "witness_first_forbidden_step": ff34, "witness_ones": len(o34)}, ok)

# ----------------------------------------------------------------------------------------------
# K11  cyclic caps: OEIS A304884 vs the certified ladder, and our own brute force for small n
# ----------------------------------------------------------------------------------------------
A304884 = load_bfile(HERE / "oeis" / "b304884.txt")


def cap3_cyclic(n):
    """Largest S in Z_n with no x, y, z in S, x != y, x + z = 2y (mod n).  x = z allowed as in OEIS:
    {x, y} with 2x = 2y, x != y is a (degenerate) progression."""
    best = 0

    def ok_add(S, v):
        T = S | {v}
        for a in T:                      # v as an end term: v + a = 2y
            for y in T:
                if (v + a - 2 * y) % n == 0 and not (v == a == y):
                    return False
        for a in T:                      # v as the middle term: a + c = 2v
            c = (2 * v - a) % n
            if c in T and not (a == c == v):
                return False
        return True

    def rec(start, S):
        nonlocal best
        if len(S) > best:
            best = len(S)
        if len(S) + (n - start) <= best:
            return
        for v in range(start, n):
            if len(S) + (n - v) <= best:
                return
            if ok_add(S, v):
                S.add(v)
                rec(v + 1, S)
                S.remove(v)

    rec(1, {0}) if n > 1 else None
    return max(best, 1)


own = {n: cap3_cyclic(n) for n in range(2, 30)}
diff_small = {n: (own[n], A304884[n]) for n in own if own[n] != A304884[n]}
CAP = dict(A304884)
CAP.update(own)          # our own values for n <= 29 (they differ from OEIS only at n = 2)
beta = {}
for D in (1, 2): beta[D] = F(2, 3)
beta[3] = F(1, 2)
for D in range(4, 9): beta[D] = F(4, 9)
beta[9], beta[10], beta[11], beta[12] = F(2, 5), F(4, 11), F(1, 3), F(56, 177)
for D in range(13, 19): beta[D] = F(6, 19)
for D in range(19, 27): beta[D] = F(8, 27)
beta[27], beta[28] = F(2, 7), F(8, 29)
for D in range(29, 37): beta[D] = F(10, 37)
for D in (37, 38): beta[D] = F(10, 39)
for D in range(39, 52): beta[D] = F(3, 13)
capmax = {D: max(F(CAP[n], n) for n in range(D + 1, 80)) for D in range(1, 52)}
exceptions = [D for D in range(1, 52) if beta[D] != capmax[D]]
viol = [D for D in range(1, 52) if capmax[D] > beta[D]]
ok = (diff_small == {2: (1, 2)} and exceptions == [12] and not viol and beta[12] - capmax[12] == F(2, 3363)
      and [A304884[n] for n in (19, 27, 28, 29, 37, 39, 52, 65)] == [6, 8, 8, 8, 10, 10, 12, 14]
      and max(F(A304884[n], n) for n in range(53, 80)) == F(14, 65)
      and max(F(A304884[n], n) for n in range(13, 80)) == F(6, 19))
record("K11", "For 1 <= D <= 51 the register's beta_3(D) equals max over 79 >= n > D of A304884(n)/n except at "
       "D = 12, where 56/177 exceeds it by 2/3363; A304884 agrees with our brute force for 3 <= n <= 29 "
       "(at n = 2 OEIS prints 2, our convention gives 1)",
       "BOUND_ZOO MCB05-MCB07, ASB10-ASB14; AGENTS.md 'Roth escape'; OEIS A304884 (fetched 2026-11-30 PT)",
       {"own_vs_oeis_differences": {str(kk): list(vv) for kk, vv in diff_small.items()},
        "cutoffs_where_beta_differs_from_cap_max": exceptions,
        "cutoffs_where_cap_max_exceeds_beta": viol, "oeis_values_19_27_28_29_37_39_52_65":
        [A304884[n] for n in (19, 27, 28, 29, 37, 39, 52, 65)],
        "max_cap_ratio_n_53_79": str(max(F(A304884[n], n) for n in range(53, 80)))}, ok,
       "our observation from published OEIS data plus the register values; periods above 79 cannot beat 3/13 "
       "because a(n)/n <= beta_3(n-1) <= beta_3(51)")

# ----------------------------------------------------------------------------------------------
# K12  the D = 12 extremal word contains a step-13 triple (MCB06)
# ----------------------------------------------------------------------------------------------
dens = json.loads((HERE.parent / "cross_model_audit" / "results_independent_density.json").read_text(encoding="utf-8"))
w177 = dens[11]["howard_word_canonical"]
o177 = word_to_occ(w177)
hits177 = {d: periodic_hits(o177, 177, 3, d) for d in range(1, 20)}
ok = (len(w177) == 177 and len(o177) == 56 and all(hits177[d] == 0 for d in range(1, 13)) and hits177[13] > 0
      and F(56, 177) - F(6, 19) == F(2, 3363))
record("K12", "A period-177 word of density 56/177 is legal for steps 1..12 and contains 3-APs of step 13; "
       "56/177 - 6/19 = 2/3363", "BOUND_ZOO MCB06; ATLAS 3.6-3.7",
       {"hits_by_step_1_to_19": hits177}, ok,
       "word taken from our own earlier file cross_model_audit/results_independent_density.json; any density-56/177 "
       "word legal at D=12 must contain a longer-step triple because beta_3(13) = 6/19 < 56/177")

# ----------------------------------------------------------------------------------------------
# K13  OEIS A334187 / A051013 / A003002 / A262347: log-concavity and entropy-ratio statements (ATLAS 3.5, 7.2)
# ----------------------------------------------------------------------------------------------
od = HERE.parent / "cross_model_audit" / "oeis_downloads"
r3 = load_bfile(od / "b003002.txt")
I3 = load_bfile(od / "b051013.txt")
M3 = load_bfile(od / "b262347.txt")
T = load_bfile(HERE / "oeis" / "b334187.txt")
flat = [T[i] for i in range(len(T))]
rows, pos, n = {}, 0, 0
while pos < len(flat):
    L = r3[n] + 1
    rows[n] = flat[pos:pos + L]
    pos += L
    n += 1
fails = {m: [i for i in range(1, len(c) - 1) if c[i] * c[i] < c[i - 1] * c[i + 1]] for m, c in rows.items()}
fails = {m: v for m, v in fails.items() if v}
ratio = {m: math.log2(I3[m]) / r3[m] for m in range(20, 61)}
lo_m = min(ratio, key=ratio.get)
hi_m = max(ratio, key=ratio.get)
ok = (max(rows) == 70 and pos == len(flat) and all(sum(rows[m]) == I3[m] for m in rows)
      and all(rows[m][-1] == M3[m] for m in rows)
      and rows[58][17:20] == [34226, 187, 2] and rows[59][17:20] == [85112, 500, 4]
      and 187 ** 2 == 34969 and 34226 * 2 == 68452 and 500 ** 2 == 250000 and 85112 * 4 == 340448
      and sorted(fails) == [58, 59, 63, 64, 65] and max(I3) == 80 and M3[58] == 2 and M3[59] == 4)
record("K13a", "The published OEIS triangle A334187 (rows 0..70) already contains T(58,17..19) = 34226,187,2 and "
       "T(59,17..19) = 85112,500,4; log-concavity fails in rows 58, 59, 63, 64, 65 and nowhere else for n <= 70; "
       "A051013 is published to n = 80",
       "ATLAS 3.5 and 7.2 ('independence polynomial is not log-concave at N=58 and N=59'; 'I_3(N) is now exact to N=60')",
       {"rows_with_log_concavity_failure_n_le_70": {str(m): v for m, v in fails.items()},
        "A051013_max_n": max(I3), "A334187_max_row": max(rows)}, ok,
       "numbers confirmed against a primary source; the data are prior art (OEIS A334187, A051013)")
okr = abs(ratio[lo_m] - 1.5758) < 5e-4 and lo_m == 41 and abs(ratio[hi_m] - 1.8352) < 5e-4 and hi_m == 50
record("K13b", "log2 I_3(N) / r_3(N) over N = 20..60 ranges over [1.5758 (N=41), 1.8352 (N=50)], not [1.60, 1.81]",
       "ATLAS 3.5 'oscillates in [1.60, 1.81]'",
       {"min": round(ratio[lo_m], 4), "argmin": lo_m, "max": round(ratio[hi_m], 4), "argmax": hi_m,
        "range_N_20_32": [round(min(ratio[m] for m in range(20, 33)), 4), round(max(ratio[m] for m in range(20, 33)), 4)]},
       okr, "PASS here means our recomputation is as stated; the atlas's printed range is wrong at both ends")

# ----------------------------------------------------------------------------------------------
# K14  Behrend sphere slices against the base-3 set (NTB11)
# ----------------------------------------------------------------------------------------------
def sphere_max(d, m):
    cnt = {0: 1}
    for _ in range(d):
        new = {}
        for r, c in cnt.items():
            for x in range(m):
                new[r + x * x] = new.get(r + x * x, 0) + c
        cnt = new
    return max(cnt.values())


def base3_count(N):
    """number of n in [0, N) whose ternary digits are all 0 or 1"""
    digs = []
    x = N
    while x:
        digs.append(x % 3)
        x //= 3
    digs.reverse()
    total = 0
    for i, dg in enumerate(digs):
        rest = len(digs) - i - 1
        if dg == 0:
            continue
        if dg == 1:
            total += 2 ** rest
            continue
        total += 2 ** (rest + 1)
        break
    return total


TOP = 27 ** 11
wins = []
for m in range(3, 40):
    d = 1
    while (2 * m - 1) ** d <= TOP:
        N = (2 * m - 1) ** d
        s = sphere_max(d, m)
        if s > base3_count(N):
            wins.append((N, d, m, s))
        d += 1
wins.sort()
ok = (TOP == 5559060566555523 and wins and wins[0][:3] == (TOP, 11, 14) and wins[0][3] == 9194279765
      and base3_count(TOP) == 2 ** 33)
record("K14", "Within the family 'digits 0..m-1 in base 2m-1, one sphere, N = (2m-1)^d, m >= 3' the first win over "
       "the base-3 set is (d,m) = (11,14) at N = 27^11 = 5,559,060,566,555,523 with 9,194,279,765 > 2^33 points",
       "BOUND_ZOO NTB11", {"wins_up_to_27^11": [list(w) for w in wins[:5]]}, ok,
       "reproduced for this family only; other Behrend-type families win far earlier (our note 24: 51,219)")

# ----------------------------------------------------------------------------------------------
# K15  exact arithmetic quoted in the delta
# ----------------------------------------------------------------------------------------------
arith = {
    "6/19 - 8/27 = 10/513": F(6, 19) - F(8, 27) == F(10, 513),
    "56/177 - 6/19 = 2/3363": F(56, 177) - F(6, 19) == F(2, 3363),
    "(10/513)/(2/3363) = 295/9": F(10, 513) / F(2, 3363) == F(295, 9),
    "25/86 - 2/7 = 3/602": F(25, 86) - F(2, 7) == F(3, 602),
    "384/1321 = 25/86 - 1/113606": F(384, 1321) == F(25, 86) - F(1, 113606),
    "384/1321 - 2/7 = 46/9247": F(384, 1321) - F(2, 7) == F(46, 9247),
    "61/250 - 3/13 = 43/3250": F(61, 250) - F(3, 13) == F(43, 3250),
    "3/13 - 14/65 = 1/65": F(3, 13) - F(14, 65) == F(1, 65),
    "36/64 - 32/64 = 1/16": F(36, 64) - F(32, 64) == F(1, 16),
    "22829073/47500000 < 1/2": F(22829073, 47500000) < F(1, 2),
    "1198211/2500000 < 22829073/47500000": F(1198211, 2500000) < F(22829073, 47500000),
    "109452849/230000000 < 1198211/2500000": F(109452849, 230000000) < F(1198211, 2500000),
    "27^11 = 3^33": 27 ** 11 == 3 ** 33,
    "2*sqrt(ln(250/73)) rounds to 2.219010": abs(2 * math.sqrt(math.log(250 / 73)) - 2.219010) < 5e-7,
    "2*sqrt(ln(24/7)) rounds to 2.220039": abs(2 * math.sqrt(math.log(24 / 7)) - 2.220039) < 5e-7,
    "2^(log_3 2) rounds to 1.548563": abs(2 ** (math.log(2) / math.log(3)) - 1.548563) < 5e-7,
    "2^(1 - log_3 2) rounds to 1.2915": abs(2 ** (1 - math.log(2) / math.log(3)) - 1.2915) < 5e-5,
}
record("K15", "Exact arithmetic quoted in the delta (differences of densities, orderings, constants)",
       "BOUND_ZOO shape fields; ATLAS 1, 3.2, 3.3, 3.6, 7.2; HYPOTHESES T4/N1",
       {"decimals": {"22829073/47500000": float(F(22829073, 47500000)), "1198211/2500000": float(F(1198211, 2500000)),
                     "109452849/230000000": float(F(109452849, 230000000))},
        "failed": [k for k, v in arith.items() if not v]}, all(arith.values()))

# ----------------------------------------------------------------------------------------------
# K16  the MCode cap table as committed at the cut-off (MCB05)
# ----------------------------------------------------------------------------------------------
try:
    rj = json.loads(git_show("mcode-lab/results/roth_escape.json"))
    caps = {int(k): v for k, v in rj["roth_caps"].items()}
    nulls = sorted(k for k, v in caps.items() if v is None)
    wrong = sorted(k for k, v in caps.items() if v is not None and k in A304884 and v != A304884[k])
    ok = nulls == [53, 55, 56, 57, 58, 59, 177] and not wrong and len(caps) == 59 and len(range(3, 61)) == 58
    record("K16", "The cited evidence file holds 59 keys (3..60 and 177); 7 of them (53, 55-59, 177) are null, the "
           "other 52 equal OEIS A304884; so 'computed exactly for 3 <= p <= 60 (59 periods), plus p = 177' overstates it",
           "BOUND_ZOO MCB05; mcode-lab/results/roth_escape.json at the cut-off commit",
           {"keys": len(caps), "null_keys": nulls, "values_differing_from_A304884": wrong}, ok,
           "PASS means the file is as described here; the register row is an overclaim")
except Exception as e:  # pragma: no cover
    record("K16", "MCode cap table readable at the cut-off", "mcode-lab/results/roth_escape.json", {"error": str(e)}, False)

# ----------------------------------------------------------------------------------------------
# K17  the opposite regime N <= 2k (HYPOTHESES Q3 theorem; ATLAS 2.5 (i))
# ----------------------------------------------------------------------------------------------
def rk_and_count(k, N):
    aps = []
    for a in range(N):
        d = 1
        while a + (k - 1) * d < N:
            mask = 0
            for jj in range(k):
                mask |= 1 << (a + jj * d)
            aps.append(mask)
            d += 1
    best, cnt = -1, 0
    # search by number of deletions 0,1,2,3 (enough here)
    for dele in range(0, 4):
        c = 0
        for rem in itertools.combinations(range(N), dele):
            s = (1 << N) - 1
            for x in rem:
                s &= ~(1 << x)
            if all((s & m) != m for m in aps):
                c += 1
        if c:
            return N - dele, c
    return None, 0


bad = []
pairs = 0
for k in range(3, 51):
    for N in range(1, 2 * k + 1):
        val, cnt = rk_and_count(k, N)
        pairs += 1
        if N < k:
            exp = (N, 1)
        elif N <= 2 * k - 2:
            exp = (N - 1, 2 * k - N)
        elif N == 2 * k - 1 and k % 2 == 1:
            exp = (N - 1, 1)
        elif N == 2 * k - 1:
            mm = k // 2
            exp = (N - 2, 3 * mm * (mm + 1) // 2)
        else:
            exp = (N - 2, ((k + 1) // 2) ** 2)
        if (val, cnt) != exp:
            bad.append((k, N, val, cnt, exp))
record("K17", "For 1 <= N <= 2k: r_k(N) = N (N<k); N-1 with 2k-N maximizers (k<=N<=2k-2); N-1 with 1 maximizer "
       "(N=2k-1, k odd); N-2 with 3m(m+1)/2 maximizers (N=2k-1, k=2m); N-2 with ceil(k/2)^2 maximizers (N=2k)",
       "HYPOTHESES Q3 theorem; ATLAS 2.5 (i)", {"pairs_checked": pairs, "k_range": [3, 50], "mismatches": bad[:10]},
       not bad and pairs == 2544, "exhaustive for 3 <= k <= 50, 1 <= N <= 2k (%d pairs, the count the atlas reports)" % pairs)

# ----------------------------------------------------------------------------------------------
# K18  finite group counts quoted for the Heisenberg comparison (AHB01, AHB04, MCB12)
# ----------------------------------------------------------------------------------------------
def heis_supports(m):
    els = [(x, y, z) for x in range(m) for y in range(m) for z in range(m)]

    def mul(a, b):
        return ((a[0] + b[0]) % m, (a[1] + b[1]) % m, (a[2] + b[2] + a[0] * b[1]) % m)

    sup = set()
    ordered = 0
    for a in els:
        for g in els:
            t = [a]
            for _ in range(3):
                t.append(mul(t[-1], g))
            if len(set(t)) == 4:
                ordered += 1
                sup.add(frozenset(t))
    return ordered, sup


def enc4(t):
    return 16 * t[0] + 4 * t[1] + t[2]


o3, s3 = heis_supports(3)
o4, s4 = heis_supports(4)
o5, s5 = heis_supports(5)
W32 = [0, 4, 5, 6, 9, 11, 12, 13, 14, 16, 18, 20, 21, 22, 24, 26, 33, 35, 36, 37, 38, 40, 44, 45, 46, 48, 50, 56, 58, 60, 61, 62]
w32 = set(W32)
bad32 = sum(1 for sp in s4 if all(enc4(t) in w32 for t in sp))
# abelian Z_8^2
sup8 = set()
for a in itertools.product(range(8), repeat=2):
    for d in itertools.product(range(8), repeat=2):
        t = [((a[0] + j * d[0]) % 8, (a[1] + j * d[1]) % 8) for j in range(4)]
        if len(set(t)) == 4:
            sup8.add(frozenset(t))
W28 = [0, 1, 3, 4, 5, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 27, 31, 35, 41, 42, 44, 45, 46, 48, 49, 52, 53, 55]
w28 = set(W28)
bad28 = sum(1 for sp in sup8 if all((8 * t[0] + t[1]) in w28 for t in sp))
# abelian Z_4^3 supports
sup43 = set()
for a in itertools.product(range(4), repeat=3):
    for d in itertools.product(range(4), repeat=3):
        t = [tuple((a[i] + j * d[i]) % 4 for i in range(3)) for j in range(4)]
        if len(set(t)) == 4:
            sup43.add(frozenset(t))
ok = (o3 == 0 and len(s3) == 0 and o4 == 3584 and len(s4) == 832 and o5 == 15500 and len(s5) == 3875
      and len(W32) == 32 and bad32 == 0 and len(sup8) == 1632 and len(W28) == 28 and bad28 == 0 and len(sup43) == 448)
record("K18", "H_3 has no 4-term right progression with distinct terms; H_4 has 3,584 ordered tuples and 832 supports; "
       "H_5 has 15,500 and 3,875; the listed 32-site set is progression-free in H_4; (Z/8)^2 has 1,632 supports and "
       "the listed 28-site set is progression-free; (Z/4)^3 has 448 supports",
       "BOUND_ZOO AHB01, AHB04, MCB12; lab/astra_heisenberg/README.md, z8_square.md",
       {"H3": [o3, len(s3)], "H4": [o4, len(s4)], "H5": [o5, len(s5)], "Z8^2_supports": len(sup8),
        "Z4^3_supports": len(sup43), "witness32_violations": bad32, "witness28_violations": bad28}, ok,
       "counts and witnesses only; the optimality claims 32, 28 and 36 were NOT replayed here")

# ----------------------------------------------------------------------------------------------
# K19  four-term ladder for D >= 11 (NW6B2): upper certificates, and the two lower bounds we can
#      build ourselves (cyclic sets of period 17 and 22 found by our own search)
# ----------------------------------------------------------------------------------------------
def cyclic_kap_free_search(period, size, k, steps):
    """first subset of Z_period of the given size containing 0 with no k-AP of any step in `steps`
    (integer progressions in the periodic set), by depth-first search; None if there is none"""
    occ = [0]
    sset = {0}

    def bad_with(v):
        for d in steps:
            # v can sit at any of the k positions of a progression of step d
            for pos in range(k):
                a = (v - pos * d) % period
                if all(((a + j * d) % period) in sset or ((a + j * d) % period) == v for j in range(k)):
                    return True
        return False

    def rec(start):
        if len(occ) == size:
            return list(occ)
        for v in range(start, period):
            if len(occ) + (period - v) < size:
                return None
            if not bad_with(v):
                occ.append(v); sset.add(v)
                r = rec(v + 1)
                if r:
                    return r
                occ.pop(); sset.discard(v)
        return None

    return rec(1)


k4 = {}
ok19 = True
for (D, p, q, hmax) in ((11, 27, 56, 215), (12, 33, 70, 278), (14, 8, 17, 68), (17, 5, 11, 50)):
    jj = prefix(4, D, p, q, "closure", max_states=20000000)
    k4["upper_D%d_%d/%d" % (D, p, q)] = slim(jj)
    ok19 = ok19 and jj["status"] == "UPPER" and jj["max_surplus"] == hmax
w17 = cyclic_kap_free_search(17, 8, 4, range(1, 17))
w22 = cyclic_kap_free_search(22, 10, 4, range(1, 22))
k4["own_witness_period17"] = w17
k4["own_witness_period22"] = w22
ok19 = (ok19 and w17 is not None and first_forbidden_step(w17, 17, 4, 40) == 17
        and w22 is not None and first_forbidden_step(w22, 22, 4, 60) == 22)
record("K19", "Four-term cutoffs: 56*f <= 27n + 215 at D=11, 70*f <= 33n + 278 at D=12, 17*f <= 8n + 68 at D=14, "
       "11*f <= 5n + 50 at D=17; cyclic sets of density 8/17 (period 17) and 5/11 (period 22) avoid 4-APs of all "
       "steps below the period, so beta_4 = 8/17 for 14 <= D <= 16 and 5/11 for 17 <= D <= 21",
       "BOUND_ZOO NW6B2; neon4-dossier/tsotchke-bridge/results/beta4_D11_22_exact_cert.txt", k4, ok19,
       "upper bounds replayed at D = 11, 12, 14, 17 by a verified label closure; lower bounds 8/17 and 5/11 from "
       "our own search; the lower bounds 27/56 (D=11), 33/70 (D=12..13) and 11/27 (D=22) were NOT checked")

# ----------------------------------------------------------------------------------------------
# K07U (heavy, optional)  48*f_52(n) <= 11n + 317  (NW6B1 upper)
# ----------------------------------------------------------------------------------------------
if not SKIP_HEAVY:
    try:
        j52 = prefix(3, 52, 11, 48, "dom", max_states=14000000)
        ok = j52["status"] == "UPPER" and j52["max_surplus"] == 317
        record("K07U", "48*f_52(n) <= 11n + 317 for all n, so beta_3(D) <= 11/48 < 3/13 for D >= 52",
               "BOUND_ZOO NW6B1; lab/astra_prefix_crosscheck/cutoff52-lower.md", slim(j52), ok,
               "status LIMIT would mean our budget was hit and nothing is proved by this run")
    except Exception as e:  # pragma: no cover
        record("K07U", "48*f_52(n) <= 11n + 317", "BOUND_ZOO NW6B1", {"error": str(e)}, False, "run failed")

RESULTS["wall_seconds_total"] = round(time.perf_counter() - T0, 1)
RESULTS["all_pass"] = all(c["pass"] for c in RESULTS["checks"])
RESULTS["n_checks"] = len(RESULTS["checks"])
RESULTS["n_pass"] = sum(c["pass"] for c in RESULTS["checks"])
(HERE / "results.json").write_text(json.dumps(RESULTS, indent=1, sort_keys=True) + "\n", encoding="ascii")
print("checks: %d, pass: %d, wall: %.1fs" % (RESULTS["n_checks"], RESULTS["n_pass"], RESULTS["wall_seconds_total"]))
