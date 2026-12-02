# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.
# d2pw_checks_v4.py - third small batch. Standard library only. Usage: py -3.12 d2pw_checks_v4.py <oeis_dir> <v2_log.json> <out.json>
import json, sys, hashlib
from fractions import Fraction as F
from pathlib import Path
OE = Path(sys.argv[1]); V2 = json.load(open(sys.argv[2])); OUT = Path(sys.argv[3])
def read_b(p):
    o = {}
    for l in Path(p).read_text().splitlines():
        t = l.split()
        if len(t) == 2 and t[0].lstrip('-').isdigit(): o[int(t[0])] = int(t[1])
    return o
out = {"_banner": "AI-assisted working document, not peer-reviewed.",
       "_author": "Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.",
       "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
# (a) cutoff-27 orbit relation: x -> 23x mod 28 maps one displayed word onto the other; both legal through step 27
w1 = "0000000000000011011000011011"; w2 = "0000010001100010000010100101"
S1 = [i for i, c in enumerate(w1) if c == "1"]; S2 = [i for i, c in enumerate(w2) if c == "1"]
def first_bad(S, per, k=3):
    s = set(S)
    for d in range(1, per + 4):
        for a in s:
            if all((a + j * d) % per in s for j in range(1, k)): return d
orb = {"w1_ones": len(S1), "w2_ones": len(S2), "w1_first_bad": first_bad(S1, 28), "w2_first_bad": first_bad(S2, 28),
       "x23_maps_w1_to_a_translate_of_w2": any(sorted((23 * x + t) % 28 for x in S1) == S2 for t in range(28)),
       "x23_maps_w1_exactly_to_w2": sorted((23 * x) % 28 for x in S1) == S2,
       "w1_is_translate_of_P_0_1_3_4_9_10_12_13": any(sorted((x + t) % 28 for x in [0, 1, 3, 4, 9, 10, 12, 13]) == S1 for t in range(28))}
out["cutoff27_orbits"] = orb
# (b) two prescribed steps {1,3}: f(n) = ceil(4n/7) for n != 5, f(5) = 4 (WP App U / Lean claim), exhaustive n <= 22
def f13(n):
    best = 0
    # DP over last 3 bits is not enough for step 3 triples (needs x, x+3, x+6): history of 6 bits
    from functools import lru_cache
    @lru_cache(None)
    def go(i, h):  # h = last 6 bits, bit0 = position i-1
        if i == n: return 0
        b0 = go(i + 1, (h << 1) & 63)
        ok = not ((h & 1) and (h >> 1 & 1)) and not ((h >> 2 & 1) and (h >> 5 & 1))
        # step1 triple: positions i-2,i-1,i -> bits 1,0 of h ; step3 triple: i-6,i-3,i -> bits 5,2 of h
        ok = not (((h >> 1) & 1) and (h & 1)) and not (((h >> 5) & 1) and ((h >> 2) & 1))
        b1 = 1 + go(i + 1, ((h << 1) | 1) & 63) if ok else -1
        return max(b0, b1)
    return go(0, 0)
fs = {n: f13(n) for n in range(1, 41)}
exp = {n: (-(-4 * n // 7)) for n in range(1, 41)}; exp[5] = 4
out["steps_1_3_f_n"] = {"computed": [fs[n] for n in range(1, 25)], "ceil_4n_over_7_except_5": [exp[n] for n in range(1, 25)],
                         "match_all_n_le_40": all(fs[n] == exp[n] for n in range(1, 41)), "mismatch": [n for n in range(1, 41) if fs[n] != exp[n]]}
# (c) relaxation arithmetic
a = {}
a["sa1_n15_60_over_7"] = [str(F(4 * 15, 7)), "60/7"]
a["grok23_limit"] = [str(F(109452849, 230000000)), float(F(109452849, 230000000)), F(109452849, 230000000) < F("0.47588196")]
a["sa2_n26_limit"] = [str(F(123372457, 260000000)), F(123372457, 260000000) == F(9490189, 20000000)]
a["lasserre_23"] = [float(F(46363623121702599, 115000000000000000)), F(46363623121702599, 115000000000000000) < F("0.403162")]
a["comb042_denominator_is_2^37"] = 137438953472 == 2 ** 37
a["ratio_61024094993_over_2^37"] = float(F(61024094993, 137438953472))
a["moonlab_pairs_21"] = 7 * 6 // 2
a["masks_127_proper"] = 2 ** 7 - 1
out["relaxation_arithmetic"] = a
# (d) edges vs vertices of the D-graph: I_3(2D) states; I_3(2D+1) edges?
rows = {}; flat = [v for _, v in sorted(read_b(OE / "b334187.txt").items())]
r3 = read_b(OE / "b003002.txt"); r3[0] = 0; pos = 0; n = 0
while pos < len(flat):
    rows[n] = flat[pos:pos + r3[n] + 1]; pos += r3[n] + 1; n += 1
I3 = {N: sum(r) for N, r in rows.items()}
out["I3_values"] = {"24": I3[24], "25": I3[25], "36": I3[36], "37": I3[37], "38": I3[38], "39": I3.get(39)}
out["edges_equal_I3_2D_plus_1_for_D12_D18_D19"] = [I3[25] == 140840, I3[37], I3.get(39)]
# (e) k=4 closure intercepts vs OEIS lower bound
cl = V2["sections"]["closure"]
out["k4_closure"] = {k: {"status": v["status"], "max_score": v["max_score"]} for k, v in cl.items() if k.startswith("k4_D") or k.startswith("k5_D") or k.startswith("k3_D")}
out["k4_intercept_lower_bounds"] = cl["intercept_lower_bounds_from_oeis"]
json.dump(out, open(OUT, "w"), indent=1, sort_keys=True)
print(json.dumps(out, indent=1, sort_keys=True)[:3500])
