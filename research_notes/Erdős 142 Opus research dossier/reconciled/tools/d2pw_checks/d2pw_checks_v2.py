# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-fable-5-2 (delta update, reader "papers-white"), 2026-12-01 PT.
#
# d2pw_checks_v2.py - small exact computations of our own, written from scratch, that test
# claims printed in white-paper/, papers/local-density/ and seats/astra-audit-white-paper/
# (delta BASE d987d4dc2e .. CUT 85dec43fbd). Nothing here imports or runs another team's code.
# Witness words and published counts are copied as DATA from their papers. Pure Python standard
# library (integers and Fractions only), plain ASCII. The k = 3, D = 39 enumeration (90.8 million
# states) is NOT rerun here; see d2pw_checks_log_2026-11-30.json (same lane, numpy version).
# Usage:  py -3.12 d2pw_checks_v2.py <out.json> <dir with OEIS b-files> [section ...]
#
# Upper-bound method (their prefix lemma, re-proved by reading): score(w) = q*ones(w) - p*len(w).
# If every legal word all of whose nonempty prefixes have strictly positive score has score <= M,
# then every legal word has score <= M, so q*f(n) <= p*n + M for all n and the density is <= p/q.
# At a fixed length two words with the same recent history have the same legal futures, so keeping
# the largest score per history ("dom") preserves the maximum and the emptiness of later levels.
import hashlib
import json
import sys
import time
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, log, sqrt
from pathlib import Path

LOG = {"_banner": "AI-assisted working document, not peer-reviewed.",
       "_author": "Prepared for the user by claude-fable-5-2 (delta update, reader papers-white), 2026-12-01 PT.",
       "script": "d2pw_checks_v2.py", "python": sys.version.split()[0], "sections": {}}
SECTIONS = {}


def section(name):
    def deco(fn):
        SECTIONS[name] = fn
        return fn
    return deco


def read_b(path):
    out = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        p = line.split()
        if len(p) == 2 and p[0].lstrip("-").isdigit():
            out[int(p[0])] = int(p[1])
    return out


# ------------------------------------------------------------ strict-prefix enumerations
def prefix_k3(D, p, q, mode="dom", max_layer=3_500_000, max_len=3000, time_cap=200.0):
    """k = 3, steps 1..D. State (O1, E2, LO): O1 bit d-1 = site at offset 2d-1, E2 bit d-1 =
    offset 2d, LO bit d-1 = offset d. Appending 1 is legal iff LO & E2 == 0."""
    t0 = time.time()
    mask = (1 << D) - 1
    layer = {(1, 0, 1): q - p} if mode == "dom" else [((1, 0, 1), q - p)]
    length, sizes, M, first = 1, [1], q - p, 1
    status = "CLOSED"
    while True:
        items = layer.items() if mode == "dom" else layer
        nxt = {} if mode == "dom" else []
        for (o1, e2, lo), s in items:
            if s > p:
                key = ((e2 << 1) & mask, o1, (lo << 1) & mask)
                v = s - p
                if mode == "dom":
                    if nxt.get(key, 0) < v:
                        nxt[key] = v
                else:
                    nxt.append((key, v))
            if lo & e2 == 0:
                key = (((e2 << 1) | 1) & mask, o1, ((lo << 1) | 1) & mask)
                v = s + q - p
                if mode == "dom":
                    if nxt.get(key, 0) < v:
                        nxt[key] = v
                else:
                    nxt.append((key, v))
        if not nxt:
            break
        if len(nxt) > max_layer or length >= max_len or time.time() - t0 > time_cap:
            status = "LIMIT"
            break
        layer = nxt
        length += 1
        sizes.append(len(layer))
        m = max(layer.values()) if mode == "dom" else max(v for _, v in layer)
        if m > M:
            M, first = m, length
    return {"k": 3, "D": D, "p": p, "q": q, "mode": mode, "status": status,
            "max_score": M if status == "CLOSED" else None, "max_score_seen": M,
            "first_length_at_max": first, "last_nonempty_length": length,
            "count_at_last_length": sizes[-1], "total_incl_empty": sum(sizes) + 1,
            "max_layer": max(sizes), "seconds": round(time.time() - t0, 2)}


def prefix_general(k, D, p, q, mode="dom", max_layer=3_000_000, max_len=3000, time_cap=200.0):
    """Any k. History = last (k-1)*D bits as one integer (bit j-1 = offset j)."""
    t0 = time.time()
    W = (k - 1) * D
    wmask = (1 << W) - 1
    ap = [sum(1 << (j * d - 1) for j in range(1, k)) for d in range(1, D + 1)]
    layer = {1: q - p} if mode == "dom" else [(1, q - p)]
    length, sizes, M, first = 1, [1], q - p, 1
    status = "CLOSED"
    while True:
        items = layer.items() if mode == "dom" else layer
        nxt = {} if mode == "dom" else []
        for h, s in items:
            if s > p:
                h0, v = (h << 1) & wmask, s - p
                if mode == "dom":
                    if nxt.get(h0, 0) < v:
                        nxt[h0] = v
                else:
                    nxt.append((h0, v))
            for m in ap:
                if h & m == m:
                    break
            else:
                h1, v = ((h << 1) | 1) & wmask, s + q - p
                if mode == "dom":
                    if nxt.get(h1, 0) < v:
                        nxt[h1] = v
                else:
                    nxt.append((h1, v))
        if not nxt:
            break
        if len(nxt) > max_layer or length >= max_len or time.time() - t0 > time_cap:
            status = "LIMIT"
            break
        layer = nxt
        length += 1
        sizes.append(len(layer))
        m = max(layer.values()) if mode == "dom" else max(v for _, v in layer)
        if m > M:
            M, first = m, length
    return {"k": k, "D": D, "p": p, "q": q, "mode": mode, "status": status,
            "max_score": M if status == "CLOSED" else None, "max_score_seen": M,
            "first_length_at_max": first, "last_nonempty_length": length,
            "first_empty_length": length + 1 if status == "CLOSED" else None,
            "count_at_last_length": sizes[-1], "total_incl_empty": sum(sizes) + 1,
            "max_layer": max(sizes), "seconds": round(time.time() - t0, 2)}


# ------------------------------------------------------------ witnesses
def first_bad_step(ones, period, k, upto):
    """Smallest step d in 1..upto at which the periodic integer word has k equally spaced ones."""
    S = set(ones)
    for d in range(1, upto + 1):
        for a in S:
            if all(((a + j * d) % period) in S for j in range(1, k)):
                return d
    return None


def word_ones(w):
    return [i for i, c in enumerate(w) if c == "1"]


def ap_free(S, k):
    S = set(S)
    lo, hi = min(S), max(S)
    for a in S:
        d = 1
        while a + (k - 1) * d <= hi:
            if all(a + j * d in S for j in range(1, k)):
                return False
            d += 1
    return True


@section("ladder_upper_k3")
def sec_ladder_upper(out, bdir):
    out["sanity_known"] = [prefix_k3(D, p, q) for D, p, q in
                           [(1, 2, 3), (3, 1, 2), (4, 4, 9), (8, 4, 9), (9, 2, 5), (18, 6, 19)]]
    out["negative_controls_must_not_close"] = [
        prefix_k3(4, 3, 7, max_layer=200_000, max_len=300, time_cap=30),
        prefix_k3(27, 8, 29, max_layer=300_000, max_len=400, time_cap=40)]
    out["D27_words"] = prefix_k3(27, 2, 7, "words")
    out["D27_dom"] = prefix_k3(27, 2, 7)
    out["D28_words"] = prefix_k3(28, 8, 29, "words")
    out["D28_dom"] = prefix_k3(28, 8, 29)
    out["D29_dom"] = prefix_k3(29, 10, 37)
    out["D37_dom"] = prefix_k3(37, 10, 39)
    out["published"] = {"D27": {"words_incl_empty": 79685, "last_len": 62, "count_last": 1, "M": 30},
                        "D28": {"words_incl_empty": 285079, "last_len": 68, "count_last": 3, "M": 136},
                        "D29": {"M": 182}, "D37": {"M": 214},
                        "D39_not_rerun_here": {"M": 85, "last_len": 242}}
    out["checks"] = {
        "D27": out["D27_words"]["status"] == "CLOSED" and out["D27_words"]["max_score"] == 30
               and out["D27_words"]["total_incl_empty"] == 79685 and out["D27_words"]["last_nonempty_length"] == 62
               and out["D27_words"]["count_at_last_length"] == 1 and out["D27_dom"]["max_score"] == 30,
        "D28": out["D28_words"]["status"] == "CLOSED" and out["D28_words"]["max_score"] == 136
               and out["D28_words"]["total_incl_empty"] == 285079 and out["D28_words"]["last_nonempty_length"] == 68
               and out["D28_words"]["count_at_last_length"] == 3,
        "D29": out["D29_dom"]["status"] == "CLOSED" and out["D29_dom"]["max_score"] == 182,
        "D37": out["D37_dom"]["status"] == "CLOSED" and out["D37_dom"]["max_score"] == 214,
        "controls_open": all(r["status"] == "LIMIT" for r in out["negative_controls_must_not_close"]),
        "sanity_closed": all(r["status"] == "CLOSED" for r in out["sanity_known"])}


@section("witnesses")
def sec_witnesses(out, bdir):
    given = {
        "k3_p28": (3, 28, [0, 1, 3, 4, 9, 10, 12, 13], 27, "2/7"),
        "k3_p29": (3, 29, [0, 1, 3, 4, 9, 10, 12, 13], 28, "8/29"),
        "k3_p27": (3, 27, [0, 1, 3, 4, 9, 10, 12, 13], 26, "8/27"),
        "k3_p27_neon": (3, 27, [5, 7, 8, 10, 14, 19, 25, 26], 26, "8/27"),
        "k3_p52": (3, 52, [0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43], 51, "3/13"),
        "k3_p65": (3, 65, [0, 3, 11, 12, 16, 23, 27, 28, 36, 39, 41, 47, 57, 63], 64, "14/65"),
        "k4_p27": (4, 27, word_ones("111011011100000101010000000"), 26, "11/27"),
        "k4_p78": (4, 78, word_ones("1100101101001010110010000011011001010011011000001001101010010110"
                                    "10011000000000"), 22, "16/39"),
        "k4_p56": (4, 56, word_ones("01100011100101110010010001110110000110110111001001000101"), 11, "27/56"),
        "k4_p17": (4, 17, word_ones("10111001110100000"), 16, "8/17"),
        "k4_p22": (4, 22, word_ones("1110110111000010010000"), 21, "5/11"),
        "k5_p25": (5, 25, word_ones("1110110101111011110001001"), 24, "16/25"),
        "k5_p27": (5, 27, word_ones("011001010111001101100110110"), 26, "5/9"),
    }
    for name, (k, per, ones, dmax, dens) in given.items():
        fb = first_bad_step(ones, per, k, per + 3)
        out[name] = {"k": k, "period": per, "weight": len(ones), "density": str(F(len(ones), per)),
                     "claimed_density": dens, "first_forbidden_step": fb, "claimed_legal_through": dmax,
                     "ok": F(len(ones), per) == F(dens) and fb is not None and fb - 1 >= dmax}
    out["k4_p78_first_bad_is_23"] = out["k4_p78"]["first_forbidden_step"] == 23
    out["k5_p27_is_affine_copy_17S+17"] = sorted((17 * s + 17) % 27 for s in
                                                 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 25]) == \
        sorted(word_ones("011001010111001101100110110"))
    # equality witnesses for the additive constants
    w41 = "11011000011011000000000000011011000011011"
    w94 = ("1111011110111101111" + "000000") * 3 + "1111011110111101111"
    s19 = [x for x in range(1, 20) if x not in (5, 10, 15)]
    out["k3_len41"] = {"len": len(w41), "ones": w41.count("1"), "ap_free": ap_free(word_ones(w41), 3),
                       "13*16-3*41": 13 * 16 - 3 * 41, "7*16-2*41": 7 * 16 - 2 * 41, "29*16-8*41": 29 * 16 - 8 * 41,
                       "37*16-10*41": 37 * 16 - 10 * 41, "39*16-10*41": 39 * 16 - 10 * 41}
    out["k5_len94"] = {"len": len(w94), "ones": w94.count("1"), "ap_free": ap_free(word_ones(w94), 5),
                       "8*64-5*94": 8 * 64 - 5 * 94}
    out["k5_len19"] = {"size": len(s19), "ap_free": ap_free(s19, 5), "25*16-16*19": 25 * 16 - 16 * 19}
    out["all_ok"] = all(v.get("ok", True) for v in out.values() if isinstance(v, dict)) and \
        out["k3_len41"]["ap_free"] and out["k5_len94"]["ap_free"] and out["k5_len19"]["ap_free"]


@section("constants_from_oeis")
def sec_constants(out, bdir):
    r3 = read_b(Path(bdir) / "b003002.txt")
    r4 = read_b(Path(bdir) / "b003003.txt")
    r5 = read_b(Path(bdir) / "b003004.txt")
    out["r3_41"] = r3[41]
    out["r4_34"] = r4[34]
    out["r5_19"] = r5[19]
    out["r5_94"] = r5[94]
    out["r4_28"] = r4[28]
    out["k4_intercepts_q*r4(34)-p*34"] = {f"{p}/{q}": q * r4[34] - p * 34 for p, q in
                                          [(7, 16), (13, 31), (18, 43), (23, 55), (16, 39), (11, 27)]}
    out["k4_published_intercepts"] = {"7/16": 82, "13/31": 178, "18/43": 248, "23/55": 318, "16/39": 236, "11/27": 166}
    out["k4_intercepts_match"] = out["k4_intercepts_q*r4(34)-p*34"] == out["k4_published_intercepts"]
    out["k3_intercepts_q*r3(41)-p*41"] = {f"{p}/{q}": q * r3[41] - p * 41 for p, q in
                                          [(2, 7), (8, 29), (10, 37), (10, 39), (3, 13)]}
    out["k3_published_intercepts"] = {"2/7": 30, "8/29": 136, "10/37": 182, "10/39": 214, "3/13": 85}
    out["k3_intercepts_match"] = out["k3_intercepts_q*r3(41)-p*41"] == out["k3_published_intercepts"]
    out["k5_intercepts"] = {"16/25 at n=19": 25 * r5[19] - 16 * 19, "5/8 at n=94": 8 * r5[94] - 5 * 94}
    # sandwich r_k(n)/(n+D) <= beta_k(D) <= r_k(m)/m for m <= (k-1)(D+1), as a necessary condition
    lad3 = [((1, 2), "2/3"), ((3, 3), "1/2"), ((4, 8), "4/9"), ((9, 9), "2/5"), ((10, 10), "4/11"),
            ((11, 11), "1/3"), ((12, 12), "56/177"), ((13, 18), "6/19"), ((19, 26), "8/27"), ((27, 27), "2/7"),
            ((28, 28), "8/29"), ((29, 36), "10/37"), ((37, 38), "10/39"), ((39, 51), "3/13")]
    lad4 = [((1, 1), "3/4"), ((2, 3), "2/3"), ((4, 4), "3/5"), ((5, 6), "4/7"), ((7, 10), "6/11"),
            ((11, 11), "27/56"), ((12, 13), "33/70"), ((14, 16), "8/17"), ((17, 21), "5/11"),
            ((22, 22), "16/39"), ((23, 26), "11/27")]
    lad5 = [((1, 4), "4/5"), ((5, 5), "2/3"), ((6, 6), "11/17"), ((7, 24), "16/25")]
    res = {}
    for k, lad, r in ((3, lad3, r3), (4, lad4, r4), (5, lad5, r5)):
        beta = {}
        for (a, b), v in lad:
            for D in range(a, b + 1):
                beta[D] = F(v)
        nmax = max(r)
        viol, tight = [], []
        for D in sorted(beta):
            lo = max(F(r[n], n + D) for n in range(1, nmax + 1))
            ms = [m for m in range(1, (k - 1) * (D + 1) + 1) if m in r]
            hi = min(F(r[m], m) for m in ms)
            if not (lo <= beta[D] <= hi):
                viol.append(D)
            if hi == beta[D]:
                tight.append(D)
        mono = all(beta[D] >= beta[D + 1] for D in sorted(beta)[:-1])
        res[str(k)] = {"entries": len(beta), "violations": viol, "monotone": mono, "upper_tight_at": tight,
                       "oeis_max_n": nmax}
    out["sandwich"] = res
    out["entries_beyond_RZ_table"] = {"k3": 51 - 17, "k4": 26 - 8, "k5": 24 - 5, "sum": (51 - 17) + (26 - 8) + (24 - 5)}
    out["D52_bracket_in_sandwich"] = bool(max(F(r3[n], n + 52) for n in range(1, 212)) <= F(14, 65)
                                          and F(11, 48) <= min(F(r3[m], m) for m in range(1, 107)))
    out["k5_D25_bracket_in_sandwich"] = bool(max(F(r5[n], n + 25) for n in range(1, 116)) <= F(5, 9)
                                             and F(5, 8) <= min(F(r5[m], m) for m in range(1, 105)))


@section("five_term")
def sec_five(out, bdir):
    out["k5_D7_16_25_dom"] = prefix_general(5, 7, 16, 25, "dom", time_cap=150)
    out["k5_D7_control_3_5_must_not_close"] = prefix_general(5, 7, 3, 5, "dom", max_layer=200_000, max_len=300, time_cap=30)
    out["k5_D25_5_8_words"] = prefix_general(5, 25, 5, 8, "words", max_layer=2_000_000, time_cap=200)
    out["published"] = {"D7": {"M": 96}, "D25": {"M": 42, "words_incl_empty": 1017956, "first_empty_length": 103,
                                                "equality_length": 94}}
    a, b = out["k5_D7_16_25_dom"], out["k5_D25_5_8_words"]
    out["checks"] = {"D7": a["status"] == "CLOSED" and a["max_score"] == 96,
                     "D25": b["status"] == "CLOSED" and b["max_score"] == 42 and b["total_incl_empty"] == 1017956
                            and b["first_empty_length"] == 103,
                     "control_open": out["k5_D7_control_3_5_must_not_close"]["status"] == "LIMIT"}


def prefix_closure(k, D, p, q, max_states=2_500_000, time_cap=150.0):
    """Length-free version: best[h] = largest score of a legal positive-prefix word ending in history h.
    Label-correcting relaxation over the finite history graph. It stops exactly when no positive-score
    cycle exists among positive-prefix words; then max(best) bounds the score of every legal word.
    Needed when a zero-score cycle (the periodic extremal word) keeps the level enumeration alive."""
    from collections import deque
    t0 = time.time()
    W = (k - 1) * D
    wmask = (1 << W) - 1
    ap = [sum(1 << (j * d - 1) for j in range(1, k)) for d in range(1, D + 1)]
    best = {1: q - p}
    queue = deque([1])
    relax, status, cap = 0, "CLOSED", 2000 * q
    while queue:
        h = queue.popleft()
        s = best[h]
        relax += 1
        if relax % 4096 == 0 and (len(best) > max_states or time.time() - t0 > time_cap):
            status = "LIMIT"
            break
        if s > cap:
            status = "DIVERGES"
            break
        if s > p:
            h0, v = (h << 1) & wmask, s - p
            if best.get(h0, 0) < v:
                best[h0] = v
                queue.append(h0)
        for m in ap:
            if h & m == m:
                break
        else:
            h1, v = ((h << 1) | 1) & wmask, s + q - p
            if best.get(h1, 0) < v:
                best[h1] = v
                queue.append(h1)
    return {"k": k, "D": D, "p": p, "q": q, "status": status,
            "max_score": max(best.values()) if status == "CLOSED" else None,
            "states": len(best), "relaxations": relax, "seconds": round(time.time() - t0, 2)}


@section("closure")
def sec_closure(out, bdir):
    r3 = read_b(Path(bdir) / "b003002.txt")
    r4 = read_b(Path(bdir) / "b003003.txt")
    r5 = read_b(Path(bdir) / "b003004.txt")
    out["k5_D7_16_25"] = prefix_closure(5, 7, 16, 25)
    out["k5_D7_control_5_8"] = prefix_closure(5, 7, 5, 8, max_states=400_000, time_cap=40)
    out["k3_D13_6_19"] = prefix_closure(3, 13, 6, 19)
    out["k3_D12_56_177"] = prefix_closure(3, 12, 56, 177)
    out["k3_D10_4_11"] = prefix_closure(3, 10, 4, 11)
    for name, (D, p, q) in {"k4_D7_6_11": (7, 6, 11), "k4_D9_6_11": (9, 6, 11), "k4_D11_27_56": (11, 27, 56),
                            "k4_D12_33_70": (12, 33, 70), "k4_D14_8_17": (14, 8, 17), "k4_D17_5_11": (17, 5, 11)}.items():
        out[name] = prefix_closure(4, D, p, q)
    out["k4_D11_control_26_55"] = prefix_closure(4, 11, 26, 55, max_states=400_000, time_cap=40)
    # the intercept must equal max_n (q*r_k(n) - p*n) over n <= (k-1)(D+1) at least; report that lower bound
    def low(k, D, p, q, r):
        return max(q * r[n] - p * n for n in range(1, min(max(r), (k - 1) * (D + 1)) + 1))
    out["intercept_lower_bounds_from_oeis"] = {"k5_D7_16_25": low(5, 7, 16, 25, r5), "k3_D13_6_19": low(3, 13, 6, 19, r3),
                                               "k3_D12_56_177": low(3, 12, 56, 177, r3), "k4_D11_27_56": low(4, 11, 27, 56, r4),
                                               "k4_D12_33_70": low(4, 12, 33, 70, r4), "k4_D14_8_17": low(4, 14, 8, 17, r4),
                                               "k4_D17_5_11": low(4, 17, 5, 11, r4), "k4_D9_6_11": low(4, 9, 6, 11, r4)}
    out["checks"] = {"k5_D7": out["k5_D7_16_25"]["status"] == "CLOSED" and out["k5_D7_16_25"]["max_score"] == 96,
                     "k3_D13": out["k3_D13_6_19"]["status"] == "CLOSED" and out["k3_D13_6_19"]["max_score"] == 68,
                     "k3_D12": out["k3_D12_56_177"]["status"] == "CLOSED",
                     "k4_all_closed": all(out[n]["status"] == "CLOSED" for n in out if n.startswith("k4_D") and "control" not in n),
                     "controls_diverge": out["k5_D7_control_5_8"]["status"] != "CLOSED"
                                         and out["k4_D11_control_26_55"]["status"] != "CLOSED"}


def r_exact_with_count(k, N):
    aps = []
    for a in range(1, N + 1):
        d = 1
        while a + (k - 1) * d <= N:
            aps.append(sum(1 << (a + j * d - 1) for j in range(k)))
            d += 1
    best, cnt, adm = 0, 0, 0
    for s in range(1 << N):
        if all(s & m != m for m in aps):
            adm += 1
            c = s.bit_count()
            if c > best:
                best, cnt = c, 1
            elif c == best:
                cnt += 1
    return best, cnt, adm


@section("opposite_regime")
def sec_opposite(out, bdir):
    def formula(k, N):
        if N < k:
            return N, 1
        if N <= 2 * k - 2:
            return N - 1, 2 * k - N
        if N == 2 * k - 1:
            return (N - 1, 1) if k % 2 else (N - 2, 3 * (k // 2) * (k // 2 + 1) // 2)
        return N - 2, ((k + 1) // 2) ** 2
    mism, old_false, checked = [], [], 0
    for k in range(3, 9):
        for N in range(1, 2 * k + 1):
            r, c, _ = r_exact_with_count(k, N)
            checked += 1
            if (r, c) != formula(k, N):
                mism.append([k, N, r, c])
            if k <= N <= 2 * k - 1 and r != N - 1:
                old_false.append([k, N, r])
    out.update({"pairs_checked": checked, "k_range": [3, 8], "value_and_count_mismatches": mism,
                "counterexamples_to_old_one_deletion_claim": old_false})
    tab = {}
    for N, k in [(7, 4), (9, 5), (11, 6), (15, 8)]:
        r, c, adm = r_exact_with_count(k, N)
        tab[f"N{N}_k{k}"] = {"subsets": 1 << N, "admissible": adm, "max": r, "maximizers": c}
    out["appendix_R_table"] = tab
    out["appendix_R_published"] = {"N7_k4": [128, 103, 5, 9], "N9_k5": [512, 456, 8, 1],
                                   "N11_k6": [2048, 1912, 9, 18], "N15_k8": [32768, 32084, 13, 30]}
    out["appendix_R_match"] = all([v["subsets"], v["admissible"], v["max"], v["maximizers"]] ==
                                  out["appendix_R_published"][n] for n, v in tab.items())
    out["total_subsets"] = sum(v["subsets"] for v in tab.values())


def new_point_ok(S, x, P):
    for a in S:
        d = (x - a) % P
        if ((a - d) % P) in S or ((x + d) % P) in S:
            return False
        t = (a + x) % P
        if P % 2 == 1:
            if (t * ((P + 1) // 2)) % P in S:
                return False
        elif t % 2 == 0:
            if (t // 2) in S or (t // 2 + P // 2) % P in S:
                return False
    return True


@section("orbits27_complement")
def sec_orbits(out, bdir):
    P, found, cur, S = 27, [], [], set()

    def rec(start, size):
        if len(cur) == size:
            found.append(tuple(cur))
            return
        if P - start < size - len(cur):
            return
        for x in range(start, P):
            if new_point_ok(S, x, P):
                cur.append(x); S.add(x)
                rec(x + 1, size)
                cur.pop(); S.discard(x)

    rec(0, 8)
    eight = list(found)
    for s in eight:
        assert first_bad_step(list(s), P, 3, 26) is None
    classes = {min(tuple(sorted((x + t) % P for x in s)) for t in range(P)) for s in eight}
    found.clear()
    rec(0, 9)
    c3, neon = (0, 1, 3, 4, 9, 10, 12, 13), (5, 7, 8, 10, 14, 19, 25, 26)
    out["Z27"] = {"eight_subsets": len(eight), "rotation_classes": len(classes), "nine_subsets": len(found),
                  "P_in_list": c3 in set(eight), "Q_in_list": neon in set(eight),
                  "P_Q_same_rotation_class": any(tuple(sorted((x + t) % P for x in c3)) == neon for t in range(P)),
                  "sym_diff_P_Q": len(set(c3) ^ set(neon)), "common": sorted(set(c3) & set(neon))}
    # complement triples at N = 7, 39, 40
    r3 = read_b(Path(bdir) / "b003002.txt")
    comp = {}
    for N in (7, 39, 40):
        target, sols, cur2, blocked = r3[N], [], [], [0] * (N + 2)

        def rec2(pos):
            if len(cur2) == target:
                sols.append(tuple(cur2))
                return
            if pos > N or len(cur2) + r3[N - pos + 1] < target:
                return
            if not blocked[pos]:
                added = []
                for a in cur2:
                    t = 2 * pos - a
                    if t <= N:
                        blocked[t] += 1
                        added.append(t)
                cur2.append(pos)
                rec2(pos + 1)
                cur2.pop()
                for t in added:
                    blocked[t] -= 1
            rec2(pos + 1)

        rec2(1)
        costs = []
        for s in sols:
            Sx = set(s)
            assert ap_free(Sx, 3)
            c = set(range(1, N + 1)) - Sx
            costs.append(sum(1 for a in c for d in range(1, (N - a) // 2 + 1) if a + d in c and a + 2 * d in c))
        comp[str(N)] = {"r3": target, "maximum_sets": len(sols), "min": min(costs), "max": max(costs)}
    out["complement_triples"] = comp
    out["checks"] = {"Z27": out["Z27"]["eight_subsets"] == 2187 and out["Z27"]["rotation_classes"] == 81
                            and out["Z27"]["nine_subsets"] == 0 and out["Z27"]["sym_diff_P_Q"] == 14,
                     "complement": comp["7"] == {"r3": 4, "maximum_sets": 10, "min": 0, "max": 1}
                                   and comp["39"] == {"r3": 14, "maximum_sets": 307, "min": 102, "max": 118}
                                   and comp["40"] == {"r3": 15, "maximum_sets": 20, "min": 110, "max": 113}}


def supports(elements, mul, k):
    idx = {e: i for i, e in enumerate(elements)}
    directed, sup = set(), set()
    for a in elements:
        for g in elements:
            line = [a]
            for _ in range(k - 1):
                line.append(mul(line[-1], g))
            if len(set(line)) == k:
                directed.add(tuple(idx[x] for x in line))
                sup.add(frozenset(idx[x] for x in line))
    return len(directed), len({min(t, t[::-1]) for t in directed}), sup


@section("groups_counts")
def sec_groups(out, bdir):
    res = {}
    for m in (3, 4, 5):
        el = list(product(range(m), repeat=3))
        mul = lambda a, b, m=m: ((a[0] + b[0]) % m, (a[1] + b[1]) % m, (a[2] + b[2] + a[0] * b[1]) % m)
        d, u, sup = supports(el, mul, 4)
        res[f"H_{m}_k4"] = {"directed": d, "reversal_classes": u, "supports": len(sup)}
        if m == 4:
            wit = {0, 4, 5, 6, 9, 11, 12, 13, 14, 16, 18, 20, 21, 22, 24, 26, 33, 35, 36, 37, 38, 40,
                   44, 45, 46, 48, 50, 56, 58, 60, 61, 62}
            res["H_4_k4"]["published_32_witness_free"] = all(not s <= wit for s in sup)
            # parity halves by y-coordinate
            half = {i for i, e in enumerate(el) if e[1] % 2 == 0}
            ins = sum(1 for s in sup if s <= half)
            outs = sum(1 for s in sup if not (s & half))
            res["H_4_k4"]["supports_inside_even_half"] = ins
            res["H_4_k4"]["supports_inside_odd_half"] = outs
            res["H_4_k4"]["supports_crossing"] = len(sup) - ins - outs
            d5, u5, sup5 = supports(el, mul, 5)
            w48 = {i for i, e in enumerate(el) if e[0] != 0}
            res["H_4_k5"] = {"directed": d5, "supports": len(sup5), "witness_48_free": all(not s <= w48 for s in sup5),
                             "increments_with_5_distinct": sum(1 for g in el if len(set(_powers(mul, g, 5))) == 5)}
            # eight disjoint 8-cycles under right multiplication by (1,1,0): at most 6 of 8 per cycle
            g = (1, 1, 0)
            seen, cycles = set(), 0
            for a in el:
                if a in seen:
                    continue
                x, cyc = a, []
                while x not in cyc:
                    cyc.append(x)
                    x = mul(x, g)
                seen.update(cyc)
                cycles += 1
                assert len(cyc) == 8
            best = max(bin(s).count("1") for s in range(256)
                       if not any(all((s >> ((i + j) % 8)) & 1 for j in range(5)) for i in range(8)))
            res["H_4_k5"]["cycles_of_length_8"] = cycles
            res["H_4_k5"]["max_per_8_cycle_without_5_consecutive"] = best
            res["H_4_k5"]["upper_bound_8_cycles"] = cycles * best
    el = list(product(range(4), repeat=3))
    add = lambda a, b: tuple((x + y) % 4 for x, y in zip(a, b))
    d, u, sup = supports(el, add, 4)
    normal = (0, 1, 3, 6, 7, 4, 5, 2)
    enc = lambda bits: sum(b << i for i, b in enumerate(bits))
    w36 = {i for i, x in enumerate(el) if bin(normal[enc([v % 2 for v in x])] & enc([v // 2 for v in x])).count("1") % 2 == 0}
    res["Z4_cubed_k4"] = {"directed": d, "supports": len(sup), "witness_size": len(w36),
                          "witness_free": all(not s <= w36 for s in sup)}
    d5, u5, sup5 = supports(el, add, 5)
    res["Z4_cubed_k5"] = {"supports": len(sup5)}
    el8 = list(product(range(8), repeat=2))
    add8 = lambda a, b: tuple((x + y) % 8 for x, y in zip(a, b))
    d, u, sup = supports(el8, add8, 4)
    res["Z8_squared_k4"] = {"directed": d, "supports": len(sup)}
    out.update(res)
    out["checks"] = {"H4": res["H_4_k4"] == {"directed": 3584, "reversal_classes": 1792, "supports": 832,
                                             "published_32_witness_free": True, "supports_inside_even_half": 96,
                                             "supports_inside_odd_half": 96, "supports_crossing": 640},
                     "H5": res["H_5_k4"] == {"directed": 15500, "reversal_classes": 7750, "supports": 3875},
                     "H3": res["H_3_k4"]["supports"] == 0,
                     "H4_k5": res["H_4_k5"]["supports"] == 512 and res["H_4_k5"]["directed"] == 1024
                              and res["H_4_k5"]["witness_48_free"] and res["H_4_k5"]["upper_bound_8_cycles"] == 48,
                     "Z4^3": res["Z4_cubed_k4"]["supports"] == 448 and res["Z4_cubed_k4"]["witness_size"] == 36
                             and res["Z4_cubed_k4"]["witness_free"] and res["Z4_cubed_k5"]["supports"] == 0,
                     "Z8^2": res["Z8_squared_k4"]["supports"] == 1632}


def _powers(mul, g, k):
    x, out = (0, 0, 0), [(0, 0, 0)]
    for _ in range(k - 1):
        x = mul(x, g)
        out.append(x)
    return out


@section("pg35")
def sec_pg35(out, bdir):
    M = ['10101024214010324122314004133122403041412243', '01100112344001122330011344112334400112240234',
         '00011111111000000001111111222222233333334444', '00000000000111111111111111111111111111111111',
         '10101024210101322014340142323142041234231203', '01100112340011234122334401122440223344001133',
         '00011111110000000111111122222223333333444444', '00000000001111111111111111111111111111111111']

    def norm(p):
        f = pow(next(x for x in p if x), -1, 5)
        return tuple((f * x) % 5 for x in p)

    pts = sorted({norm(x) for x in product(range(5), repeat=4) if any(x)})
    lines = {frozenset([b] + [norm(tuple((u + t * v) % 5 for u, v in zip(a, b))) for t in range(5)])
             for a, b in combinations(pts, 2)}
    res = {"points": len(pts), "lines": len(lines)}
    for i in range(2):
        cap = {norm(tuple(int(c) for c in col)) for col in zip(*M[4 * i:4 * i + 4])}
        spec = {}
        for f in pts:                      # planes are the 156 linear forms up to scalar
            n = sum(1 for x in cap if sum(a * b for a, b in zip(x, f)) % 5 == 0)
            spec[n] = spec.get(n, 0) + 1
        res[f"cap{i + 1}"] = {"size": len(cap), "max_on_a_line": max(len(cap & l) for l in lines),
                              "plane_spectrum": {str(k): spec[k] for k in sorted(spec)},
                              "affine_42_sections": spec.get(2, 0)}
    atlas_idx = [0, 1, 4, 7, 9, 15, 16, 18, 22, 25, 26, 29, 31, 36, 37, 39, 48, 55, 56, 59, 60, 63, 64, 67, 68, 69,
                 78, 79, 81, 82, 83, 85, 91, 92, 94, 100, 101, 103, 109, 110, 111, 117]
    atlas = {norm((1, i // 25, (i // 5) % 5, i % 5)) for i in atlas_idx}
    tri = [l for l in lines if len(l & atlas) == 3]
    res["atlas42"] = {"size": len(atlas), "max_on_a_line": max(len(l & atlas) for l in lines),
                      "outside_points": len(pts) - len(atlas),
                      "outside_points_on_a_3_secant": sum(1 for p in pts if p not in atlas and any(p in l for l in tri))}
    # the elementary bound 49: counting identity for a hypothetical 50-set in AG(3,5)
    res["plane_count_identity"] = {"planes": 155, "sum_X": 50 * 31, "sum_X(X-1)": 50 * 49 * 6,
                                   "sum_(X-6)(X-11)": (50 * 49 * 6 + 50 * 31) - 17 * 50 * 31 + 66 * 155}
    out.update(res)
    out["checks"] = {"geometry": res["points"] == 156 and res["lines"] == 806,
                     "caps": all(res[c]["size"] == 44 and res[c]["max_on_a_line"] == 3 for c in ("cap1", "cap2")),
                     "sections": res["cap1"]["affine_42_sections"] == 8 and res["cap2"]["affine_42_sections"] == 6,
                     "atlas42": res["atlas42"] == {"size": 42, "max_on_a_line": 3, "outside_points": 114,
                                                   "outside_points_on_a_3_secant": 114},
                     "identity_130": res["plane_count_identity"]["sum_(X-6)(X-11)"] == 130}


@section("csajbok_nagy_interval")
def sec_cn(out, bdir):
    """Lemma 3.3 of arXiv:2606.30186v1 (read 2026-12-01): d_1 = 1, 2 S_i + 1 <= d_{i+1} <= 3 S_i + 1; the
    2^n subset sums P are S_n-complete: P is (2,-1)-avoiding and P u (2P -. P) = [-S_n, 2 S_n].
    Consequence tested here: for every N in a range there is an inclusion-maximal 3-AP-free subset of an
    integer interval of length N with at most 2 sqrt(N) elements."""
    def build(n, R):
        # choose d_2..d_n greedily so that S_n = R; returns d list or None
        lo = [1]; hi = [1]
        for _ in range(n - 1):
            lo.append(3 * lo[-1] + 1); hi.append(4 * hi[-1] + 1)
        if not (lo[-1] <= R <= hi[-1]):
            return None
        d, S = [1], 1
        for i in range(1, n):
            rem = n - 1 - i
            for cand in range(2 * S + 1, 3 * S + 2):
                s2 = S + cand
                l2, h2 = s2, s2
                for _ in range(rem):
                    l2, h2 = 3 * l2 + 1, 4 * h2 + 1
                if l2 <= R <= h2:
                    d.append(cand); S = s2
                    break
            else:
                return None
        return d if S == R else None

    def check(N):
        best = None
        for n in range(1, 12):
            # need R + 1 <= N <= 3R + 1
            for R in range(max(1, ceil((N - 1) / 3)), N):
                d = build(n, R)
                if d:
                    best = (n, R, d)
                    break
            if best:
                break
        if not best:
            return None
        n, R, d = best
        P = {sum(x for x, e in zip(d, bits) if e) for bits in product((0, 1), repeat=n)}
        # interval I of length N with [0,R] inside I inside [-R, 2R]
        a = -min(R, N - 1 - R)
        I = range(a, a + N)
        assert a >= -R and a + N - 1 <= 2 * R and a <= 0 and a + N - 1 >= R
        T = {2 * y - x for x in P for y in P if x != y}      # points completing a 3-AP x, y, 2y-x
        free = not (T & P)
        endpoint_only = all((z in P) or (z in T) for z in I)
        maximal = endpoint_only and T | P == set(range(-R, 2 * R + 1))
        return {"n": n, "R": R, "size": len(P), "free": free, "maximal": maximal, "endpoint_completion": endpoint_only,
                "ratio": len(P) / sqrt(N)}

    bad, worst, uncovered = [], 0.0, []
    for N in range(41, 1500):
        r = check(N)
        if r is None:
            uncovered.append(N)
            continue
        if not (r["free"] and r["maximal"] and r["endpoint_completion"]):
            bad.append(N)
        worst = max(worst, r["ratio"])
    out.update({"N_range": [41, 1499], "uncovered": uncovered[:20], "failed": bad[:20],
                "max_size_over_sqrtN": round(worst, 6), "numerical_approximation_note": "ratio is a float",
                "example_N100": check(100), "example_N1000": check(1000)})
    out["checks"] = {"all_covered_and_maximal": not uncovered and not bad, "ratio_below_2": worst < 2}


@section("arithmetic")
def sec_arith(out, bdir):
    a = {}
    # Appendix M item 3: "worst finite excess max_{1<=r<=18}(SA_R2(r) - r/2) = 1 (at r = 14)"
    r3 = read_b(Path(bdir) / "b003002.txt")
    exc = {r: F(r3[r]) - F(r, 2) for r in range(1, 19)}          # SA_R2(r) >= r3(r): integral points are feasible
    a["appM_lower_bound_on_excess_by_r"] = {str(r): str(v) for r, v in exc.items() if v >= 1}
    a["appM_max_excess_lower_bound"] = [str(max(exc.values())), max(exc, key=exc.get)]
    a["appM_claim_max_excess_is_1_false"] = max(exc.values()) > 1
    u19 = F(22829073, 2500000)
    a["appM_three_19_blocks_plus_5"] = {"N": 62, "bound": str(3 * u19 + 4), "half": "31",
                                        "bound_below_half": 3 * u19 + 4 < 31}
    a["appM_four_19_blocks_plus_5"] = {"N": 81, "bound": str(4 * u19 + 4), "bound_below_half": 4 * u19 + 4 < F(81, 2)}
    a["appM_saving_per_19_block"] = str(F(19, 2) - u19)
    a["sa2_17_18_19_per_site"] = [float(F(20715833, 2500000) / 17), float(F(43538257, 5000000) / 18), float(u19 / 19)]
    a["sa2_limit_26"] = [str(F(123372457, 260000000)), F(123372457, 260000000) == F("0.47450945"),
                         F(9490189, 20000000) == F(123372457, 260000000)]
    a["sa2_20_limit"] = [str(F(1198211, 2500000)), float(F(1198211, 2500000)), F(1198211, 125000) / 20 == F(1198211, 2500000)]
    a["l2_23_below_0.403162"] = F(46363623121702599, 115000000000000000) < F("0.403162")
    a["sa1_4N_over_7"] = [str(F(4 * 60, 7)), round(4 * 60 / 7, 4), str(F(4 * 70, 7))]
    # ladder arithmetic
    a["drops"] = {"19": str(F(6, 19) - F(8, 27)), "ratio_19_to_13": str((F(6, 19) - F(8, 27)) / (F(56, 177) - F(6, 19))),
                  "12_13": str(F(56, 177) - F(6, 19)), "52_at_least": str(F(3, 13) - F(11, 48)),
                  "52_bracket_width": str(F(11, 48) - F(14, 65)), "k4_22_23": str(F(16, 39) - F(11, 27)),
                  "k4_width_23_55": str(F(23, 55) - F(11, 27)), "k4_18_43_minus_23_55": str(F(18, 43) - F(23, 55)),
                  "k4_width_18_43": str(F(18, 43) - F(11, 27)), "k5_25_at_least": str(F(16, 25) - F(5, 8)),
                  "old_27_width": str(F(384, 1321) - F(2, 7)), "scalar_minus_local": str(F(25, 86) - F(384, 1321)),
                  "D39_4_17_width": str(F(4, 17) - F(3, 13))}
    beta = {}
    for (lo, hi), v in [((1, 2), "2/3"), ((3, 3), "1/2"), ((4, 8), "4/9"), ((9, 9), "2/5"), ((10, 10), "4/11"),
                        ((11, 11), "1/3"), ((12, 12), "56/177"), ((13, 18), "6/19"), ((19, 26), "8/27"), ((27, 27), "2/7"),
                        ((28, 28), "8/29"), ((29, 36), "10/37"), ((37, 38), "10/39"), ((39, 51), "3/13")]:
        for D in range(lo, hi + 1):
            beta[D] = F(v)
    dbl = {D: str(beta[2 * D] / beta[D]) for D in range(1, 26)}
    pub = "1 2/3 8/9 1 9/11 42/59 27/38 27/38 15/19 22/27 8/9 59/63 76/81 76/87 95/111 95/111 95/111 95/111 45/52 " \
          "81/104 81/104 81/104 81/104 81/104 81/104".split()
    a["doubling_exact_matches_published"] = [dbl[D] for D in range(1, 26)] == pub
    a["doubling_26_32"] = {str(D): [str(F(14, 65) / beta[D]), str(F(11, 48) / beta[D])] for D in range(26, 33)}
    a["doubling_26_32_published"] = {"26": ["189/260", "99/128"], "27": ["49/65", "77/96"], "28": ["203/260", "319/384"],
                                     "29": ["259/325", "407/480"]}
    a["doubling_intervals_match"] = all(a["doubling_26_32"][k] == v for k, v in a["doubling_26_32_published"].items())
    a["strict_decreases_and_runs"] = [sum(1 for D in range(1, 51) if beta[D] > beta[D + 1]),
                                      1 + sum(1 for D in range(1, 51) if beta[D] != beta[D + 1])]
    a["appK_G_39"] = [round(log(13 / 3), 4), round(log(13 / 3) / sqrt(log(39)), 4), round(log(13 / 3) / log(39), 4)]
    # ratio thresholds and crossover
    thr = {}
    for t in (6, 9, 12):
        m = 3
        while not ((m - 1).bit_length() > t):
            m += 1
        thr[f"1/{t}"] = m
    a["ratio_thresholds_m"] = thr
    a["adjacent_ratio_counts"] = {"j=3..64": 64 - 3 + 1, "j=3..4096": 4096 - 3 + 1}

    def E(L):
        return -(L / log(L)) ** (1 / 6) + L ** (1 / 7)
    lo, hi = 1e9, 1e10
    for _ in range(200):
        mid = (lo + hi) / 2
        if E(mid) > 0:
            lo = mid
        else:
            hi = mid
    a["crossover_logN_numerical_approximation"] = lo
    a["E_at_10^200_numerical_approximation"] = round(E(200 * log(10)), 3)
    # constants
    a["const_555tery"] = round(2 * sqrt(log(250 / 73)), 8)
    a["const_ehps"] = round(2 * sqrt(log(24 / 7)), 8)
    a["250*7<24*73"] = 250 * 7 < 24 * 73
    a["base2_ehps"] = round(2 * sqrt(log(24 / 7) / log(2)), 4)
    a["behrend_natural"] = round(2 * sqrt(2) * sqrt(log(2)), 4)
    a["ripple_coeff"] = round(log(2) ** 1.5 / (4 * sqrt(2)), 6)
    # counting data from OEIS A334187 (size-refined triangle) and A304884
    flat = [v for _, v in sorted(read_b(Path(bdir) / "b334187.txt").items())]
    rows, pos, n = {}, 0, 0
    r3[0] = 0
    while pos < len(flat):
        rows[n] = flat[pos:pos + r3[n] + 1]
        pos += r3[n] + 1
        n += 1
    a["A334187_rows"] = [0, n - 1, len(flat)]
    a["lc_failures_all_indices_through_70"] = [[N, j] for N, row in rows.items() for j in range(1, len(row) - 1)
                                               if row[j] ** 2 < row[j - 1] * row[j + 1]]
    a["top3"] = {str(N): rows[N][-3:] for N in (58, 59, 63, 64, 65)}
    a["I3_from_row_sums"] = {str(N): sum(rows[N]) for N in (32, 34, 36, 38, 40, 60)}
    a["I3_2D_D1_16"] = [sum(rows[2 * D]) for D in range(1, 17)]
    a["I3_2D_matches_published_states"] = a["I3_2D_D1_16"] == [4, 13, 40, 106, 278, 705, 1760, 4151, 9526, 20944, 45589,
                                                              96847, 204380, 425859, 880288, 1794256]
    a["state_growth_per_D_18_to_19"] = round(sum(rows[38]) / sum(rows[36]), 4)
    a["log2_I3_60_over_r3_numerical_approximation"] = round(log(sum(rows[60])) / log(2) / r3[60], 3)
    a["lc_74"] = [278 ** 2, 79166, 79166 - 278 ** 2]
    a["neon_ratios_63_64_65"] = [round(rows[N][-2] ** 2 / (rows[N][-3] * rows[N][-1]), 4) for N in (63, 64, 65)]
    cap = read_b(Path(bdir) / "b304884.txt")
    a["A304884"] = {str(nn): cap[nn] for nn in (13, 19, 27, 28, 29, 37, 39, 52, 53, 59, 61, 65)}
    a["A304884_max_n"] = max(cap)
    a["pow_3_7"] = 3 ** 7
    a["behrend_horizon_27^11"] = 27 ** 11
    a["H5_counts_arith"] = {"points_PG35": (5 ** 4 - 1) // 4, "lines_PG35": (5 ** 4 - 1) * (5 ** 4 - 5) // ((5 ** 2 - 1) * (5 ** 2 - 5))}
    a["join_cost_multiplicities_sum"] = sum([22, 84, 214, 204, 177, 75, 8])
    a["cyclic_checks"] = {"52*51": 52 * 51, "65*64": 65 * 64, "28*27": 28 * 27}
    a["four22_integer_bounds"] = {"n77": [(7 * 77 + 82) // 16, (13 * 77 + 178) // 31],
                                  "n78": [(7 * 78 + 82) // 16, (13 * 78 + 178) // 31],
                                  "n65_third_vs_second": [(18 * 65 + 248) // 43, (13 * 65 + 178) // 31],
                                  "n1324": [(18 * 1324 + 248) // 43, (13 * 1324 + 178) // 31],
                                  "n2344_23_55_vs_18_43": [(23 * 2344 + 318) // 55, (18 * 2344 + 248) // 43],
                                  "n77_23_55_vs_18_43": [(23 * 77 + 318) // 55, (18 * 77 + 248) // 43]}
    out.update(a)


def main():
    out_path, bdir = Path(sys.argv[1]), sys.argv[2]
    want = sys.argv[3:] or list(SECTIONS)
    if out_path.exists():
        LOG["sections"] = json.loads(out_path.read_text(encoding="ascii")).get("sections", {})
    LOG["script_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    LOG["inputs_sha256"] = {f: hashlib.sha256((Path(bdir) / f).read_bytes()).hexdigest()
                            for f in ("b003002.txt", "b003003.txt", "b003004.txt", "b334187.txt", "b304884.txt")}
    for name in want:
        t0 = time.time()
        o = {}
        SECTIONS[name](o, bdir)
        o["_seconds"] = round(time.time() - t0, 2)
        LOG["sections"][name] = o
        out_path.write_text(json.dumps(LOG, indent=1, sort_keys=True), encoding="ascii")
        print(name, "done in", o["_seconds"], "s", "| checks:", json.dumps(o.get("checks", {}), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
