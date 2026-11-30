"""Separate checker for the bounded-difference plateau certificate (k = 3).

AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, PL plateau certifier), 2026-11-30 PT.

This file shares no code with plateau_gen.c.  It works on character strings:
a window is a string of W = 2D characters '0'/'1', read oldest first, and the
new symbol is appended on the right.  Two strings of equal length are tested
for a common '1' by adding them as decimal numerals and looking for the digit
'2' (no carries can occur).  Binary integers appear only as sort keys, via
int(window, 2), so that windows can be found by bisection; for windows of one
length, ascending int order is lexicographic string order.

Subcommands
  cert   enumerate every 3-AP-free window of length 2D (lexicographic order),
         rebuild every edge from the strings, and check
             h[v] >= h[u] + q*b - p      on every edge u --b--> v,
         where h is the certificate in the same (ascending) order.  Compares
         |V| and |E| with the OEIS A051013 b-file at n = 2D and n = 2D + 1.
         Optional: check witness words as closed walks against h, and a
         perturbation test that must fail.
  words  check periodic words: exact density, no 3-AP of step <= M in the
         cyclic extension (two methods), smallest step with a 3-AP, plus
         negative tests that must be rejected.
  cycle  check a cyclic word reported by the generator when a bound is
         refuted: no 3-AP of step <= D in its cyclic extension and density
         strictly greater than p/q.

Run with: py -3.12 -I plateau_check.py <subcommand> ...
"""

import argparse
import gzip
import hashlib
import json
import sys
from array import array
from bisect import bisect_left
from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------- string helpers

def common_one(a, b):
    """True iff equal-length '0'/'1' strings a, b have a '1' in the same place."""
    if not a:
        return False
    return "2" in str(int(a) + int(b))


def new_one_conflicts(s, m):
    """Would a '1' appended to s (length i >= 2m) complete a 3-AP of step d <= m?

    Positions of the earlier terms are i - d and i - 2d.  With r = s reversed,
    r[t] is position i-1-t (d = t+1) and r[1 + 2t] is position i-2-2t (2d).
    """
    if m <= 0:
        return False
    r = s[::-1]
    return common_one(r[:m], r[1:2 * m:2])


def enumerate_windows(width):
    """All 3-AP-free strings of the given length, as ints, in lexicographic order."""
    out = array("Q")
    stack = [""]
    while stack:
        s = stack.pop()
        i = len(s)
        if i == width:
            out.append(int(s, 2) if s else 0)
            continue
        # Children pushed '1' first so that '0' is expanded first (lexicographic order).
        if not new_one_conflicts(s, i // 2):
            stack.append(s + "1")
        stack.append(s + "0")
    return out


def read_bfile(path):
    values = {}
    with open(path, "r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            n_str, a_str = line.split()
            values[int(n_str)] = int(a_str)
    return values


def load_h(path, dtype, count):
    typecode = {"u8": "B", "u16le": "H", "i64le": "q"}[dtype]
    with gzip.open(path, "rb") as fh:
        raw = fh.read()
    h = array(typecode)
    if h.itemsize * count != len(raw):
        raise SystemExit(f"certificate length {len(raw)} bytes does not match {count} windows of {dtype}")
    h.frombytes(raw)
    if sys.byteorder != "little" and h.itemsize > 1:
        h.byteswap()
    return h


def find(V, value):
    k = bisect_left(V, value)
    if k < len(V) and V[k] == value:
        return k
    return -1


def check_edges(V, h, D, p, q):
    """Rebuild every edge from strings; count edges and inequality violations."""
    width = 2 * D
    fmt = "0%db" % width
    edges = violations = missing = 0
    first_violation = None
    tight_example = None
    for j in range(len(V)):
        w = format(V[j], fmt)
        tail = w[1:]
        hj = h[j]
        for bit in ("0", "1"):
            if bit == "1" and new_one_conflicts(w, D):
                continue
            k = find(V, int(tail + bit, 2))
            if k < 0:
                missing += 1
                continue
            edges += 1
            weight = q * (1 if bit == "1" else 0) - p
            slack = h[k] - (hj + weight)
            if slack < 0:
                violations += 1
                if first_violation is None:
                    first_violation = {"from": w, "bit": bit, "slack": slack}
            elif slack == 0 and tight_example is None:
                tight_example = (j, k)
    return edges, violations, missing, first_violation, tight_example


def walk_word(V, h, D, p, q, word):
    """Treat a periodic word as a closed walk: every window must be in V,
    every append allowed; returns total weight and the slacks along one period."""
    width = 2 * D
    reps = width // len(word) + 3
    u = word * reps          # a stretch of the bi-infinite periodic word
    start = width            # every step t has a full window u[t-width:t] before it
    slacks = []
    total = 0
    for t in range(start, start + len(word)):
        w_from = u[t - width:t]
        w_to = u[t - width + 1:t + 1]
        bit = u[t]
        if bit == "1" and new_one_conflicts(w_from, D):
            return {"admissible": False, "reason": f"append at offset {t} completes a 3-AP of step <= {D}"}
        i_from, i_to = find(V, int(w_from, 2)), find(V, int(w_to, 2))
        if i_from < 0 or i_to < 0:
            return {"admissible": False, "reason": "window not in vertex set"}
        weight = q * (1 if bit == "1" else 0) - p
        total += weight
        slacks.append(h[i_to] - h[i_from] - weight)
    return {"admissible": True, "period": len(word), "total_weight": total,
            "slack_sum": sum(slacks), "min_slack": min(slacks), "max_slack": max(slacks)}


# ---------------------------------------------------------------- periodic words

def ap_hits_modular(word, maxstep):
    n = len(word)
    return [(s, d) for d in range(1, maxstep + 1) for s in range(n)
            if word[s] == "1" and word[(s + d) % n] == "1" and word[(s + 2 * d) % n] == "1"]


def ap_hits_unrolled(word, maxstep):
    n = len(word)
    copies = (n + 2 * maxstep) // n + 2
    u = word * copies
    hits = []
    for d in range(1, maxstep + 1):
        for s in range(n):
            if u[s] == "1" and u[s + d] == "1" and u[s + 2 * d] == "1":
                hits.append((s, d))
    return hits


def smallest_ap_step(word):
    n = len(word)
    for d in range(1, 3 * n + 1):
        for s in range(n):
            if word[s] == "1" and word[(s + d) % n] == "1" and word[(s + 2 * d) % n] == "1":
                return d, s
    return None, None


def word_report(word, maxstep):
    if not word or set(word) - {"0", "1"}:
        raise SystemExit("word must be a nonempty 0/1 string")
    hits_a = ap_hits_modular(word, maxstep)
    hits_b = ap_hits_unrolled(word, maxstep)
    if sorted(hits_a) != sorted(hits_b):
        raise SystemExit("internal disagreement between the two 3-AP scans")
    step, start = smallest_ap_step(word)
    ones = word.count("1")
    return {"word": word, "period": len(word), "ones": ones,
            "density": str(Fraction(ones, len(word))),
            "maxstep": maxstep, "ap_hits_up_to_maxstep": len(hits_a),
            "first_hit": list(hits_a[0]) if hits_a else None,
            "smallest_ap_step_in_cyclic_extension": step, "its_start": start,
            "passes": not hits_a}


def residues(word):
    return sorted(i for i, c in enumerate(word) if c == "1")


def affine_images(S, T, n):
    """Number of maps x -> a*x + b (mod n), gcd(a, n) = 1, taking T onto S."""
    target = set(S)
    count = 0
    for a in range(1, n):
        if gcd(a, n) != 1:
            continue
        for b in range(n):
            if {(a * x + b) % n for x in T} == target:
                count += 1
    return count


def ternary_tree(S, levels):
    """Each occupied class mod 3^(j-1) has exactly two occupied lifts mod 3^j,
    for j = 1..levels, and S has 2^levels elements (one per class mod 3^levels)."""
    if len(S) != 2 ** levels:
        return False
    for j in range(1, levels + 1):
        lo, hi = 3 ** (j - 1), 3 ** j
        parents = {x % lo for x in S}
        for c in parents:
            lifts = {x % hi for x in S if x % lo == c}
            if len(lifts) != 2:
                return False
    return True


# ---------------------------------------------------------------- subcommands

def cmd_cert(args):
    D, p, q = args.D, args.p, args.q
    width = 2 * D
    result = {"tool": "plateau_check.py cert", "k": 3, "D": D, "W": width, "p": p, "q": q}
    bfile = read_bfile(args.bfile)
    V = enumerate_windows(width)
    if V[0] != 0:
        raise SystemExit("zero window is not first")
    vertices = len(V)
    if sys.byteorder != "little":
        raise SystemExit("this checker assumes a little-endian host for the hash")
    result["vertices"] = vertices
    result["vertex_list_sha256_u64le"] = hashlib.sha256(V.tobytes()).hexdigest()
    if args.states_sha256:
        result["vertex_list_matches_generator"] = (result["vertex_list_sha256_u64le"] == args.states_sha256)
    result["A051013_at_2D"] = bfile.get(width)
    result["A051013_at_2D_plus_1"] = bfile.get(width + 1)
    h = load_h(args.h, args.dtype, vertices)
    result["certificate_sha256_gz"] = hashlib.sha256(open(args.h, "rb").read()).hexdigest()
    edges, violations, missing, first_violation, tight = check_edges(V, h, D, p, q)
    result["edges"] = edges
    result["edge_inequality_violations"] = violations
    result["first_violation"] = first_violation
    result["successor_not_in_vertex_set"] = missing
    result["h_zero_window"] = h[0]
    result["h_max"] = max(h)
    result["h_min"] = min(h)
    excess = result["h_max"] - result["h_zero_window"]
    result["prefix_excess_C"] = excess
    result["bound"] = (f"every word of length L with no 3-AP of step <= {D} has at most "
                       f"({p}L + {excess})/{q} ones")
    result["vertices_equal_A051013"] = (vertices == bfile.get(width))
    result["edges_equal_A051013"] = (edges == bfile.get(width + 1))
    result["certificate_valid"] = (violations == 0 and missing == 0)
    if args.witness:
        result["witness_walks"] = {}
        for word in args.witness:
            result["witness_walks"][word] = walk_word(V, h, D, p, q, word)
    if args.perturb_test:
        if tight is None:
            raise SystemExit("no tight edge found for the perturbation test")
        j, k = tight
        h2 = array(h.typecode, h)
        if h2[k] == 0:
            h2[j] += 1  # raise the tail instead
            changed = ("raise h at tail of a tight edge by 1", j)
        else:
            h2[k] -= 1
            changed = ("lower h at head of a tight edge by 1", k)
        e2, v2, m2, fv2, _ = check_edges(V, h2, D, p, q)
        result["perturbation_test"] = {"change": changed[0], "window_index": changed[1],
                                       "violations_found": v2, "rejected": v2 > 0}
    ok = result["certificate_valid"] and result["vertices_equal_A051013"] and result["edges_equal_A051013"]
    if args.states_sha256:
        ok = ok and result["vertex_list_matches_generator"]
    if args.perturb_test:
        ok = ok and result["perturbation_test"]["rejected"]
    result["all_checks_pass"] = ok
    emit(result, args.out)
    return 0 if ok else 1


def cmd_words(args):
    result = {"tool": "plateau_check.py words", "maxstep": args.maxstep, "positive": [], "negative": []}
    ok = True
    for word in args.word:
        rep = word_report(word, args.maxstep)
        rep["expected"] = "pass"
        ok = ok and rep["passes"]
        result["positive"].append(rep)
    for word, maxstep in negative_cases(args.word[0] if args.word else None):
        rep = word_report(word, maxstep)
        rep["expected"] = "reject"
        ok = ok and not rep["passes"]
        result["negative"].append(rep)
    # Boundary control: steps exactly at the cutoff.
    boundary = "1" + "0" * 25 + "1" + "0" * 25 + "1" + "0" * 7  # ones at 0, 26, 52; period 60
    rep_in = word_report(boundary, 26)
    rep_out = word_report(boundary, 25)
    result["boundary_control"] = {"word_ones": residues(boundary), "period": len(boundary),
                                  "maxstep26_rejected": not rep_in["passes"],
                                  "maxstep25_passes": rep_out["passes"]}
    ok = ok and (not rep_in["passes"]) and rep_out["passes"]
    if args.structure and len(args.word) >= 1:
        cantor = [0, 1, 3, 4, 9, 10, 12, 13]
        structure = {}
        for word in args.word:
            S = residues(word)
            if len(word) == 27:
                structure[word] = {"residues": S,
                                   "affine_images_of_Cantor_C3_mod27": affine_images(S, cantor, 27),
                                   "ternary_tree_two_of_three_lifts": ternary_tree(S, 3)}
        result["structure_mod27"] = structure
    result["all_checks_pass"] = ok
    emit(result, args.out)
    return 0 if ok else 1


def negative_cases(base):
    cases = []
    if base and len(base) == 27:
        S = residues(base)
        # Add a one that completes a short-step progression with two existing ones.
        for a in S:
            for b in S:
                if b > a and 2 * b - a < 27 and base[2 * b - a] == "0":
                    flipped = base[:2 * b - a] + "1" + base[2 * b - a + 1:]
                    cases.append((flipped, 26))
                    break
            if cases:
                break
    cases.append(("111" + "0" * 24, 26))                       # step 1
    wrap = ["0"] * 27
    for i in (0, 25, 26):
        wrap[i] = "1"
    cases.append(("".join(wrap), 26))                          # step 1 only through the wrap
    cases.append(("1" * 27, 26))                               # everything
    return cases


def cmd_cycle(args):
    with open(args.word_file, "r", encoding="ascii") as fh:
        word = fh.read().strip()
    rep = word_report(word, args.D)
    dens = Fraction(rep["ones"], rep["period"])
    claimed = Fraction(args.p, args.q)
    result = {"tool": "plateau_check.py cycle", "D": args.D, "claimed_bound": str(claimed),
              "cycle": rep, "density_exceeds_claimed_bound": dens > claimed,
              "refutes_claimed_bound": rep["passes"] and dens > claimed}
    result["all_checks_pass"] = result["refutes_claimed_bound"]
    emit(result, args.out)
    return 0 if result["all_checks_pass"] else 1


def emit(result, out):
    text = json.dumps(result, indent=1, sort_keys=True) + "\n"
    if out:
        with open(out, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
    sys.stdout.write(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("cert")
    c.add_argument("--D", type=int, required=True)
    c.add_argument("--p", type=int, required=True)
    c.add_argument("--q", type=int, required=True)
    c.add_argument("--h", required=True, help="gzip file with h in ascending window order")
    c.add_argument("--dtype", required=True, choices=["u8", "u16le", "i64le"])
    c.add_argument("--bfile", required=True, help="OEIS b051013.txt")
    c.add_argument("--states-sha256", default=None)
    c.add_argument("--witness", nargs="*", default=[])
    c.add_argument("--perturb-test", action="store_true")
    c.add_argument("--out", default=None)
    w = sub.add_parser("words")
    w.add_argument("--word", nargs="+", required=True)
    w.add_argument("--maxstep", type=int, required=True)
    w.add_argument("--structure", action="store_true")
    w.add_argument("--out", default=None)
    y = sub.add_parser("cycle")
    y.add_argument("--word-file", required=True)
    y.add_argument("--D", type=int, required=True)
    y.add_argument("--p", type=int, required=True)
    y.add_argument("--q", type=int, required=True)
    y.add_argument("--out", default=None)
    args = ap.parse_args()
    handler = {"cert": cmd_cert, "words": cmd_words, "cycle": cmd_cycle}[args.cmd]
    sys.exit(handler(args))


if __name__ == "__main__":
    main()
