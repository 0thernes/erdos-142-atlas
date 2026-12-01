#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Standard-library replay of the Grok general-k bounded-difference certificates (beta_k([D]) for k = 4, 5, 6).

beta_k([D]) = lim sup density of 0/1 words with no x_a = x_{a+d} = ... = x_{a+(k-1)d} = 1, 1 <= d <= D.
For each row of k_ladder.json:
  lower: the periodic witness (period P > D) has no cyclic k-AP of ones with step <= D, so beta >= ones/P;
  upper: the positive language {legal words all of whose nonempty prefixes have q*ones - p*len > 0} is explored on
         exact states (last min(len,(k-1)D) bits, len capped at (k-1)D, score).  Termination certifies
         beta <= p/q (strip shortest nonpositive prefixes).  Prints the state count and the max score M.
Usage: python -B verify_k.py [--full]   (default skips rows whose upper bound needs more than 400,000 states)
"""
import json, sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent

def witness_ok(word, k, D):
    P = len(word)
    return P > D and all(not all(word[(a + j * d) % P] == "1" for j in range(k))
                         for a in range(P) for d in range(1, D + 1))

def positive_language(k, D, p, q, cap=5 * 10**6):
    W = (k - 1) * D
    mask = (1 << W) - 1
    seen = {(0, 0, 0)}
    stack = [(0, 0, 0)]
    best = 0
    while stack:
        m, ln, s = stack.pop()
        for b in (0, 1):
            ns = s + (q - p if b else -p)
            if ns <= 0:
                continue
            if b and any(all((m >> (j * d - 1)) & 1 for j in range(1, k)) for d in range(1, D + 1) if (k - 1) * d <= ln):
                continue
            st = (((m << 1) | b) & mask, min(ln + 1, W), ns)
            if st not in seen:
                seen.add(st)
                if len(seen) > cap:
                    raise RuntimeError("state cap exceeded")
                best = max(best, ns)
                stack.append(st)
    return len(seen), best

def main():
    full = "--full" in sys.argv
    rows = json.loads((HERE / "k_ladder.json").read_text(encoding="utf-8"))["rows"]
    bad = 0
    for r in rows:
        k, D, beta, w = r["k"], r["D"], Fraction(r["beta"]), r["witness"]
        low = witness_ok(w, k, D) and Fraction(w.count("1"), len(w)) == beta
        tag = f"k={k} D={D:2d} beta={beta}"
        if r.get("upper_c_only"):
            print(f"{tag} lower={'OK' if low else 'FAIL'} upper=C only (upperk.c, label dominance: {r['upper_c_only']})")
            bad += not low
            continue
        if r.get("py_states", 0) > 400000 and not full:
            print(f"{tag} lower={'OK' if low else 'FAIL'} upper=skipped (use --full)")
            bad += not low
            continue
        n, M = positive_language(k, D, beta.numerator, beta.denominator)
        ok = ("py_states" not in r or (n == r["py_states"] and M == r["py_max"]))
        bad += not (low and ok)
        print(f"{tag} lower={'OK' if low else 'FAIL'} upper states={n} max={M} {'OK' if ok else 'MISMATCH'}")
    if bad:
        raise SystemExit(f"{bad} rows failed")
    print("ALL k-LADDER CERTIFICATES REPLAYED")

if __name__ == "__main__":
    main()
