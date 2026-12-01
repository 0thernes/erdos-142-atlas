#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent Python replay of the Grok beta_3([D]) ladder certificates (standard library only).

For each row (D, p/q, witness):
  * lower: the periodic witness (period P > D) has no x_a = x_{a+d} = x_{a+2d} = 1 (indices mod P), 1 <= d <= D,
    so beta_3([D]) >= ones/P = p/q;
  * upper: the "positive language" L = {legal words all of whose nonempty prefixes have score q*ones - p*len > 0}
    is explored on states (last min(len, 2D) bits, len capped at 2D, score).  The next bit's legality depends only
    on those bits, so the exploration is exact.  If it terminates, every word in L has score <= M, and stripping
    shortest nonpositive prefixes shows every legal word has score <= M; hence beta_3([D]) <= p/q.
Usage: python -B verify.py [--full]   (default skips rows with more than 600,000 states)
"""
import json, sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent

def witness_ok(word, D):
    P = len(word)
    if P <= D:
        return False
    return all(not (word[a] == "1" and word[(a + d) % P] == "1" and word[(a + 2 * d) % P] == "1")
               for a in range(P) for d in range(1, D + 1))

def positive_language(D, p, q, cap_states=10**8):
    W = 2 * D
    mask = (1 << W) - 1
    start = (0, 0, 0)
    seen = {start}
    stack = [start]
    best = 0
    while stack:
        m, ln, s = stack.pop()
        for b in (0, 1):
            ns = s + (q - p if b else -p)
            if ns <= 0:
                continue
            if b and any((m >> (d - 1)) & 1 and (m >> (2 * d - 1)) & 1 for d in range(1, D + 1) if 2 * d <= ln):
                continue
            st = (((m << 1) | b) & mask, min(ln + 1, W), ns)
            if st not in seen:
                seen.add(st)
                if len(seen) > cap_states:
                    raise RuntimeError("state cap exceeded")
                best = max(best, ns)
                stack.append(st)
    return len(seen), best

def main():
    full = "--full" in sys.argv
    rows = json.loads((HERE / "ladder.json").read_text(encoding="utf-8"))["rows"]
    bad = 0
    for r in rows:
        D, beta = r["D"], Fraction(r["beta"])
        w = r["witness"]
        ok_low = witness_ok(w, D) and Fraction(w.count("1"), len(w)) == beta
        if r["states"] > 600000 and not full:
            print(f"D={D:2d} beta={beta} lower={'OK' if ok_low else 'FAIL'} upper=skipped ({r['states']} states; use --full)")
            bad += not ok_low
            continue
        n, M = positive_language(D, beta.numerator, beta.denominator)
        ok_up = (n == r["states"] and M == r["max_score"])
        bad += not (ok_low and ok_up)
        print(f"D={D:2d} beta={beta} lower={'OK' if ok_low else 'FAIL'} upper states={n} max={M} {'OK' if ok_up else 'MISMATCH'}")
    if bad:
        raise SystemExit(f"{bad} rows failed")
    print("ALL LADDER CERTIFICATES REPLAYED")

if __name__ == "__main__":
    main()
