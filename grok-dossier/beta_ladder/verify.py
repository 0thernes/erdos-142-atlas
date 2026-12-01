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
import argparse
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent

def witness_ok(word, D):
    if not isinstance(word, str) or not word or any(bit not in "01" for bit in word):
        return False
    P = len(word)
    if P <= D:
        return False
    return all(not (word[a] == "1" and word[(a + d) % P] == "1" and word[(a + 2 * d) % P] == "1")
               for a in range(P) for d in range(1, D + 1))

def positive_language(D, p, q, cap_states=10**8):
    W = 2 * D
    mask = (1 << W) - 1
    # Bits preceding the word are zero, so unavailable predecessors cannot complete an AP.
    forbidden = [((1 << (d - 1)) | (1 << (2 * d - 1))) for d in range(1, D + 1)]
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
            if b and any(m & required == required for required in forbidden):
                continue
            st = (((m << 1) | b) & mask, min(ln + 1, W), ns)
            if st not in seen:
                seen.add(st)
                if len(seen) > cap_states:
                    raise RuntimeError("state cap exceeded")
                best = max(best, ns)
                stack.append(st)
    return len(seen), best

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="Include the larger Python state searches.")
    full = parser.parse_args(argv).full
    rows = json.loads((HERE / "ladder.json").read_text(encoding="utf-8"))["rows"]
    if not isinstance(rows, list) or not rows:
        raise SystemExit("Expected a nonempty list of certificate rows")
    bad = lower_passed = upper_passed = skipped = 0
    for r in rows:
        D, beta = r["D"], Fraction(r["beta"])
        w = r["witness"]
        if type(D) is not int or D < 1 or not 0 < beta < 1:
            raise SystemExit("Invalid cutoff, progression length or density")
        ok_low = witness_ok(w, D) and Fraction(w.count("1"), len(w)) == beta
        if "period" in r:
            ok_low = ok_low and r["period"] == len(w)
        lower_passed += ok_low
        if r["states"] > 600000 and not full:
            print(f"D={D:2d} beta={beta} lower={'OK' if ok_low else 'FAIL'} upper=skipped ({r['states']} states; use --full)")
            skipped += 1
            bad += not ok_low
            continue
        n, M = positive_language(D, beta.numerator, beta.denominator)
        ok_up = (n == r["states"] and M == r["max_score"])
        upper_passed += ok_up
        bad += not (ok_low and ok_up)
        print(f"D={D:2d} beta={beta} lower={'OK' if ok_low else 'FAIL'} upper states={n} max={M} {'OK' if ok_up else 'MISMATCH'}")
    print(f"rows={len(rows)} lower_passed={lower_passed} python_upper_passed={upper_passed} "
          f"python_upper_skipped={skipped} c_only_upper=0 failed_rows={bad}")
    if bad:
        raise SystemExit(f"{bad} rows failed")


if __name__ == "__main__":
    main()
