"""Independent check of the ERDOS_142.md claim (whose script period19.py is not in
the folder): 'among all periodic words with period at most 40, the maximum
density avoiding 3-APs of step <= 19 is 8/27'.

For each period p, compute the maximum number of ones in a length-p word whose
periodic extension has no ones at x, x+d, x+2d (1 <= d <= D), i.e. a maximum
independent set of the residue hypergraph.  Branch and bound over residues in
increasing order with residue 0 occupied (rotation), pruning with
size + r_3(p - pos)  (the undecided residues form an integer interval, and an
integer 3-AP inside it of step <= D is forbidden) and with the target
floor(8p/27)+1 (we only need to know whether 8/27 can be beaten).
Python >= 3.8, exact integers.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

# r_3(n) for n <= 40 (OEIS A003002, also recomputed by half_extension_independent.py)
R3 = [0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10,
      11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15]


def capf(rem, D=19):
    """Valid upper bound for ones in `rem` consecutive residues (an integer
    interval) under steps <= D: r_3(n) for n <= 2D+1 (every 3-AP inside has
    step <= D), extended by subadditivity R(a+b) <= R(a)+R(b)."""
    blk = 2 * D + 1
    if rem <= blk:
        return R3[rem]
    return (rem // blk) * R3[blk] + R3[rem % blk]


def max_ones(p, D, need):
    """Return (best, word) where best = max ones if >= need, else best < need
    reported as the largest value found below need (search proves nothing
    larger than need-1 exists when the result is < need)."""
    if D != 19:
        raise ValueError("caps tabulated for D=19 only")
    by_max = [[] for _ in range(p)]
    seen = set()
    for d in range(1, D + 1):
        for x in range(p):
            e = frozenset((x + j * d) % p for j in range(3))
            if len(e) == 1:
                return 0, ""
            if e in seen:
                continue
            seen.add(e)
            mx = max(e)
            by_max[mx].append(sum(1 << r for r in e if r != mx))
    best = [need - 1, 0]

    def rec(pos, mask, size):
        rem = p - pos
        cap = capf(rem)
        if size + cap <= best[0]:
            return
        if pos == p:
            best[0], best[1] = size, mask
            return
        if all(mask & m != m for m in by_max[pos]):
            rec(pos + 1, mask | (1 << pos), size + 1)
        if pos > 0:
            rec(pos + 1, mask, size)

    rec(0, 0, 0)
    word = "".join("1" if (best[1] >> r) & 1 else "0" for r in range(p)) if best[1] else ""
    return best[0], word


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--D", type=int, default=19)
    ap.add_argument("--pmax", type=int, default=40)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    target = Fraction(8, 27)
    rows = []
    for p in range(1, args.pmax + 1):
        t0 = time.perf_counter()
        need = (8 * p) // 27 + 1  # strictly beat 8/27
        best, word = max_ones(p, args.D, need)
        beats = best >= need
        rows.append({"p": p, "need_to_beat_8/27": need, "found": best if beats else None,
                     "beats_8_27": beats, "word": word if beats else "",
                     "seconds": round(time.perf_counter() - t0, 2)})
        print(json.dumps(rows[-1]), flush=True)
        args.out.write_text(json.dumps(rows, indent=1) + "\n", encoding="utf-8")
    print("any period <= %d beats 8/27:" % args.pmax, any(r["beats_8_27"] for r in rows))


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
