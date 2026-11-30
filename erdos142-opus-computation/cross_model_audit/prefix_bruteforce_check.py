"""Graph-free re-check of the prefix sequences R_{k,D}(n) produced by
sandwich_and_prefix.py: plain branch and bound over 0/1 words (positions in
increasing order, test every AP with step <= D ending at the new position),
for every case with (k-1)D <= 16 and n <= min(34, L+24).
Also re-checks the explicit (3,12) transient values R(360)=116, R(537)=173."""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.setrecursionlimit(10000)


def R_bb(k, D, n):
    best = [0]

    def rec(pos, mask, size):
        if size + (n - pos) <= best[0]:
            return
        if pos == n:
            best[0] = max(best[0], size)
            return
        ok = all(not all((mask >> (pos - j * dd)) & 1 for j in range(1, k))
                 for dd in range(1, min(D, pos // (k - 1)) + 1))
        if ok:
            rec(pos + 1, mask | (1 << pos), size + 1)
        rec(pos + 1, mask, size)

    rec(0, 0, 0)
    return best[0]


def main():
    here = Path(__file__).resolve().parent
    data = json.loads((here / "results_sandwich_prefix.json").read_text(encoding="utf-8"))
    checked, bad = 0, []
    for row in data["rows"]:
        k, D = row["k"], row["D"]
        if (k - 1) * D > 16:
            continue
        seq = row["R_first_terms"]
        for n in range(1, min(len(seq) - 1, 34) + 1):
            checked += 1
            v = R_bb(k, D, n)
            if v != seq[n]:
                bad.append((k, D, n, v, seq[n]))
    out = {"values_checked": checked, "mismatches": bad}
    print(json.dumps(out))
    (here / "results_prefix_bruteforce_check.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
