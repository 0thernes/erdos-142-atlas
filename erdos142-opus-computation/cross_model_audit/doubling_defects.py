"""Doubling defects Delta(m) = 2 r_k(m) - r_k(2m) from OEIS b-files (k = 3..6).
Run:  py -3.12 -I doubling_defects.py <oeis folder> <out.json>
By Proposition F of the audit, Delta(m) <= 1 forces PoC(m) = 0 (some optimal set of
[2m] has an optimal left half), and PoC(m) > 0 forces Delta(m) >= 2."""

from __future__ import annotations

import json
import sys
from pathlib import Path


def load(p):
    d = {}
    for line in Path(p).read_text(encoding="utf-8").splitlines():
        s = line.split()
        if len(s) >= 2 and s[0].isdigit():
            d[int(s[0])] = int(s[1])
    return d


def main():
    folder, outp = Path(sys.argv[1]), Path(sys.argv[2])
    out = {}
    for k, f in ((3, "b003002.txt"), (4, "b003003.txt"), (5, "b003004.txt"), (6, "b003005.txt")):
        r = load(folder / f)
        top = max(r) // 2
        D = {m: 2 * r[m] - r[2 * m] for m in range(1, top + 1)}
        out[k] = {
            "m_max": top,
            "m_with_Delta_le_1": [m for m in D if D[m] <= 1],
            "max_Delta": max(D.values()),
            "Delta_at_m_max": D[top],
            "relative_Delta_last": [(m, round(D[m] / r[m], 3)) for m in range(top - 5, top + 1)],
            "mean_rel_Delta_upper_half": round(sum(D[m] / r[m] for m in range(top // 2, top + 1)) / (top - top // 2 + 1), 3),
        }
        print(k, out[k])
    outp.write_text(json.dumps(out, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
