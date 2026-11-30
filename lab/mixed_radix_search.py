#!/usr/bin/env python3
"""Mixed-radix digit search, optimized (Google lead #3)."""
from __future__ import annotations

import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lab" / "out"
TYPES = [(4, 2), (6, 3), (8, 4), (10, 5)]
POLY = {}
for m, h in TYPES:
    p = [0] * (h * h)
    for a in range(h):
        p[a * a] += 1
    POLY[(m, h)] = p


def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def eval_counts(counts):
    poly = [1]
    N = 1
    d = 0
    for (m, h), c in zip(TYPES, counts):
        base = POLY[(m, h)]
        for _ in range(c):
            poly = conv(poly, base)
            N *= m
            d += 1
    return N, d, max(poly)


def main():
    rows = []
    for c1 in range(13):
        for c2 in range(13 - c1):
            for c3 in range(13 - c1 - c2):
                for c4 in range(13 - c1 - c2 - c3):
                    counts = (c1, c2, c3, c4)
                    if sum(counts) < 2:
                        continue
                    N, d, size = eval_counts(counts)
                    if N < 10 ** 3 or N > 10 ** 13:
                        continue
                    G = math.log(N / size)
                    rows.append({"counts": counts, "N": N, "d": d, "size": size,
                                 "density": size / N, "c": G / math.sqrt(math.log(N))})
    rows.sort(key=lambda r: r["c"])
    best = {}
    for r in rows:
        b = int(math.floor(math.log10(r["N"])))
        if b not in best or r["c"] < best[b]["c"]:
            best[b] = r
    out = {"types": TYPES, "n": len(rows), "best10": rows[:10],
           "best_per_decade": {str(k): v for k, v in sorted(best.items())}}
    (OUT / "mixed_radix.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    lines = ["# Mixed-radix digit search", "",
             "| N | d | counts (4,6,8,10) | density | c |", "|---:|---:|---|---:|---:|"]
    for r in rows[:15]:
        lines.append(f"| {r['N']} | {r['d']} | {r['counts']} | {r['density']:.4g} | {r['c']:.4f} |")
    lines += ["", "Best per decade:", "", "| decade | N | d | c |", "|---:|---:|---:|---:|"]
    for b, r in sorted(best.items()):
        lines.append(f"| 10^{b} | {r['N']} | {r['d']} | {r['c']:.4f} |")
    (OUT / "mixed_radix.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(json.dumps({"n": len(rows), "best10": [{k: r[k] for k in ("N", "d", "counts", "c")} for r in rows[:10]],
                      "best_per_decade": {k: round(v["c"], 4) for k, v in sorted(best.items())}}, indent=2))


if __name__ == "__main__":
    main()
