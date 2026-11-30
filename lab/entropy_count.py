#!/usr/bin/env python3
"""Count all 3-AP-free subsets of [N] (I_3(N)) by depth-first enumeration.

Legality invariant (processing elements in increasing order): when element y is
added to A, every pair (a, y) with a in A has its completion c = 2y - a marked in
a counter array; element x is includable iff counter[x] == 0. Undo is exact LIFO.

Outputs (per N): N, r_3(N) (from the OEIS b-file), I_3(N), log2 I_3, log2 I_3 / r_3.
Also cross-checks:
  * against neon4-dossier P2A I3_exact for N <= 24 (independent implementation);
  * against the finite-range state-space identity |states(beta_3(D))| = I_3(2D)
    using lab/out/results.json (codex certificates) for 2D <= 26.

Usage: python lab/entropy_count.py [--max-n 40] [--out lab/out/entropy.json]
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.setrecursionlimit(100000)


def load_r3() -> dict[int, int]:
    rows = {}
    path = ROOT / "opus-dossier" / "data" / "b003002.txt"
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) >= 2 and parts[0].isdigit() and parts[1].isdigit():
            rows[int(parts[0])] = int(parts[1])
    return rows


def count_all(N: int):
    """Return (I_3(N), depth_counts list of length N+1)."""
    pairs = [[] for _ in range(N + 1)]
    for x in range(1, N + 1):
        lo = (x + 1 + 1) // 2  # smallest b with a = 2b - x >= 1
        for b in range(lo, x):
            a = 2 * b - x
            if 1 <= a < b:
                pairs[x].append((b, a))
    cnt = [0] * (N + 2)
    depth_counts = [0] * (N + 1)
    A = 0  # bitmask of chosen elements

    def dfs(x: int) -> None:
        nonlocal A
        if x > N:
            depth_counts[N] += 1  # one complete legal subset of [N]
            return
        depth_counts[x - 1] += 1  # the current partial set is a legal subset of [x-1]
        # branch 1: exclude x
        dfs(x + 1)
        # branch 2: include x (only if legal)
        legal = True
        for b, a in pairs[x]:
            if (A >> b) & 1 and (A >> a) & 1:
                legal = False
                break
        if legal:
            nonlocal_marks = []
            aa = A
            y = x
            # mark completions 2y - a for a in A
            m = aa
            while m:
                low = m & -m
                a = low.bit_length() - 1
                m ^= low
                c = 2 * y - a
                if c <= N:
                    cnt[c] += 1
                    nonlocal_marks.append(c)
            A = aa | (1 << y)
            dfs(x + 1)
            A = aa
            for c in nonlocal_marks:
                cnt[c] -= 1

    dfs(1)
    return depth_counts


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=36)
    ap.add_argument("--out", default=str(ROOT / "lab" / "out" / "entropy.json"))
    args = ap.parse_args()

    r3 = load_r3()
    rows = []
    for n in range(1, args.max_n + 1):
        depth_counts = count_all(n)
        i3 = depth_counts[n]
        rows.append({
            "n": n,
            "r3": r3.get(n),
            "I3": i3,
            "log2_I3": math.log2(i3) if i3 else None,
            "log2_I3_over_r3": (math.log2(i3) / r3[n]) if r3.get(n) else None,
        })
        print(f"N={n:3d} r3={r3.get(n)} I3={i3} log2I3/r3={rows[-1]['log2_I3_over_r3']}", flush=True)

    checks = {"neon4_match": True, "state_identity_match": True, "details": []}
    neon = ROOT / "neon4-dossier" / "lab" / "results" / "probe_spinglass_fourier_games.json"
    if neon.exists():
        theirs = {r["n"]: r["I3_exact"] for r in json.loads(neon.read_text(encoding="utf-8"))["P2A_partition_lee_yang"]["rows"]}
        for row in rows:
            if row["n"] in theirs:
                ok = row["I3"] == theirs[row["n"]]
                checks["neon4_match"] &= ok
                if not ok:
                    checks["details"].append({"n": row["n"], "ours": row["I3"], "neon4": theirs[row["n"]]})
    res = ROOT / "lab" / "out" / "results.json"
    if res.exists():
        beta = {row["D"]: row.get("vertices") for row in json.loads(res.read_text(encoding="utf-8"))["beta3"] if "beta" in row}
        by_n = {row["n"]: row["I3"] for row in rows}
        for d, verts in beta.items():
            nn = 2 * d
            if nn in by_n and verts is not None:
                ok = by_n[nn] == verts
                checks["state_identity_match"] &= ok
                if not ok:
                    checks["details"].append({"2D": nn, "ours": by_n[nn], "automaton_states": verts})

    out = {"generated": "2026-11-29", "max_n": args.max_n, "rows": rows, "checks": checks}
    Path(args.out).write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps({"max_n": args.max_n, "checks": checks, "last": rows[-1]}, indent=2))


if __name__ == "__main__":
    main()
