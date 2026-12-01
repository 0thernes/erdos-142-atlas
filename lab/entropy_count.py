#!/usr/bin/env python3
"""Count all 3-AP-free subsets of [N] (I_3(N)) by depth-first enumeration.

When adding y in increasing order, block each future completion c = 2y - a
for earlier a in the subset. Enumerate each legal subset once and count by its
maximum; prefix sums recover the count for every smaller interval.

Outputs (per N): N, r_3(N) (from the OEIS b-file), I_3(N), log2 I_3, log2 I_3 / r_3.
Also cross-checks:
  * against neon4-dossier P2A I3_exact for N <= 24 (independent implementation);
  * against the finite-range state-space identity |states(beta_3(D))| = I_3(2D)
    using lab/out/results.json (codex certificates) for 2D <= 26.

Usage: python lab/entropy_count.py [--max-n 36] [--out lab/out/entropy.json]
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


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


def count_all(N: int) -> list[int]:
    """Return the exact subset counts for all prefixes [0], ... , [N].

    Enumerate each legal subset once, in increasing order of chosen elements.
    The forbidden mask contains every possible future upper endpoint of an
    arithmetic progression whose first two terms have already been chosen.
    Counting each subset by its largest element gives all prefix counts in a
    single traversal, rather than re-enumerating the shorter prefixes.
    """
    if N < 0:
        raise ValueError("N must be nonnegative")
    universe = (1 << N) - 1
    by_max = [0] * (N + 1)
    by_max[0] = 1  # the empty set lies in every prefix
    first_terms = [0] * N
    for y in range(N):
        # With zero-based positions, a >= 2*y-(N-1) keeps c=2*y-a < N.
        first_terms[y] = ((1 << y) - 1) ^ ((1 << max(0, 2 * y - N + 1)) - 1)

    def visit(chosen: int, forbidden: int, candidates: int) -> None:
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            y = bit.bit_length() - 1
            by_max[y + 1] += 1
            if not candidates:
                break
            new_forbidden = forbidden
            earlier = chosen & first_terms[y]
            while earlier:
                a = earlier & -earlier
                earlier ^= a
                new_forbidden |= 1 << (2 * y + 1 - a.bit_length())
            remaining = candidates & ~new_forbidden
            if remaining:
                visit(chosen | bit, new_forbidden, remaining)

    visit(0, 0, universe)
    for i in range(1, N + 1):
        by_max[i] += by_max[i - 1]
    return by_max


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=36)
    ap.add_argument("--out", default=str(ROOT / "lab" / "out" / "entropy.json"))
    args = ap.parse_args()

    if args.max_n < 1:
        ap.error("--max-n must be at least 1")

    r3 = load_r3()
    rows = []
    depth_counts = count_all(args.max_n)
    for n in range(1, args.max_n + 1):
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
