# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Frontier computation: complete difference-family classification + extended range.

Outputs mcode-lab/results/frontier.json

Part 1: alpha_{3,F} for EVERY subset F of {1,...,8} (256 families), each with an
        explicit periodic witness and an independently re-checked potential certificate.
Part 2: alpha_{3,D} extended beyond the previously published range (D = 14, 15, 16),
        plus alpha_{4,D} for D = 7, 8 and alpha_{5,D} for D = 6.
Part 3: the optimal period p* and cyclic cap that realise each alpha_{3,D}.
"""

from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import mcode_alpha as M

HERE = Path(__file__).resolve().parent
OUT = HERE / "results" / "frontier.json"
OUT.parent.mkdir(parents=True, exist_ok=True)


def alpha_full(k: int, steps: tuple[int, ...]):
    """Return dict with exact density, witness and certificate status."""
    if not steps:
        return {"density": "1", "witness": "1", "certificate": True, "states": 0}
    states, p1, p2, bits = M.build_graph(k, steps)
    ratio = M.max_cycle_mean(states, p1, p2, bits)
    h = M.potential(states, p1, p2, bits, ratio)
    cert = M.certificate_holds(states, p1, p2, bits, h, ratio)
    word = M.tight_cycle_word(states, p1, p2, bits, h, ratio)
    wit = (
        M.word_avoids(word, k, steps)
        and M.long_segment_avoids(word, k, steps)
        and Fraction(word.count("1"), len(word)) == ratio
    )
    return {
        "density": str(ratio),
        "witness": word,
        "certificate": cert,
        "witness_verified": wit,
        "states": len(states),
    }


def main() -> None:
    result: dict = {"generated": time.strftime("%Y-%m-%dT%H:%M:%S"), "parts": {}}

    # ---- Part 1: all 256 families of {1..8} -------------------------------------------
    print("PART 1: alpha_{3,F} for all 256 subsets of {1..8}", flush=True)
    table = {}
    for size in range(0, 9):
        for combo in combinations(range(1, 9), size):
            steps = tuple(combo)
            t0 = time.time()
            rec = alpha_full(3, steps)
            rec["seconds"] = round(time.time() - t0, 3)
            table[",".join(map(str, steps))] = rec
            if not rec["certificate"] or not rec.get("witness_verified", True):
                print("  !! certificate/witness failure for", steps, flush=True)
    result["parts"]["family_table_3_8"] = table

    def enc(steps):
        return sum(1 << (d - 1) for d in steps)

    def dec(mask):
        return tuple(d for d in range(1, 9) if mask & (1 << (d - 1)))

    target = Fraction(4, 9)
    dens = {enc(tuple(int(x) for x in k.split(",")) if k else ()): Fraction(v["density"])
            for k, v in table.items()}
    minimal = []
    maximal_higher = []
    for mask in range(256):
        d = dens[mask]
        if d <= target:
            continue
        if not any(dens[mask | (1 << (j - 1))] > target for j in range(1, 9)):
            maximal_higher.append(dec(mask))
    for mask in range(256):
        if dens[mask] != target:
            continue
        if all(dens[mask & ~(1 << (j - 1))] != target for j in range(1, 9)):
            minimal.append(dec(mask))
    result["parts"]["minimal_families_at_4_9"] = [list(x) for x in minimal]
    result["parts"]["maximal_families_above_4_9"] = [list(x) for x in maximal_higher]
    result["parts"]["counts"] = {
        "families_total": 256,
        "families_at_exactly_4_9": sum(1 for v in dens.values() if v == target),
        "families_above_4_9": sum(1 for v in dens.values() if v > target),
        "families_below_4_9": sum(1 for v in dens.values() if v < target),
    }
    print("  minimal families at 4/9:", minimal, flush=True)
    print("  maximal families above 4/9:", maximal_higher, flush=True)

    # ---- Part 2: extended cutoff ranges -----------------------------------------------
    print("PART 2: extended cutoffs", flush=True)
    extended = {}
    plan = [("3", range(14, 17)), ("4", range(7, 9)), ("5", range(6, 7))]
    for k_str, cuts in plan:
        k = int(k_str)
        for cutoff in cuts:
            steps = tuple(range(1, cutoff + 1))
            t0 = time.time()
            try:
                rec = alpha_full(k, steps)
            except Exception as exc:  # pragma: no cover - honest failure record
                rec = {"error": f"{type(exc).__name__}: {exc}"}
            rec["seconds"] = round(time.time() - t0, 2)
            extended[f"k={k},D={cutoff}"] = rec
            print(f"  k={k} D={cutoff}: {rec.get('density')} states={rec.get('states')} "
                  f"({rec['seconds']}s)", flush=True)
    result["parts"]["extended_cutoffs"] = extended

    # ---- Part 3: optimal period table -------------------------------------------------
    print("PART 3: cyclic-cap period table for k=3", flush=True)
    periods = list(range(1, 41))
    caps = {}
    for D in range(1, 17):
        best = (Fraction(0), 0, 0)
        for p in periods:
            cap, msg = M.cyclic_cap_milp(3, tuple(range(1, D + 1)), p)
            if cap is None:
                continue
            frac = Fraction(cap, p)
            if frac > best[0]:
                best = (frac, p, cap)
        caps[f"D={D}"] = {"density": str(best[0]), "period": best[1], "cap": best[2]}
        print(f"  D={D}: best {best[0]} at period {best[1]} (cap {best[2]})", flush=True)
    result["parts"]["cyclic_cap_period_table"] = caps

    OUT.write_text(json.dumps(result, indent=2, default=str) + chr(10), encoding="utf-8", newline="\n")
    print("wrote", OUT, flush=True)


if __name__ == "__main__":
    main()
