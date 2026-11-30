# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Single entry point: re-verify every computational claim in the Erdos #142 white paper.

    python mcode_verify.py --all

Stages
  1  reproduce the 24 pre-existing certificates with an independent solver,
     an independent potential-certificate checker and an independent witness checker
  2  recompute alpha_{3,F} for all 256 families F subset {1,...,8}
  3  recompute the minimal / maximal frontier and compare against the stored lists
  4  bounded-period integer-programming sweep over Z_p, p <= 40
  5  brute-force versus integer-programming validation of r_k(N) for n <= 16
  6  witness-tightness audit of the stored higher-density families

Exits non-zero on any disagreement.
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
import time
from contextlib import nullcontext
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import mcode_alpha as M  # noqa: E402

# This repository vendors the two reference JSON files beside the script.
# The original standalone probe keeps the same files in reference/.
REFERENCE = HERE if (HERE / "certificates.json").is_file() else HERE / "reference"
ARCHIVED_RESULTS = HERE.parent / "results" if REFERENCE == HERE else HERE / "results"

FAILURES: list[str] = []


def fail(msg: str) -> None:
    FAILURES.append(msg)
    print("  FAIL:", msg, flush=True)


def ok(msg: str) -> None:
    print("  ok:", msg, flush=True)


# --------------------------------------------------------------------------- stage 1
def stage_certificates() -> None:
    print("STAGE 1: reproduce the 24 pre-existing certificates", flush=True)
    records = json.loads((REFERENCE / "certificates.json").read_text(encoding="utf-8"))
    reproduced = 0
    for rec in records:
        k, cutoff = rec["k"], rec["cutoff"]
        steps = tuple(range(1, cutoff + 1))
        states, p1, p2, bits = M.build_graph(k, steps)
        ratio = M.max_cycle_mean(states, p1, p2, bits)
        if ratio != Fraction(rec["density"]):
            fail(f"k={k} D={cutoff}: alpha {ratio} != claimed {rec['density']}")
            continue
        h = M.potential(states, p1, p2, bits, ratio)
        if not M.certificate_holds(states, p1, p2, bits, h, ratio):
            fail(f"k={k} D={cutoff}: potential certificate does not hold")
            continue
        word = M.tight_cycle_word(states, p1, p2, bits, h, ratio)
        if not (M.word_avoids(word, k, steps)
                and M.long_segment_avoids(word, k, steps)
                and Fraction(word.count("1"), len(word)) == ratio):
            fail(f"k={k} D={cutoff}: witness failed independent re-check")
            continue
        reproduced += 1
    if reproduced != len(records):
        fail(f"stage 1: only {reproduced}/{len(records)} certificates reproduced")
    else:
        ok(f"all {reproduced}/{len(records)} certificates reproduced with both checks passing")


# --------------------------------------------------------------------------- stage 2
def stage_family_table(results: Path) -> dict[int, dict]:
    print("STAGE 2: alpha_{3,F} for all 256 families F subset {1,...,8}", flush=True)
    from itertools import combinations

    table: dict[int, dict] = {}
    for size in range(9):
        for combo in combinations(range(1, 9), size):
            steps = tuple(combo)
            mask = sum(1 << (d - 1) for d in steps)
            if not steps:
                table[mask] = {"density": "1", "witness": "1"}
                continue
            states, p1, p2, bits = M.build_graph(3, steps)
            ratio = M.max_cycle_mean(states, p1, p2, bits)
            h = M.potential(states, p1, p2, bits, ratio)
            if not M.certificate_holds(states, p1, p2, bits, h, ratio):
                fail(f"F={steps}: potential certificate does not hold")
                continue
            word = M.tight_cycle_word(states, p1, p2, bits, h, ratio)
            if not (M.word_avoids(word, 3, steps)
                    and M.long_segment_avoids(word, 3, steps)
                    and Fraction(word.count("1"), len(word)) == ratio):
                fail(f"F={steps}: witness failed independent re-check")
                continue
            table[mask] = {"density": str(ratio), "witness": word}
    if len(table) == 256:
        ok("256/256 families computed with certificate + witness checks passing")
    else:
        fail(f"stage 2: only {len(table)}/256 families verified")
    (results / "frontier.json").write_text(
        json.dumps({"parts": {"family_table_3_8": {
            ",".join(str(d) for d in range(1, 9) if mask & (1 << (d - 1))): rec
            for mask, rec in sorted(table.items())}}},
            indent=2, sort_keys=True) + chr(10), encoding="utf-8", newline="\n")
    return table


# --------------------------------------------------------------------------- stage 2b
def verify_large_cutoff(k: int, cutoff: int, word: str) -> tuple[Fraction, int]:
    """Certify the witness density using a compact potential on all legal windows."""
    import numpy as np

    steps = range(1, cutoff + 1)
    if not word or set(word) - {"0", "1"} or not M.word_avoids(word, k, steps):
        raise ValueError("Invalid periodic witness")
    ratio = Fraction(word.count("1"), len(word))
    width = (k - 1) * cutoff
    domain = 1 << width
    # The large archived instance has width 24. Split the mask scan to keep
    # temporary arrays bounded, and store graph indices in four bytes.
    if width > 24:
        raise ValueError("Dense window lookup is limited to width 24")
    chunk_size = 1 << 18
    chunks = []
    for lo in range(0, domain, chunk_size):
        masks = np.arange(lo, min(lo + chunk_size, domain), dtype=np.uint32)
        valid = np.ones(len(masks), dtype=bool)
        for d in steps:
            runs = masks.copy()
            for j in range(1, k):
                runs &= masks >> (j * d)
            valid &= runs == 0
        chunks.append(masks[valid])
    states = np.concatenate(chunks)
    del chunks
    index = np.full(domain, -1, dtype=np.int32)
    index[states] = np.arange(len(states), dtype=np.int32)

    # The predecessor with leading zero is always legal. A legal predecessor
    # with leading one can create a new progression across both window ends
    # only at the largest common difference.
    low = index[states >> 1]
    high = index[(states >> 1) | (domain >> 1)]
    crossing = sum(1 << (j * cutoff) for j in range(k - 1))
    available = (high >= 0) & ((states & crossing) != crossing)
    if np.any(low < 0):
        raise AssertionError("Missing zero-padded predecessor")
    edge_count = len(states) + int(available.sum())
    high = np.where(available, high, low)
    del available

    p, q = ratio.numerator, ratio.denominator
    weights = (states & 1).astype(np.int64) * q - p
    height = np.zeros(len(states), dtype=np.int64)
    for _ in range(len(states) + 1):
        updated = np.maximum(height[low], height[high]) + weights
        np.maximum(updated, 0, out=updated)
        if np.array_equal(updated, height):
            break
        height = updated
    else:
        raise ValueError("No potential for the supplied density")
    del low, high, weights

    # Independent check in the opposite direction, with every forbidden step
    # generated from its definition. This also checks the incoming edge count.
    verified = 0
    forbids = [sum(1 << (j * d - 1) for j in range(1, k)) for d in steps]
    for lo in range(0, len(states), chunk_size):
        src = states[lo:lo + chunk_size]
        score = height[lo:lo + chunk_size]
        next_zero = (src << 1) & (domain - 1)
        ones = np.ones(len(src), dtype=bool)
        for f in forbids:
            ones &= (src & f) != f
        zero_ids = index[next_zero]
        one_ids = index[next_zero[ones] | 1]
        if (np.any(zero_ids < 0) or np.any(one_ids < 0)
                or np.any(height[zero_ids] < score - p)
                or np.any(height[one_ids] < score[ones] + q - p)):
            raise ValueError("Potential fails an admissible forward edge")
        verified += len(src) + len(one_ids)
    if verified != edge_count:
        raise ValueError("Forward and reverse graphs disagree")
    print(f"    compact replay: {len(states)} legal windows, {verified} forward inequalities; "
          "lower word supplied by the archived computation", flush=True)
    return ratio, len(states)


def stage_extended(results: Path) -> None:
    """Exact alpha_{k,D} beyond the previously computed range (new values)."""
    print("STAGE 2b: extended cutoffs", flush=True)
    extended: dict = {}
    plan = [(3, 14), (3, 15), (3, 16), (4, 7), (4, 8), (5, 6)]
    for k, cutoff in plan:
        steps = tuple(range(1, cutoff + 1))
        archive = ARCHIVED_RESULTS / "extended_cutoffs.json"
        if (k, cutoff) == (5, 6) and archive.is_file():
            word = json.loads(archive.read_text(encoding="utf-8"))["k=5,D=6"]["witness"]
            ratio, count = verify_large_cutoff(k, cutoff, word)
            extended["k=5,D=6"] = {
                "density": str(ratio), "states": count, "witness": word, "certificate": True,
                "witness_verified": True}
            continue
        try:
            states, p1, p2, bits = M.build_graph(k, steps)
            ratio = M.max_cycle_mean(states, p1, p2, bits)
            h = M.potential(states, p1, p2, bits, ratio)
            cert = M.certificate_holds(states, p1, p2, bits, h, ratio)
            word = M.tight_cycle_word(states, p1, p2, bits, h, ratio)
            wit = (M.word_avoids(word, k, steps)
                   and M.long_segment_avoids(word, k, steps)
                   and Fraction(word.count("1"), len(word)) == ratio)
        except MemoryError:
            extended[f"k={k},D={cutoff}"] = {
                "density": None, "skipped": "insufficient memory to build the constraint graph"}
            print(f"    alpha_{{{k},{cutoff}}} = SKIPPED (insufficient memory; "
                  f"this case needs roughly 2-3 GB of address space)", flush=True)
            continue
        extended[f"k={k},D={cutoff}"] = {
            "density": str(ratio), "states": len(states), "witness": word,
            "certificate": cert, "witness_verified": wit}
        if not (cert and wit):
            fail(f"extended cutoff k={k} D={cutoff}: certificate or witness check failed")
        print(f"    alpha_{{{k},{cutoff}}} = {ratio}  (states={len(states)}, "
              f"witness period {len(word)})", flush=True)
    expected = {"k=3,D=14": "6/19", "k=3,D=15": "6/19", "k=3,D=16": "6/19",
                "k=4,D=7": "6/11", "k=4,D=8": "6/11", "k=5,D=6": "11/17"}
    for key, want in expected.items():
        got = extended[key].get("density")
        if got is None:
            fail(f"{key}: not recomputed ({extended[key]['skipped']}); published value {want}")
            continue
        if got != want:
            fail(f"extended cutoff {key}: {got} != published {want}")
        else:
            ok(f"{key} = {got} (value beyond the previously computed range)")
    (results / "extended_cutoffs.json").write_text(
        json.dumps(extended, indent=2) + chr(10), encoding="utf-8", newline="\n")


# --------------------------------------------------------------------------- stage 3
def stage_frontier(table: dict[int, dict], results: Path) -> None:
    print("STAGE 3: minimal / maximal frontier vs stored lists", flush=True)
    target = Fraction(4, 9)
    dens = {m: Fraction(rec["density"]) for m, rec in table.items()}

    def dec(mask: int) -> tuple[int, ...]:
        return tuple(d for d in range(1, 9) if mask & (1 << (d - 1)))

    minimal, maximal = [], []
    for m in range(256):
        d = dens.get(m)
        if d is None:
            continue
        if d > target:
            if all(dens.get(m | (1 << (j - 1)), target) <= target
                   for j in range(1, 9) if not m & (1 << (j - 1))):
                maximal.append(dec(m))
        elif d == target:
            if all(dens.get(m & ~(1 << (j - 1)), target) != target
                   for j in range(1, 9) if m & (1 << (j - 1))):
                minimal.append(dec(m))

    stored = json.loads((REFERENCE / "constraint_cores.json").read_text(encoding="utf-8"))
    stored_min = sorted(tuple(r["steps"]) for r in stored["minimal_upper_bound_families"])
    stored_max = sorted(tuple(r["steps"]) for r in stored["maximal_higher_density_families"])
    mine_min, mine_max = sorted(minimal), sorted(maximal)

    if mine_min == stored_min:
        ok(f"minimal families at 4/9 identical to stored list ({len(mine_min)} families)")
    else:
        fail(f"minimal families differ: only-mine={[x for x in mine_min if x not in stored_min]} "
             f"only-stored={[x for x in stored_min if x not in mine_min]}")
    if mine_max == stored_max:
        ok(f"maximal families above 4/9 identical to stored list ({len(mine_max)} families)")
    else:
        fail(f"maximal families differ: only-mine={[x for x in mine_max if x not in stored_max]} "
             f"only-stored={[x for x in stored_max if x not in mine_max]}")

    counts = {"at_4_9": sum(1 for v in dens.values() if v == target),
              "above_4_9": sum(1 for v in dens.values() if v > target),
              "below_4_9": sum(1 for v in dens.values() if v < target)}
    if counts["below_4_9"] == 0 and counts["at_4_9"] == 54 and counts["above_4_9"] == 202:
        ok(f"family counts as published: {counts}")
    else:
        fail(f"family counts differ from published: {counts}")

    upgrades = []
    for row in stored["maximal_higher_density_families"]:
        s = tuple(row["steps"])
        m = sum(1 << (d - 1) for d in s)
        old = row["periodic_word"]
        new = table.get(m, {}).get("witness", "")
        oldd = Fraction(old.count("1"), len(old))
        newd = Fraction(new.count("1"), len(new)) if new else Fraction(0)
        if newd > oldd:
            upgrades.append({"steps": list(s), "stored_witness": old, "stored_density": str(oldd),
                             "optimal_witness": new, "optimal_density": str(newd)})
    if len(upgrades) == 3:
        ok("witness-tightness audit: exactly 3 stored witnesses are improvable, as published")
    else:
        fail(f"witness-tightness audit: expected 3 improvable witnesses, found {len(upgrades)}")
    for u in upgrades:
        print("      upgrade:", u["steps"], u["stored_density"], "->", u["optimal_density"], flush=True)

    (results / "frontier_classification.json").write_text(
        json.dumps({"target": str(target), "counts": counts,
                    "minimal_at_4_9": [list(x) for x in mine_min],
                    "maximal_above_4_9": [list(x) for x in mine_max],
                    "agrees_with_stored": {"minimal": mine_min == stored_min,
                                            "maximal": mine_max == stored_max},
                    "witness_upgrades": upgrades,
                    "full_table": {",".join(map(str, dec(m))): str(dens[m])
                                   for m in range(256) if m in dens}},
                   indent=2) + chr(10), encoding="utf-8", newline="\n")


# --------------------------------------------------------------------------- stage 4
def stage_bounded_period(results: Path) -> None:
    print("STAGE 4: bounded-period integer-programming sweep (p <= 40)", flush=True)
    claims: dict[int, Fraction] = {}
    for rec in json.loads((REFERENCE / "certificates.json").read_text(encoding="utf-8")):
        if rec["k"] == 3:
            claims[rec["cutoff"]] = Fraction(rec["density"])
    ext_path = results / "extended_cutoffs.json"
    if ext_path.exists():
        for key, rec in json.loads(ext_path.read_text(encoding="utf-8")).items():
            k_part, d_part = key.split(",")
            if k_part.strip() == "k=3" and rec["density"] is not None:
                claims[int(d_part.split("=")[1])] = Fraction(rec["density"])
    rows = []
    for cutoff in range(1, 17):
        steps = tuple(range(1, cutoff + 1))
        best = (Fraction(0), 0, 0)
        for p in range(1, 41):
            cap, message = M.cyclic_cap_milp(3, steps, p)
            if cap is None:
                fail(f"bounded-period optimum missing for D={cutoff}, p={p}: {message}")
                continue
            frac = Fraction(cap, p)
            if frac > best[0]:
                best = (frac, p, cap)
        claim = claims.get(cutoff)
        agree = claim == best[0] if claim is not None else None
        rows.append({"D": cutoff, "bounded_period_density": str(best[0]),
                     "period": best[1], "cap": best[2],
                     "exact_alpha": str(claim) if claim else None,
                     "agrees": agree})
        print(f"    D={cutoff:2d} bounded={str(best[0]):>7s} (p={best[1]:2d}, cap={best[2]})"
              f"  exact={claim}  {'OK' if agree else ('DIFF (expected only at D=12)' if cutoff == 12 else 'UNEXPECTED')}",
              flush=True)
    diffs = [r["D"] for r in rows if r["agrees"] is False]
    if diffs == [12] and claims[12] - Fraction(rows[11]["bounded_period_density"]) == Fraction(2, 3363):
        ok("bounded-period sweep differs from exact only at D=12, as published (gap 2/3363)")
    else:
        fail(f"bounded-period sweep did not reproduce the published D=12 gap (mismatches {diffs})")
    (results / "bounded_period_sweep.json").write_text(
        json.dumps(rows, indent=2) + chr(10), encoding="utf-8", newline="\n")


# --------------------------------------------------------------------------- stage 5
def stage_rk(results: Path) -> None:
    print("STAGE 5: r_k(N) brute force versus integer programming (n <= 16)", flush=True)
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import coo_matrix

    def brute(k: int, n: int) -> int:
        best = 0
        for mask in range(1 << n):
            good = True
            for d in range(1, (n - 1) // (k - 1) + 1):
                hits = mask
                for _ in range(k - 1):
                    hits = (hits << d) & mask
                if hits:
                    good = False
                    break
            if good:
                best = max(best, bin(mask).count("1"))
        return best

    def milp_rk(k: int, n: int) -> int | None:
        rows_, cols, data = [], [], []
        row = 0
        for d in range(1, (n - 1) // (k - 1) + 1):
            for a in range(n - (k - 1) * d):
                for j in range(k):
                    rows_.append(row)
                    cols.append(a + j * d)
                    data.append(1.0)
                row += 1
        mat = coo_matrix((data, (rows_, cols)), shape=(row, n)).tocsr()
        res = milp(c=-np.ones(n),
                   constraints=LinearConstraint(mat, -np.inf, np.full(row, float(k - 1))),
                   integrality=np.ones(n), bounds=Bounds(0, 1),
                   options={"time_limit": 120.0})
        if res.status != 0:
            return None
        return int(round(-res.fun))

    mismatches = []
    for k in (3, 4, 5):
        for n in range(1, 17):
            bf = brute(k, n)
            mp = milp_rk(k, n)
            if mp != bf:
                mismatches.append({"k": k, "n": n, "brute": bf, "milp": mp})
    if mismatches:
        fail(f"stage 5: brute force versus MILP mismatches {mismatches}")
    else:
        ok("0 mismatches across k in {3,4,5}, n <= 16 (48 exact comparisons)")
    (results / "rk_validation.json").write_text(
        json.dumps({"mismatches": mismatches}, indent=2) + chr(10), encoding="utf-8", newline="\n")


# --------------------------------------------------------------------------- main
def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="run every stage")
    parser.add_argument("--quick", action="store_true",
                        help="skip the slow bounded-period sweep")
    parser.add_argument("--output-dir", type=Path,
                        help="retain this run's JSON files in a separate directory (default: temporary)")
    args = parser.parse_args()
    if not args.all and not args.quick:
        parser.error("choose --all or --quick")
    t0 = time.time()
    if args.output_dir and args.output_dir.resolve() == ARCHIVED_RESULTS.resolve():
        parser.error("choose an output directory separate from the archived MCode results")
    with (nullcontext(args.output_dir) if args.output_dir else
          tempfile.TemporaryDirectory(prefix="mcode-verify-")) as directory:
        results = Path(directory)
        results.mkdir(parents=True, exist_ok=True)
        stage_certificates()
        table = stage_family_table(results)
        stage_extended(results)
        stage_frontier(table, results)
        if not args.quick:
            stage_bounded_period(results)
        stage_rk(results)
    print()
    if FAILURES:
        print(f"VERIFICATION FAILED: {len(FAILURES)} problem(s) in {time.time()-t0:.1f}s")
        for f in FAILURES:
            print("  -", f)
        return 1
    print(f"VERIFICATION PASSED: every checked claim reproduced in {time.time()-t0:.1f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
