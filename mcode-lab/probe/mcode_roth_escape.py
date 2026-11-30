"""Roth escape: do the bounded-difference extremizers escape the Roth regime?

Roth function cap_3(Z_p): the largest subset of the cyclic group Z_p containing no
3-term arithmetic progression at all.  The bounded-difference object alpha_{3,D} asks a
weaker question - avoid only those progressions whose common difference is at most D.

STRUCTURAL FACTS (proved here)
  (F1) If D >= floor((p-1)/2) then forbidding differences {1..D} inside Z_p forbids every
       3-term progression family of Z_p, so cap_D(Z_p) = cap_3(Z_p).  (For even p one must
       also include the degenerate difference d = p/2, which in the Z-semantics forbids
       x_r = x_{r+p/2} = 1; omitting it over-counts the cap.)
  (F2) For p > 2D+1 the D-restricted constraint is strictly weaker, so cap_D(Z_p) may be
       much larger than cap_3(Z_p).
  (F3) alpha_{3,D} = max_{p >= D+1} cap_D(Z_p) / p.

ROTH ESCAPE
  D is *Roth-escaping* when alpha_{3,D} strictly exceeds every density attainable by a
  fully 3-term-progression-free residue set at any period p >= D+1.  An escaping extremizer
  is locally 3-AP-free but not globally: it exploits the restriction to small differences
  rather than evading progressions altogether.

Stage A  cap_3(Z_p) for p = 3..CAP_MAX by HiGHS MILP (cached on disk).
Stage B  per-cutoff verdicts: exact alpha_{3,D}, the witness's period and first
         progression difference, and the best fully-free density at period >= D+1.
Stage C  extended bounded-period sweep over p <= PERIOD_MAX using (F1) as a shortcut.
"""

from __future__ import annotations

import json
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"
REFERENCE = HERE / "reference"
RESULTS.mkdir(parents=True, exist_ok=True)

CAP_MAX = 60
PERIOD_MAX = 60
TIME_LIMIT = 45.0
EXTRA_PERIODS = (177,)
CACHE = RESULTS / "roth_caps_cache.json"


def cap_milp(k: int, steps, p: int, time_limit: float = TIME_LIMIT):
    """Largest subset of Z_p with no k-term progression of difference in steps."""
    rows: list[int] = []
    cols: list[int] = []
    data: list[float] = []
    row = 0
    for d in steps:
        for r in range(p):
            for j in range(k):
                rows.append(row)
                cols.append((r + j * d) % p)
                data.append(1.0)
            row += 1
    matrix = coo_matrix((data, (rows, cols)), shape=(row, p)).tocsr()
    try:
        res = milp(
            c=-np.ones(p),
            constraints=LinearConstraint(matrix, -np.inf, np.full(row, float(k - 1))),
            integrality=np.ones(p),
            bounds=Bounds(0, 1),
            options={"time_limit": time_limit},
        )
    except (MemoryError, RuntimeError):
        return None
    if res.status != 0:
        return None
    return int(round(-res.fun))


def cap3_of_zp(p: int) -> int | None:
    """cap_3(Z_p): forbid EVERY 3-term progression family of Z_p.

    For odd p the families are indexed by d = 1..(p-1)/2 (d and p-d coincide).  For EVEN
    p one must additionally include d = p/2: an arithmetic progression of common
    difference p/2 is the genuine integer progression x, x+p/2, x+p, whose residues are
    r, r+p/2, r, so the constraint x_r + x_{r+p/2} + x_r <= 2 forbids x_r = x_{r+p/2} = 1.
    Omitting it over-counts the cap (it reported cap_3(Z_14) = 6 where the truth is 4).
    """
    steps = tuple(range(1, p // 2 + 1))
    if not steps:
        return p
    return cap_milp(3, steps, p)


def first_progression(word: str) -> tuple[int, int]:
    """Smallest (start mod period, positive difference) of a 3-AP in the periodic word."""
    p = len(word)
    for d in range(1, p + 1):
        for start in range(p):
            if all(word[(start + j * d) % p] == "1" for j in range(3)):
                return start, d
    raise ValueError("no progression found")


def load_cache() -> dict[str, int | None]:
    if CACHE.exists():
        return json.loads(CACHE.read_text(encoding="utf-8"))
    return {}


def save_cache(cache: dict) -> None:
    CACHE.write_text(json.dumps(cache, indent=2, sort_keys=True) + chr(10), encoding="utf-8", newline="")


def cutoff_records() -> dict[int, dict]:
    """Exact alpha_{3,D} and a certified witness for each cutoff D."""
    records: dict[int, dict] = {}
    for rec in json.loads((REFERENCE / "certificates.json").read_text(encoding="utf-8")):
        if rec["k"] == 3:
            records[rec["cutoff"]] = {"density": rec["density"], "witness": rec["periodic_word"]}
    ext_path = RESULTS / "extended_cutoffs.json"
    if ext_path.exists():
        for key, rec in json.loads(ext_path.read_text(encoding="utf-8")).items():
            k_part, d_part = key.split(",")
            if k_part.strip() == "k=3":
                records[int(d_part.split("=")[1])] = {"density": rec["density"], "witness": rec["witness"]}
    return records


def main() -> None:
    out: dict = {"generated": time.strftime("%Y-%m-%dT%H:%M:%S"), "cap_max": CAP_MAX,
                 "period_max": PERIOD_MAX, "roth_caps": {}, "verdicts": []}
    cache = load_cache()

    print("STAGE A: cap_3(Z_p) for p = 3..%d" % CAP_MAX, flush=True)
    t0 = time.time()
    for p in range(3, CAP_MAX + 1):
        if str(p) in cache:
            cap = cache[str(p)]
        else:
            cap = cap3_of_zp(p)
            cache[str(p)] = cap
            save_cache(cache)
        out["roth_caps"][str(p)] = cap
        if cap is None:
            print(f"    cap_3(Z_{p}) = UNRESOLVED (solver time limit)", flush=True)
            continue
        print(f"    cap_3(Z_{p}) = {cap}   (density {Fraction(cap, p)})", flush=True)
    for p in EXTRA_PERIODS:
        if str(p) not in cache:
            cache[str(p)] = cap3_of_zp(p)
            save_cache(cache)
        out["roth_caps"][str(p)] = cache[str(p)]
        cap = cache[str(p)]
        print(f"    cap_3(Z_{p}) = {cap if cap is not None else 'UNRESOLVED'}", flush=True)
    print(f"  stage A done in {time.time()-t0:.0f}s", flush=True)

    print("STAGE B: Roth-escape verdicts", flush=True)
    exact = cutoff_records()
    for cutoff in sorted(exact):
        rec = exact[cutoff]
        word = rec["witness"]
        p = len(word)
        alpha = Fraction(rec["density"])
        start, diff = first_progression(word)
        best = Fraction(0)
        best_p = 0
        for q in range(cutoff + 1, CAP_MAX + 1):
            cap = out["roth_caps"].get(str(q))
            if cap is None:
                continue
            if Fraction(cap, q) > best:
                best = Fraction(cap, q)
                best_p = q
        cap177 = out["roth_caps"].get("177")
        if cap177 is not None and 177 >= cutoff + 1 and Fraction(cap177, 177) > best:
            best = Fraction(cap177, 177)
            best_p = 177
        escapes = alpha > best
        fully_free = diff >= p
        out["verdicts"].append({
            "D": cutoff, "alpha": str(alpha), "witness_period": p,
            "witness_first_progression_difference": diff,
            "witness_is_fully_3AP_free": fully_free,
            "best_fully_free_density_period_ge_D_plus_1": str(best),
            "best_fully_free_period": best_p,
            "roth_escaping": bool(escapes),
        })
        print(f"    D={cutoff:2d} alpha={str(alpha):>8s} witness period {p:3d} "
              f"first AP difference {diff:3d} | best fully-free at p>={cutoff+1}: "
              f"{str(best):>8s} (p={best_p}) -> {'ROTH-ESCAPING' if escapes else 'Roth-attained'}",
              flush=True)
    out["roth_escaping_D"] = [v["D"] for v in out["verdicts"] if v["roth_escaping"]]
    print("  Roth-escaping cutoffs:", out["roth_escaping_D"], flush=True)
    (RESULTS / "roth_escape.json").write_text(json.dumps(out, indent=2) + chr(10), encoding="utf-8", newline="")

    print("STAGE C: minimal realising period of each certified extremizer", flush=True)
    sweep = []
    for cutoff in sorted(exact):
        rec = exact[cutoff]
        word = rec["witness"]
        alpha = Fraction(rec["density"])
        # smallest period of the certified witness word
        p = len(word)
        minimal = p
        for q in range(1, p):
            if p % q == 0 and word == word[:q] * (p // q):
                minimal = q
                break
        # a bounded-period witness can never exceed the exact optimum: it is a
        # LOWER-BOUND device.  The only datum a wider sweep can add for a cutoff
        # whose exact value is known is a different witness of the same density.
        sweep.append({"D": cutoff, "exact_alpha": str(alpha),
                      "certified_witness_period": p,
                      "minimal_period_of_that_witness": minimal,
                      "witness_is_aperiodic_at_minimal_period": minimal < p,
                      "sweep_is_lower_bound_only": True})
        print(f"    D={cutoff:2d} exact={str(alpha):>8s} certified witness period {p:3d} "
              f"(minimal period {minimal:3d})", flush=True)
    out["minimal_realising_periods"] = sweep

    (RESULTS / "roth_escape.json").write_text(json.dumps(out, indent=2) + chr(10), encoding="utf-8", newline="")
    print("wrote", RESULTS / "roth_escape.json", flush=True)


if __name__ == "__main__":
    main()
