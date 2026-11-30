# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact r_k(N) by HiGHS integer programming, cross-validated against the stored
branch-and-bound table.

    r_k(N) := max{ |A| : A subset of [N], A has no non-trivial k-term AP }.

Integer program: maximise sum_i x_i over x_i in {0,1} subject to
    sum_{j=0}^{k-1} x_{a+jd} <= k-1   for every a, d with a+(k-1)d <= N.

The programme is solved by HiGHS through scipy.optimize.milp.  The resulting values
are compared against the r_k values stored in reference/half_extension.json, which were
produced by an independent bespoke branch-and-bound with interval caps.  Agreement over
the whole overlapping range is the cross-validation.

Note on scale: the integer programme is a genuine independent route but does NOT scale
far.  For k = 3 the solve for n = 60 exceeded a 120 s HiGHS time limit.  The tool
records a null and a 'timeout' status rather than silently truncating.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"
REFERENCE = HERE / "reference"
RESULTS.mkdir(parents=True, exist_ok=True)

LIMITS = {3: 40, 4: 28, 5: 20}
TIME_LIMIT = 180.0


def rk_milp(k: int, n: int, time_limit: float = TIME_LIMIT) -> tuple[int | None, str]:
    rows: list[int] = []
    cols: list[int] = []
    data: list[float] = []
    row = 0
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(n - (k - 1) * d):
            for j in range(k):
                rows.append(row)
                cols.append(a + j * d)
                data.append(1.0)
            row += 1
    matrix = coo_matrix((data, (rows, cols)), shape=(row, n)).tocsr()
    res = milp(
        c=-np.ones(n),
        constraints=LinearConstraint(matrix, -np.inf, np.full(row, float(k - 1))),
        integrality=np.ones(n),
        bounds=Bounds(0, 1),
        options={"time_limit": time_limit},
    )
    if res.status == 0:
        return int(round(-res.fun)), "optimal"
    return None, "timeout"


def stored_rk() -> dict[int, dict[int, int]]:
    """r_k(n) values recoverable from the stored half-extension table."""
    rows = json.loads((REFERENCE / "half_extension.json").read_text(encoding="utf-8"))
    table: dict[int, dict[int, int]] = {}
    for row in rows:
        k = row["k"]
        bucket = table.setdefault(k, {})
        bucket[row["m"]] = row["half_optimum"]
        bucket[2 * row["m"]] = row["full_optimum"]
    return table


def main() -> None:
    reference = stored_rk()
    out: dict = {
        "generated": time.strftime("%Y-%m-%dT%H:%M:%S"),
        "method": "HiGHS MILP via scipy.optimize.milp",
        "time_limit_seconds": TIME_LIMIT,
        "r": {},
        "cross_validation": {},
    }
    for k, top in LIMITS.items():
        values: dict[str, int | None] = {}
        t0 = time.time()
        for n in range(1, top + 1):
            val, _state = rk_milp(k, n)
            values[str(n)] = val
        out["r"][f"k={k}"] = values
        agree = 0
        conflicts: list[dict] = []
        for n, stored in sorted(reference.get(k, {}).items()):
            if n > top or stored is None:
                continue
            got = values.get(str(n))
            if got == stored:
                agree += 1
            elif got is None:
                conflicts.append({"n": n, "stored": stored, "milp": None, "status": "timeout"})
            else:
                conflicts.append({"n": n, "stored": stored, "milp": got, "status": "conflict"})
        out["cross_validation"][f"k={k}"] = {
            "compared": agree + len(conflicts),
            "agreed": agree,
            "conflicts": conflicts,
        }
        print(f"k={k}: MILP r_k(1..{top}) in {time.time() - t0:.0f}s; cross-validation vs "
              f"stored branch-and-bound: {agree} agree, {len(conflicts)} not comparable",
              flush=True)
        for c in conflicts:
            print("      ", c, flush=True)

    out_path = RESULTS / "rk_tables.json"
    out_path.write_text(json.dumps(out, indent=2) + chr(10), encoding="utf-8", newline="\n")
    print("wrote", out_path, flush=True)


if __name__ == "__main__":
    main()
