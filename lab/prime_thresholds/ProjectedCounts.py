# SPDX-License-Identifier: MIT OR Apache-2.0
"""An independent site-projected SAT census for Atlas issue 12.

Python 3.10+, python-sat (tested with 1.9.dev25). No input files are needed.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path

from pysat.solvers import Solver

PRIMES = (5, 7, 11, 13, 17, 19, 23)
CASES = tuple((p, s) for p in PRIMES for s in range(3))
Sites = tuple[int, ...]


class Formula:
    """Site variables are 1..n. All remaining variables are auxiliary."""

    def __init__(self, n: int):
        self.top = n
        self.clauses: list[list[int]] = []
        self.true = self.fresh()
        self.clauses.append([self.true])

    def fresh(self) -> int:
        self.top += 1
        return self.top

    def thresholds(self, inputs: list[int], limit: int) -> list[int]:
        """Output j (one-based) is equivalent to count(inputs) >= j."""
        prev = [self.true] + [-self.true] * limit
        for i, lit in enumerate(inputs, start=1):
            row = [self.true] + [-self.true] * limit
            for j in range(1, min(limit, i) + 1):
                a, b, y = prev[j], prev[j - 1], self.fresh()
                # y iff a or (b and lit).
                self.clauses.extend(([-a, y], [-b, -lit, y], [-y, a, b], [-y, a, lit]))
                row[j] = y
            prev = row
        return prev[1:]

    def exact(self, inputs: list[int], k: int) -> None:
        bounds = self.thresholds(inputs, k + 1)
        if k:
            self.clauses.append([bounds[k - 1]])
        self.clauses.append([-bounds[k]])


def direct_cnf(p: int, s: int) -> Formula:
    """All positive-step p-APs and exactly p-1+s selected sites."""
    core = p * (p - 1)
    n = core + s
    f = Formula(n)
    for d in range(1, (n - 1) // (p - 1) + 1):
        for start in range(1, n - d * (p - 1) + 1):
            f.clauses.append(list(range(start, start + d * p, d)))

    # Two redundant decompositions of [1, core] into p-1 mandatory APs.
    # Each contributes its first hit for free, so exactly s hits remain.
    for stride in (1, p - 1):
        extra = list(range(core + 1, n + 1))
        for i in range(p - 1):
            start = i * p + 1 if stride == 1 else i + 1
            block = [start + j * stride for j in range(p)]
            levels = f.thresholds(block, s + 2)
            f.clauses.extend([[levels[0]], [-levels[-1]]])
            extra.extend(levels[1:-1])
        f.exact(extra, s)
    return f


def validate(p: int, s: int, sites: Sites) -> int:
    """Check a projection by shifting the complement, independent of the CNF.

    Return the full class representative in 1..p, or zero if exceptional.
    """
    n = p * (p - 1) + s
    if (len(sites) != p - 1 + s or sites != tuple(sorted(set(sites)))
            or any(not 1 <= x <= n for x in sites)):
        raise ValueError(f"invalid sites: {sites}")
    gaps = ((1 << n) - 1) ^ sum(1 << (x - 1) for x in sites)
    for d in range(1, (n - 1) // (p - 1) + 1):
        starts = gaps
        for j in range(1, p):
            starts &= gaps >> (d * j)
        if starts:
            raise ValueError(f"unhit progression with step {d}: {sites}")
    residues = [0] * p
    for x in sites:
        residues[(x - 1) % p] += 1
    return next((r + 1 for r, hits in enumerate(residues)
                 if hits == p - 1 + (r < s)), 0)


def projected(p: int, s: int) -> set[Sites]:
    """Block just the selected sites. Exact cardinality makes this unique."""
    n = p * (p - 1) + s
    f = direct_cnf(p, s)
    seen: set[Sites] = set()
    with Solver(name="cadical195", bootstrap_with=f.clauses) as solver:
        while True:
            status = solver.solve()
            if status is False:
                return seen
            if status is not True:
                raise RuntimeError(f"unknown SAT status at p={p}, s={s}")
            sites = tuple(sorted(x for x in solver.get_model() if 1 <= x <= n))
            validate(p, s, sites)
            if sites in seen:
                raise RuntimeError(f"projection repeated: {sites}")
            seen.add(sites)
            solver.add_clause([-x for x in sites])


def digest(rows: list[Sites]) -> str:
    """SHA-256 of lexicographically sorted ASCII CSV rows, each ending in LF."""
    return sha256("".join(",".join(map(str, row)) + "\n"
                          for row in sorted(rows)).encode("ascii")).hexdigest()


def census_row(p: int, s: int, models: set[Sites]) -> dict:
    exceptions = sorted(h for h in models if not validate(p, s, h))
    return {"p": p, "s": s, "sites": p * (p - 1) + s, "cardinality": p - 1 + s,
            "total": len(models), "off_class": len(exceptions),
            "all_sha256": digest(sorted(models)), "off_class_sha256": digest(exceptions),
            "exceptions": [list(h) for h in exceptions]}


def encode(rows: list[dict]) -> str:
    return "[\n" + ",\n".join("  " + json.dumps(row) for row in rows) + "\n]\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--output", type=Path, help="write the complete census as JSON")
    choice.add_argument("--check", type=Path, help="recompute and compare with saved JSON")
    args = parser.parse_args()
    rows = []
    for p, s in CASES:
        row = census_row(p, s, projected(p, s))
        rows.append(row)
        print(f"p={p}, s={s}, total={row['total']}, off-class={row['off_class']}", flush=True)
    data = encode(rows)
    if args.output:
        args.output.write_bytes(data.encode("ascii"))
    elif data != args.check.read_text(encoding="ascii"):
        raise SystemExit("projected census differs")
    print("PASS")


if __name__ == "__main__":
    main()
