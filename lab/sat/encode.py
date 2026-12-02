#!/usr/bin/env python3
"""CNF encoder for the finite Erdős #142 extremal values r_k(N).

Semantics
---------
A subset S of {1, ..., N} is *k-AP-free* when it contains no **non-constant**
k-term arithmetic progression

    a, a+d, a+2d, ..., a+(k-1)d      with d >= 1 and a + (k-1)d <= N.

d = 0 is never a constraint: a constant progression is excluded by the words
"non-constant".  The repository indexes r_3 by the interval length N (the OEIS
A003002 convention); this encoder uses the same convention.

Variables
---------
x_i (i in 1..N) is true iff i belongs to S.  Variable number = element number,
matching the repository's own generator grok-dossier/lab/r3_212/gen_cnf.py.

Clauses
-------
For every progression P = (t_1, ..., t_k) the encoder emits exactly ONE clause

    ( -x_{t_1}  OR  -x_{t_2}  OR ... OR  -x_{t_k} )

i.e. the k negated variables of P.  That clause is satisfied by a total
assignment iff at least one term of P is *excluded* from S, i.e. iff P is
broken.  Hence

    {S : S is k-AP-free}  ==  {truth sets of the satisfying assignments}.

The maximum number of true x_i over all satisfying assignments is therefore
exactly r_k(N).  The alternative "k clauses of k-1 positive literals per
progression" is *not* the same condition: that conjunction forces at least two
terms of P into S (take j-th clause = OR of the other k-1 x's), so it would
reject legal k-AP-free sets such as a single element of P.  See
lab/sat/TRUSTED_BASE.md for the one-paragraph reading argument.

Bounded differences
-------------------
With --max-d D only progressions whose common difference satisfies 1 <= d <= D
are constrained.  That is the finite-interval analogue f_{k,D}(N) of the
repository's bounded-difference flow beta_k(D) (BOUND_ZOO.csv rows B021, B043,
B052; lab/out/beta3.csv).  It is *not* the same quantity as beta_k(D): beta_k(D)
is a periodic/cyclic density, f_{k,D}(N) is a finite interval maximum.

Usage
-----
    python -B lab/sat/encode.py --n 9 --k 3 --dump
    python -B lab/sat/encode.py --n 9 --k 3 --max-d 1 --dump
    python -B lab/sat/encode.py --n 211 --k 3 --dimacs out.cnf
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path


def progressions(n, k, max_d=None):
    """All non-constant k-term progressions inside {1..n}.

    Yields (terms, a, d) with terms = (a, a+d, ..., a+(k-1)d), d >= 1.
    With max_d set, only differences d <= max_d are produced.
    """
    if k < 2:
        raise ValueError("k must be at least 2")
    if n < 1:
        return []
    largest_step = (n - 1) // (k - 1)
    if max_d is not None:
        if max_d < 1:
            raise ValueError("max_d must be at least 1")
        largest_step = min(largest_step, max_d)
    out = []
    for d in range(1, largest_step + 1):
        for a in range(1, n - (k - 1) * d + 1):
            out.append((tuple(a + j * d for j in range(k)), a, d))
    return out


def clause_for(terms):
    """The single clause that breaks the progression (one negated literal per term)."""
    return [-t for t in terms]


def build_cnf(n, k, max_d=None):
    """Return (n_vars, clauses, progression_records) for the k-AP-free problem.

    progression_records is a list of (terms, a, d) in emission order, so that a
    reader can map every clause back to the progression that produced it.
    """
    records = progressions(n, k, max_d)
    clauses = [clause_for(terms) for terms, _a, _d in records]
    return n, clauses, records


def cyclic_progressions(period, k, max_d=None):
    """All non-constant cyclic k-term progressions on Z/period Z (1-indexed 1..period).

    Uses the repository's cyclic convention (Proposition 5.7): for every start
    residue a in 0..period-1 and step d in 1..limit, the residue tuple
    ((a + j*d) mod period + 1 for j in 0..k-1) is forbidden (deduplicated by
    distinct vertex set so even-order repeated residues emit a clean clause).
    """
    if k < 2:
        raise ValueError("k must be at least 2")
    if period < 1:
        return []
    limit = period - 1 if max_d is None else min(period - 1, max_d)
    seen: set[tuple[int, ...]] = set()
    out = []
    for d in range(1, limit + 1):
        for a in range(period):
            terms = tuple(((a + j * d) % period) + 1 for j in range(k))
            uniq = tuple(sorted(set(terms)))
            if uniq not in seen:
                seen.add(uniq)
                out.append((uniq, a + 1, d))
    return out


def build_cyclic_cnf(period, k, max_d=None):
    """Return (n_vars, clauses, progression_records) for cyclic k-AP-free supports."""
    records = cyclic_progressions(period, k, max_d)
    clauses = [clause_for(terms) for terms, _a, _d in records]
    return period, clauses, records


def build_saturation_cnf(n, k):
    """Return (n_vars, clauses, progression_records) for inclusion-maximal k-AP-free sets.

    Variables 1..n encode membership in S (x_i true iff i in S).
    Auxiliary Tseitin variables y_Q (for each (k-1)-subset Q that completes a k-AP
    with some site i) enforce:
      1. S is k-AP-free (one negated clause per k-AP).
      2. Maximality: for every i in 1..n, either x_i is true or some (k-1)-set Q
         forming a k-AP with i is completely contained in S (`y_Q` true).
    """
    records = progressions(n, k, max_d=None)
    clauses: list[list[int]] = [clause_for(terms) for terms, _a, _d in records]
    by_site: dict[int, list[tuple[int, ...]]] = {i: [] for i in range(1, n + 1)}
    for terms, _a, _d in records:
        for idx, site in enumerate(terms):
            others = tuple(terms[j] for j in range(k) if j != idx)
            by_site[site].append(others)

    next_var = n + 1
    aux_map: dict[tuple[int, ...], int] = {}
    for site in range(1, n + 1):
        blockers = [site]
        for others in by_site[site]:
            key = tuple(sorted(others))
            y = aux_map.get(key)
            if y is None:
                y = next_var
                next_var += 1
                aux_map[key] = y
                # y -> AND_{q in key} x_q  (only the upward implication is needed for maximality)
                for q in key:
                    clauses.append([-y, q])
            blockers.append(y)
        clauses.append(blockers)
    return next_var - 1, clauses, records


def dimacs_text(n, k, max_d=None):
    """The CNF in DIMACS format (one clause per line, LF terminated)."""
    n_vars, clauses, _records = build_cnf(n, k, max_d)
    lines = [f"p cnf {n_vars} {len(clauses)}"]
    for clause in clauses:
        lines.append(" ".join(str(lit) for lit in clause) + " 0")
    return "\n".join(lines) + "\n"


def write_dimacs(path, n, k, max_d=None):
    """Write the DIMACS CNF to path; returns the number of clauses written."""
    n_vars, clauses, _records = build_cnf(n, k, max_d)
    Path(path).write_text(dimacs_text(n, k, max_d), encoding="ascii", newline="\n")
    return len(clauses)


def dump(n, k, max_d=None, stream=sys.stdout):
    """Print the progression list, the clause per progression and the DIMACS CNF."""
    n_vars, clauses, records = build_cnf(n, k, max_d)
    print(f"N={n} k={k} max_d={max_d}", file=stream)
    print(f"variables: {n_vars}  (x_i is true iff i in S)", file=stream)
    print(f"progressions: {len(records)}", file=stream)
    for terms, a, d in records:
        clause = clause_for(terms)
        pretty = " ".join(f"x{t}" for t in terms)
        print(
            f"  a={a} d={d} terms=({pretty})  clause: "
            + " ".join(str(lit) for lit in clause),
            file=stream,
        )
    print(f"clauses: {len(clauses)}", file=stream)
    print(f"p cnf {n_vars} {len(clauses)}", file=stream)
    for clause in clauses:
        print(" ".join(str(lit) for lit in clause) + " 0", file=stream)


def main(argv=None):
    parser = argparse.ArgumentParser(description="CNF encoder for r_k(N) (Erdős #142).")
    parser.add_argument("--n", type=int, required=True, help="interval length N")
    parser.add_argument("--k", type=int, required=True, help="number of terms in the forbidden progression")
    parser.add_argument("--max-d", type=int, default=None,
                        help="only forbid progressions with common difference <= D")
    parser.add_argument("--dump", action="store_true", help="print progressions, clauses and the CNF")
    parser.add_argument("--dimacs", metavar="FILE", default=None, help="write the CNF as DIMACS")
    args = parser.parse_args(argv)
    if args.k < 2:
        parser.error("--k must be at least 2")
    if args.max_d is not None and args.max_d < 1:
        parser.error("--max-d must be at least 1")
    if args.dimacs:
        written = write_dimacs(args.dimacs, args.n, args.k, args.max_d)
        print(f"wrote {args.dimacs}: N={args.n} k={args.k} max_d={args.max_d} clauses={written}")
    if args.dump or not args.dimacs:
        dump(args.n, args.k, args.max_d)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
