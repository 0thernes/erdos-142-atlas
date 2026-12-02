"""Decide bounded-size maximal four-term-free sets in [1,n] and enumerate their supports.

Install python-sat==1.9.dev25 for search. The direct witness checker is standard library.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path


def maximal(n, sites):
    """Independent of the CNF generator: explicitly try each one-site extension."""
    selected = set(sites)
    interval = set(range(1, n + 1))
    if n < 0 or len(selected) != len(sites) or not selected <= interval:
        return False

    def free(points):
        for a, b in combinations(sorted(points), 2):
            d = b - a
            if b + d in points and b + 2 * d in points:
                return False
        return True

    return free(selected) and all(not free(selected | {x}) for x in interval - selected)


def formula(n, cap):
    """Return CNF whose site projections are exactly the maximal sets of size <= cap."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF

    if n < 0 or not 0 <= cap <= n:
        raise ValueError("Require 0 <= cap <= n.")
    cnf = CNF()
    covers = [[x] for x in range(1, n + 1)]
    triple_vars = {}
    for d in range(1, (n - 1) // 3 + 1):
        for a in range(1, n - 3 * d + 1):
            edge = tuple(a + i * d for i in range(4))
            cnf.append([-x for x in edge])
            for x in edge:
                triple = tuple(y for y in edge if y != x)
                if triple not in triple_vars:
                    var = n + len(triple_vars) + 1
                    triple_vars[triple] = var
                    for y in triple:
                        cnf.append([-var, y])
                covers[x - 1].append(triple_vars[triple])
    cnf.extend(covers)
    if cap < n:
        counter = CardEnc.atmost(lits=list(range(1, n + 1)), bound=cap,
                                 top_id=n + len(triple_vars), encoding=EncType.seqcounter)
        cnf.extend(counter.clauses)
    return cnf


def enumerate_supports(n, cap):
    from pysat.solvers import Solver

    count, fixed, best_mask = 0, 0, None
    with Solver(name="cadical195", bootstrap_with=formula(n, cap).clauses) as solver:
        while solver.solve():
            positive = {v for v in solver.get_model() if 1 <= v <= n}
            sites = sorted(positive)
            if len(sites) > cap or not maximal(n, sites):
                raise ValueError(f"Invalid model at n={n}: {sites}")
            if len(sites) != cap:
                raise ValueError(f"Claimed minimum {cap} is too large at n={n}: {sites}")
            mask = sum(1 << (x - 1) for x in sites)
            best_mask = mask if best_mask is None else min(mask, best_mask)
            count += 1
            fixed += positive == {n + 1 - x for x in sites}
            # Block the site projection, including every choice of auxiliary variables.
            solver.add_clause([-x if x in positive else x for x in range(1, n + 1)])
    if not count or (count - fixed) % 2:
        raise ValueError(f"Missing models or inconsistent reflection count at n={n}.")
    witness = [x for x in range(1, n + 1) if best_mask & (1 << (x - 1))]
    return dict(n=n, minimum=cap, minimizers=count, reflection_fixed=fixed,
                reflection_orbits=(count + fixed) // 2, witness=witness)


def write_refutation(n, cap, directory, except_witness=None):
    from pysat.solvers import Solver

    cnf = formula(n, cap)
    if except_witness is not None:
        if len(except_witness) != cap or not maximal(n, except_witness):
            raise ValueError("The uniqueness witness must be maximal and have exactly cap sites.")
        occupied = set(except_witness)
        cnf.append([-x if x in occupied else x for x in range(1, n + 1)])
    with Solver(name="glucose4", bootstrap_with=cnf.clauses, with_proof=True) as solver:
        if solver.solve():
            raise ValueError(f"Satisfiable at n={n}, cap={cap}")
        proof = solver.get_proof()
    directory.mkdir(parents=True, exist_ok=True)
    base = directory / f"s4-{n}-atmost-{cap}"
    if except_witness is not None:
        base = base.with_name(base.name + "-other")
    with base.with_suffix(".cnf").open("w", encoding="ascii", newline="\n") as stream:
        cnf.to_fp(stream)
    base.with_suffix(".drup").write_bytes(("\n".join(proof) + "\n").encode("ascii"))


def decide(n, cap, conflict_budget):
    """Check a larger threshold without generating a proof trace."""
    from pysat.solvers import Solver

    if conflict_budget <= 0:
        raise ValueError("The conflict budget must be positive.")
    with Solver(name="cadical195", bootstrap_with=formula(n, cap).clauses) as solver:
        solver.conf_budget(conflict_budget)
        result = solver.solve_limited()
        verdict = "UNKNOWN" if result is None else ("SAT" if result else "UNSAT")
        row = dict(n=n, atmost=cap, decision=verdict, **solver.accum_stats())
        if result:
            sites = sorted(x for x in solver.get_model() if 1 <= x <= n)
            if len(sites) > cap or not maximal(n, sites):
                raise ValueError(f"Invalid maximal support at length {n}.")
            row["witness"] = sites
        return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["count", "prove", "decide"])
    p.add_argument("n", type=int)
    p.add_argument("cap", type=int)
    p.add_argument("--out", type=Path)
    p.add_argument("--conflicts", type=int, default=2000000, help="Conflict budget for decide")
    p.add_argument("--except-witness", nargs="+", type=int,
                   help="For prove, refute all supports except this checked witness.")
    args = p.parse_args()
    if args.action != "prove" and args.except_witness is not None:
        p.error("--except-witness is only valid for prove")
    if args.action == "decide":
        print(json.dumps(decide(args.n, args.cap, args.conflicts)))
    elif args.action == "count":
        print(json.dumps(enumerate_supports(args.n, args.cap)))
    elif args.out is None:
        p.error("provide --out to store the CNF and DRUP trace")
    else:
        write_refutation(args.n, args.cap, args.out, args.except_witness)


if __name__ == "__main__":
    main()
