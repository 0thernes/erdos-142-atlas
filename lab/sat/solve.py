#!/usr/bin/env python3
"""SAT front end for r_k(N): python-sat when available, stdlib DPLL otherwise.

The question asked of the solver is the maximum-weight question on the CNF
produced by encode.py: how many of x_1..x_N can be true at once?

    max { |{i : x_i true}| : the CNF is satisfied }  =  r_k(N).

Two engines are supported and must agree:

  * "pysat"  -- python-sat (python-sat==1.9.dev25 in CI).  The cardinality
    side condition is encoded with pysat's sequential counter.
  * "dpll"   -- the standard-library solver in lab/sat/dpll.py, used when
    python-sat is not importable so that the kit still runs on a bare machine.

Both engines are complete, so a maximum is backed by a model for the lower
bound and by an exhausted (UNSAT) search for the upper bound.  Neither engine
writes a proof, so a run of this module is *computer-assisted*, not verified.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from dpll import solve_cardinality  # noqa: E402
from encode import build_cnf  # noqa: E402

PYSAT_SOLVERS = ("cadical153", "cadical195", "cadical103", "glucose42", "glucose4", "minisat22")


def pysat_available():
    """True if python-sat can be imported."""
    try:
        import pysat  # noqa: F401
    except Exception:
        return False
    return True


def _pysat_engine():
    from pysat.solvers import Solver

    for name in PYSAT_SOLVERS:
        try:
            solver = Solver(name=name)
        except Exception:
            continue
        solver.delete()
        return name
    return "m22"


def _max_size_pysat(n, k, max_d, engine_name):
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver

    n_vars, clauses, _records = build_cnf(n, k, max_d)
    lits = list(range(1, n_vars + 1))
    lower = 1
    best_model = None
    while True:
        vpool = IDPool(start_from=n_vars + 1)
        card = CardEnc.atleast(lits=lits, bound=lower, vpool=vpool, encoding=EncType.seqcounter)
        with Solver(name=engine_name, bootstrap_with=list(clauses) + card.clauses) as solver:
            if not solver.solve():
                break
            model = solver.get_model()
        chosen = tuple(sorted(lit for lit in model if lit > 0 and lit <= n_vars))
        if len(chosen) < lower:
            raise RuntimeError("solver returned a model below the requested cardinality")
        best_model = chosen
        lower = len(chosen) + 1
    return len(best_model), best_model, engine_name


def _max_size_dpll(n, k, max_d):
    n_vars, clauses, _records = build_cnf(n, k, max_d)
    lits = list(range(1, n_vars + 1))
    lower = 1
    best_model = ()
    while True:
        ok, model = solve_cardinality(clauses, n_vars, lits, lower)
        if not ok:
            break
        chosen = tuple(v for v in lits if model[v])
        if len(chosen) < lower:
            raise RuntimeError("solver returned a model below the requested cardinality")
        best_model = chosen
        lower = len(chosen) + 1
    return len(best_model), best_model, "dpll"


def max_size_sat(n, k, max_d=None, engine="auto"):
    """Exact r_k(N) (or f_{k,D}(N) when max_d is set) computed by SAT.

    Returns (value, witness_tuple, engine_name).
    """
    if engine in ("auto", "pysat") and pysat_available():
        name = _pysat_engine()
        return _max_size_pysat(n, k, max_d, name)
    if engine == "pysat":
        raise RuntimeError("python-sat requested but not importable")
    return _max_size_dpll(n, k, max_d)


def main(argv=None):
    import argparse

    parser = argparse.ArgumentParser(description="r_k(N) by SAT (python-sat or stdlib DPLL).")
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--max-d", type=int, default=None)
    parser.add_argument("--engine", choices=("auto", "pysat", "dpll"), default="auto")
    args = parser.parse_args(argv)
    value, witness, engine = max_size_sat(args.n, args.k, args.max_d, args.engine)
    print(f"N={args.n} k={args.k} max_d={args.max_d} r_k(N)={value} engine={engine}")
    print("witness: " + " ".join(str(e) for e in witness))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
