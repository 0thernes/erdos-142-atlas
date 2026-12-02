#!/usr/bin/env python3
"""SAT front end for r_k(N), cyclic beta_k(D) periods, and saturation s_k(N).

The primary question asked of the solver is the maximum-weight question on the
CNF produced by encode.py: how many of x_1..x_N can be true at once?

    max { |{i : x_i true}| : the CNF is satisfied }  =  r_k(N).

Two solver engines and an independent DRAT/DRUP certification mode are supported:

  * "pysat"  -- python-sat (python-sat==1.9.dev25 in CI).  The cardinality
    side condition is encoded with pysat's sequential counter.
  * "dpll"   -- the standard-library solver in lab/sat/dpll.py, used when
    python-sat is not importable so that the kit still runs on a bare machine.
  * `--certify` (`certify_max_size_sat`, `certify_max_cyclic_sat`,
    `certify_min_saturation_sat`) -- requests a proof-logging backend
    (CaDiCaL / Glucose) to emit a DRUP/DRAT UNSAT proof for the tight upper
    (or lower, for saturation) bound and independently verifies every step
    with `lab/sat/drup.py`.
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import bruteforce  # noqa: E402
import drup  # noqa: E402
from dpll import solve_cardinality  # noqa: E402
from encode import build_cnf, build_cyclic_cnf, build_saturation_cnf  # noqa: E402

PYSAT_SOLVERS = ("cadical195", "cadical153", "cadical103", "glucose42", "glucose4", "minisat22")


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


def _cnf_sha256(n_vars: int, clauses: list[list[int]]) -> str:
    lines = [f"p cnf {n_vars} {len(clauses)}"]
    lines.extend(" ".join(str(lit) for lit in cl) + " 0" for cl in clauses)
    return hashlib.sha256(("\n".join(lines) + "\n").encode("ascii")).hexdigest()


def _max_size_pysat(n, k, max_d, engine_name):
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver

    n_vars, clauses, _records = build_cnf(n, k, max_d)
    lits = list(range(1, n_vars + 1))
    lower = 1
    best_model = ()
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


def _certify_max_on_cnf(n_vars: int, clauses: list[list[int]], solver_name: str | None = None):
    """Find max true variables in 1..n_vars and return an independently verified DRAT report."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver

    lits = list(range(1, n_vars + 1))
    engine = solver_name or _pysat_engine()
    lower = 1
    best_model: tuple[int, ...] = ()
    while lower <= n_vars:
        vpool = IDPool(start_from=n_vars + 1)
        card = CardEnc.atleast(lits=lits, bound=lower, vpool=vpool, encoding=EncType.seqcounter)
        with Solver(name=engine, bootstrap_with=list(clauses) + card.clauses) as solver:
            if not solver.solve():
                break
            model = solver.get_model()
        chosen = tuple(sorted(lit for lit in model if lit > 0 and lit <= n_vars))
        best_model = chosen
        lower = len(chosen) + 1

    # Certify upper bound |S| <= len(best_model) via DRAT UNSAT of |S| >= len(best_model) + 1.
    target_unsat = len(best_model) + 1
    if target_unsat > n_vars:
        return len(best_model), best_model, engine, {
            "valid": True,
            "trivial_full_interval": True,
            "unsat_bound": target_unsat,
            "cnf_sha256": _cnf_sha256(n_vars, clauses),
            "proof_sha256": None,
            "rup_steps": 0,
            "rat_steps": 0,
            "deletions": 0,
            "proof_lines": 0,
        }
    vpool = IDPool(start_from=n_vars + 1)
    card = CardEnc.atleast(lits=lits, bound=target_unsat, vpool=vpool, encoding=EncType.seqcounter)
    full_clauses = list(clauses) + list(card.clauses)
    report = drup.certify_unsat(full_clauses, solver_name=solver_name)
    if report.get("sat") or not report.get("valid"):
        raise RuntimeError(f"DRAT upper-bound certification failed: {report.get('error')}")
    report["unsat_bound"] = target_unsat
    report["cnf_vars"] = vpool.top
    report["cnf_clauses"] = len(full_clauses)
    report["cnf_sha256"] = _cnf_sha256(vpool.top, full_clauses)
    return len(best_model), best_model, report["solver"], report


def certify_max_size_sat(n: int, k: int, max_d: int | None = None, solver_name: str | None = None):
    """Compute r_k(N) (or f_{k,D}(N)), verify witness, and DRAT-certify the upper bound."""
    n_vars, clauses, _records = build_cnf(n, k, max_d)
    val, witness, engine, report = _certify_max_on_cnf(n_vars, clauses, solver_name=solver_name)
    if not bruteforce.is_ap_free(witness, k, max_d):
        raise RuntimeError(f"Witness {witness} failed independent AP-free check")
    return val, witness, engine, report


def certify_max_cyclic_sat(period: int, k: int, max_d: int | None = None, solver_name: str | None = None):
    """Compute max cyclic k-AP-free support in Z/period Z and DRAT-certify the upper bound."""
    n_vars, clauses, records = build_cyclic_cnf(period, k, max_d)
    val, witness, engine, report = _certify_max_on_cnf(n_vars, clauses, solver_name=solver_name)
    wset = set(witness)
    for terms, _a, _d in records:
        if all(t in wset for t in terms):
            raise RuntimeError(f"Cyclic witness {witness} contains forbidden tuple {terms}")
    return val, witness, engine, report


def is_maximal_ap_free(witness: tuple[int, ...], n: int, k: int) -> bool:
    """Independently verify that `witness` is inclusion-maximal k-AP-free in {1..n}."""
    if not bruteforce.is_ap_free(witness, k):
        return False
    wset = set(witness)
    for x in range(1, n + 1):
        if x in wset:
            continue
        if bruteforce.is_ap_free(witness + (x,), k):
            return False
    return True


def certify_min_saturation_sat(n: int, k: int, solver_name: str | None = None):
    """Compute exact saturation number s_k(N), verify maximality, and DRAT-certify lower bound."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver

    n_vars, clauses, _records = build_saturation_cnf(n, k)
    site_lits = list(range(1, n + 1))
    engine = solver_name or _pysat_engine()

    # Search upward from size 1 for the first satisfiable maximal k-AP-free subset.
    for size in range(1, n + 1):
        vpool = IDPool(start_from=n_vars + 1)
        card = CardEnc.atmost(lits=site_lits, bound=size, vpool=vpool, encoding=EncType.seqcounter)
        with Solver(name=engine, bootstrap_with=list(clauses) + card.clauses) as solver:
            if solver.solve():
                model = solver.get_model()
                witness = tuple(sorted(lit for lit in model if 1 <= lit <= n))
                if not is_maximal_ap_free(witness, n, k):
                    raise RuntimeError(f"Saturation witness {witness} is not maximal {k}-AP-free")
                opt = len(witness)
                break
    else:
        raise RuntimeError(f"No maximal {k}-AP-free subset found for N={n}")

    # Certify lower bound |S| >= opt via DRAT UNSAT of |S| <= opt - 1.
    if opt <= 1:
        report = {
            "valid": True,
            "trivial_lower": True,
            "unsat_bound": opt - 1,
            "cnf_sha256": _cnf_sha256(n_vars, clauses),
            "proof_sha256": None,
            "rup_steps": 0,
            "rat_steps": 0,
            "deletions": 0,
            "proof_lines": 0,
        }
        return opt, witness, engine, report

    vpool = IDPool(start_from=n_vars + 1)
    card = CardEnc.atmost(lits=site_lits, bound=opt - 1, vpool=vpool, encoding=EncType.seqcounter)
    full_clauses = list(clauses) + list(card.clauses)
    report = drup.certify_unsat(full_clauses, solver_name=solver_name)
    if report.get("sat") or not report.get("valid"):
        raise RuntimeError(f"DRAT saturation lower-bound certification failed: {report.get('error')}")
    report["unsat_bound"] = opt - 1
    report["cnf_vars"] = vpool.top
    report["cnf_clauses"] = len(full_clauses)
    report["cnf_sha256"] = _cnf_sha256(vpool.top, full_clauses)
    return opt, witness, report["solver"], report


def main(argv=None):
    import argparse

    parser = argparse.ArgumentParser(description="r_k(N) by SAT (python-sat or stdlib DPLL).")
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--max-d", type=int, default=None)
    parser.add_argument("--engine", choices=("auto", "pysat", "dpll"), default="auto")
    parser.add_argument("--certify", action="store_true",
                        help="emit and independently verify a DRAT/DRUP UNSAT proof")
    args = parser.parse_args(argv)
    if args.certify:
        value, witness, engine, report = certify_max_size_sat(args.n, args.k, args.max_d)
        print(
            f"N={args.n} k={args.k} max_d={args.max_d} r_k(N)={value} engine={engine} "
            f"drat=VALID rup={report['rup_steps']} rat={report['rat_steps']} "
            f"del={report['deletions']} sha256={str(report['proof_sha256'])[:16]}"
        )
        print("witness: " + " ".join(str(e) for e in witness))
        return 0
    value, witness, engine = max_size_sat(args.n, args.k, args.max_d, args.engine)
    print(f"N={args.n} k={args.k} max_d={args.max_d} r_k(N)={value} engine={engine}")
    print("witness: " + " ".join(str(e) for e in witness))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
