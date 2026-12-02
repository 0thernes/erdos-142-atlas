#!/usr/bin/env python3
"""Independent zero-dependency DRUP/DRAT UNSAT proof emitter and verifier.

Upgrades the SAT starter kit from uncertified UNSAT claims to independently
checked DRAT (Deletion Resolution Asymmetric Tautology, covering both RUP and
RAT steps) proofs:

  * Emission (`certify_unsat`): runs a proof-logging python-sat backend
    (CaDiCaL 1.9.5 / 1.5.3 or Glucose 4.2) with `with_proof=True`.
  * Verification (`verify_drat` / `verify_drup`): pure Python standard-library
    checker that maintains an occurrence-indexed active clause database and
    checks every added clause via Reverse Unit Propagation (RUP), falling back
    to Resolution Asymmetric Tautology (RAT) on the pivot literal `clause[0]`
    when `allow_rat=True`.  Zero dependency on python-sat or any external tool.

Every verified proof must end by deriving the empty clause `[]`.  Any failed
step, missing empty clause, or tampered proof is rejected deterministically.
"""
from __future__ import annotations

import hashlib
from collections import defaultdict
from typing import Iterable, Sequence


PROOF_SOLVERS = ("cadical195", "cadical153", "glucose42")


def parse_proof_lines(proof_lines: Iterable[str]) -> list[tuple[bool, tuple[int, ...]]]:
    """Parse text DRUP/DRAT lines into `(is_delete, literals)` steps."""
    steps: list[tuple[bool, tuple[int, ...]]] = []
    for raw in proof_lines:
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        tokens = line.split()
        is_del = False
        if tokens[0] == "d":
            is_del = True
            tokens = tokens[1:]
        lits: list[int] = []
        for tok in tokens:
            val = int(tok)
            if val == 0:
                break
            lits.append(val)
        steps.append((is_del, tuple(lits)))
    return steps


def proof_sha256(proof_lines: Sequence[str]) -> str:
    """Canonical SHA-256 hex digest of LF-joined proof lines."""
    payload = ("\n".join(line.strip() for line in proof_lines if line.strip()) + "\n").encode("ascii")
    return hashlib.sha256(payload).hexdigest()


def _dedup_clause(lits: Sequence[int]) -> tuple[tuple[int, ...], bool]:
    """Preserve literal order (important for RAT pivot `lits[0]`) and detect tautology."""
    seen: set[int] = set()
    out: list[int] = []
    for lit in lits:
        if -lit in seen:
            return (), True
        if lit not in seen:
            seen.add(lit)
            out.append(lit)
    return tuple(out), False


def verify_drat(
    clauses: Sequence[Sequence[int]],
    proof_lines: Sequence[str],
    *,
    allow_rat: bool = True,
) -> dict:
    """Independently verify a DRUP/DRAT proof against a CNF clause list.

    Returns a dictionary with `valid` (bool), `rup_steps`, `rat_steps`,
    `deletions`, `propagations`, `proof_sha256`, and (on failure) `error`.
    """
    steps = parse_proof_lines(proof_lines)
    digest = proof_sha256(proof_lines)

    max_var = 0
    for c in clauses:
        for lit in c:
            v = abs(lit)
            if v > max_var:
                max_var = v
    for _is_del, lits in steps:
        for lit in lits:
            v = abs(lit)
            if v > max_var:
                max_var = v

    active_clauses: list[tuple[int, ...]] = []
    alive: list[bool] = []
    occ: dict[int, list[int]] = defaultdict(list)
    by_key: dict[tuple[int, ...], list[int]] = defaultdict(list)
    unit_cids: list[int] = []
    has_empty = False

    def add_clause(lits: Sequence[int]) -> int | None:
        nonlocal has_empty
        dedup, is_taut = _dedup_clause(lits)
        if is_taut:
            return None
        cid = len(active_clauses)
        active_clauses.append(dedup)
        alive.append(True)
        key = tuple(sorted(dedup))
        by_key[key].append(cid)
        if len(dedup) == 0:
            has_empty = True
        elif len(dedup) == 1:
            unit_cids.append(cid)
        for lit in dedup:
            occ[lit].append(cid)
        return cid

    def del_clause(lits: Sequence[int]) -> bool:
        dedup, is_taut = _dedup_clause(lits)
        if is_taut:
            return False
        key = tuple(sorted(dedup))
        bucket = by_key.get(key)
        if not bucket:
            return False
        cid = bucket.pop()
        alive[cid] = False
        return True

    for c in clauses:
        add_clause(c)

    assign = [0] * (max_var + 1)
    trail: list[int] = []
    propagations = 0

    def is_rup(target: Sequence[int]) -> bool:
        nonlocal propagations
        if has_empty:
            return True
        trail.clear()
        q_head = 0
        conflict = False

        def enqueue(lit: int) -> bool:
            nonlocal propagations
            v = abs(lit)
            val = 1 if lit > 0 else -1
            cur = assign[v]
            if cur == val:
                return True
            if cur == -val:
                return False
            assign[v] = val
            trail.append(v)
            propagations += 1
            return True

        # Seed active unit clauses
        live_units: list[int] = []
        for cid in unit_cids:
            if not alive[cid]:
                continue
            live_units.append(cid)
            if not enqueue(active_clauses[cid][0]):
                conflict = True
                break
        if len(live_units) < len(unit_cids) and not conflict:
            unit_cids[:] = live_units

        # Negate every literal of target
        if not conflict:
            for lit in target:
                if not enqueue(-lit):
                    conflict = True
                    break

        # Occurrence-list unit propagation
        while not conflict and q_head < len(trail):
            v = trail[q_head]
            q_head += 1
            falsified = -v if assign[v] == 1 else v
            for cid in occ.get(falsified, ()):
                if not alive[cid]:
                    continue
                cl = active_clauses[cid]
                sat = False
                unassigned_lit = 0
                unassigned_count = 0
                for lit in cl:
                    lv = assign[abs(lit)]
                    if lv == 0:
                        unassigned_count += 1
                        if unassigned_count > 1:
                            break
                        unassigned_lit = lit
                    elif (lv == 1 and lit > 0) or (lv == -1 and lit < 0):
                        sat = True
                        break
                if sat or unassigned_count > 1:
                    continue
                if unassigned_count == 0:
                    conflict = True
                    break
                if not enqueue(unassigned_lit):
                    conflict = True
                    break

        for v in trail:
            assign[v] = 0
        trail.clear()
        return conflict

    def is_rat(target: tuple[int, ...]) -> bool:
        if not target:
            return False
        pivot = target[0]
        neg_pivot = -pivot
        rest_target = [lit for lit in target[1:]]
        rest_set = set(rest_target)
        for cid in list(occ.get(neg_pivot, ())):
            if not alive[cid]:
                continue
            cl = active_clauses[cid]
            resolvent = list(rest_target)
            taut = False
            for lit in cl:
                if lit == neg_pivot:
                    continue
                if -lit in rest_set:
                    taut = True
                    break
                if lit not in rest_set:
                    resolvent.append(lit)
            if taut:
                continue
            res_dedup, res_taut = _dedup_clause(resolvent)
            if res_taut:
                continue
            if not is_rup(res_dedup):
                return False
        return True

    rup_steps = 0
    rat_steps = 0
    deletions = 0

    for idx, (is_del, lits) in enumerate(steps, start=1):
        if is_del:
            del_clause(lits)
            deletions += 1
            continue
        dedup, is_taut = _dedup_clause(lits)
        if is_taut:
            continue
        if is_rup(dedup):
            rup_steps += 1
        elif allow_rat and is_rat(dedup):
            rat_steps += 1
        else:
            return {
                "valid": False,
                "error": f"step {idx} is neither RUP nor RAT: {list(dedup)}",
                "rup_steps": rup_steps,
                "rat_steps": rat_steps,
                "deletions": deletions,
                "propagations": propagations,
                "proof_sha256": digest,
            }
        if len(dedup) == 0:
            return {
                "valid": True,
                "rup_steps": rup_steps,
                "rat_steps": rat_steps,
                "deletions": deletions,
                "propagations": propagations,
                "proof_lines": len(steps),
                "proof_sha256": digest,
            }
        add_clause(dedup)

    return {
        "valid": False,
        "error": "proof ended without deriving the empty clause",
        "rup_steps": rup_steps,
        "rat_steps": rat_steps,
        "deletions": deletions,
        "propagations": propagations,
        "proof_sha256": digest,
    }


def verify_drup(clauses: Sequence[Sequence[int]], proof_lines: Sequence[str]) -> dict:
    """Strict DRUP verifier (RUP + deletion only, no RAT fallback)."""
    return verify_drat(clauses, proof_lines, allow_rat=False)


def certify_unsat(
    clauses: Sequence[Sequence[int]],
    *,
    solver_name: str | None = None,
    allow_rat: bool = True,
) -> dict:
    """Solve `clauses` with a proof-logging PySAT backend and verify its UNSAT proof."""
    from pysat.solvers import Solver

    chosen = solver_name
    if chosen is None:
        for cand in PROOF_SOLVERS:
            try:
                s = Solver(name=cand, with_proof=True)
            except Exception:
                continue
            s.delete()
            chosen = cand
            break
    if chosen is None:
        raise RuntimeError("No proof-logging python-sat solver available")

    with Solver(name=chosen, bootstrap_with=[list(c) for c in clauses], with_proof=True) as solver:
        sat = solver.solve()
        if sat:
            return {"sat": True, "model": solver.get_model(), "solver": chosen}
        proof = solver.get_proof() or []

    check = verify_drat(clauses, proof, allow_rat=allow_rat)
    check["sat"] = False
    check["solver"] = chosen
    check["proof"] = proof
    return check
