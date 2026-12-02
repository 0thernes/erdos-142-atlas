#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Standalone, zero-dependency pure-Python LRAT UNSAT proof verifier.

Checks DIMACS CNF + text LRAT proof files directly using Reverse Unit Propagation (RUP)
and Resolution Asymmetric Tautology (RAT) verification. Fail-closed: rejects truncated
proofs, missing empty clause, invalid/deleted hint IDs, duplicate IDs, or non-conflicting
derivations. Zero external binaries required (works identically on Windows/Linux/macOS CI).
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import sys


@dataclass(frozen=True)
class LratResult:
    verified: bool
    reason: str
    original_clauses: int
    added_clauses: int
    deleted_clauses: int
    rat_steps: int


def parse_dimacs_cnf(text: str) -> tuple[int, dict[int, tuple[int, ...]]]:
    num_vars = 0
    expected_clauses: int | None = None
    clauses: dict[int, tuple[int, ...]] = {}
    cur: list[int] = []
    cid = 0
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p "):
            parts = line.split()
            if len(parts) < 4 or parts[1] != "cnf":
                raise ValueError(f"Malformed DIMACS header: {line}")
            num_vars = int(parts[2])
            expected_clauses = int(parts[3])
            continue
        for tok in line.split():
            lit = int(tok)
            if lit == 0:
                cid += 1
                clauses[cid] = tuple(cur)
                cur = []
            else:
                if abs(lit) > num_vars and expected_clauses is not None:
                    raise ValueError(f"Literal {lit} exceeds declared num_vars={num_vars}")
                cur.append(lit)
    if cur:
        raise ValueError("Unterminated clause in DIMACS CNF (missing trailing 0)")
    if expected_clauses is not None and cid != expected_clauses:
        raise ValueError(f"DIMACS clause count mismatch: header={expected_clauses}, parsed={cid}")
    return num_vars, clauses


def _verify_rup_with_hints(
    clause: tuple[int, ...],
    hints: list[int],
    db: dict[int, tuple[int, ...]],
) -> tuple[bool, str]:
    """Verify `clause` is RUP from `db` using exact positive unit-propagation `hints`."""
    # Assume negation of every literal in `clause`: every lit in `clause` is FALSE.
    falsified: set[int] = set(clause)
    # Tautological clause (contains both x and -x) is trivially satisfied under assumption -> check
    for lit in clause:
        if -lit in falsified:
            return True, "tautology"
    for hid in hints:
        if hid <= 0:
            return False, f"unexpected non-positive hint {hid} inside RUP chain"
        hclause = db.get(hid)
        if hclause is None:
            return False, f"hint clause id {hid} missing or deleted"
        unit: int | None = None
        satisfied = False
        for lit in hclause:
            if -lit in falsified:
                satisfied = True
                break
            if lit not in falsified:
                if unit is None:
                    unit = lit
                else:
                    return False, f"hint clause {hid} is not unit (at least {unit}, {lit} unassigned)"
        if satisfied:
            return False, f"hint clause {hid} already satisfied under current trail"
        if unit is None:
            return True, "conflict"
        # Propagate `unit` = TRUE, i.e., `-unit` is FALSE.
        falsified.add(-unit)
    return False, "RUP hint chain ended without reaching conflict"


def _verify_rat_step(
    clause: tuple[int, ...],
    hints: list[int],
    db: dict[int, tuple[int, ...]],
) -> tuple[bool, str]:
    """Verify a RAT step with pivot = clause[0], splitting hints on negative clause IDs."""
    if not clause:
        return False, "empty clause cannot be RAT"
    pivot = clause[0]
    neg_pivot = -pivot
    # Split hints into initial RUP prefix (before first negative id) and RAT resolvent chains.
    pos_prefix: list[int] = []
    rat_groups: list[tuple[int, list[int]]] = []
    idx = 0
    while idx < len(hints) and hints[idx] > 0:
        pos_prefix.append(hints[idx])
        idx += 1
    while idx < len(hints):
        neg_id = -hints[idx]
        if neg_id <= 0:
            return False, f"malformed RAT hint {hints[idx]}"
        idx += 1
        sub: list[int] = []
        while idx < len(hints) and hints[idx] > 0:
            sub.append(hints[idx])
            idx += 1
        rat_groups.append((neg_id, sub))

    # Build base trail from negating `clause` + propagating `pos_prefix`.
    base_falsified: set[int] = set(clause)
    for lit in clause:
        if -lit in base_falsified:
            return True, "tautology"
    for hid in pos_prefix:
        hclause = db.get(hid)
        if hclause is None:
            return False, f"RAT prefix hint {hid} missing or deleted"
        unit: int | None = None
        for lit in hclause:
            if -lit in base_falsified:
                return False, f"RAT prefix hint {hid} already satisfied"
            if lit not in base_falsified:
                if unit is None:
                    unit = lit
                else:
                    return False, f"RAT prefix hint {hid} not unit"
        if unit is None:
            return True, "rup-conflict"
        base_falsified.add(-unit)

    # Check every active clause containing `-pivot` is covered by `rat_groups` (or blocked).
    expected_rat_ids = {cid for cid, cl in db.items() if neg_pivot in cl}
    covered: set[int] = set()
    for target_id, sub_hints in rat_groups:
        target = db.get(target_id)
        if target is None:
            return False, f"RAT target clause {target_id} missing or deleted"
        if neg_pivot not in target:
            return False, f"RAT target clause {target_id} does not contain {-pivot}"
        covered.add(target_id)
        falsified = set(base_falsified)
        taut = False
        for lit in target:
            if lit == neg_pivot:
                continue
            if -lit in falsified:
                taut = True
                break
            falsified.add(lit)
        if taut:
            continue
        conflict = False
        for hid in sub_hints:
            hclause = db.get(hid)
            if hclause is None:
                return False, f"RAT sub-hint {hid} missing or deleted"
            unit = None
            for lit in hclause:
                if -lit in falsified:
                    return False, f"RAT sub-hint {hid} already satisfied"
                if lit not in falsified:
                    if unit is None:
                        unit = lit
                    else:
                        return False, f"RAT sub-hint {hid} not unit"
            if unit is None:
                conflict = True
                break
            falsified.add(-unit)
        if not conflict:
            return False, f"RAT resolvent for clause {target_id} did not reach conflict"

    # Any active clause with `-pivot` not listed must be tautological with base trail.
    for cid in expected_rat_ids - covered:
        target = db[cid]
        if not any(lit != neg_pivot and -lit in base_falsified for lit in target):
            return False, f"active clause {cid} containing {neg_pivot} omitted from RAT hints"
    return True, "rat"


def verify_lrat(cnf_text: str, lrat_text: str) -> LratResult:
    try:
        _, db = parse_dimacs_cnf(cnf_text)
    except ValueError as exc:
        return LratResult(False, f"CNF parse error: {exc}", 0, 0, 0, 0)

    orig_count = len(db)
    added = 0
    deleted = 0
    rat_steps = 0
    derived_empty = False

    # Check if original CNF already contains an empty clause.
    if any(len(cl) == 0 for cl in db.values()):
        return LratResult(True, "original CNF contains empty clause", orig_count, 0, 0, 0)

    for lineno, raw in enumerate(lrat_text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        toks = line.split()
        if len(toks) < 2:
            return LratResult(False, f"LRAT line {lineno}: too few tokens", orig_count, added, deleted, rat_steps)
        try:
            step_id = int(toks[0])
        except ValueError:
            return LratResult(False, f"LRAT line {lineno}: bad step id {toks[0]!r}", orig_count, added, deleted, rat_steps)

        if toks[1] == "d":
            if toks[-1] != "0":
                return LratResult(False, f"LRAT line {lineno}: delete line missing trailing 0", orig_count, added, deleted, rat_steps)
            for dt in toks[2:-1]:
                did = int(dt)
                if did in db:
                    del db[did]
                    deleted += 1
            continue

        # Addition step: <step_id> <lits...> 0 <hints...> 0
        try:
            nums = [int(t) for t in toks[1:]]
        except ValueError:
            return LratResult(False, f"LRAT line {lineno}: non-integer token", orig_count, added, deleted, rat_steps)
        zeros = [i for i, v in enumerate(nums) if v == 0]
        if len(zeros) != 2 or zeros[1] != len(nums) - 1:
            return LratResult(False, f"LRAT line {lineno}: expected two 0 terminators", orig_count, added, deleted, rat_steps)
        clause = tuple(nums[: zeros[0]])
        hints = nums[zeros[0] + 1 : zeros[1]]

        if step_id in db:
            return LratResult(False, f"LRAT line {lineno}: duplicate clause id {step_id}", orig_count, added, deleted, rat_steps)

        has_neg = any(h < 0 for h in hints)
        if has_neg:
            ok, msg = _verify_rat_step(clause, hints, db)
            rat_steps += 1
        else:
            ok, msg = _verify_rup_with_hints(clause, hints, db)
        if not ok:
            return LratResult(False, f"LRAT line {lineno} (id={step_id}): {msg}", orig_count, added, deleted, rat_steps)

        db[step_id] = clause
        added += 1
        if len(clause) == 0:
            derived_empty = True
            break

    if not derived_empty:
        return LratResult(False, "LRAT proof ended without deriving empty clause", orig_count, added, deleted, rat_steps)
    return LratResult(True, "VERIFIED UNSAT", orig_count, added, deleted, rat_steps)


def verify_files(cnf_path: Path, lrat_path: Path) -> LratResult:
    return verify_lrat(cnf_path.read_text(encoding="utf-8"), lrat_path.read_text(encoding="utf-8"))


def main(argv: list[str]) -> int:
    if len(argv) != 3:
        print("Usage: lrat_checker.py <formula.cnf> <proof.lrat>", file=sys.stderr)
        return 2
    res = verify_files(Path(argv[1]), Path(argv[2]))
    status = "s VERIFIED UNSAT" if res.verified else f"s REJECTED: {res.reason}"
    print(f"{status} (orig={res.original_clauses}, added={res.added_clauses}, del={res.deleted_clauses}, rat={res.rat_steps})")
    return 0 if res.verified else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
