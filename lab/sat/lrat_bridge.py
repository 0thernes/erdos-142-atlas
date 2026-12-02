#!/usr/bin/env python3
"""LRAT proof converter, backward-reachability trimmer, independent verifier, and Lean 4 exporter.

This module bridges SAT solvers (CaDiCaL via PySAT) with the zero-Mathlib Lean 4.35.0
verified LRAT checker (`lean/LeanLRAT.lean` and `lean/Order64LRAT.lean`).

Architecture & Trusted Base
---------------------------
1. **Literal convention (matching `lean/LeanLRAT.lean` bit-for-bit):**
   - Variables are 0-indexed `v >= 0`.
   - Positive literal for `v`: `pos_lit(v) = 2 * v`.
   - Negative literal for `v`: `neg_lit(v) = 2 * v + 1`.
   - Negation / flip: `flip_lit(l) = l ^ 1`.
   - Conversion from 1-indexed DIMACS signed integer `d != 0`:
     `dimacs_to_lit(d) = 2 * (d - 1)` if `d > 0` else `2 * (-d - 1) + 1`.

2. **Encoders (matching `lean/LeanLRAT.lean` clause-for-clause):**
   - `sinz_at_most_lits(lits, k, aux_base)` / `sinz_at_least_vars(vars_list, m, aux_base)`
   - `interval_ap_cnf(k, n, m)` for Erdős #142 interval bounds `r_k(N) < m`
   - `group_ap4_clauses(n, mul)` and `group_ap4_cnf(n, mul, m)` for finite groups `FinGroup n`

3. **DRAT/RUP -> Trimmed LRAT conversion:**
   - Forward-to-backward RUP hint extraction with two trimming modes:
     (a) `trim_mode="forward"`: single-pass forward BCP + backward reachability trimming.
     (b) `trim_mode="core"`: multi-pass core-first backward trimming (drat-trim style).
     (c) `trim_mode="best"`: runs both and returns whichever has fewer total hints.
   - Densely remaps surviving derived clause IDs starting at `len(initial_clauses) + 1`.

4. **Independent pure-stdlib LRAT verifier (`verify_lrat` & `verify_lrat_bitmask`):**
   - Zero solver code shared; verifies every `add` step by Reverse Unit Propagation
     using ONLY the listed hint IDs in order, respects `del` steps, and requires
     deriving the empty clause `[]`.
   - `verify_lrat_bitmask` mirrors the exact O(1)-per-hint bitmask-clause arithmetic
     of `lean/LeanLRAT.lean` and is cross-checked against `verify_lrat`.

Usage
-----
    python -B lab/sat/lrat_bridge.py --interval 4 14 10
    python -B lab/sat/lrat_bridge.py --group z32
    python -B lab/sat/lrat_bridge.py --group z4xz8
"""
from __future__ import annotations

import argparse
import sys
import time
from dataclasses import dataclass
from typing import Callable, Iterable, Sequence


# ---------------------------------------------------------------------------
# Literal encoding (0-indexed variables, LeanLRAT Nat convention)
# ---------------------------------------------------------------------------

def pos_lit(v: int) -> int:
    if v < 0:
        raise ValueError(f"variable must be non-negative, got {v}")
    return 2 * v


def neg_lit(v: int) -> int:
    if v < 0:
        raise ValueError(f"variable must be non-negative, got {v}")
    return 2 * v + 1


def flip_lit(lit: int) -> int:
    if lit < 0:
        raise ValueError(f"literal must be non-negative, got {lit}")
    return lit ^ 1


def lit_var(lit: int) -> int:
    return lit >> 1


def dimacs_to_lit(d: int) -> int:
    if d == 0:
        raise ValueError("DIMACS literal cannot be 0")
    return 2 * (d - 1) if d > 0 else 2 * (-d - 1) + 1


def lit_to_dimacs(lit: int) -> int:
    v = (lit >> 1) + 1
    return v if (lit & 1) == 0 else -v


# ---------------------------------------------------------------------------
# LRAT data structures
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LRATAdd:
    cid: int
    clause: tuple[int, ...]
    hints: tuple[int, ...]


@dataclass(frozen=True)
class LRATDel:
    cids: tuple[int, ...]


LRATStep = LRATAdd | LRATDel


# ---------------------------------------------------------------------------
# Encoders (exact clause-for-clause mirrors of lean/LeanLRAT.lean)
# ---------------------------------------------------------------------------

def sinz_var(aux_base: int, k: int, i: int, j: int) -> int:
    return aux_base + i * k + j


def sinz_aux_count(n: int, k: int) -> int:
    if 0 < k < n:
        return (n - 1) * k
    return 0


def sinz_at_most_lits(lits: Sequence[int], k: int, aux_base: int) -> tuple[list[list[int]], int]:
    """Sinz (2005) sequential counter enforcing at most `k` literals in `lits` are true.

    Emits clauses in exact 0-indexed `Nat` literal format matching `LeanLRAT.sinzAtMostLits`.
    Returns `(clauses, next_aux_var)`.
    """
    n = len(lits)
    if k >= n:
        return [], aux_base
    if k == 0:
        return [[flip_lit(l)] for l in lits], aux_base

    clauses: list[list[int]] = []
    # Row i = 0
    clauses.append([flip_lit(lits[0]), pos_lit(sinz_var(aux_base, k, 0, 0))])
    for j in range(1, k):
        clauses.append([neg_lit(sinz_var(aux_base, k, 0, j))])

    # Rows i = 1 .. n - 2
    for i in range(1, n - 1):
        xi = lits[i]
        clauses.append([flip_lit(xi), pos_lit(sinz_var(aux_base, k, i, 0))])
        clauses.append([neg_lit(sinz_var(aux_base, k, i - 1, 0)), pos_lit(sinz_var(aux_base, k, i, 0))])
        for j in range(1, k):
            clauses.append([
                flip_lit(xi),
                neg_lit(sinz_var(aux_base, k, i - 1, j - 1)),
                pos_lit(sinz_var(aux_base, k, i, j)),
            ])
            clauses.append([
                neg_lit(sinz_var(aux_base, k, i - 1, j)),
                pos_lit(sinz_var(aux_base, k, i, j)),
            ])
        clauses.append([flip_lit(xi), neg_lit(sinz_var(aux_base, k, i - 1, k - 1))])

    # Final element i = n - 1
    clauses.append([flip_lit(lits[n - 1]), neg_lit(sinz_var(aux_base, k, n - 2, k - 1))])
    return clauses, aux_base + (n - 1) * k


def sinz_at_least_vars(vars_list: Sequence[int], m: int, aux_base: int) -> tuple[list[list[int]], int]:
    """Encode `countTrue(vars_list) >= m` via `countFalse(vars_list) <= len(vars_list) - m`.

    Exact mirror of `LeanLRAT.sinzAtLeastVars`.
    """
    n = len(vars_list)
    if m > n:
        return [[]], aux_base
    return sinz_at_most_lits([neg_lit(v) for v in vars_list], n - m, aux_base)


def interval_ap_clauses(k: int, n: int) -> list[list[int]]:
    """Forbidden non-constant `k`-AP clauses on `[0, n)`. Exact mirror of `LeanLRAT.intervalAPClauses`."""
    clauses: list[list[int]] = []
    for step in range(n):
        d = step + 1
        if (k - 1) * d < n:
            for a in range(n - (k - 1) * d):
                clauses.append([neg_lit(a + i * d) for i in range(k)])
    return clauses


def interval_ap_cnf(k: int, n: int, m: int) -> tuple[int, list[list[int]]]:
    """Full CNF for `k`-AP-free subset of `[0, n)` with cardinality `>= m`.

    Exact mirror of `LeanLRAT.intervalAPCNF`. Returns `(num_vars, clauses)`.
    """
    ap_cl = interval_ap_clauses(k, n)
    card_cl, next_var = sinz_at_least_vars(list(range(n)), m, n)
    return next_var, ap_cl + card_cl


def group_ap4_clauses(n: int, mul: Callable[[int, int], int]) -> list[list[int]]:
    """Forbidden 4-distinct-term right AP clauses on `FinGroup n` with `t0 < t3` deduplication.

    Exact mirror of `LeanLRAT.groupAP4Clauses`.
    """
    clauses: list[list[int]] = []
    for a in range(n):
        for g in range(n):
            t0 = a
            t1 = mul(t0, g)
            t2 = mul(t1, g)
            t3 = mul(t2, g)
            if (
                t0 < t3
                and t0 != t1
                and t0 != t2
                and t1 != t2
                and t1 != t3
                and t2 != t3
            ):
                clauses.append([neg_lit(t0), neg_lit(t1), neg_lit(t2), neg_lit(t3)])
    return clauses


def group_ap4_cnf(n: int, mul: Callable[[int, int], int], m: int) -> tuple[int, list[list[int]]]:
    """Full CNF for 4-AP-free subset of `FinGroup n` with cardinality `>= m`.

    Exact mirror of `LeanLRAT.groupAP4CNF`. Returns `(num_vars, clauses)`.
    """
    ap_cl = group_ap4_clauses(n, mul)
    card_cl, next_var = sinz_at_least_vars(list(range(n)), m, n)
    return next_var, ap_cl + card_cl


# ---------------------------------------------------------------------------
# Group multiplication tables matching Order64Abelian.lean
# ---------------------------------------------------------------------------

def mul_cyclic(m: int) -> Callable[[int, int], int]:
    return lambda a, b: (a + b) % m


def mul_prod(m: int, n: int, mul_g: Callable[[int, int], int], mul_h: Callable[[int, int], int]) -> Callable[[int, int], int]:
    return lambda a, b: mul_g(a // n, b // n) * n + mul_h(a % n, b % n)


MUL_Z32 = mul_cyclic(32)
MUL_Z4xZ8 = mul_prod(4, 8, mul_cyclic(4), mul_cyclic(8))


# ---------------------------------------------------------------------------
# Independent Pure-Stdlib LRAT Verifiers (Zero Shared Code with Solver)
# ---------------------------------------------------------------------------

def verify_lrat(
    initial_clauses: Sequence[Sequence[int]],
    steps: Sequence[LRATStep],
) -> tuple[bool, dict]:
    """Independently verify a LeanLRAT proof (0-indexed Nat literal convention).

    Checks:
    - Original clauses are stored at 1-based IDs `1 .. len(initial_clauses)`.
    - Every `LRATAdd(cid, clause, hints)` derives `clause` by Reverse Unit Propagation
      using ONLY `hints` in the exact listed order:
        * Initialize partial assignment by assuming every literal of `clause` is FALSE.
        * For each hint ID `h` in `hints`:
          - Clause `h` must exist (not missing or deleted).
          - Scan `h`: if all literals are falsified -> RUP conflict (step succeeds!).
          - If exactly one distinct literal `u` is not falsified -> assign `u` TRUE and continue.
          - If two or more distinct literals are not falsified -> FAIL.
        * If `hints` finishes without reaching a conflict -> FAIL.
      Then insert `clause` at `cid`.
    - Every `LRATDel(cids)` removes each `cid` from the active clause database.
    - At least one derived step must prove the empty clause `()`.
    """
    info: dict = {
        "n_orig": len(initial_clauses),
        "n_steps": len(steps),
        "n_adds": 0,
        "n_dels": 0,
        "total_hints": 0,
        "derived_empty": False,
        "error": None,
    }
    db: dict[int, tuple[int, ...]] = {
        idx: tuple(cl) for idx, cl in enumerate(initial_clauses, 1)
    }

    for step_idx, step in enumerate(steps, 1):
        if isinstance(step, LRATDel):
            info["n_dels"] += 1
            for cid in step.cids:
                db.pop(cid, None)
            continue

        info["n_adds"] += 1
        info["total_hints"] += len(step.hints)
        # Assume negations of every literal in step.clause
        assigned_true: set[int] = {flip_lit(l) for l in step.clause}
        conflict = False
        for h_pos, hid in enumerate(step.hints):
            hc = db.get(hid)
            if hc is None:
                info["error"] = f"step {step_idx} (cid={step.cid}): missing/deleted hint {hid} at pos {h_pos}"
                return False, info
            unfalsified: int | None = None
            for lit in hc:
                if flip_lit(lit) in assigned_true:
                    continue
                if unfalsified is None:
                    unfalsified = lit
                elif lit != unfalsified:
                    info["error"] = (
                        f"step {step_idx} (cid={step.cid}): hint {hid} not unit/conflict "
                        f"(unfalsified {unfalsified} and {lit})"
                    )
                    return False, info
            if unfalsified is None:
                conflict = True
                break
            assigned_true.add(unfalsified)

        if not conflict:
            info["error"] = f"step {step_idx} (cid={step.cid}): hints exhausted without conflict"
            return False, info

        db[step.cid] = tuple(step.clause)
        if len(step.clause) == 0:
            info["derived_empty"] = True

    if not info["derived_empty"]:
        info["error"] = "proof finished without deriving the empty clause"
        return False, info
    return True, info


def clause_fmask(clause: Sequence[int]) -> int:
    """Falsification bitmask matching `LeanLRAT.clauseFMask`: bit `flip_lit(l)` is set for each `l`."""
    m = 0
    for l in clause:
        m |= 1 << (l ^ 1)
    return m


def verify_lrat_bitmask(
    initial_clauses: Sequence[Sequence[int]],
    steps: Sequence[LRATStep],
) -> tuple[bool, dict]:
    """Exact bitmask-arithmetic mirror of `LeanLRAT.checkLRAT` (independent cross-check)."""
    db: dict[int, int] = {
        idx: clause_fmask(cl) for idx, cl in enumerate(initial_clauses, 1)
    }
    derived_empty = False
    for step_idx, step in enumerate(steps, 1):
        if isinstance(step, LRATDel):
            for cid in step.cids:
                db.pop(cid, None)
            continue
        fm = clause_fmask(step.clause)
        mask = fm
        ok = False
        for hid in step.hints:
            hfm = db.get(hid)
            if hfm is None:
                return False, {"error": f"step {step_idx}: missing hint {hid}"}
            rem = hfm ^ (mask & hfm)
            if rem == 0:
                ok = True
                break
            if (rem & (rem - 1)) == 0:
                ubit = (rem << 1) if (rem % 3 == 1) else (rem >> 1)
                mask |= ubit
            else:
                return False, {"error": f"step {step_idx}: hint {hid} non-unit"}
        if not ok:
            return False, {"error": f"step {step_idx}: no conflict"}
        db[step.cid] = fm
        if len(step.clause) == 0:
            derived_empty = True
    if not derived_empty:
        return False, {"error": "empty clause not derived"}
    return True, {"error": None, "derived_empty": True}


# ---------------------------------------------------------------------------
# DRAT -> Trimmed Minimal LRAT Converter
# ---------------------------------------------------------------------------

def _clean_dimacs_clause(c: Sequence[int]) -> list[int] | None:
    seen: set[int] = set()
    out: list[int] = []
    for x in c:
        if -x in seen:
            return None
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def _drat_to_lrat_forward_trim(
    n_vars: int,
    orig_dimacs: Sequence[Sequence[int]],
    drat_lines: Sequence[str],
) -> list[LRATStep]:
    """Single-pass forward BCP hint extraction + backward reachability trimming."""
    db: dict[int, list[int]] = {}
    active: dict[int, bool] = {}
    by_key: dict[tuple[int, ...], list[int]] = {}
    units: list[int] = []
    watches: dict[int, list[int]] = {s * v: [] for v in range(1, n_vars + 1) for s in (1, -1)}
    empty_orig_cid: int | None = None
    next_id = 1

    def add_db(cid: int, c: list[int]) -> None:
        db[cid] = list(c)
        active[cid] = True
        by_key.setdefault(tuple(sorted(c)), []).append(cid)
        if len(c) == 1:
            units.append(cid)
        elif len(c) >= 2:
            watches[c[0]].append(cid)
            watches[c[1]].append(cid)

    for cl in orig_dimacs:
        c = _clean_dimacs_clause(cl)
        cid = next_id
        next_id += 1
        if c is None:
            db[cid] = list(cl)
            active[cid] = False
        elif len(c) == 0:
            db[cid] = []
            active[cid] = True
            if empty_orig_cid is None:
                empty_orig_cid = cid
        else:
            add_db(cid, c)

    n_orig = next_id - 1
    if empty_orig_cid is not None:
        return [LRATAdd(n_orig + 1, (), (empty_orig_cid,))]

    def find_rup_hints(clause: Sequence[int]) -> list[int] | None:
        val = [0] * (n_vars + 1)
        reason = [0] * (n_vars + 1)
        trail: list[int] = []

        def assign(lit: int, rcid: int) -> bool:
            v = abs(lit)
            s = 1 if lit > 0 else -1
            if val[v] == -s:
                return False
            if val[v] == 0:
                val[v] = s
                reason[v] = rcid
                trail.append(lit)
            return True

        for lit in clause:
            if not assign(-lit, 0):
                return []

        conflict_cid: int | None = None
        for cid in units:
            if not active.get(cid, False):
                continue
            if not assign(db[cid][0], cid):
                conflict_cid = cid
                break

        head = 0
        while conflict_cid is None and head < len(trail):
            falsified = -trail[head]
            head += 1
            wlist = watches[falsified]
            i = k = 0
            while i < len(wlist):
                cid = wlist[i]
                i += 1
                if not active.get(cid, False):
                    continue
                c = db[cid]
                if c[0] == falsified:
                    c[0], c[1] = c[1], c[0]
                if val[abs(c[0])] == (1 if c[0] > 0 else -1):
                    wlist[k] = cid
                    k += 1
                    continue
                found = False
                for j in range(2, len(c)):
                    if val[abs(c[j])] != (-1 if c[j] > 0 else 1):
                        c[1], c[j] = c[j], c[1]
                        watches[c[1]].append(cid)
                        found = True
                        break
                if not found:
                    wlist[k] = cid
                    k += 1
                    if not assign(c[0], cid):
                        wlist[k:] = wlist[i:]
                        conflict_cid = cid
                        break
            if conflict_cid is None:
                del wlist[k:]

        if conflict_cid is None:
            return None

        need_vars = {abs(lit) for lit in db[conflict_cid]}
        used_cids: set[int] = set()
        ordered_hints: list[int] = []
        for lit in reversed(trail):
            v = abs(lit)
            if v in need_vars:
                rc = reason[v]
                if rc != 0 and rc not in used_cids:
                    used_cids.add(rc)
                    ordered_hints.append(rc)
                    for olit in db[rc]:
                        need_vars.add(abs(olit))
        ordered_hints.reverse()
        ordered_hints.append(conflict_cid)
        return ordered_hints

    derived: dict[int, tuple[list[int], list[int]]] = {}
    empty_cid: int | None = None
    for raw in drat_lines:
        toks = raw.strip().split()
        if not toks or toks[0] == "c":
            continue
        if toks[0] == "d":
            lits = [int(x) for x in toks[1:-1]]
            c = _clean_dimacs_clause(lits)
            if c is not None:
                cids = by_key.get(tuple(sorted(c)))
                if cids:
                    active[cids.pop()] = False
        else:
            lits = [int(x) for x in toks[:-1]]
            c_clean = _clean_dimacs_clause(lits)
            if c_clean is None:
                continue  # skip tautology
            hints = find_rup_hints(c_clean)
            if hints is None:
                raise ValueError(f"Non-RUP DRAT step encountered: {lits}")
            cid = next_id
            next_id += 1
            derived[cid] = (c_clean, hints)
            if len(c_clean) == 0:
                empty_cid = cid
                break
            add_db(cid, c_clean)

    if empty_cid is None:
        raise ValueError("DRAT proof did not derive the empty clause")

    needed: set[int] = {empty_cid}
    stack = [empty_cid]
    while stack:
        cid = stack.pop()
        if cid in derived:
            for h in derived[cid][1]:
                if h not in needed:
                    needed.add(h)
                    stack.append(h)

    kept_old = sorted(cid for cid in derived if cid in needed)
    remap = {cid: cid for cid in range(1, n_orig + 1)}
    for new_cid, old_cid in enumerate(kept_old, n_orig + 1):
        remap[old_cid] = new_cid

    return [
        LRATAdd(
            cid=remap[old_cid],
            clause=tuple(dimacs_to_lit(l) for l in derived[old_cid][0]),
            hints=tuple(remap[h] for h in derived[old_cid][1]),
        )
        for old_cid in kept_old
    ]


def _drat_to_lrat_core_trim(
    n_vars: int,
    orig_dimacs: Sequence[Sequence[int]],
    drat_lines: Sequence[str],
    passes: int = 2,
) -> list[LRATStep]:
    """Multi-pass core-first backward DRAT trimming (drat-trim style)."""
    db: dict[int, list[int]] = {}
    by_key: dict[tuple[int, ...], list[int]] = {}
    events: list[tuple[str, int, list[int] | None]] = []
    empty_orig_cid: int | None = None
    next_id = 1

    for cl in orig_dimacs:
        c = _clean_dimacs_clause(cl)
        cid = next_id
        next_id += 1
        if c is None:
            db[cid] = []
        elif len(c) == 0:
            db[cid] = []
            if empty_orig_cid is None:
                empty_orig_cid = cid
        else:
            db[cid] = c
            by_key.setdefault(tuple(sorted(c)), []).append(cid)

    n_orig = next_id - 1
    if empty_orig_cid is not None:
        return [LRATAdd(n_orig + 1, (), (empty_orig_cid,))]

    empty_cid: int | None = None
    for raw in drat_lines:
        toks = raw.strip().split()
        if not toks or toks[0] == "c":
            continue
        if toks[0] == "d":
            lits = [int(x) for x in toks[1:-1]]
            c = _clean_dimacs_clause(lits)
            if c is not None:
                cids = by_key.get(tuple(sorted(c)))
                if cids:
                    events.append(("del", cids.pop(), None))
        else:
            lits = [int(x) for x in toks[:-1]]
            c = _clean_dimacs_clause(lits)
            if c is None:
                continue
            cid = next_id
            next_id += 1
            db[cid] = c
            events.append(("add", cid, c))
            if len(c) == 0:
                empty_cid = cid
                break
            by_key.setdefault(tuple(sorted(c)), []).append(cid)

    if empty_cid is None:
        raise ValueError("DRAT proof did not derive the empty clause")

    def backward_pass(allowed_derived: set[int] | None) -> tuple[list[int], dict[int, list[int]]]:
        active: dict[int, bool] = {cid: True for cid in range(1, n_orig + 1) if len(db[cid]) > 0}
        for kind, cid, c in events:
            if kind == "add":
                if (allowed_derived is None or cid in allowed_derived) and c and len(c) > 0:
                    active[cid] = True
            else:
                active[cid] = False

        all_cids = [cid for cid in range(1, n_orig + 1) if len(db[cid]) > 0]
        for kind, cid, c in events:
            if kind == "add" and c and len(c) > 0:
                if allowed_derived is None or cid in allowed_derived:
                    all_cids.append(cid)

        watches: dict[int, list[int]] = {s * v: [] for v in range(1, n_vars + 1) for s in (1, -1)}
        units: list[int] = []
        c_copy: dict[int, list[int]] = {}
        for cid in all_cids:
            c = list(db[cid])
            c_copy[cid] = c
            if len(c) == 1:
                units.append(cid)
            elif len(c) >= 2:
                watches[c[0]].append(cid)
                watches[c[1]].append(cid)

        marked: set[int] = {empty_cid}
        core_set: set[int] = set(range(1, n_orig + 1))

        def find_core_first_hints(clause: Sequence[int]) -> list[int] | None:
            val = [0] * (n_vars + 1)
            reason = [0] * (n_vars + 1)
            trail: list[int] = []

            def assign(lit: int, rcid: int) -> bool:
                v = abs(lit)
                s = 1 if lit > 0 else -1
                if val[v] == -s:
                    return False
                if val[v] == 0:
                    val[v] = s
                    reason[v] = rcid
                    trail.append(lit)
                return True

            for lit in clause:
                if not assign(-lit, 0):
                    return []

            conflict_cid: int | None = None
            head_core = 0
            head_all = 0
            units_core_done = False
            units_all_done = False

            while conflict_cid is None:
                if not units_core_done:
                    units_core_done = True
                    for cid in units:
                        if active.get(cid, False) and (cid in core_set or cid in marked):
                            if not assign(c_copy[cid][0], cid):
                                conflict_cid = cid
                                break
                    if conflict_cid is not None:
                        break

                while conflict_cid is None and head_core < len(trail):
                    falsified = -trail[head_core]
                    head_core += 1
                    wlist = watches[falsified]
                    i = k = 0
                    while i < len(wlist):
                        cid = wlist[i]
                        i += 1
                        if not active.get(cid, False) or (cid not in core_set and cid not in marked):
                            wlist[k] = cid
                            k += 1
                            continue
                        c = c_copy[cid]
                        if c[0] == falsified:
                            c[0], c[1] = c[1], c[0]
                        if val[abs(c[0])] == (1 if c[0] > 0 else -1):
                            wlist[k] = cid
                            k += 1
                            continue
                        found = False
                        for j in range(2, len(c)):
                            if val[abs(c[j])] != (-1 if c[j] > 0 else 1):
                                c[1], c[j] = c[j], c[1]
                                watches[c[1]].append(cid)
                                found = True
                                break
                        if not found:
                            wlist[k] = cid
                            k += 1
                            if not assign(c[0], cid):
                                wlist[k:] = wlist[i:]
                                conflict_cid = cid
                                break
                    if conflict_cid is None:
                        del wlist[k:]
                if conflict_cid is not None:
                    break

                if not units_all_done:
                    units_all_done = True
                    for cid in units:
                        if active.get(cid, False) and cid not in core_set and cid not in marked:
                            if not assign(c_copy[cid][0], cid):
                                conflict_cid = cid
                                break
                    if conflict_cid is not None:
                        break
                    if head_core < len(trail):
                        continue

                if head_all >= len(trail):
                    break

                falsified = -trail[head_all]
                head_all += 1
                wlist = watches[falsified]
                i = k = 0
                while i < len(wlist):
                    cid = wlist[i]
                    i += 1
                    if not active.get(cid, False) or (cid in core_set or cid in marked):
                        wlist[k] = cid
                        k += 1
                        continue
                    c = c_copy[cid]
                    if c[0] == falsified:
                        c[0], c[1] = c[1], c[0]
                    if val[abs(c[0])] == (1 if c[0] > 0 else -1):
                        wlist[k] = cid
                        k += 1
                        continue
                    found = False
                    for j in range(2, len(c)):
                        if val[abs(c[j])] != (-1 if c[j] > 0 else 1):
                            c[1], c[j] = c[j], c[1]
                            watches[c[1]].append(cid)
                            found = True
                            break
                    if not found:
                        wlist[k] = cid
                        k += 1
                        if not assign(c[0], cid):
                            wlist[k:] = wlist[i:]
                            conflict_cid = cid
                            break
                if conflict_cid is None:
                    del wlist[k:]

            if conflict_cid is None:
                return None

            need_vars = {abs(lit) for lit in c_copy[conflict_cid]}
            used_cids: set[int] = set()
            ordered_hints: list[int] = []
            for lit in reversed(trail):
                v = abs(lit)
                if v in need_vars:
                    rc = reason[v]
                    if rc != 0 and rc not in used_cids:
                        used_cids.add(rc)
                        ordered_hints.append(rc)
                        for olit in c_copy[rc]:
                            need_vars.add(abs(olit))
            ordered_hints.reverse()
            ordered_hints.append(conflict_cid)
            return ordered_hints

        hints_map: dict[int, list[int]] = {}
        for kind, cid, c in reversed(events):
            if kind == "del":
                if (allowed_derived is None or cid <= n_orig or cid in allowed_derived) and len(db[cid]) > 0:
                    active[cid] = True
            else:
                active[cid] = False
                if cid in marked:
                    assert c is not None
                    hints = find_core_first_hints(c)
                    if hints is None:
                        raise ValueError(f"Backward RUP check failed at cid={cid}, clause={c}")
                    hints_map[cid] = hints
                    for h in hints:
                        if h > n_orig:
                            marked.add(h)
        return sorted(hints_map.keys()), hints_map

    allowed: set[int] | None = None
    kept: list[int] = []
    hints_map: dict[int, list[int]] = {}
    for _ in range(max(1, passes)):
        kept, hints_map = backward_pass(allowed)
        allowed = set(kept)

    remap = {cid: cid for cid in range(1, n_orig + 1)}
    for new_cid, old_cid in enumerate(kept, n_orig + 1):
        remap[old_cid] = new_cid

    return [
        LRATAdd(
            cid=remap[old_cid],
            clause=tuple(dimacs_to_lit(l) for l in db[old_cid]),
            hints=tuple(remap[h] for h in hints_map[old_cid]),
        )
        for old_cid in kept
    ]


def drat_to_trimmed_lrat(
    num_vars: int,
    initial_clauses: Sequence[Sequence[int]],
    drat_lines: Sequence[str],
    trim_mode: str = "best",
) -> list[LRATStep]:
    """Convert DRAT proof lines (1-indexed DIMACS) into trimmed LeanLRAT steps (0-indexed Nat lits).

    Parameters
    ----------
    num_vars : int
        Upper bound on 0-indexed variable count (all literals in `initial_clauses` have `l < 2 * num_vars`).
    initial_clauses : Sequence[Sequence[int]]
        Clauses in LeanLRAT 0-indexed `Nat` literal encoding (`2*v` = pos, `2*v+1` = neg).
    drat_lines : Sequence[str]
        Raw ASCII DRAT proof lines from CaDiCaL / RUP solver (1-indexed DIMACS).
    trim_mode : str
        `"forward"`, `"core"`, or `"best"` (chooses fewer total hints).
    """
    orig_dimacs = [[lit_to_dimacs(l) for l in cl] for cl in initial_clauses]
    if trim_mode == "forward":
        steps = _drat_to_lrat_forward_trim(num_vars, orig_dimacs, drat_lines)
    elif trim_mode == "core":
        steps = _drat_to_lrat_core_trim(num_vars, orig_dimacs, drat_lines, passes=2)
    elif trim_mode == "best":
        s_fwd = _drat_to_lrat_forward_trim(num_vars, orig_dimacs, drat_lines)
        s_core = _drat_to_lrat_core_trim(num_vars, orig_dimacs, drat_lines, passes=2)
        h_fwd = sum(len(st.hints) for st in s_fwd if isinstance(st, LRATAdd))
        h_core = sum(len(st.hints) for st in s_core if isinstance(st, LRATAdd))
        steps = s_core if h_core < h_fwd else s_fwd
    else:
        raise ValueError(f"Unknown trim_mode: {trim_mode!r}")
    return steps


def solve_and_export_lrat(
    num_vars: int,
    initial_clauses: Sequence[Sequence[int]],
    trim_mode: str = "best",
    cadical_options: dict[str, int] | None = None,
) -> tuple[bool, list[int] | list[LRATStep]]:
    """Solve a LeanLRAT CNF with CaDiCaL 1.9.5 (pure RUP mode) and return model or trimmed LRAT.

    Returns `(True, model_vars_true)` if SAT, or `(False, lrat_steps)` if UNSAT.
    Every returned UNSAT proof is immediately verified by BOTH `verify_lrat` and `verify_lrat_bitmask`.
    """
    # Short-circuit if initial_clauses already contains an empty clause
    for idx, cl in enumerate(initial_clauses, 1):
        if len(cl) == 0:
            steps: list[LRATStep] = [LRATAdd(len(initial_clauses) + 1, (), (idx,))]
            ok, info = verify_lrat(initial_clauses, steps)
            assert ok, f"internal empty-clause check failed: {info}"
            return False, steps

    from pysat.solvers import Cadical195

    opts = {"plain": 1}
    if cadical_options:
        opts.update(cadical_options)

    dimacs_clauses = [[lit_to_dimacs(l) for l in cl] for cl in initial_clauses]
    solver = Cadical195(with_proof=True)
    solver.configure(opts)
    for cl in dimacs_clauses:
        solver.add_clause(cl)
    sat = solver.solve()
    if sat:
        model = [lit - 1 for lit in (solver.get_model() or []) if lit > 0]
        # Flush CaDiCaL's internal proof tracer before delete() to avoid C++ abort on Windows.
        solver.get_proof()
        solver.delete()
        return True, model
    drat = solver.get_proof() or []
    solver.delete()

    steps = drat_to_trimmed_lrat(num_vars, initial_clauses, drat, trim_mode=trim_mode)
    ok1, info1 = verify_lrat(initial_clauses, steps)
    if not ok1:
        raise RuntimeError(f"Independent verify_lrat failed: {info1}")
    ok2, info2 = verify_lrat_bitmask(initial_clauses, steps)
    if not ok2:
        raise RuntimeError(f"Independent verify_lrat_bitmask failed: {info2}")
    return False, steps


# ---------------------------------------------------------------------------
# Lean 4 code formatter (chunked to keep Lean elaboration fast & shallow)
# ---------------------------------------------------------------------------

def format_lean_step(step: LRATStep) -> str:
    if isinstance(step, LRATDel):
        cids = ",".join(str(c) for c in step.cids)
        return f".del [{cids}]"
    cl = ",".join(str(l) for l in step.clause)
    hs = ",".join(str(h) for h in step.hints)
    return f".add {step.cid} [{cl}] [{hs}]"


def format_lean_proof_def(
    def_name: str,
    steps: Sequence[LRATStep],
    chunk_size: int = 80,
    visibility: str = "private ",
) -> str:
    """Format an LRAT proof as a Lean 4 `List LRATStep` definition, chunked into sublists
    so elaboration stays fast without blowing recursion depth."""
    if len(steps) <= chunk_size:
        body = ",\n  ".join(format_lean_step(st) for st in steps)
        return f"{visibility}def {def_name} : List LRATStep := [\n  {body}\n]\n"

    lines: list[str] = []
    chunk_names: list[str] = []
    for idx in range(0, len(steps), chunk_size):
        chunk = steps[idx : idx + chunk_size]
        cname = f"{def_name}_c{idx // chunk_size}"
        chunk_names.append(cname)
        body = ",\n  ".join(format_lean_step(st) for st in chunk)
        lines.append(f"{visibility}def {cname} : List LRATStep := [\n  {body}\n]\n")
    joined = " ++ ".join(chunk_names)
    lines.append(f"{visibility}def {def_name} : List LRATStep := {joined}\n")
    return "\n".join(lines)


def lrat_stats(steps: Sequence[LRATStep]) -> dict[str, int]:
    adds = [st for st in steps if isinstance(st, LRATAdd)]
    dels = [st for st in steps if isinstance(st, LRATDel)]
    return {
        "steps": len(steps),
        "adds": len(adds),
        "dels": len(dels),
        "hints": sum(len(st.hints) for st in adds),
        "clause_lits": sum(len(st.clause) for st in adds),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate, trim, verify, and export LeanLRAT proofs.")
    parser.add_argument("--interval", nargs=3, type=int, metavar=("K", "N", "M"),
                        help="Certify r_K(N) < M via trimmed LRAT")
    parser.add_argument("--trim", choices=("forward", "core", "best"), default="best",
                        help="Trimming strategy (default: best)")
    parser.add_argument("--lean-def", metavar="NAME", default=None,
                        help="Print Lean 4 definition with the given name")
    args = parser.parse_args(argv)

    if args.interval:
        k, n, m = args.interval
        t0 = time.perf_counter()
        nv, clauses = interval_ap_cnf(k, n, m)
        sat, res = solve_and_export_lrat(nv, clauses, trim_mode=args.trim)
        dt = time.perf_counter() - t0
        if sat:
            print(f"SAT: found {k}-AP-free subset of [0,{n}) of size >= {m}: {res[:m]} ({dt:.3f}s)")
            return 0
        assert isinstance(res, list)
        st = lrat_stats(res)
        print(
            f"VERIFIED UNSAT: r_{k}({n}) < {m} | vars={nv} orig={len(clauses)} "
            f"steps={st['steps']} hints={st['hints']} ({dt:.3f}s)"
        )
        if args.lean_def:
            print(format_lean_proof_def(args.lean_def, res))
        return 0

    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
