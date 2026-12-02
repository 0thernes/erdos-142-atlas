#!/usr/bin/env python3
"""Optimized complete DPLL SAT solver with cardinality propagation (stdlib only).

The starter kit must run on a machine with no third-party packages, so this
module provides the fallback used when python-sat is not importable.  It uses:

  * literal-indexed occurrence lists for O(degree) unit propagation;
  * exact cardinality pruning (`true_count + unassigned_card < lower_bound`)
    and cardinality forcing (`true_count + unassigned_card == lower_bound`
    forces every remaining unassigned cardinality variable true);
  * highest-degree branching over remaining cardinality variables.

Two properties matter for this kit:

  * it is *complete* (it decides every CNF it is given), so a "satisfiable"
    answer is backed by an explicit model and an "unsatisfiable" answer is
    backed by an exhausted search;
  * it accepts a cardinality side condition ("at least m of these variables
    are true"), which is how the maximum-weight question r_k(N) is asked.

For independently checked UNSAT proofs (DRUP/DRAT), see lab/sat/drup.py.
"""
from __future__ import annotations

import sys


def solve_cardinality(clauses, n_vars, card_vars, lower_bound):
    """Decide whether clauses admit a model with at least lower_bound of card_vars true.

    Returns (True, model) or (False, None).  model is a list of length
    n_vars + 1 where model[v] is True/False for v in 1..n_vars (index 0 unused).
    """
    card_list = sorted(set(card_vars))
    card_set = set(card_list)
    if lower_bound <= 0:
        lower_bound = 0
    if lower_bound > len(card_list):
        return False, None

    # Normalize clauses: deduplicate literals, drop tautologies, detect empty/unit clauses.
    norm_clauses: list[tuple[int, ...]] = []
    init_units: list[int] = []
    occ: dict[int, list[int]] = {}
    neg_deg = [0] * (n_vars + 1)

    for raw in clauses:
        seen: set[int] = set()
        taut = False
        cleaned: list[int] = []
        for lit in raw:
            if -lit in seen:
                taut = True
                break
            if lit not in seen:
                seen.add(lit)
                cleaned.append(lit)
        if taut:
            continue
        if not cleaned:
            return False, None
        cid = len(norm_clauses)
        cl = tuple(cleaned)
        norm_clauses.append(cl)
        if len(cl) == 1:
            init_units.append(cl[0])
        for lit in cl:
            bucket = occ.get(lit)
            if bucket is None:
                occ[lit] = [cid]
            else:
                bucket.append(cid)
            if lit < 0:
                neg_deg[-lit] += 1

    # Order cardinality variables by descending constraint degree for tighter branching.
    card_ordered = sorted(card_list, key=lambda v: (-neg_deg[v], v))
    occ_tuple = {lit: tuple(cids) for lit, cids in occ.items()}

    assign = [0] * (n_vars + 1)  # 0 unassigned, 1 true, -1 false
    trail: list[int] = []
    true_count = 0
    unassigned_card = len(card_list)
    sys.setrecursionlimit(max(2000, 20 * n_vars + 200))

    def do_assign(v: int, value: int) -> bool:
        nonlocal true_count, unassigned_card
        cur = assign[v]
        if cur != 0:
            return cur == value
        assign[v] = value
        trail.append(v)
        if v in card_set:
            unassigned_card -= 1
            if value == 1:
                true_count += 1
        return True

    def undo_to(mark: int) -> None:
        nonlocal true_count, unassigned_card
        while len(trail) > mark:
            v = trail.pop()
            if v in card_set:
                unassigned_card += 1
                if assign[v] == 1:
                    true_count -= 1
            assign[v] = 0

    def enforce_card() -> bool:
        if true_count + unassigned_card < lower_bound:
            return False
        if unassigned_card > 0 and true_count + unassigned_card == lower_bound:
            for v in card_ordered:
                if assign[v] == 0:
                    if not do_assign(v, 1):
                        return False
        return True

    def propagate(q_head: int) -> bool:
        if not enforce_card():
            return False
        while q_head < len(trail):
            v = trail[q_head]
            q_head += 1
            falsified = -v if assign[v] == 1 else v
            cids = occ_tuple.get(falsified)
            if not cids:
                continue
            for cid in cids:
                cl = norm_clauses[cid]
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
                    return False
                uv = abs(unassigned_lit)
                uval = 1 if unassigned_lit > 0 else -1
                if not do_assign(uv, uval):
                    return False
                if not enforce_card():
                    return False
        return True

    def pick_branch_var() -> int:
        # First prefer an unassigned cardinality variable when the bound is not yet met.
        if true_count < lower_bound:
            for v in card_ordered:
                if assign[v] == 0:
                    return v
        # Otherwise find the first unsatisfied clause and branch on one of its unassigned vars.
        for cl in norm_clauses:
            sat = False
            first_u = 0
            for lit in cl:
                lv = assign[abs(lit)]
                if lv == 0:
                    if first_u == 0:
                        first_u = abs(lit)
                elif (lv == 1 and lit > 0) or (lv == -1 and lit < 0):
                    sat = True
                    break
            if not sat:
                return first_u  # 0 means conflict, >0 means unassigned var
        return -1  # all clauses satisfied

    def search() -> bool:
        if true_count + unassigned_card < lower_bound:
            return False
        v = pick_branch_var()
        if v == -1:
            # All clauses satisfied; assign remaining variables to preserve satisfaction.
            for u in range(1, n_vars + 1):
                if assign[u] == 0:
                    do_assign(u, 1 if u in card_set else -1)
            return true_count >= lower_bound
        if v == 0:
            return False
        for value in (1, -1):
            mark = len(trail)
            if do_assign(v, value) and propagate(mark) and search():
                return True
            undo_to(mark)
        return False

    # Seed initial unit clauses and propagate before branching.
    for lit in init_units:
        if not do_assign(abs(lit), 1 if lit > 0 else -1):
            return False, None
    if not propagate(0):
        return False, None

    ok = search()
    if not ok:
        return False, None
    model = [False] * (n_vars + 1)
    for v in range(1, n_vars + 1):
        model[v] = assign[v] == 1
    return True, model
