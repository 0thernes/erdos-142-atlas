#!/usr/bin/env python3
"""A small DPLL SAT solver (standard library only).

The starter kit must run on a machine with no third-party packages, so this
module provides the fallback used when python-sat is not importable.  It is a
plain DPLL with unit propagation, no clause learning and no proof logging.

Two properties matter for this kit:

  * it is *complete* (it decides every CNF it is given), so a "satisfiable"
    answer is backed by an explicit model and an "unsatisfiable" answer is
    backed by an exhausted search;
  * it accepts a cardinality side condition ("at least m of these variables
    are true"), which is how the maximum-weight question r_k(N) is asked.

Because there is no proof logging, an UNSAT answer from this solver is a
*computer-assisted* result, not a verified one (see lab/sat/TRUSTED_BASE.md).
"""
from __future__ import annotations

import sys


def solve_cardinality(clauses, n_vars, card_vars, lower_bound):
    """Decide whether clauses admit a model with at least lower_bound of card_vars true.

    Returns (True, model) or (False, None).  model is a list of length
    n_vars + 1 where model[v] is True/False for v in 1..n_vars (index 0 unused).
    """
    card_set = set(card_vars)
    assign = [0] * (n_vars + 1)  # 0 unassigned, 1 true, -1 false
    trail = []
    true_count = 0
    unassigned_card = len(card_vars)
    sys.setrecursionlimit(max(1000, 20 * n_vars + 100))

    def do_assign(v, value):
        nonlocal true_count, unassigned_card
        assign[v] = value
        trail.append(v)
        if v in card_set:
            unassigned_card -= 1
            if value == 1:
                true_count += 1

    def undo_to(mark):
        nonlocal true_count, unassigned_card
        while len(trail) > mark:
            v = trail.pop()
            if v in card_set:
                unassigned_card += 1
                if assign[v] == 1:
                    true_count -= 1
            assign[v] = 0

    def clause_state(clause):
        """Return (satisfied, unassigned_literals)."""
        unassigned = []
        for lit in clause:
            val = assign[abs(lit)]
            if val == 0:
                unassigned.append(lit)
            elif (val == 1 and lit > 0) or (val == -1 and lit < 0):
                return True, []
        return False, unassigned

    def propagate():
        changed = True
        while changed:
            changed = False
            for clause in clauses:
                satisfied, unassigned = clause_state(clause)
                if satisfied:
                    continue
                if not unassigned:
                    return False
                if len(unassigned) == 1:
                    lit = unassigned[0]
                    do_assign(abs(lit), 1 if lit > 0 else -1)
                    changed = True
        return True

    def first_unsatisfied():
        for clause in clauses:
            satisfied, unassigned = clause_state(clause)
            if not satisfied:
                return clause, unassigned
        return None, None

    def search():
        nonlocal true_count, unassigned_card
        if true_count + unassigned_card < lower_bound:
            return False
        clause, unassigned = first_unsatisfied()
        if clause is None:
            # every clause is satisfied: complete the model greedily
            for v in range(1, n_vars + 1):
                if assign[v] == 0:
                    do_assign(v, 1 if v in card_set else -1)
            return True
        if not unassigned:
            return False
        lit = unassigned[0]
        v = abs(lit)
        for value in (1, -1):
            mark = len(trail)
            do_assign(v, value)
            if propagate() and search():
                return True
            undo_to(mark)
        return False

    if lower_bound <= 0:
        # trivial: any model suffices
        lower_bound = 0
    ok = search()
    if not ok:
        return False, None
    model = [False] * (n_vars + 1)
    for v in range(1, n_vars + 1):
        model[v] = assign[v] == 1
    return True, model
