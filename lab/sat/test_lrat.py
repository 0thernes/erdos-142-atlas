#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Regression and tamper-control tests for lab/sat/lrat.py (RUP->LRAT compiler & verifier)."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

SAT_DIR = Path(__file__).resolve().parent
if str(SAT_DIR) not in sys.path:
    sys.path.insert(0, str(SAT_DIR))

import cdcl_rup
import encode
import lrat


def _interval_atleast_cnf(k: int, n: int, lb: int) -> tuple[int, list[list[int]]]:
    """Build exact DIMACS CNF for 'subset of [1..n] avoiding k-APs has size >= lb' using Sinz."""
    ap_clauses = [[-t for t in terms] for terms, _, _ in encode.progressions(n, k)]
    # At least lb of x_1..x_n <=> at most (n - lb) of ~x_1..~x_n
    cap = n - lb
    if cap < 0:
        return n, ap_clauses + [[]]
    if cap == 0:
        return n, ap_clauses + [[i] for i in range(1, n + 1)]
    # Standard Sinz sequential counter for sum_{i=1}^n y_i <= cap, where y_i = -i
    s_var: dict[tuple[int, int], int] = {}
    nxt = n + 1
    for i in range(1, n):
        for j in range(1, cap + 1):
            s_var[(i, j)] = nxt
            nxt += 1
    card: list[list[int]] = []
    # y_1 -> s(1,1)  === x_1 \/ s(1,1)
    card.append([1, s_var[(1, 1)]])
    for j in range(2, cap + 1):
        card.append([-s_var[(1, j)]])
    for i in range(2, n):
        card.append([i, s_var[(i, 1)]])
        card.append([-s_var[(i - 1, 1)], s_var[(i, 1)]])
        for j in range(2, cap + 1):
            card.append([i, -s_var[(i - 1, j - 1)], s_var[(i, j)]])
            card.append([-s_var[(i - 1, j)], s_var[(i, j)]])
        card.append([i, -s_var[(i - 1, cap)]])
    card.append([n, -s_var[(n - 1, cap)]])
    return nxt - 1, ap_clauses + card


class LratTests(unittest.TestCase):
    def test_compile_trim_verify_on_erdos142_instances(self):
        # r_3(9)=5, r_3(14)=8, r_3(20)=9, r_3(24)=10, r_4(7)=5 (E19), r_4(8)=6, r_4(12)=8, r_4(14)=9, r_5(9)=8 (odd Prop 5.16), r_5(10)=8
        cases = [(3, 9, 6), (3, 14, 9), (3, 20, 10), (3, 24, 11), (4, 7, 6), (4, 8, 7), (4, 12, 9), (4, 14, 10), (5, 9, 9), (5, 10, 9)]
        for k, n, lb in cases:
            n_vars, clauses = _interval_atleast_cnf(k, n, lb)
            solver = cdcl_rup.CDCLSolver(n_vars, clauses, emit_proof=True)
            res = solver.solve()
            self.assertFalse(res["sat"], f"r_{k}({n}) >= {lb} should be UNSAT")
            rup_text = "\n".join(solver.proof_lines) + "\n"
            cnf_text = cdcl_rup.format_dimacs(n_vars, clauses)
            rup_steps = lrat.parse_rup_steps(rup_text, n_vars)
            steps, stats = lrat.rup_to_lrat(n_vars, clauses, rup_steps, trim=True)
            lrat_text = lrat.format_lrat(steps)
            ok, info = lrat.verify_lrat(cnf_text, lrat_text)
            self.assertTrue(ok, f"LRAT rejected for k={k}, n={n}, lb={lb}: {info}")
            self.assertTrue(info["derived_empty"])
            self.assertLessEqual(stats["lrat_adds"], stats["rup_adds"])

    def test_tamper_controls_rejected(self):
        n_vars, clauses = _interval_atleast_cnf(3, 9, 6)
        solver = cdcl_rup.CDCLSolver(n_vars, clauses, emit_proof=True)
        res = solver.solve()
        self.assertFalse(res["sat"])
        cnf_text = cdcl_rup.format_dimacs(n_vars, clauses)
        rup_steps = lrat.parse_rup_steps("\n".join(solver.proof_lines) + "\n", n_vars)
        steps, _ = lrat.rup_to_lrat(n_vars, clauses, rup_steps, trim=True)
        good_text = lrat.format_lrat(steps)
        ok, _ = lrat.verify_lrat(cnf_text, good_text)
        self.assertTrue(ok)

        # 1. Truncated proof (drop final empty clause)
        lines = good_text.strip().splitlines()
        ok1, info1 = lrat.verify_lrat(cnf_text, "\n".join(lines[:-1]) + "\n")
        self.assertFalse(ok1)
        self.assertIn("empty clause", info1["error"])

        # 2. Drop a hint from the final empty-clause derivation
        last_toks = lines[-1].split()
        # Format: "<cid> 0 <h1> <h2> ... 0"
        if len(last_toks) > 4:
            tampered_last = " ".join(last_toks[:-2] + ["0"])
            ok2, _ = lrat.verify_lrat(cnf_text, "\n".join(lines[:-1] + [tampered_last]) + "\n")
            self.assertFalse(ok2)

        # 3. Reuse a deleted clause ID
        bad_reuse = f"{len(clauses) + 1} d 1 0\n{len(clauses) + 1} 0 1 0\n"
        ok3, info3 = lrat.verify_lrat(cnf_text, bad_reuse)
        self.assertFalse(ok3)
        self.assertIn("inactive", info3["error"])

        # 4. Out-of-order / non-increasing clause ID
        bad_id = f"{len(clauses)} 0 1 0\n"
        ok4, info4 = lrat.verify_lrat(cnf_text, bad_id)
        self.assertFalse(ok4)
        self.assertIn("strictly increasing", info4["error"])

    def test_lean_export_format(self):
        cnf_text = "p cnf 1 2\n1 0\n-1 0\n"
        n_vars, clauses = lrat.parse_dimacs(cnf_text)
        steps, _ = lrat.rup_to_lrat(n_vars, clauses, [("a", [])])
        ok, _ = lrat.verify_lrat(cnf_text, lrat.format_lrat(steps))
        self.assertTrue(ok)
        lean = lrat.export_lean_lrat("toy", clauses, steps)
        self.assertIn("lrat_unsat_sound toy_formula toy_proof (by decide)", lean)


if __name__ == "__main__":
    unittest.main()
