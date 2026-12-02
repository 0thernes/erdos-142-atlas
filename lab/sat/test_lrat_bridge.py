#!/usr/bin/env python3
"""Unit and adversarial tamper tests for lab/sat/lrat_bridge.py."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import lrat_bridge as lb


class TestLiteralEncoding(unittest.TestCase):
    def test_roundtrip(self) -> None:
        for d in [-100, -32, -2, -1, 1, 2, 32, 100]:
            lit = lb.dimacs_to_lit(d)
            self.assertEqual(lb.lit_to_dimacs(lit), d)
            self.assertEqual(lb.flip_lit(lb.flip_lit(lit)), lit)
            self.assertEqual(lb.lit_to_dimacs(lb.flip_lit(lit)), -d)

    def test_zero_dimacs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            lb.dimacs_to_lit(0)

    def test_pos_neg_consistency(self) -> None:
        for v in range(20):
            self.assertEqual(lb.pos_lit(v), 2 * v)
            self.assertEqual(lb.neg_lit(v), 2 * v + 1)
            self.assertEqual(lb.flip_lit(lb.pos_lit(v)), lb.neg_lit(v))
            self.assertEqual(lb.flip_lit(lb.neg_lit(v)), lb.pos_lit(v))
            self.assertEqual(lb.lit_var(lb.pos_lit(v)), v)
            self.assertEqual(lb.lit_var(lb.neg_lit(v)), v)


class TestSinzAndEncoders(unittest.TestCase):
    def test_sinz_exact_threshold(self) -> None:
        # 5 variables, at least 3 true: SAT at 3, UNSAT when 3 are forced false
        cl, nv = lb.sinz_at_least_vars([0, 1, 2, 3, 4], 3, 5)
        self.assertEqual(nv, 5 + 4 * 2)
        sat_ok, model = lb.solve_and_export_lrat(nv, cl + [[lb.neg_lit(0)], [lb.neg_lit(1)]])
        self.assertTrue(sat_ok)
        self.assertIsInstance(model, list)
        # Forcing 3 false makes countTrue <= 2 < 3 -> UNSAT
        sat_bad, steps = lb.solve_and_export_lrat(
            nv, cl + [[lb.neg_lit(0)], [lb.neg_lit(1)], [lb.neg_lit(2)]]
        )
        self.assertFalse(sat_bad)
        ok1, _ = lb.verify_lrat(cl + [[lb.neg_lit(0)], [lb.neg_lit(1)], [lb.neg_lit(2)]], steps)
        ok2, _ = lb.verify_lrat_bitmask(cl + [[lb.neg_lit(0)], [lb.neg_lit(1)], [lb.neg_lit(2)]], steps)
        self.assertTrue(ok1 and ok2)

    def test_sinz_edge_cases(self) -> None:
        # m > n -> immediately empty clause
        cl_over, nv_over = lb.sinz_at_least_vars([0, 1, 2], 4, 3)
        self.assertEqual(cl_over, [[]])
        self.assertEqual(nv_over, 3)
        sat, steps = lb.solve_and_export_lrat(nv_over, cl_over)
        self.assertFalse(sat)
        ok1, _ = lb.verify_lrat(cl_over, steps)
        ok2, _ = lb.verify_lrat_bitmask(cl_over, steps)
        self.assertTrue(ok1 and ok2)

        # m == n -> all positive unit clauses
        cl_full, nv_full = lb.sinz_at_least_vars([0, 1, 2], 3, 3)
        self.assertEqual(cl_full, [[lb.pos_lit(0)], [lb.pos_lit(1)], [lb.pos_lit(2)]])
        self.assertEqual(nv_full, 3)

        # m == 0 -> empty clause list
        cl_zero, nv_zero = lb.sinz_at_least_vars([0, 1, 2], 0, 3)
        self.assertEqual(cl_zero, [])
        self.assertEqual(nv_zero, 3)

    def test_interval_exact_benchmarks(self) -> None:
        # Check SAT at exact value m and UNSAT+LRAT at m+1
        for k, n, m in [(3, 9, 5), (3, 14, 8), (4, 12, 8), (4, 14, 9), (5, 14, 12)]:
            nv_s, cl_s = lb.interval_ap_cnf(k, n, m)
            sat_s, _ = lb.solve_and_export_lrat(nv_s, cl_s)
            self.assertTrue(sat_s, f"Expected SAT for r_{k}({n}) >= {m}")

            nv_u, cl_u = lb.interval_ap_cnf(k, n, m + 1)
            for mode in ("forward", "core", "best"):
                sat_u, steps = lb.solve_and_export_lrat(nv_u, cl_u, trim_mode=mode)
                self.assertFalse(sat_u, f"Expected UNSAT for r_{k}({n}) >= {m + 1}")
                ok1, info1 = lb.verify_lrat(cl_u, steps)
                ok2, info2 = lb.verify_lrat_bitmask(cl_u, steps)
                self.assertTrue(ok1, f"verify_lrat failed ({mode}): {info1}")
                self.assertTrue(ok2, f"verify_lrat_bitmask failed ({mode}): {info2}")

    def test_group_z8_and_z16_lrat(self) -> None:
        # alpha4(Z_8) = 5, alpha4(Z_16) = 8
        for n, exact in [(8, 5), (16, 8)]:
            mul = lb.mul_cyclic(n)
            nv_s, cl_s = lb.group_ap4_cnf(n, mul, exact)
            sat_s, _ = lb.solve_and_export_lrat(nv_s, cl_s)
            self.assertTrue(sat_s)

            nv_u, cl_u = lb.group_ap4_cnf(n, mul, exact + 1)
            sat_u, steps = lb.solve_and_export_lrat(nv_u, cl_u)
            self.assertFalse(sat_u)
            ok1, _ = lb.verify_lrat(cl_u, steps)
            ok2, _ = lb.verify_lrat_bitmask(cl_u, steps)
            self.assertTrue(ok1 and ok2)


class TestLRATVerifierAndTamperControls(unittest.TestCase):
    def setUp(self) -> None:
        # Minimal UNSAT CNF on 2 vars (0, 1):
        # 1: (x0 v x1)   -> [0, 2]
        # 2: (x0 v ~x1)  -> [0, 3]
        # 3: (~x0 v x1)  -> [1, 2]
        # 4: (~x0 v ~x1) -> [1, 3]
        self.cnf = [[0, 2], [0, 3], [1, 2], [1, 3]]
        # Valid LRAT proof:
        # cid 5: [0] derived from [1, 2] (assume ~x0 -> c1 forces x1 -> c2 conflicts!)
        # cid 6: []  derived from [5, 3, 4] (c5 forces x0 -> c3 forces x1 -> c4 conflicts!)
        self.valid_steps = [
            lb.LRATAdd(5, (0,), (1, 2)),
            lb.LRATAdd(6, (), (5, 3, 4)),
        ]

    def test_valid_proof_and_unused_deletion(self) -> None:
        ok1, _ = lb.verify_lrat(self.cnf, self.valid_steps)
        ok2, _ = lb.verify_lrat_bitmask(self.cnf, self.valid_steps)
        self.assertTrue(ok1 and ok2)

        # Deleting clauses 1 and 2 AFTER deriving cid 5 is valid!
        with_del = [
            lb.LRATAdd(5, (0,), (1, 2)),
            lb.LRATDel((1, 2)),
            lb.LRATAdd(6, (), (5, 3, 4)),
        ]
        ok1d, _ = lb.verify_lrat(self.cnf, with_del)
        ok2d, _ = lb.verify_lrat_bitmask(self.cnf, with_del)
        self.assertTrue(ok1d and ok2d)

    def test_tamper_corrupted_hint_id(self) -> None:
        bad = [
            lb.LRATAdd(5, (0,), (1, 99)),  # 99 does not exist
            lb.LRATAdd(6, (), (5, 3, 4)),
        ]
        self.assertFalse(lb.verify_lrat(self.cnf, bad)[0])
        self.assertFalse(lb.verify_lrat_bitmask(self.cnf, bad)[0])

    def test_tamper_missing_empty_clause(self) -> None:
        bad = [lb.LRATAdd(5, (0,), (1, 2))]  # stops without []
        self.assertFalse(lb.verify_lrat(self.cnf, bad)[0])
        self.assertFalse(lb.verify_lrat_bitmask(self.cnf, bad)[0])

    def test_tamper_flipped_literal(self) -> None:
        # Claim ~x0 (lit 1) using hints (1, 2) which actually prove x0
        bad = [
            lb.LRATAdd(5, (1,), (1, 2)),
            lb.LRATAdd(6, (), (5, 3, 4)),
        ]
        self.assertFalse(lb.verify_lrat(self.cnf, bad)[0])
        self.assertFalse(lb.verify_lrat_bitmask(self.cnf, bad)[0])

    def test_tamper_deleted_needed_clause(self) -> None:
        # Delete clause 3 before cid 6 tries to use it
        bad = [
            lb.LRATAdd(5, (0,), (1, 2)),
            lb.LRATDel((3,)),
            lb.LRATAdd(6, (), (5, 3, 4)),
        ]
        self.assertFalse(lb.verify_lrat(self.cnf, bad)[0])
        self.assertFalse(lb.verify_lrat_bitmask(self.cnf, bad)[0])

    def test_tamper_out_of_order_hints(self) -> None:
        # Swap hints (3, 5, 4) -> clause 3 has 2 unassigned lits before cid 5 propagates x0!
        bad = [
            lb.LRATAdd(5, (0,), (1, 2)),
            lb.LRATAdd(6, (), (3, 5, 4)),
        ]
        self.assertFalse(lb.verify_lrat(self.cnf, bad)[0])
        self.assertFalse(lb.verify_lrat_bitmask(self.cnf, bad)[0])

    def test_tamper_wrong_cardinality_sat_instance(self) -> None:
        # Proof for r_4(12) < 9 must FAIL when checked against SAT CNF r_4(12) >= 8!
        nv_u, cl_u = lb.interval_ap_cnf(4, 12, 9)
        sat_u, steps = lb.solve_and_export_lrat(nv_u, cl_u)
        self.assertFalse(sat_u)
        _nv_s, cl_s = lb.interval_ap_cnf(4, 12, 8)
        self.assertFalse(lb.verify_lrat(cl_s, steps)[0])
        self.assertFalse(lb.verify_lrat_bitmask(cl_s, steps)[0])

    def test_lean_formatter_chunks(self) -> None:
        # Verify chunked Lean formatter produces valid structure
        steps = [lb.LRATAdd(i + 1, (0,), (1,)) for i in range(170)]
        text = lb.format_lean_proof_def("demoProof", steps, chunk_size=80)
        self.assertIn("private def demoProof_c0", text)
        self.assertIn("private def demoProof_c2", text)
        self.assertIn("private def demoProof : List LRATStep := demoProof_c0 ++ demoProof_c1 ++ demoProof_c2", text)


if __name__ == "__main__":
    unittest.main()
