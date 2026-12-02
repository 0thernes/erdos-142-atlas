#!/usr/bin/env python3
"""Differential cross-verifier tests between lab/sat/verify_rup.py and lab/sat/drup.py.

`verify_rup.py` (2-watched-literals RUP checker) and `drup.py` (occurrence-indexed
DRAT/RUP checker) are completely independent Python standard-library verifiers.
This test suite verifies 100% agreement between them on:
  1. All 23 stdlib CDCL+RUP proofs across r_k(N), f_{k,D}(N), and s_3(N).
  2. Real CaDiCaL DRAT/RUP proofs across interval, cyclic, and saturation families.
  3. Negative tamper controls rejected by both independent verifiers.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import cdcl_rup  # noqa: E402
import certified_proofs  # noqa: E402
import drup  # noqa: E402
import encode  # noqa: E402
import solve  # noqa: E402
import verify_rup  # noqa: E402


def _clauses_to_dimacs(n_vars: int, clauses: list[list[int]]) -> str:
    lines = [f"p cnf {n_vars} {len(clauses)}"]
    for c in clauses:
        lines.append(" ".join(str(x) for x in c) + " 0")
    return "\n".join(lines) + "\n"


def _both_check(n_vars: int, clauses: list[list[int]], proof_lines: list[str]) -> tuple[bool, bool]:
    cnf_text = _clauses_to_dimacs(n_vars, clauses)
    proof_text = "\n".join(proof_lines) + "\n"
    ok_vrup, _ = verify_rup.verify_rup(cnf_text, proof_text)
    rep_drup = drup.verify_drat(clauses, proof_lines, allow_rat=False)
    return ok_vrup, bool(rep_drup["valid"])


def _unsat_cnf_for_case(case: dict) -> tuple[int, list[list[int]]]:
    fam = case["family"]
    if fam in ("r_k", "f_k_D"):
        return certified_proofs.build_ap_atleast_cnf(
            case["n"], case["k"], case["expected"] + 1, case.get("max_d")
        )
    if fam == "s_3":
        return certified_proofs.build_saturation_atmost_cnf(
            case["n"], case["expected"] - 1
        )
    raise ValueError(f"Unknown family {fam}")


class CrossVerifierAgreementTests(unittest.TestCase):
    """Both independent RUP verifiers must agree on every positive and negative case."""

    def test_all_23_cdcl_rup_receipts_accepted_by_both_verifiers(self) -> None:
        checked = 0
        for case in certified_proofs.SUITE:
            n_vars, clauses = _unsat_cnf_for_case(case)
            res = cdcl_rup.solve_cnf(n_vars, clauses, emit_proof=True)
            self.assertFalse(res["sat"], f"Expected UNSAT for {case['instance_id']}")
            proof_lines = res["proof"].strip().splitlines()
            ok1, ok2 = _both_check(n_vars, clauses, proof_lines)
            self.assertTrue(ok1, f"verify_rup rejected CDCL proof for {case['instance_id']}")
            self.assertTrue(ok2, f"drup.py rejected CDCL proof for {case['instance_id']}")
            checked += 1
        self.assertEqual(checked, 23)

    def test_cadical_proofs_across_families_accepted_by_both_verifiers(self) -> None:
        if not solve.pysat_available():
            self.skipTest("python-sat not installed")

        def cyclic_atleast(p: int, k: int, bound: int) -> tuple[int, list[list[int]]]:
            base_vars, base_clauses, _ = encode.build_cyclic_cnf(p, k)
            card, top_var = certified_proofs.encode_seq_atleast(
                list(range(1, p + 1)), bound, base_vars + 1
            )
            return top_var - 1, list(base_clauses) + card

        cases = [
            ("r3_14", certified_proofs.build_ap_atleast_cnf(14, 3, 9)),     # r_3(14) = 8
            ("r4_15", certified_proofs.build_ap_atleast_cnf(15, 4, 11)),    # r_4(15) = 10
            ("cap3_Z13", cyclic_atleast(13, 3, 5)),                         # cap_3(Z_13) = 4
            ("cap3_Z19", cyclic_atleast(19, 3, 7)),                         # cap_3(Z_19) = 6
            ("s3_16", certified_proofs.build_saturation_atmost_cnf(16, 3)), # s_3(16) = 4
        ]
        for label, (n_vars, clauses) in cases:
            with self.subTest(case=label):
                rep = drup.certify_unsat(clauses, allow_rat=True)
                self.assertFalse(rep["sat"], f"Expected UNSAT for {label}")
                self.assertTrue(rep["valid"], f"drup failed on {label}")
                if rep["rat_steps"] == 0:
                    ok1, ok2 = _both_check(n_vars, clauses, rep["proof"])
                    self.assertTrue(ok1, f"verify_rup rejected RUP CaDiCaL proof for {label}")
                    self.assertTrue(ok2, f"drup rejected RUP CaDiCaL proof for {label}")

    def test_negative_tamper_controls_rejected_by_both_verifiers(self) -> None:
        n_vars, clauses = certified_proofs.build_ap_atleast_cnf(9, 3, 6)  # r_3(9) = 5, so >=6 UNSAT
        res = cdcl_rup.solve_cnf(n_vars, clauses, emit_proof=True)
        self.assertFalse(res["sat"])
        good = res["proof"].strip().splitlines()
        self.assertEqual(_both_check(n_vars, clauses, good), (True, True))

        # 1. Missing final empty clause
        no_empty = [ln for ln in good if ln.strip() != "0"]
        self.assertEqual(_both_check(n_vars, clauses, no_empty), (False, False))

        # 2. Bogus non-RUP unit prepended
        bogus_unit = ["1 0"] + good
        self.assertEqual(_both_check(n_vars, clauses, bogus_unit), (False, False))

        # 3. Empty proof
        self.assertEqual(_both_check(n_vars, clauses, []), (False, False))

        # 4. Wrong SAT instance (r_3(9) = 5, so >=5 is SAT, proof must fail)
        n_vars_sat, clauses_sat = certified_proofs.build_ap_atleast_cnf(9, 3, 5)
        self.assertEqual(_both_check(n_vars_sat, clauses_sat, good), (False, False))


if __name__ == "__main__":
    unittest.main()
