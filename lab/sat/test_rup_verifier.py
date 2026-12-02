#!/usr/bin/env python3
"""Comprehensive test suite for cdcl_rup.py, verify_rup.py, and certified_proofs.py.

Run with:
    python -B -m unittest discover -s lab/sat -v
    python -B -m unittest lab/sat/test_rup_verifier.py -v
"""
from __future__ import annotations

import bisect
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import cdcl_rup  # noqa: E402
import certified_proofs  # noqa: E402
import verify_rup  # noqa: E402


def build_pigeonhole_cnf(pigeons: int, holes: int) -> tuple[int, list[list[int]]]:
    """PHP(pigeons, holes): pigeons > holes is UNSAT. Var p*holes + h + 1 (1-based)."""
    n_vars = pigeons * holes
    clauses: list[list[int]] = []
    # Every pigeon is in at least one hole
    for p in range(pigeons):
        clauses.append([p * holes + h + 1 for h in range(holes)])
    # No two pigeons share a hole
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                clauses.append([-(p1 * holes + h + 1), -(p2 * holes + h + 1)])
    return n_vars, clauses


def _pysat_cadical_available() -> bool:
    try:
        from pysat.solvers import Solver

        with Solver(name="cadical195", with_proof=True) as s:
            s.add_clause([1])
            s.solve()
        return True
    except Exception:
        return False


class AuditAndEdgeTests(unittest.TestCase):
    def test_verifier_is_minimal_and_independent(self):
        src = (HERE / "verify_rup.py").read_text(encoding="utf-8")
        lines = src.splitlines()
        self.assertLess(len(lines), 150, f"verify_rup.py has {len(lines)} lines (must be < 150)")
        self.assertNotIn("cdcl_rup", src)
        self.assertNotIn("pysat", src)

    def test_sha256_lf_normalizes_line_endings(self):
        lf = "p cnf 2 1\n1 -2 0\n"
        crlf = "p cnf 2 1\r\n1 -2 0\r\n"
        self.assertEqual(verify_rup.sha256_lf(lf), verify_rup.sha256_lf(crlf))

    def test_trivial_empty_clause_and_unit_contradiction(self):
        cnf_empty = "p cnf 1 1\n0\n"
        res = cdcl_rup.solve_dimacs(cnf_empty)
        self.assertFalse(res["sat"])
        ok, info = verify_rup.verify_rup(cnf_empty, res["proof"])
        self.assertTrue(ok, info)

        cnf_units = "p cnf 2 2\n1 0\n-1 0\n"
        res2 = cdcl_rup.solve_dimacs(cnf_units)
        self.assertFalse(res2["sat"])
        ok2, info2 = verify_rup.verify_rup(cnf_units, res2["proof"])
        self.assertTrue(ok2, info2)

    def test_tautology_and_duplicate_literals(self):
        cnf = "p cnf 2 4\n1 -1 2 0\n1 1 0\n-1 2 2 0\n-2 0\n"
        res = cdcl_rup.solve_dimacs(cnf)
        self.assertFalse(res["sat"])
        ok, info = verify_rup.verify_rup(cnf, res["proof"])
        self.assertTrue(ok, info)

    def test_verify_model_accepts_multiple_formats(self):
        cnf = "p cnf 3 2\n1 2 0\n-2 3 0\n"
        self.assertTrue(verify_rup.verify_model(cnf, [1, -2, 3])[0])
        self.assertTrue(verify_rup.verify_model(cnf, {1: True, 2: False, 3: True})[0])
        self.assertTrue(verify_rup.verify_model(cnf, [False, True, False, True])[0])


class PositiveSolverAndVerifierTests(unittest.TestCase):
    def test_pigeonhole_php43_and_php54_certified(self):
        for pigeons, holes in ((4, 3), (5, 4)):
            n_vars, clauses = build_pigeonhole_cnf(pigeons, holes)
            cnf_text = cdcl_rup.format_dimacs(n_vars, clauses)
            res = cdcl_rup.solve_dimacs(cnf_text, emit_proof=True)
            self.assertFalse(res["sat"], f"PHP({pigeons},{holes}) must be UNSAT")
            self.assertGreater(res["proof_steps"], 1)
            ok, info = verify_rup.verify_rup(cnf_text, res["proof"])
            self.assertTrue(ok, f"PHP({pigeons},{holes}) failed RUP check: {info}")
            self.assertTrue(info["derived_empty"])

    def test_erdos142_three_families_positive(self):
        # Classical r_3(14)=8, r_4(14)=9, bounded f_{3,3}(12)=7, saturation s_3(16)=4
        cases = [
            {"instance_id": "t_r3_14", "family": "r_k", "k": 3, "n": 14, "expected": 8},
            {"instance_id": "t_r4_14", "family": "r_k", "k": 4, "n": 14, "expected": 9},
            {"instance_id": "t_f33_12", "family": "f_k_D", "k": 3, "max_d": 3, "n": 12, "expected": 7},
            {"instance_id": "t_s3_16", "family": "s_3", "n": 16, "expected": 4},
        ]
        for spec in cases:
            rec = certified_proofs.certify_instance(spec)
            self.assertTrue(rec["verifier_ok"], spec)
            self.assertGreaterEqual(rec["rup_steps"], 1)

    def test_cli_roundtrip_unsat_and_sat(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            # UNSAT CLI roundtrip on PHP(4,3)
            nv, cl = build_pigeonhole_cnf(4, 3)
            cnf_path = tmp_dir / "php43.cnf"
            rup_path = tmp_dir / "php43.rup"
            cnf_path.write_text(cdcl_rup.format_dimacs(nv, cl), encoding="ascii", newline="\n")
            buf1 = io.StringIO()
            with contextlib.redirect_stdout(buf1):
                rc_solve = cdcl_rup.main([str(cnf_path), "--proof", str(rup_path), "--verify"])
            self.assertEqual(rc_solve, 20)
            self.assertIn("s UNSATISFIABLE", buf1.getvalue())
            self.assertIn("rup_verified=True", buf1.getvalue())

            buf2 = io.StringIO()
            with contextlib.redirect_stdout(buf2):
                rc_ver = verify_rup.main([str(cnf_path), str(rup_path)])
            self.assertEqual(rc_ver, 0)
            self.assertIn("VERIFIED UNSAT", buf2.getvalue())

            # SAT CLI roundtrip on r_3(9) >= 5
            nv_s, cl_s = certified_proofs.build_ap_atleast_cnf(9, 3, 5)
            sat_path = tmp_dir / "r3_9_ge5.cnf"
            sat_path.write_text(cdcl_rup.format_dimacs(nv_s, cl_s), encoding="ascii", newline="\n")
            buf3 = io.StringIO()
            with contextlib.redirect_stdout(buf3):
                rc_sat = cdcl_rup.main([str(sat_path), "--verify"])
            self.assertEqual(rc_sat, 10)
            self.assertIn("s SATISFIABLE", buf3.getvalue())
            self.assertIn("model_verified=True", buf3.getvalue())


class CrossSolverTests(unittest.TestCase):
    @unittest.skipUnless(_pysat_cadical_available(), "pysat cadical195 not installed")
    def test_verify_real_cadical195_drat_proofs(self):
        from pysat.solvers import Solver

        formulas = [
            ("PHP(4,3)", *build_pigeonhole_cnf(4, 3)),
            ("r_3(14)>=9", *certified_proofs.build_ap_atleast_cnf(14, 3, 9)),
            ("s_3(16)<=3", *certified_proofs.build_saturation_atmost_cnf(16, 3)),
        ]
        for name, n_vars, clauses in formulas:
            cnf_text = cdcl_rup.format_dimacs(n_vars, clauses)
            with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as s:
                sat = s.solve()
                self.assertFalse(sat, f"CaDiCaL195 expected UNSAT on {name}")
                proof_lines = s.get_proof()
            self.assertIsNotNone(proof_lines)
            proof_text = "\n".join(proof_lines) + "\n"
            ok, info = verify_rup.verify_rup(cnf_text, proof_text)
            self.assertTrue(ok, f"verify_rup rejected real CaDiCaL195 proof for {name}: {info}")
            self.assertTrue(info["derived_empty"])


class NegativeTamperTests(unittest.TestCase):
    def setUp(self):
        nv, cl = build_pigeonhole_cnf(4, 3)
        self.cnf = cdcl_rup.format_dimacs(nv, cl)
        res = cdcl_rup.solve_dimacs(self.cnf, emit_proof=True)
        assert not res["sat"] and res["proof"] is not None
        self.valid_proof = res["proof"]
        self.valid_lines = [ln for ln in self.valid_proof.splitlines() if ln.strip()]

    def test_reject_proof_missing_final_empty_clause(self):
        self.assertEqual(self.valid_lines[-1].strip(), "0")
        truncated = "\n".join(self.valid_lines[:-1]) + "\n"
        ok, info = verify_rup.verify_rup(self.cnf, truncated)
        self.assertFalse(ok)
        self.assertIn("empty clause 0", info["error"])

    def test_reject_empty_proof(self):
        ok, info = verify_rup.verify_rup(self.cnf, "")
        self.assertFalse(ok)
        self.assertIn("empty clause 0", info["error"])

    def test_reject_single_flipped_literal_in_learned_clause(self):
        # Find a non-empty learned clause and flip the sign of its first literal
        tampered = list(self.valid_lines)
        flipped_any = False
        for i, line in enumerate(tampered[:-1]):
            toks = line.split()
            if len(toks) >= 2:  # at least one literal + trailing 0
                lit = int(toks[0])
                toks[0] = str(-lit)
                tampered[i] = " ".join(toks)
                flipped_any = True
                break
        self.assertTrue(flipped_any)
        ok, info = verify_rup.verify_rup(self.cnf, "\n".join(tampered) + "\n")
        self.assertFalse(ok)
        self.assertIn("failed RUP check", info["error"])

    def test_reject_bogus_non_rup_unit_clause(self):
        bogus = "1 0\n" + self.valid_proof
        ok, info = verify_rup.verify_rup(self.cnf, bogus)
        self.assertFalse(ok)
        self.assertIn("step 1", info["error"])
        self.assertIn("failed RUP check", info["error"])

    def test_reject_out_of_range_variable_in_proof(self):
        bad_add = "999 0\n" + self.valid_proof
        ok1, info1 = verify_rup.verify_rup(self.cnf, bad_add)
        self.assertFalse(ok1)
        self.assertIn("out of range", info1["error"])

        bad_del = "d 999 0\n" + self.valid_proof
        ok2, info2 = verify_rup.verify_rup(self.cnf, bad_del)
        self.assertFalse(ok2)
        self.assertIn("out of range", info2["error"])

    def test_reject_deleted_needed_clause_before_conflict(self):
        # Simple UNSAT CNF: (1 2), (-1 2), (1 -2), (-1 -2)
        # Valid RUP proof: add 2 0, add 0
        # Deleting (-1 2) before adding 2 0 makes the remaining formula SAT, so 2 0 is NOT RUP!
        cnf = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n"
        self.assertTrue(verify_rup.verify_rup(cnf, "2 0\n0\n")[0])

        tampered_orig_del = "d -1 2 0\n2 0\n0\n"
        ok1, info1 = verify_rup.verify_rup(cnf, tampered_orig_del)
        self.assertFalse(ok1)
        self.assertIn("failed RUP check", info1["error"])

        # Also test reversed literal order in deletion line (2 -1 vs -1 2)
        tampered_rev_del = "d 2 -1 0\n2 0\n0\n"
        ok_rev, info_rev = verify_rup.verify_rup(cnf, tampered_rev_del)
        self.assertFalse(ok_rev)
        self.assertIn("failed RUP check", info_rev["error"])

        # Also test deleting a needed learned clause right before final 0!
        tampered_learned_del = "2 0\nd 2 0\n0\n"
        ok2, info2 = verify_rup.verify_rup(cnf, tampered_learned_del)
        self.assertFalse(ok2)
        self.assertIn("failed RUP check", info2["error"])

        # Also test deleting a needed clause in PHP(4,3) before valid proof!
        del_php = "d 1 2 3 0\n" + self.valid_proof
        ok3, info3 = verify_rup.verify_rup(self.cnf, del_php)
        self.assertFalse(ok3)
        self.assertIn("failed RUP check", info3["error"])

    def test_reject_sat_model_violating_single_clause(self):
        nv, cl = certified_proofs.build_ap_atleast_cnf(14, 3, 8)
        cnf = cdcl_rup.format_dimacs(nv, cl)
        res = cdcl_rup.solve_dimacs(cnf, emit_proof=False)
        self.assertTrue(res["sat"])
        good_model = list(res["model"])
        self.assertTrue(verify_rup.verify_model(cnf, good_model)[0])

        # Flip variable 3 (which is False in the unique r_3(14)=8 witness {1,2,4,5,10,11,13,14})
        # to True -> creates forbidden 3-AP (1,2,3) & (2,3,4), falsifying original 3-AP clauses!
        bad_model = [3 if lit == -3 else lit for lit in good_model]
        self.assertNotEqual(bad_model, good_model)
        ok, info = verify_rup.verify_model(cnf, bad_model)
        self.assertFalse(ok)
        self.assertIn("not satisfied", info["error"])

        # Contradictory model must also be rejected
        ok2, info2 = verify_rup.verify_model(cnf, good_model + [-good_model[0]])
        self.assertFalse(ok2)
        self.assertIn("contradictory", info2["error"])

    def test_wrong_r3_upper_bound_returns_sat_with_valid_witness(self):
        # Attempting to prove r_3(14) < 8 (i.e. >= 8 is UNSAT) MUST return SAT with valid 8-element witness!
        nv, cl = certified_proofs.build_ap_atleast_cnf(14, 3, 8)
        cnf = cdcl_rup.format_dimacs(nv, cl)
        res = cdcl_rup.solve_dimacs(cnf, emit_proof=True)
        self.assertTrue(res["sat"], "r_3(14) >= 8 is SAT; solver must not claim UNSAT")
        self.assertIsNone(res["proof"])
        ok_m, info_m = verify_rup.verify_model(cnf, res["model"])
        self.assertTrue(ok_m, info_m)
        witness = sorted(lit for lit in res["model"] if 1 <= lit <= 14)
        self.assertEqual(len(witness), 8)
        self.assertTrue(certified_proofs.is_ap_free_direct(witness, 14, 3))
        # And verify_rup MUST reject claiming 0 on this SAT formula!
        ok_p, _ = verify_rup.verify_rup(cnf, "0\n")
        self.assertFalse(ok_p)


class CertifiedReceiptsTests(unittest.TestCase):
    def test_receipts_replay_matches_100_percent(self):
        ok, errors = certified_proofs.verify_receipts(certified_proofs.DEFAULT_RECEIPTS)
        self.assertTrue(ok, f"receipt verification errors: {errors}")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = certified_proofs.main(["--verify"])
        self.assertEqual(rc, 0)
        self.assertIn(f"VERIFIED {len(certified_proofs.SUITE)}/{len(certified_proofs.SUITE)}", buf.getvalue())

    def test_tampered_receipt_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_receipts = Path(tmp) / "receipts.jsonl"
            lines = certified_proofs.DEFAULT_RECEIPTS.read_text(encoding="utf-8").splitlines()
            rec = json.loads(lines[0])
            rec["rup_sha256"] = ("0" if rec["rup_sha256"][0] != "0" else "1") + rec["rup_sha256"][1:]
            lines[0] = json.dumps(rec, separators=(",", ":"))
            tmp_receipts.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
            ok, errors = certified_proofs.verify_receipts(tmp_receipts)
            self.assertFalse(ok)
            self.assertTrue(any("rup_sha256" in e for e in errors))

    def test_suite_values_match_canonical_repo_tables(self):
        # Cross-check r_k(N) values against lab/out/results.json
        results = json.loads((REPO_ROOT / "lab" / "out" / "results.json").read_text(encoding="utf-8"))
        # Cross-check s_3(N) values against lab/tsotchke_fit/maximal_spectrum.tsv
        s3_min: dict[int, int] = {}
        for line in (REPO_ROOT / "lab" / "tsotchke_fit" / "maximal_spectrum.tsv").read_text(encoding="utf-8").splitlines()[1:]:
            if not line.strip():
                continue
            n_s, sz_s, cnt_s = line.split("\t")
            if int(cnt_s) > 0:
                n_val, sz_val = int(n_s), int(sz_s)
                if n_val not in s3_min or sz_val < s3_min[n_val]:
                    s3_min[n_val] = sz_val

        for spec in certified_proofs.SUITE:
            if spec["family"] == "r_k":
                recs = sorted((int(r["N"]), int(r["value"])) for r in results["exact"][str(spec["k"])]["records"])
                xs = [r[0] for r in recs]
                idx = bisect.bisect_right(xs, spec["n"]) - 1
                self.assertGreaterEqual(idx, 0)
                self.assertEqual(spec["expected"], recs[idx][1], spec)
            elif spec["family"] == "s_3":
                self.assertEqual(spec["expected"], s3_min[spec["n"]], spec)


if __name__ == "__main__":
    unittest.main()
