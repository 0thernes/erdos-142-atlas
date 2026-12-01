"""Exercise cyclic replay failure modes with isolated process outputs."""
import contextlib
import io
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from pysat.formula import CNF
from pysat.solvers import Solver

import prove_cyclic
import check_receipts


class CyclicReplayTests(unittest.TestCase):
    def test_archive_rejects_invalid_metadata(self):
        rows = check_receipts.load()
        self.assertEqual(check_receipts.check(rows), [])
        for field, value in (("cnf_sha256", "x" * 64), ("lrat_bytes", True),
                             ("P", None), ("D", 22.0), ("cake_exit", 1)):
            with self.subTest(field=field):
                self.assertTrue(check_receipts.check([dict(rows[0], **{field: value}), *rows[1:]]))

    def test_cnf_mismatch_stops_before_solver(self):
        row = next(r for r in check_receipts.load() if r["P"] == 35)
        with TemporaryDirectory() as temp, patch.object(prove_cyclic.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "differs from the archived instance"):
                prove_cyclic.solve_one(35, 4, 22, Path(temp), Path("solver"), Path("checker"),
                                       dict(row, cnf_sha256="0" * 64))
            run.assert_not_called()

    def exercise(self, folder, solver=(20, "s UNSATISFIABLE"), checker=(0, "s VERIFIED UNSAT"), proof=b"trace"):
        def run(command, **kwargs):
            if command[0] == "cadical":
                kwargs["stdout"].write((solver[1] + "\n").encode("ascii"))
                if proof is not None:
                    Path(command[-1]).write_bytes(proof)
                return subprocess.CompletedProcess(command, solver[0])
            self.assertEqual(command[0], "cake")
            return subprocess.CompletedProcess(command, checker[0], checker[1], "")

        with patch.object(prove_cyclic.subprocess, "run", side_effect=run):
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                code = prove_cyclic.main(["--from-P", "23", "--to-P", "23", "--out", str(folder),
                                          "--cadical", "cadical", "--cake-lpr", "cake"])
        return code, json.loads((folder / "results.jsonl").read_text())

    def test_archived_input_bytes_and_positive_controls(self):
        with TemporaryDirectory() as name:
            folder = Path(name)
            code, row = self.exercise(folder)
            self.assertEqual(code, 0)
            self.assertEqual(row["cake_exit"], 0)
            self.assertEqual(row["cnf_sha256"], "ca72172c7c6c96a6160540422c12499cbea53068ea76739dea8b280114db1c13")
            self.assertNotIn(b"\r", (folder / "P23_w10.cnf").read_bytes())

    def test_rejects_status_substrings_conflicts_and_wrong_exit(self):
        with TemporaryDirectory() as name:
            folder = Path(name)
            for solver in [(0, "s UNSATISFIABLE"), (20, "c mentions UNSAT in s UNSATISFIABLE"),
                           (20, "s UNSATISFIABLE\ns SATISFIABLE")]:
                with self.subTest(solver=solver):
                    code, row = self.exercise(folder, solver=solver)
                    self.assertEqual(code, 1)
                    self.assertIsNone(row["cake_exit"])
            for checker in [(1, "s VERIFIED UNSAT"), (0, ""), (0, "c s VERIFIED UNSAT"),
                            (0, "s FAILED\ns VERIFIED UNSAT")]:
                with self.subTest(checker=checker):
                    code, row = self.exercise(folder, checker=checker)
                    self.assertEqual(code, 1)
                    self.assertNotEqual(row["cake_lpr"], "s VERIFIED UNSAT")

    def test_retry_cannot_admit_an_earlier_proof(self):
        with TemporaryDirectory() as name:
            folder = Path(name)
            self.assertEqual(self.exercise(folder)[0], 0)
            code, row = self.exercise(folder, proof=None)
            self.assertEqual(code, 1)
            self.assertEqual(row["lrat_bytes"], 0)
            self.assertIsNone(row["cake_exit"])
            self.assertEqual((folder / "P23_w10.lrat").read_bytes(), b"")

    def test_reversed_or_out_of_domain_ranges_are_errors(self):
        for lower, upper in [(23, 22), (1, 23), (48, 49)]:
            with self.subTest(lower=lower, upper=upper), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as exc:
                    prove_cyclic.main(["--cadical", "unused", "--cake-lpr", "unused",
                                       "--from-P", str(lower), "--to-P", str(upper)])
            self.assertEqual(exc.exception.code, 2)

    def test_dimacs_projection_for_short_cycles_including_repeated_residues(self):
        with TemporaryDirectory() as name:
            folder = Path(name)
            for period in range(2, 9):
                for cutoff in sorted({1, period // 2, period}):
                    with self.subTest(period=period, cutoff=cutoff):
                        with patch.object(prove_cyclic.subprocess, "run",
                                          return_value=subprocess.CompletedProcess([], 0)):
                            row = prove_cyclic.solve_one(period, 4, cutoff, folder, Path("unused"), Path("unused"))
                        formula = CNF(from_file=str(folder / f"P{period}_w{row['w']}.cnf"))
                        with Solver(bootstrap_with=formula.clauses) as solver:
                            for word in range(1 << period):
                                occupied = {i for i in range(period) if word & (1 << i)}
                                has_four = any(all((a + j * d) % period in occupied for j in range(4))
                                               for a in range(period) for d in range(1, cutoff + 1))
                                points = [i + 1 if i in occupied else -(i + 1) for i in range(period)]
                                expected = len(occupied) >= (11 * period // 27 + 1) and not has_four
                                self.assertEqual(solver.solve(assumptions=points), expected, (period, cutoff, word))
