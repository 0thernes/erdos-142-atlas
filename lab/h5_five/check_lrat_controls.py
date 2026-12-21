"""Exercise the native checker and checkpoint reader without running a SAT solver.

Run python -B check_lrat_controls.py /path/to/lrat_check. No external Python packages.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from lrat_certify_70 import FIELDS, read_records

CNF = "p cnf 1 2\n1 0\n-1 0\n"
PROOF = "3 0 1 2 0\n"


class CheckProof(unittest.TestCase):
    def check(self, cnf, proof, code, diagnostic=None):
        with tempfile.TemporaryDirectory() as t:
            work = Path(t)
            (work / "test.cnf").write_bytes(cnf.encode("ascii"))
            (work / "test.lrat").write_bytes(proof.encode("ascii"))
            result = subprocess.run([CHECKER, "test.cnf", "test.lrat"], cwd=work,
                                    capture_output=True, text=True, timeout=15)
            self.assertEqual(result.returncode, code, result.stderr)
            if diagnostic is not None:
                self.assertEqual(result.stderr.strip(), "malformed input: " + diagnostic)
            if code == 0:
                self.assertIn("LRAT_VERIFIED_UNSAT", result.stdout)
            else:
                self.assertNotIn("LRAT_VERIFIED_UNSAT", result.stdout)

    def test_valid(self):
        self.check(CNF, PROOF, 0)
        self.check("c test\r\n" + CNF.replace("\n", "\r\n"), PROOF.rstrip(), 0)
        self.check("p cnf 3 3\n1 0\n-1 0\n-2 3 0\n", "4 2 0 -3 1 2 0\n5 0 1 2 0\n", 0)

    def test_rat_candidate_boundaries(self):
        # Both candidates contain -2. A new candidate may start after the
        # conflict on 1 and -1, but the old candidate cannot use more hints.
        formula = "p cnf 4 4\n1 0\n-1 0\n-2 3 0\n-2 4 0\n"

        def proof(a="", b=""):
            return f"5 2 0 -3 1 2{a} -4 1 2{b} 0\n6 0 1 2 0\n"

        self.check(formula, proof(), 0)
        for extra in (" 99", " 1", " 3 1 2"):
            for branch in ("first", "last"):
                with self.subTest(branch=branch, extra=extra):
                    case = proof(extra) if branch == "first" else proof("", extra)
                    self.check(formula, case, 1, "unused hints after RAT conflict")

    def test_rat_conflict_before_propagation(self):
        # The resolvent of (2 or 3) and (-2 or -3) is tautological.
        formula = "p cnf 3 3\n1 0\n-1 0\n-2 -3 0\n"
        self.check(formula, "4 2 3 0 -3 0\n5 0 1 2 0\n", 0)
        self.check(formula, "4 2 3 0 -3 1 0\n5 0 1 2 0\n", 1,
                   "unused hints after RAT conflict")

    def test_formula(self):
        for cnf in (CNF.replace("1 2", "1 1"), CNF.replace("1 2", "0 2"),
                    CNF.replace("cnf", "other"), CNF.rstrip()[:-1],
                    CNF + "x\n", CNF + CNF, "1 0\n-1 0\n",
                    CNF.replace("1 2", "9999999999999999999999 2")):
            with self.subTest(cnf=cnf):
                self.check(cnf, PROOF, 1)

    def test_proof(self):
        for proof in ("3 0 1 2\n", "1 0 1 2 0\n", "3 0 1 2 99 0\n",
                      "3 0 1 2 0 suffix\n", "3 0 1 0\n", "3 0 4 0\n",
                      "2 d 2 0\n3 0 1 2 0\n", "2 d 1\n" + PROOF,
                      "3 0 1-2 0\n", "3 1\n" + PROOF, PROOF + PROOF):
            with self.subTest(proof=proof):
                self.check(CNF, proof, 1)

    def test_satisfiable_input(self):
        self.check("p cnf 1 1\n1 0\n", "2 -1 0 0\n3 0 1 2 0\n", 1)

    def test_checkpoint(self):
        header = "# h5-v2 scope=sample\n"
        prefix = header + "\t".join(FIELDS) + "\n"
        inputs = {("p9_18", 0): "a" * 64}
        row = "p9_18\t0\tOK\t" + "a"*64 + "\t" + "b"*64 + "\t20\t2707\t2\t0\t0\t1.2\t0.3\n"
        with tempfile.TemporaryDirectory() as t:
            path = Path(t) / "cases.tsv"
            path.write_text(prefix + row, encoding="ascii")
            self.assertEqual(read_records(path, header, inputs), {("p9_18", 0): row})
            for wrong in (row + row, row[:-1], row.replace("OK", "FAIL"),
                          row.replace("p9_18", "p11_16"), row.replace("a"*64, "c"*64),
                          row.replace("b"*64, "ffff"), row.replace("2707", "2706"),
                          row.replace("1.2", "nan"), row.replace("0.3", "-1.0")):
                with self.subTest(record=wrong):
                    path.write_text(prefix + wrong, encoding="ascii")
                    with self.assertRaises(ValueError):
                        read_records(path, header, inputs)
            path.write_text(prefix.replace("sample", "full") + row, encoding="ascii")
            with self.assertRaisesRegex(ValueError, "provenance"):
                read_records(path, header, inputs)


if __name__ == "__main__":
    CHECKER = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
