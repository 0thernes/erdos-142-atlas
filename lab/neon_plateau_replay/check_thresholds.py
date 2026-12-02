"""Replay the three finite cutoff-plateau thresholds with Glucose and drat-trim.

Run with python-sat installed and drat-trim on PATH, or pass --checker PATH.
Each stdout line is a JSON receipt. All CNFs and DRUP traces are temporary.
"""

import argparse
import hashlib
import json
from itertools import combinations
from pathlib import Path
import shutil
import subprocess
import tempfile

from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Glucose4


def instance(n, cutoff, threshold):
    # Variable x is occupied site x in [1,n]. No residues wrap at the boundary.
    formula = CNF(from_clauses=[
        [-x, -(x + d), -(x + 2 * d)]
        for d in range(1, cutoff + 1)
        for x in range(1, n - 2 * d + 1)
    ])
    formula.extend(CardEnc.atleast(list(range(1, n + 1)), bound=threshold,
                                   top_id=n, encoding=EncType.seqcounter).clauses)
    return formula


def check_case(n, cutoff, threshold, expect_sat, directory, checker):
    formula = instance(n, cutoff, threshold)
    header = f"p cnf {formula.nv} {len(formula.clauses)}\n"
    dimacs = (header + "".join(" ".join(map(str, c)) + " 0\n"
                               for c in formula.clauses)).encode("ascii")
    row = dict(n=n, cutoff=cutoff, threshold=threshold,
               cnf_sha256=hashlib.sha256(dimacs).hexdigest())
    with Glucose4(bootstrap_with=formula.clauses, with_proof=not expect_sat) as solver:
        if solver.solve() != expect_sat:
            raise ValueError(f"Unexpected solver verdict at {row}")
        if expect_sat:
            support = sorted(x for x in solver.get_model() if 1 <= x <= n)
            # Verify the actual model using pairs of endpoints, independently of
            # the clause generator's start/step enumeration.
            occupied = set(support)
            if len(occupied) < threshold or any(
                (x + z) % 2 == 0 and z - x <= 2 * cutoff and (x + z) // 2 in occupied
                for x, z in combinations(support, 2)
            ):
                raise ValueError(f"Invalid lower witness at {row}: {support}")
            return dict(row, verdict="SAT", sites=support)
        trace = solver.get_proof()
    if not trace or trace[-1].strip() != "0":
        raise ValueError(f"Missing empty clause at {row}")
    proof = ("\n".join(trace) + "\n").encode("ascii")
    cnf_path, proof_path = directory / "input.cnf", directory / "proof.drup"
    cnf_path.write_bytes(dimacs)
    proof_path.write_bytes(proof)
    result = subprocess.run([checker, str(cnf_path), str(proof_path)],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode != 0 or b"s VERIFIED" not in result.stdout.splitlines():
        raise ValueError(f"drat-trim rejected {row}: {result.stdout[-1000:]!r}")
    return dict(row, verdict="UNSAT", drat_trim="s VERIFIED",
                drup_sha256=hashlib.sha256(proof).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", default="drat-trim",
                        help="path or command name for the drat-trim proof checker")
    args = parser.parse_args()
    checker = shutil.which(args.checker)
    if checker is None:
        parser.error(f"Could not locate {args.checker!r}")
    with tempfile.TemporaryDirectory(prefix="erdos142-prefix-") as tmp:
        for n, maximum in ((14, 8), (41, 16), (68, 24)):
            for cutoff, threshold, sat in ((26, maximum, True), (19, maximum + 1, False)):
                row = check_case(n, cutoff, threshold, sat, Path(tmp), checker)
                print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
