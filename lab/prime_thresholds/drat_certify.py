#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate and independently DRAT-verify UNSAT proof certificates for all
small prime thresholds p in {5, 7, 11, 13, 17, 19, 23} (closing F-HOL-07).

Pipeline (zero trusted SAT solver):
  1. Build the exact DIMACS CNF encoding of a (p+1)-element hitting set for
     all positive-step p-APs in [1, p(p-1)+3] using the exact two-partition
     totalizer cardinality bound from SecondCheck.py.
  2. Verify the explicit (p+1)-point lower-bound witness on [1, p(p-1)+2].
  3. Run CaDiCaL 1.9.5 (`with_proof=True`) to emit a raw DRAT UNSAT proof.
  4. Compile and invoke the independent zero-dependency Rust RUP/RAT verifier
     (`drat_check.rs`) on every (CNF, DRAT) pair.
  5. Run two adversarial negative controls (corrupted DRAT step; truncated
     proof missing the empty clause) and assert the Rust verifier rejects both.
  6. Record exact SHA-256 digests, proof lengths, and verification verdicts in
     `DRAT_CERTIFICATES.txt`.
"""
from __future__ import annotations

import hashlib
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from pysat.card import CardEnc, ITotalizer
from pysat.solvers import Solver

BASE = Path(__file__).resolve().parent
PRIMES = (5, 7, 11, 13, 17, 19, 23)


def build_cnf(p: int) -> tuple[int, int, int, list[list[int]]]:
    n = p * (p - 1) + 3
    clauses = [
        [a + d * i for i in range(p)]
        for a in range(1, n + 1)
        for d in range(1, (n - a) // (p - 1) + 1)
    ]
    ap_count = len(clauses)

    # Verify explicit (p+1)-point hitting set on [1, n-1] = [1, p(p-1)+2]
    lower = set(range(1, n, p)) | {2}
    if len(lower) != p + 1 or any(lower.isdisjoint(e) for e in clauses if e[-1] < n):
        raise AssertionError(f"lower bound failed for p={p}")

    top = n
    for d in (1, p - 1):
        spare = list(range(n - 2, n + 1))
        for a in range(1, n - 2, p * d):
            for r in range(d):
                block = [a + r + i * d for i in range(p)]
                with ITotalizer(lits=block, ubound=3, top_id=top) as tot:
                    clauses.extend(tot.cnf.clauses)
                    top = tot.top_id
                    spare.extend(tot.rhs[1:3])
                    clauses.append([-tot.rhs[3]])
        bound = CardEnc.atmost(lits=spare, bound=2, top_id=top)
        clauses.extend(bound.clauses)
        top = bound.nv
    return n, ap_count, top, clauses


def write_dimacs(path: Path, nvars: int, clauses: list[list[int]]) -> str:
    lines = [f"p cnf {nvars} {len(clauses)}\n"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0\n")
    data = "".join(lines).encode("utf-8")
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def write_drat(path: Path, proof: list[str]) -> str:
    data = ("\n".join(proof) + "\n").encode("utf-8")
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    rustc = shutil.which("rustc")
    if not rustc:
        raise RuntimeError("rustc not found on PATH; required to compile independent drat_check.rs")

    report_lines = [
        "# Independent Rust DRAT UNSAT Proof Verification Receipts (F-HOL-07)",
        "# Primes: p in {5, 7, 11, 13, 17, 19, 23}; n = p(p-1) + 3",
        "# Solver: PySAT CaDiCaL 1.9.5 (untrusted proof producer)",
        "# Verifier: standalone zero-dependency Rust RUP/RAT checker (drat_check.rs)",
        "",
    ]

    with tempfile.TemporaryDirectory(prefix="prime_drat_") as tmpdir:
        tmp = Path(tmpdir)
        exe = tmp / ("drat_check.exe" if sys.platform == "win32" else "drat_check")
        subprocess.run(
            [rustc, "-O", str(BASE / "drat_check.rs"), "-o", str(exe)],
            check=True,
        )
        print(f"Compiled independent Rust DRAT checker: {exe.name}", flush=True)

        # Negative controls on p=5 first
        n5, _, top5, cls5 = build_cnf(5)
        cnf5 = tmp / "neg5.cnf"
        write_dimacs(cnf5, top5, cls5)

        bad_step = tmp / "neg_bad_step.drat"
        bad_step.write_text("1 2 0\n0\n", encoding="utf-8")
        r1 = subprocess.run([str(exe), str(cnf5), str(bad_step)], capture_output=True, text=True)
        assert r1.returncode != 0, "Negative control 1 (bogus clause) unexpectedly passed!"

        bad_trunc = tmp / "neg_trunc.drat"
        with Solver(name="cadical195", bootstrap_with=cls5, with_proof=True) as eng:
            assert eng.solve() is False
            p5_proof = eng.get_proof()
        bad_trunc.write_text("\n".join(p5_proof[:-1]) + "\n", encoding="utf-8")
        r2 = subprocess.run([str(exe), str(cnf5), str(bad_trunc)], capture_output=True, text=True)
        assert r2.returncode != 0, "Negative control 2 (missing empty clause) unexpectedly passed!"
        neg_msg = (
            f"NEGATIVE_CONTROLS: PASS (bogus_clause exit={r1.returncode}; "
            f"truncated_proof exit={r2.returncode})"
        )
        print(neg_msg, flush=True)
        report_lines.append(neg_msg)
        report_lines.append("")

        # Verify all 7 primes p = 5, 7, 11, 13, 17, 19, 23
        for p in PRIMES:
            t0 = time.time()
            n, ap_count, top, clauses = build_cnf(p)
            cnf_path = tmp / f"prime_{p}.cnf"
            drat_path = tmp / f"prime_{p}.drat"
            cnf_sha = write_dimacs(cnf_path, top, clauses)

            with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as eng:
                sat = eng.solve()
                if sat is not False:
                    raise AssertionError(f"Expected UNSAT for p={p}")
                proof = eng.get_proof()
            t_solve = time.time() - t0
            drat_sha = write_drat(drat_path, proof)

            t1 = time.time()
            chk = subprocess.run(
                [str(exe), str(cnf_path), str(drat_path)],
                capture_output=True,
                text=True,
                check=True,
            )
            t_check = time.time() - t1
            verdict = chk.stdout.strip()
            line = (
                f"p={p:2d} n={n:3d} APs={ap_count:5d} vars={top:4d} clauses={len(clauses):5d} "
                f"drat_lines={len(proof):6d} solve={t_solve:.2f}s check={t_check:.2f}s "
                f"cnf_sha256={cnf_sha[:16]} drat_sha256={drat_sha[:16]} | {verdict}"
            )
            print(line, flush=True)
            report_lines.append(line)

    report_lines.append("")
    report_lines.append("ALL 7 PRIMES (p=5,7,11,13,17,19,23) INDEPENDENTLY DRAT-VERIFIED UNSAT.")
    if "--write" in sys.argv:
        (BASE / "DRAT_CERTIFICATES.txt").write_bytes(
            ("\n".join(report_lines) + "\n").encode("utf-8")
        )
        print("Wrote DRAT_CERTIFICATES.txt")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
