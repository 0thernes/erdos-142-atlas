#!/usr/bin/env python3
"""Run the pinned r_k(N) instances through both engines and an independent check.

Three computations must agree for every instance:

  1. the SAT answer, from the CNF produced by encode.py and solved by
     python-sat when it is importable, otherwise by the standard-library DPLL;
  2. an independent brute-force enumerator that never builds a clause;
  3. the value pinned in instances.json, copied from the canonical lab table
     lab/out/results.json.

The run is report-only and exits 1 if any of the three disagrees.  Nothing here
is a proof: the DPLL writes no proof trace, so a run of this script is
computer-assisted evidence, not verified evidence.  See TRUSTED_BASE.md.
"""
from __future__ import annotations

import json
import os
import sys
import time
from contextlib import contextmanager
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import bruteforce  # noqa: E402
import solve  # noqa: E402


@contextmanager
def _quiet_solver():
    """Silence the solver's own diagnostics while it searches.

    The SAT back ends write progress and conflict notes straight to the
    process's file descriptors, which Python cannot capture as a stream.  The
    note they emit while rejecting a cardinality bound above the true maximum
    is expected and is not an error, so the smoke run discards it and keeps
    its own report readable.  Standard error is restored on the way out.
    """
    try:
        saved_out = os.dup(1)
        saved_err = os.dup(2)
    except OSError:
        yield
        return
    devnull = os.open(os.devnull, os.O_WRONLY)
    try:
        os.dup2(devnull, 1)
        os.dup2(devnull, 2)
        yield
    finally:
        os.dup2(saved_out, 1)
        os.dup2(saved_err, 2)
        os.close(devnull)
        os.close(saved_out)
        os.close(saved_err)


def _size(value):
    """The integer size of either a bare int or a (size, ...) tuple."""
    if isinstance(value, tuple):
        return value[0]
    if isinstance(value, list):
        return len(value)
    return value


def main(argv=None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    quiet = "--quiet" in argv
    certify = "--certify" in argv
    data = json.loads((HERE / "instances.json").read_text(encoding="utf-8"))
    instances = data["instances"]
    engine_note = "python-sat" if solve.pysat_available() else "stdlib DPLL"
    if certify and not solve.pysat_available():
        print("ERROR: --certify requires python-sat", file=sys.stderr)
        return 1

    header = ("k", "N", "expected", "SAT", "brute force", "engine", "sec")
    print("%-3s %-5s %-9s %-4s %-12s %-12s %s" % header)
    failures = []
    for inst in instances:
        k = inst["k"]
        n = inst["n"]
        max_d = inst.get("max_d")
        expected = inst["expected"]

        start = time.time()
        with _quiet_solver():
            if certify:
                sat_size, sat_witness, engine, rep = solve.certify_max_size_sat(n, k, max_d)
                if not rep.get("valid"):
                    failures.append((k, n, expected, sat_size, -1))
            else:
                sat_size, sat_witness, engine = solve.max_size_sat(n, k, max_d)
        sat_seconds = time.time() - start

        start = time.time()
        brute_val = bruteforce.max_size(n, k, max_d)
        brute_size = _size(brute_val)
        brute_seconds = time.time() - start

        agree = (
            sat_size == brute_size == expected
            and bruteforce.is_ap_free(sat_witness, k, max_d)
        )
        if not agree:
            failures.append((k, n, expected, sat_size, brute_size))
        if not quiet:
            suffix = "+DRAT" if certify else ""
            print("%-3d %-5d %-9d %-4d %-12d %-12s %.2f"
                  % (k, n, expected, sat_size, brute_size, engine + suffix,
                     sat_seconds + brute_seconds))

    print("SAT starter kit: %d instances, engine %s, %d disagreement(s)"
          % (len(instances), engine_note, len(failures)))
    for k, n, expected, sat_size, brute_size in failures:
        print("MISMATCH k=%d N=%d expected=%d sat=%d brute=%d"
              % (k, n, expected, sat_size, brute_size))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
