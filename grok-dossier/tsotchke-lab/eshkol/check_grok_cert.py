#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Read-only replay of a deposited Grok rational dual with Eshkol and Neon."""
import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LAB = HERE.parent
NEON = LAB.parents[1] / "neon4-dossier/lab/verify_sa_round2_certs.py"
ROW = re.compile(
    r"\(N (\d+) terms (\d+) rhs (\d+) slack (\d+) deg>3-nonzero (\d+) "
    r"upper (\d+(?:/\d+)?) recorded (\d+(?:/\d+)?) match (#[tf]) per-site<1/2 (#[tf])\)"
)


def result(output):
    lines = [line.strip() for line in output.splitlines() if line.strip().startswith("(N ")]
    match = ROW.fullmatch(lines[0]) if len(lines) == 1 else None
    if not match:
        raise ValueError("expected exactly one complete Eshkol certificate result")
    n, terms, rhs, slack, bad, upper, recorded, matches, below = match.groups()
    return (int(n), int(terms), int(rhs), int(slack), int(bad), Fraction(upper),
            Fraction(recorded), matches == "#t", below == "#t")


def replay(n, runtime, cert_path, archive_path):
    raw = cert_path.read_bytes()
    cert = json.loads(raw)
    for key in ("n", "active_terms", "denominator", "rhs_numerator", "slack_numerator",
                "upper_numerator", "upper_denominator"):
        if type(cert[key]) is not int:
            raise ValueError(f"certificate field {key} must be an integer")
    upper = Fraction(cert["upper_numerator"], cert["upper_denominator"])
    expected = (n, len(cert["terms"]), cert["rhs_numerator"], cert["slack_numerator"], 0, upper)
    if cert["n"] != n or cert["active_terms"] != len(cert["terms"]):
        raise ValueError("certificate size or active term count disagrees with its header")
    archive = result(archive_path.read_text(encoding="utf-8"))
    # The historical receipt was produced *before* the certificate header
    # was populated. Its computed numbers and below-half result still apply.
    if archive[:6] != expected or not archive[8] or archive[6:8] not in ((0, False), (upper, True)):
        raise ValueError("archived Eshkol result disagrees with the deposited certificate")

    verify_neon = runpy.run_path(str(NEON))["verify_cert"]
    neon = verify_neon(cert_path, require_below_half=True)
    if (neon["sha256"] != hashlib.sha256(raw).hexdigest() or neon["n"] != n or
            neon["active_terms"] != cert["active_terms"] or not neon["strictly_below_half"] or
            Fraction(neon["upper"]) != upper or Fraction(neon["per_site"]) != upper/n):
        raise ValueError("Neon's computed result disagrees with the deposited certificate")
    with tempfile.TemporaryDirectory(prefix="eshkol-sa2-") as folder:
        temp = Path(folder)
        sexp = temp / "certificate.sexp"
        convert = runpy.run_path(str(HERE / "cert2sexp.py"))["convert"]
        with sexp.open("w", encoding="ascii", newline="\n") as stream:
            convert(cert, stream)
        actual = subprocess.run([runtime, "-r", HERE / "verify_sa2.esk"], cwd=temp,
                                env={**os.environ, "SA2_CERT": str(sexp)}, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, errors="replace")
        if actual.returncode:
            raise ValueError(f"Eshkol exited {actual.returncode}\n{actual.stderr.strip()}\n{actual.stdout.strip()}")
        if result(actual.stdout) != (*expected, upper, True, True):
            raise ValueError("live Eshkol arithmetic or recorded-header check disagrees")
    print(next(line.strip() for line in actual.stdout.splitlines() if line.strip().startswith("(N ")))
    print(f"Neon: upper={neon['upper']} per_site={neon['per_site']} sha256={neon['sha256']}")
    print(f"PASS: Eshkol, the archive and the independent Neon check agree for N={n}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=(17, 20, 21, 22, 23, 24, 25, 26))
    args = parser.parse_args()
    requested = os.environ.get("ESHKOL_RUN") or "eshkol-run"
    runtime = shutil.which(requested)
    if not runtime:
        parser.exit(1, f"Eshkol executable not found: {requested}. Set ESHKOL_RUN or PATH.\n")
    try:
        replay(args.n, Path(runtime).resolve(), LAB / "sa_r2" / f"sa_round2_cert_grok_N{args.n}.json",
               LAB / "results" / f"G{args.n}.eshkol.txt")
    except (OSError, KeyError, TypeError, IndexError, ValueError, ZeroDivisionError,
            AssertionError) as error:
        parser.exit(1, f"certificate replay failed: {error}\n")


if __name__ == "__main__":
    main()
