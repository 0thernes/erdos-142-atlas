#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the paper's printed rational equalities, decimal approximations and bounds."""
import re
import sys
from fractions import Fraction
from pathlib import Path

SUITE = Path(__file__).resolve().parents[1]
INTEGER = r"[+-]?\d+"
DECIMAL = r"[+-]?\d+\.\d+"
POWER = r"10\^(?:\{\d+\}|\d+)"
DENOMINATOR = rf"(?:\(\s*\d+\s*\\cdot\s*{POWER}\s*\)|{POWER}|{INTEGER})"
INLINE = re.compile(
    rf"(?<![\d.])(?:"
    rf"(?P<n>{INTEGER})\s*/\s*(?P<d>{DENOMINATOR})"
    rf"|\\frac\{{(?P<tex_n>{INTEGER})\}}\{{(?P<tex_d>{DENOMINATOR})\}})"
    rf"\s*(?P<relation>\\approx|≈|\\simeq|=)\s*(?P<x>{DECIMAL})"
    r"(?P<ellipsis>\\ldots|\\dots|…|\.\.\.)?"
)
SITE = re.compile(rf"^\|\s*(\d+)\s*\|\s*\$({INTEGER})/({DENOMINATOR})\$\s*\|\s*({DECIMAL})\s*\|")
CELL = re.compile(rf"\|\s*\$({INTEGER})/({INTEGER})\$\s*\|\s*({DECIMAL})\s*\|")
IVL = re.compile(
    rf"\[({INTEGER})/({INTEGER}),\s*(?:\\,)?\s*({INTEGER})/({INTEGER})\]\$?\s*"
    rf"\|\s*\[({DECIMAL}),\s*({DECIMAL})\]"
)


def denominator(expression):
    if "^" not in expression:
        return int(expression)
    coefficient, _, power = expression.strip("() ").partition(r"\cdot")
    base_power = power if power else coefficient
    exponent = int(base_power.split("^")[1].strip("{} "))
    return (int(coefficient) if power else 1) * 10 ** exponent


def decimal_error(n, d, printed, rule):
    if d == 0:
        return "zero denominator"
    value = Fraction(n, d)
    places = len(printed.partition(".")[2])
    unit = Fraction(1, 10**places)
    error = Fraction(printed) - value
    if rule == "exact":
        ok = error == 0
    elif rule == "nearest":
        ok = abs(error) <= unit / 2
    elif rule == "down":
        ok = -unit < error <= 0
    elif rule == "up":
        ok = 0 <= error < unit
    else:  # An ellipsis specifies a prefix, including for a negative expansion.
        ok = int(value / unit) * unit == Fraction(printed)
    return None if ok else f"{value} printed as {printed} (expected {rule})"


def check_file(path):
    bad = checked = 0
    per_site_table = False
    for ln, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        def diagnose(message):
            nonlocal bad
            bad += 1
            print(f"{path.relative_to(SUITE)}:{ln}: {message}")

        def check(n, d, decimal, rule):
            nonlocal checked
            checked += 1
            problem = decimal_error(int(n), int(d), decimal, rule)
            if problem:
                diagnose(problem)
            elif "-v" in sys.argv:
                print(f"{path.relative_to(SUITE)}:{ln}: {n}/{d} -> {decimal} ({rule})")

        line = line.replace("−", "-")
        for m in INLINE.finditer(line):
            n = m["n"] or m["tex_n"]
            d = denominator(m["d"] or m["tex_d"])
            rule = "prefix" if m["ellipsis"] else "exact" if m["relation"] == "=" else "nearest"
            check(n, d, m["x"], rule)

        if not line.startswith("|"):
            per_site_table = False
        elif "per site" in line and "$U(N)" in line:
            per_site_table = True
        if per_site_table:
            if re.match(r"^\|\s*\d+\s*\|", line):
                site = SITE.match(line)
                if not site:
                    diagnose("unrecognized per-site bound row")
                    continue
                size, n, d, decimal = site.groups()
                if len(decimal.partition(".")[2]) != 6:
                    diagnose("per-site upper bound must have six decimal places")
                check(n, denominator(d) * int(size), decimal, "up")
            continue

        for n, d, decimal in CELL.findall(line):
            check(n, d, decimal, "nearest")
        for lo, dlo, hi, dhi, lower, upper in IVL.findall(line):
            check(lo, dlo, lower, "down")
            check(hi, dhi, upper, "up")
            if int(dlo) and int(dhi) and Fraction(int(lo), int(dlo)) > Fraction(int(hi), int(dhi)):
                diagnose("exact interval endpoints are reversed")
    return bad, checked


def main():
    files = [SUITE / "FRONTIER-ADDENDUM.md"] + sorted(SUITE.glob("p*/src/*.md")) + sorted(SUITE.glob("generated/*.md")) + sorted(SUITE.glob("common/*.md"))
    bad = n = 0
    for path in files:
        failures, checked = check_file(path)
        bad += failures
        n += checked
    sb, sn = stale(files)
    print(f"check_numbers: {n} fraction/decimal pairs, {bad} wrong; {sn} repository facts, {sb} stale")
    return 1 if bad or sb else 0


ROOT = SUITE.parents[1]

def repo_facts():
    """Numbers quoted in the papers, recomputed from the repository."""
    import json
    finite = (ROOT / "grok-dossier/lean-core/GrokFinite.lean").read_text(encoding="utf-8")
    sat = [json.loads(l) for l in (ROOT / "grok-dossier/lab/verified_sat/results.jsonl").read_text().splitlines() if l.strip()]
    cov = (ROOT / "grok-dossier/lean-coverage/coverage.tsv").read_text(encoding="utf-8").splitlines()[1:]
    plateau = json.loads((ROOT / "lab/cutoff23-26/certificates.json").read_bytes())
    cutoff23 = next(row for row in plateau if row["cutoff"] == 23)
    vfa = (ROOT / "lean/VerifyFiniteAxioms.lean").read_text(encoding="utf-8")
    vsa = (ROOT / "lean/VerifyStaircaseAxioms.lean").read_text(encoding="utf-8")
    vfa_n = len(re.findall(r"^#print axioms\b", vfa, re.M))
    vsa_n = len(re.findall(r"^#print axioms\b", vsa, re.M))
    return {
        "cutoff-23 distinct checkpoints": (cutoff23["checkpoints"], re.compile(r"cutoff-23 certificate uses ([\d,]+) checkpoints", re.I)),
        "cutoff-23 coordinate visits": (cutoff23["visits"], re.compile(r"coordinate-based replay visited ([\d,]+) nodes", re.I)),
        "cutoff-23 block leaves": (cutoff23["leaves"], re.compile(r"and checked ([\d,]+) block leaves")),
        "GrokFinite theorems": (len(re.findall(r"^theorem ", finite, re.M)),
                                re.compile(r"(\d+) (?:further )?(?:finite facts|kernel-checked finite facts|theorems; `TamperMustFail)")),
        "cake_lpr verified": (sum(r.get("cake_lpr") == "s VERIFIED UNSAT" for r in sat),
                              re.compile(r"(\d+) (?:of|/) ?312\b|(?:\b312 of |312/)(\d+)")),
        "coverage rows": (len(cov), re.compile(r"Rows: (\d+)")),
        "VerifyFiniteAxioms count": (vfa_n, re.compile(r"(?<!\d)(\d+)\s*\+\s*\d+\s+audited axioms")),
        "VerifyStaircaseAxioms count": (vsa_n, re.compile(r"(?<!\d)\d+\s*\+\s*(\d+)\s+audited axioms")),
    }

# An earlier cutoff-22 upper certificate can only be cited as historical.
SUPERSEDED = [(re.compile(r"\\beta_4\(22\)\\le\s*(?:7/16|13/31|18/43|23/55)\b|\[11/27,\s*(?:\\,)?\s*(?:7/16|13/31|18/43|23/55)\]"),
               "beta_4(22) is exactly 16/39"),
              (re.compile(r"\\beta_4\(23\)\\in\s*\[\s*11/27|\\beta_4\(23\)\\le\s*16/39|\[11/27,\s*(?:\\,)?\s*16/39\]"),
               "beta_4(23) is exactly 11/27"),
              (re.compile(r"`cake_lpr` has \*\*not\*\* been run|cake_lpr not run"), "cake_lpr was run in v0.5.0 (312/312)")]

def stale(files):
    facts = repo_facts(); bad = 0; n = 0
    for p in files:
        for ln, line in enumerate(p.read_text(encoding="utf-8").split("\n"), 1):
            for name, (val, rx) in facts.items():
                if p.name == "08_errata.md" and name in ("VerifyFiniteAxioms count", "VerifyStaircaseAxioms count"):
                    continue
                for m in rx.finditer(line):
                    got = int(next(g for g in m.groups() if g).replace(",", "")); n += 1
                    if got != val:
                        bad += 1; print(f"{p.relative_to(SUITE)}:{ln}: {name}: printed {got}, repository has {val}")
            for rx, why in SUPERSEDED:
                if rx.search(line) and not any(w in line for w in ("was", "improv", "intermediate", "earlier", "supersed")):
                    bad += 1; n += 1; print(f"{p.relative_to(SUITE)}:{ln}: superseded value ({why})")
    return bad, n

if __name__ == "__main__":
    sys.exit(main())
