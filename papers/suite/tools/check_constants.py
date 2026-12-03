#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the printed lower-bound constants for r_3(N) (P1, Table A and Table B).

A construction r_3(N) >= N 2^{-(C2+o(1)) sqrt(log_2 N)} is the same statement as
r_3(N) >= N exp(-(C2 sqrt(ln 2)+o(1)) sqrt(ln N)), because
2^{-C2 sqrt(log_2 N)} = exp(-C2 ln 2 sqrt(ln N / ln 2)) = exp(-C2 sqrt(ln 2) sqrt(ln N)).

The script recomputes every printed decimal with 30-digit decimal arithmetic.
Values printed with "approximately" must be rounded to nearest; values printed
with "<" must be upper bounds (rounded up).  Exit status 1 on any mismatch.
Standard library only.
"""
from decimal import Decimal as Dec, getcontext, ROUND_HALF_EVEN
import re
import sys
from pathlib import Path

getcontext().prec = 30
LN2 = Dec(2).ln()


def nat_from_ratio(num, den):
    """Natural-log constant 2 sqrt(ln(num/den))."""
    return 2 * (Dec(num) / Dec(den)).ln().sqrt()


def base2_from_ratio(num, den):
    """Base-2 constant 2 sqrt(log_2(num/den))."""
    return 2 * ((Dec(num) / Dec(den)).ln() / LN2).sqrt()


def rounded(x, places):
    return x.quantize(Dec(1).scaleb(-places), rounding=ROUND_HALF_EVEN)


CHECKS = []


def near(label, value, printed):
    places = len(printed.split(".")[1])
    ok = rounded(value, places) == Dec(printed)
    CHECKS.append((ok, f"{label}: {value} ~ {printed}"))


def below(label, value, printed):
    ok = value < Dec(printed)
    CHECKS.append((ok, f"{label}: {value} < {printed}"))


# Elsholtz-Hunter-Proske-Sauermann 2024 (arXiv:2406.12290)
near("EHPS natural", nat_from_ratio(24, 7), "2.220039")
near("EHPS base 2", base2_from_ratio(24, 7), "2.666539")
near("EHPS base 2 (as printed by Elsholtz-Roth)", base2_from_ratio(24, 7), "2.6665")
near("sqrt(7/24)", (Dec(7) / 24).sqrt(), "0.540062")
# 555tery (Lean; seats/astra-constant-replay.md)
near("555tery natural", nat_from_ratio(250, 73), "2.219010")
near("555tery base 2", base2_from_ratio(250, 73), "2.665303")
# Behrend 1946: base 2 constant 2 sqrt 2, natural 2 sqrt(2 ln 2)
near("Behrend base 2", 2 * Dec(2).sqrt(), "2.828427")
near("Behrend natural", 2 * (2 * LN2).sqrt(), "2.354820")
# Elsholtz-Roth 2026 (arXiv:2611.40206v1, Theorem 1.2): C2 < 2.60685
er_nat_bound = Dec("2.60685") * LN2.sqrt()
below("Elsholtz-Roth natural bound", er_nat_bound, "2.17035")
# Consistency: the c = 0.554993 of the (Z/mZ)^n construction gives
# 2 sqrt(log_2(1/c^2)), which agrees with the stated bound to the printed precision.
c = Dec("0.554993")
from_c = 2 * ((1 / (c * c)).ln() / LN2).sqrt()
CHECKS.append((abs(from_c - Dec("2.60685")) < Dec("0.000001"), f"Elsholtz-Roth from c: {from_c} ~ 2.60685"))
# Ordering: a smaller constant is a better construction.
CHECKS.append((er_nat_bound < nat_from_ratio(250, 73) < nat_from_ratio(24, 7),
               "order: Elsholtz-Roth < 555tery < EHPS (natural)"))
CHECKS.append((250 * 7 < 24 * 73, "250/73 < 24/7 via 250*7 < 24*73"))

# Strjker 2026 (doi:10.5281/zenodo.24664164): C' = sqrt(2 ln(1/mu))
_mu = Dec(44111015246018168349116613089) / Dec(518400000000000000000000000000)
near("Strjker natural", (2 * (1 / _mu).ln()).sqrt(), "2.219927")
near("Strjker base 2", (2 * ((1 / _mu).ln() / LN2)).sqrt(), "2.666404")
CHECKS.append((_mu > Dec(49) / Dec(576), "Strjker volume exceeds (7/24)^2"))
CHECKS.append((nat_from_ratio(250, 73) < (2 * (1 / _mu).ln()).sqrt() < nat_from_ratio(24, 7),
               "order: 555tery < Strjker < EHPS (natural)"))


# Reject the typo that writes Behrend's natural-log constant as 2\sqrt{\ln 2}
# (that expression is about 1.66511).  The correct form is 2\sqrt{2\ln 2} ≈ 2.35482.
# Do not flag the conversion factor \sqrt{\ln 2} or 2\sqrt{\ln 2}·\sqrt{log_2(...)}.
TYPO_CORE = (
    r"2\s*(?:"
    r"\\sqrt\s*\{\s*\{?\s*\\(?:ln|log)\s*2\s*\}?\s*\}"
    r"|√\s*\(\s*ln\s*2\s*\)"
    r"|sqrt\(\s*ln\s*2\s*\))"
)
TYPO_FORMULA = re.compile(TYPO_CORE, re.I)
TYPO_DECIMAL = re.compile(r"2\.354|2\.355")
MULT_AFTER = re.compile(TYPO_CORE + r"\s*(?:·|\\times|\\cdot|\*|×)", re.I)

SKIP_SUFFIX = {
    ".pdf", ".png", ".jpg", ".jpeg", ".olean", ".pyc", ".woff", ".zip",
    ".xlsx", ".ttf", ".otf", ".wasm", ".bin",
}
SCAN_ROOTS = ("README.md", "grok-dossier", "papers/suite", "site")
SKIP_PARTS = {".git", ".lake", "__pycache__", "node_modules", ".tmp", "white-paper-build"}
SKIP_FILES = {"check_constants.py"}
# Reject the Behrend base-2 typo 2^{-(2\sqrt{\log_2 N}+o(1))} missing \sqrt{2} (actual exponent is -(2\sqrt{2}+o(1))\sqrt{\log_2 N}).
BASE2_MISSING_SQRT2 = re.compile(r"2\^\s*\{\s*-\s*\(\s*2\s*\\sqrt\s*\{\s*\\log_2\s*N\s*\}", re.I)


def typo_hits(text):
    hits = []
    for i, line in enumerate(text.splitlines(), 1):
        if BASE2_MISSING_SQRT2.search(line):
            hits.append(i)
            continue
        if not TYPO_FORMULA.search(line):
            continue
        stripped = MULT_AFTER.sub("", line)
        if not TYPO_FORMULA.search(stripped):
            continue
        if TYPO_DECIMAL.search(line) or re.search(r"\bBehrend\b", line):
            hits.append(i)
    return hits


def scan_behrend_typo(repo: Path):
    findings = []
    for root_name in SCAN_ROOTS:
        root = repo / root_name
        if not root.exists():
            continue
        paths = [root] if root.is_file() else root.rglob("*")
        for path in paths:
            if path.is_dir() or path.suffix.lower() in SKIP_SUFFIX:
                continue
            if any(part in SKIP_PARTS for part in path.parts):
                continue
            if path.name in SKIP_FILES:
                continue
            try:
                text = path.read_text(encoding="utf-8")
            except (UnicodeDecodeError, OSError):
                continue
            for lineno in typo_hits(text):
                findings.append(f"{path.relative_to(repo)}:{lineno}")
    return findings


def main():
    repo = Path(__file__).resolve().parents[3]
    typos = scan_behrend_typo(repo)
    if typos:
        CHECKS.append((False, "Behrend typo 2√(ln 2) used as the 2.35482 constant: " + ", ".join(typos)))
    else:
        CHECKS.append((True, "Behrend typo scan: no 2√(ln 2)≈2.354/Behrend pairings"))
    failed = [msg for ok, msg in CHECKS if not ok]
    for ok, msg in CHECKS:
        print("ok  " if ok else "FAIL", msg)
    return 1 if failed else 0


if __name__ == "__main__":
    # Redirected output on Windows can have a legacy encoding without math glyphs.
    sys.stdout.reconfigure(errors="backslashreplace")
    sys.exit(main())
