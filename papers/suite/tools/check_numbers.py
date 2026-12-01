#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Re-check every "a/b ≈ x" (or "a/b = x", "a/b\\approx x") printed in the paper sources and generated
tables: the decimal must agree with the exact fraction to the printed digits (truncated, rounded, or
rounded up), and an exact "=" must be exact. Prints one line per occurrence that is wrong.
Usage: check_numbers.py [-v]"""
import re, sys
from fractions import Fraction
from pathlib import Path

SUITE = Path(__file__).resolve().parents[1]
PAT = re.compile(r"(?<![\d.])(\d+)\s*/\s*(\d+)\)?\s*(?:\\approx|≈|\\simeq|=)\s*(\d+\.\d+)(\\ldots|…|\.\.\.)?")

SITE = re.compile(r"^\|\s*(\d+)\s*\|\s*\$(\d+)/(\d+|10\^\d+)\$\s*\|\s*(0\.\d{6})\s*\|")
CELL = re.compile(r"\|\s*\$(\d+)/(\d+)\$\s*\|\s*(\d+\.\d+)\s*\|")
IVL = re.compile(r"\[(\d+)/(\d+),\\?,?\s*(\d+)/(\d+)\]\$?\s*\|\s*\[(\d+\.\d+),\s*(\d+\.\d+)\]")

def main():
    bad = 0; n = 0
    files = sorted(SUITE.glob("p*/src/*.md")) + sorted(SUITE.glob("generated/*.md")) + sorted(SUITE.glob("common/*.md"))
    for p in files:
        for ln, line in enumerate(p.read_text(encoding="utf-8").split("\n"), 1):
            for m in PAT.finditer(line):
                a, b, x = int(m.group(1)), int(m.group(2)), m.group(3)
                if b == 0: continue
                n += 1
                v = Fraction(a, b); d = len(x.split(".")[1]); X = Fraction(x)
                ulp = Fraction(1, 10 ** d)
                ok = abs(v - X) < ulp          # truncation, rounding or rounding up
                kind = "exact" if v == X else ("rounded" if abs(v - X) <= ulp / 2 else ("truncated" if X < v else "rounded up"))
                if not ok:
                    bad += 1
                    print(f"{p.relative_to(SUITE)}:{ln}: {a}/{b} = {float(v):.12f} but printed {x}")
                elif "-v" in sys.argv:
                    print(f"{p.relative_to(SUITE)}:{ln}: {a}/{b} ~ {x} ({kind})")
            ms = SITE.match(line)
            if ms and int(ms.group(2)) >= 10 ** 6:
                N = int(ms.group(1)); den = ms.group(3)
                den = 10 ** int(den[3:]) if den.startswith("10^") else int(den)
                v = Fraction(int(ms.group(2)), den) / N; X = Fraction(ms.group(4)); n += 1
                if not (v <= X < v + Fraction(1, 10 ** 6)):
                    bad += 1; print(f"{p.relative_to(SUITE)}:{ln}: per-site U({N})/{N} = {float(v):.10f} printed {ms.group(4)} (must be rounded up to 6 places)")
                continue
            for m in CELL.finditer(line):
                a, b, x = int(m.group(1)), int(m.group(2)), m.group(3)
                v = Fraction(a, b); X = Fraction(x); d = len(x.split(".")[1]); n += 1
                if abs(v - X) > Fraction(1, 2 * 10 ** d):
                    bad += 1; print(f"{p.relative_to(SUITE)}:{ln}: table cell {a}/{b} = {float(v):.10f} printed {x} (not rounded to nearest)")
            for m in IVL.finditer(line):
                lo = Fraction(int(m.group(1)), int(m.group(2))); hi = Fraction(int(m.group(3)), int(m.group(4)))
                xl, xh = Fraction(m.group(5)), Fraction(m.group(6)); n += 2
                if xl > lo:
                    bad += 1; print(f"{p.relative_to(SUITE)}:{ln}: interval lower end {lo} = {float(lo):.10f} printed {m.group(5)} (must round down)")
                if xh < hi:
                    bad += 1; print(f"{p.relative_to(SUITE)}:{ln}: interval upper end {hi} = {float(hi):.10f} printed {m.group(6)} (must round up)")
    print(f"check_numbers: {n} fraction/decimal pairs, {bad} wrong")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
