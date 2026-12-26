#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the Angle 14 certificate in JSON, TeX, Lean and PDF text exports."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import re

from check_upper import COUNT, TARGET, WIDTH, check

HERE = Path(__file__).resolve().parent
ORCID = "0009-0006-8168-9648"
LOWER = Fraction(1616, 4195)
TEMPLATE = re.compile(
    r"\{\s*w\s*:=\s*(\d+),\s*a0\s*:=\s*(\d+),\s*d0\s*:=\s*(\d+),"
    r"\s*I\s*:=\s*(\[[\d,\s]*\]),\s*J\s*:=\s*(\[[\d,\s]*\])\s*\}"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def expected_templates(rows):
    """Decode signs least-significant bit first. Count reflected copies too."""
    templates = Counter()
    for weight, start, step, x, y, z, mask in rows:
        pos = tuple(v for i, v in enumerate((x, y, z)) if mask & (1 << i))
        neg = tuple(v for v in (x, y, z) if v not in pos)
        templates[weight, start, step, pos, neg] += 1
        reflected = WIDTH - (start + 2 * step)
        left = tuple(WIDTH - v for v in reversed(pos))
        right = tuple(WIDTH - v for v in reversed(neg))
        templates[weight, reflected, step, left, right] += 1
    return templates


def lean_templates(source):
    # Accept only literal records in the named list. An unfamiliar representation
    # requires a review, since silently skipping one term would change the sum.
    blocks = re.findall(
        r"^def rows : List SATemplate := \[\s*\n(.*?)^\]\s*$",
        source, re.MULTILINE | re.DOTALL
    )
    require(len(blocks) == 1, "expected one literal SATemplate list")
    terms = re.split(r"(?<=\})\s*,\s*(?=\{)", blocks[0].strip())
    parsed = Counter()
    for term in terms:
        match = TEMPLATE.fullmatch(term)
        require(match, "unrecognized Lean template")
        w, a, d, i, j = match.groups()
        parsed[int(w), int(a), int(d), tuple(json.loads(i)), tuple(json.loads(j))] += 1
    return parsed


def tex_rows(source):
    blocks = re.findall(
        r"\\begin\{tabular\}\{rrrrrrr\}(.*?)\\end\{tabular\}", source, re.DOTALL
    )
    require(len(blocks) == 1, "expected one seven-column certificate table")
    body = re.fullmatch(r".*?\\midrule\s*(.*?)\s*\\bottomrule\s*", blocks[0], re.DOTALL)
    require(body, "missing certificate table delimiters")
    parts = re.split(r"\\\\\s*", body[1])
    require(parts.pop() == "", "incomplete final certificate row")
    result = []
    for row in parts:
        fields = [s.strip() for s in row.split("&")]
        require(len(fields) == 7 and all(re.fullmatch(r"[0-9]+", x) for x in fields),
                "non-integer certificate row")
        result.append([int(x) for x in fields])
    return result


def pdf_rows(text):
    # pdftotext -layout keeps the seven columns of the certificate on each line.
    return [[int(v) for v in line.split()] for line in text.splitlines()
            if re.fullmatch(r"\s*[0-9]+(?:\s+[0-9]+){6}\s*", line)]


def match_table(rows, observed, label):
    require(len(observed) == COUNT, f"{label} has {len(observed)} rows, expected {COUNT}")
    for index, (a, b) in enumerate(zip(rows, observed, strict=True), 1):
        require(a == b, f"{label} differs at row {index}: {a} vs {b}")


def compare_lean(expected, actual):
    require(actual == expected,
            f"Lean template mismatch: {sum((expected - actual).values())} missing, "
            f"{sum((actual - expected).values())} extra")


def check_window(text, label):
    compact = re.sub(r"\s+", "", text)
    for q in (TARGET, LOWER, TARGET - LOWER):
        value = str(q)
        # Require the entire fraction so a changed numerator cannot pass by suffix.
        require(re.search(r"(?<![0-9])" + re.escape(value) + r"(?![0-9])", compact),
                f"{label} does not give the expected fraction {value}")


def reject(label, fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError(f"accepted corrupted {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf-text", type=Path, nargs=2, action="append", default=[],
                        metavar=("PAPER", "SUPPLEMENT"),
                        help="two UTF-8 outputs of pdftotext -layout, repeat for other builds")
    args = parser.parse_args()
    rows = json.loads((HERE / "upper.json").read_text(encoding="utf-8"))
    check(rows)
    paper = (HERE / "paper.tex").read_text(encoding="utf-8")
    supplement = (HERE / "rational-window.tex").read_text(encoding="utf-8")
    source = (HERE / "Angle14.lean").read_text(encoding="utf-8")
    match_table(rows, tex_rows(paper), "paper.tex")
    expected = expected_templates(rows)
    actual = lean_templates(source)
    compare_lean(expected, actual)
    check_window(supplement, "rational-window.tex")
    print(f"Matched {COUNT} printed rows and {sum(actual.values())} Lean templates.")
    print(f"Comparison width: {TARGET} - {LOWER} = {TARGET - LOWER}.")
    for p, s in args.pdf_text:
        main_text, note = (f.read_text(encoding="utf-8") for f in (p, s))
        for f, txt in ((p, main_text), (s, note)):
            require(ORCID in txt and "??" not in txt, f"check author and references in {f}")
        match_table(rows, pdf_rows(main_text), str(p))
        check_window(note, str(s))
        print(f"Matched rendered table and comparison in {p.name} and {s.name}.")
    changed = [row.copy() for row in rows]
    changed[0][0] += 1
    reject("weight", match_table, rows, changed, "test table")
    reject("truncated table", match_table, rows, rows[:-1], "test table")
    changed = [row.copy() for row in rows]
    changed[0][-1] ^= 1
    reject("literal sign", compare_lean, expected_templates(changed), actual)
    removed = actual.copy()
    removed[next(iter(removed))] -= 1
    reject("multiplicity", compare_lean, expected, removed)
    reject("changed width", check_window, supplement.replace(str(TARGET - LOWER), "1/2"), "test")
    reject("unsupported row syntax", lean_templates, source.replace("w :=", "bad :=", 1))
    print("Six negative controls rejected.")


if __name__ == "__main__":
    main()
