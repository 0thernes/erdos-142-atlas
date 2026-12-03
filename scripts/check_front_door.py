#!/usr/bin/env python3
"""Check that every front door quotes the same numbers as the live registers.

The repository has several documents that a reader meets first: the README, the
index, the GitHub Pages site, the paper-suite index and the white-paper index.
Each of them quotes counts and cutoffs.  A hand-written number in any of them can
drift from the register it claims to summarise, and a stale number in a front
door is worse than no number at all: the reader cannot tell which is current.

This checker reads the live registers, derives the facts, and then verifies that
every front door agrees with them.  It is deliberately narrow: it checks the
facts that have actually drifted, and it fails with the file and the line.

Run it with no arguments.  It exits 0 when every front door agrees, 1 otherwise.
"""
from __future__ import annotations

import csv
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "site"))

# The documents a reader meets first.  A fact that appears in one of these must
# agree with the register, whichever document it appears in.
FRONT_DOORS = [
    "README.md",
    "INDEX.md",
    "docs/index.md",
    "site/index.html",
    "site/dossier.html",
    "site/lean.html",
    "site/certificates.html",
    "papers/suite/README.md",
    "white-paper/INDEX.md",
    "white-paper/ERDOS_142_ATLAS.md",
]

FINDINGS = "FINDINGS.tsv"
BOUNDS = "BOUND_ZOO.csv"


def read_tsv(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def read_csv(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def facts(root: Path = ROOT) -> dict:
    """Every fact the front doors are allowed to quote, read from the registers."""
    findings = read_tsv(root / FINDINGS)
    bounds = read_csv(root / BOUNDS)
    status: dict[str, int] = {}
    for row in findings:
        status[row["status"]] = status.get(row["status"], 0) + 1

    from dossier import ladder  # the site's own reader, which checks the register

    reach = 0
    for segment in ladder(root)[3]:
        if segment["exact"]:
            reach = max(reach, int(segment["hi"]))
    vfa = (root / "lean" / "VerifyFiniteAxioms.lean").read_text(encoding="utf-8")
    vsa = (root / "lean" / "VerifyStaircaseAxioms.lean").read_text(encoding="utf-8")
    lake = (root / "lean" / "lakefile.toml").read_text(encoding="utf-8")
    return {
        "findings_total": len(findings),
        "findings_open": status.get("open", 0),
        "bounds_total": len(bounds),
        "k3_exact_reach": reach,
        "verify_finite_axioms": len(re.findall(r"^#print axioms\b", vfa, re.M)),
        "verify_staircase_axioms": len(re.findall(r"^#print axioms\b", vsa, re.M)),
        "lean_lib_count": len(re.findall(r"^\[\[lean_lib\]\]", lake, re.M)),
    }


def lines_with(text: str, pattern: str) -> list[tuple[int, str]]:
    found = []
    for number, line in enumerate(text.splitlines(), start=1):
        if re.search(pattern, line):
            found.append((number, line.strip()))
    return found


def violations(fact: dict) -> list[tuple[str, str, int, str]]:
    """Every disagreement between a front door and the register."""
    out: list[tuple[str, str, int, str]] = []
    for name in FRONT_DOORS:
        path = ROOT / name
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")

        # R1  An arXiv-only preprint must not be labelled a proof.  The register
        #     labels the Raghavan bound as reported, because it is unreviewed.
        for number, line in lines_with(text, r"proof \(literature\)"):
            out.append((name, "R1", number,
                        "labels an unreviewed preprint as a proof: %s" % line[:90]))

        # R2  A findings row count must be the live count.
        for number, line in lines_with(text, r"\b(\d[\d,]*) rows \(open (\d+)"):
            match = re.search(r"\b(\d[\d,]*) rows \(open (\d+)", line)
            stated = int(match.group(1).replace(",", ""))
            stated_open = int(match.group(2))
            if stated != fact["findings_total"]:
                out.append((name, "R2", number,
                            "states %d findings rows; the register holds %d"
                            % (stated, fact["findings_total"])))
            if stated_open != fact["findings_open"]:
                out.append((name, "R2", number,
                            "states %d open findings; the register holds %d"
                            % (stated_open, fact["findings_open"])))

        # R3  The three-term bounded-difference reach must be the register's.
        for number, line in lines_with(
                text, r"bounded-difference D-flow: exact through D =\s*(\d+)"):
            stated = int(re.search(r"exact through D =\s*(\d+)", line).group(1))
            if stated != fact["k3_exact_reach"]:
                out.append((name, "R3", number,
                            "advertises the three-term D-flow as exact through D = %d; "
                            "the register reaches D = %d"
                            % (stated, fact["k3_exact_reach"])))

        # R4  The superseded 1/9 defect-exponent frontier must not be asserted.
        #     A line that mentions the old window in order to correct it is fine.
        for number, line in lines_with(text, r"\[1/9,\s*1/2\]"):
            lowered = line.lower()
            if any(word in lowered for word in ("not", "prior", "superseded",
                                                "stale", "instead", "was")):
                continue
            out.append((name, "R4", number,
                        "asserts the superseded 1/9 defect-exponent window: %s" % line[:90]))

        # R5  The four-term cutoff-22 value is 16/39, not the old bracket.  A
        #     line that names the kernel-checked theorem which still states the
        #     old bracket is describing what the kernel proves, not asserting a
        #     current value; the divergence is registered as a finding instead.
        for number, line in lines_with(
                text, r"(?:beta_4|\\beta_4)\(22\)[^.\n]{0,60}23/55"):
            if any(word in line for word in ("four22", "CertificateGap",
                                             "Erdos142Patched")):
                continue
            out.append((name, "R5", number,
                        "quotes the superseded cutoff-22 bracket 23/55: %s" % line[:90]))
        # R6  Audited Lean #print axioms and lean_lib counts must match live Lean sources.
        for number, line in lines_with(text, r"\b(\d+)\s*\+\s*(\d+)\s+audited\s+(?:`#print axioms`|axioms)"):
            m = re.search(r"\b(\d+)\s*\+\s*(\d+)\s+audited\s+(?:`#print axioms`|axioms)", line)
            a, b = int(m.group(1)), int(m.group(2))
            if (a, b) != (fact["verify_finite_axioms"], fact["verify_staircase_axioms"]):
                out.append((name, "R6", number,
                            "states %d + %d audited axioms; live Lean files have %d + %d"
                            % (a, b, fact["verify_finite_axioms"], fact["verify_staircase_axioms"])))
        for number, line in lines_with(text, r"\b(\d+)\s*`?\s*lean_lib"):
            m = re.search(r"\b(\d+)\s*`?\s*lean_lib", line)
            stated_lib = int(m.group(1))
            if stated_lib != fact["lean_lib_count"]:
                out.append((name, "R6", number,
                            "states %d lean_lib targets; lean/lakefile.toml has %d"
                            % (stated_lib, fact["lean_lib_count"])))
    return out


def main() -> int:
    try:
        fact = facts()
    except SystemExit as exc:
        print("check_front_door: the register does not agree with itself: %s" % exc)
        return 1
    except Exception as exc:  # a missing site package must not look like a pass
        print("check_front_door: could not read the registers: %s" % exc)
        return 1

    found = violations(fact)
    for name, rule, number, message in found:
        print("%s:%d: %s: %s" % (name, number, rule, message))
    if found:
        print("check_front_door: %d front-door disagreement(s) with the registers"
              % len(found))
        return 1
    print("check_front_door: %d front doors agree with the registers "
          "(%d findings rows, %d bounds rows, three-term D-flow exact through D = %d)"
          % (len(FRONT_DOORS), fact["findings_total"], fact["bounds_total"],
             fact["k3_exact_reach"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
