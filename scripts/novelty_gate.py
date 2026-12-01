#!/usr/bin/env python3
"""Novelty gate for the Erdos #142 registers (Grok seat, 2026-11-30).

Rule (docs/NOVELTY_GATE.md): a FINDINGS.tsv or BOUND_ZOO.csv row that claims novelty ("first", "new exact ...",
"record", "past the published", "extends A######", "no exact value existed", ...) must carry a prior-art
citation in the same row: an OEIS id (A######), an arXiv id (NNNN.NNNNN), a named check (Raff-Zeilberger / RZ 2009),
or an explicit "prior_art:" / "priority: unverified" / "priority unverified" token.

Rows that violate the rule today are grandfathered in grok-dossier/novelty_gate_baseline.txt, so the gate fails only on
NEW violations.  --strict ignores the baseline.  Known-boundary rules additionally flag novelty claims that sit inside a
published range (Raff-Zeilberger 2009 beta_k(D) table; OEIS A003002 r_3 <= 211; A051013 I_3 <= 80; A262347 counts <= 140;
A304884 cap_3(Z_n) <= 79); those are reported as "boundary" hits and also count as violations unless baselined.

Standard library only.  Exit 0 = pass, 1 = new violations.
"""
from __future__ import annotations

import argparse
import csv
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "grok-dossier" / "novelty_gate_baseline.txt"

CLAIM = re.compile(
    r"\b(first (value|values|exact|computation|computed|known|time|certified|past)|"
    r"new (exact|value|values|result|theorem|record|certificates?|bounds?|sequence|object)|"
    r"novel|new record|world record|past the published|beyond the published|extends? (oeis|a\d{6}|the (published|historical) table)|"
    r"no exact value (existed|was known)|previously unknown|never (computed|before))\b",
    re.I)
CITE = re.compile(
    r"(prior[_ -]?art|priority[: ]+(unverified|checked|verified)|priority unverified|"
    r"\bA\d{6}\b|\b\d{4}\.\d{4,5}\b|raff|zeilberger|\bRZ ?2009\b|csajb|dash 2001|burer)",
    re.I)
# Known published ranges: (regex capturing an index, max published index, source)
BOUNDARY = [
    (re.compile(r"beta_?3\s*\(\s*(\d+)", re.I), 17, "Raff-Zeilberger 2009 table (beta_3, D<=17)"),
    (re.compile(r"beta_?4\s*\(\s*(\d+)", re.I), 8, "Raff-Zeilberger 2009 table (beta_4, D<=8)"),
    (re.compile(r"beta_?5\s*\(\s*(\d+)", re.I), 5, "Raff-Zeilberger 2009 table (beta_5, D<=5)"),
    (re.compile(r"(?:beta_?6|β_?6|β₆)\s*\(\s*(\d+)", re.I), 5, "Raff-Zeilberger 2009 table (beta_6, D<=5)"),
    (re.compile(r"cap_?3\s*\(\s*Z_?\{?(\d+)", re.I), 79, "OEIS A304884 (cap_3(Z_n), n<=79)"),
    (re.compile(r"I_?3\s*\(\s*(\d+)", re.I), 80, "OEIS A051013 (I_3(n), n<=80)"),
]


def rows():
    with (ROOT / "FINDINGS.tsv").open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            yield "FINDINGS", r["id"], " ".join(r.get(k, "") or "" for k in ("finding", "evidence", "next"))
    with (ROOT / "BOUND_ZOO.csv").open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            yield "BOUND_ZOO", r["id"], " ".join(r.get(k, "") or "" for k in ("object", "bound", "author_year", "shape", "source"))


def check_text(text: str):
    """Return a list of problems for one row's text."""
    probs = []
    m = CLAIM.search(text)
    if not m:
        return probs
    if not CITE.search(text):
        probs.append(f"novelty claim '{m.group(0)}' without a prior-art citation")
    for rx, top, src in BOUNDARY:
        for g in rx.finditer(text):
            if int(g.group(1)) <= top and not re.search(r"raff|zeilberger|\bRZ ?2009\b|0907\.2831|oeis|A\d{6}", text, re.I):
                probs.append(f"novelty claim inside published range: {g.group(0)} (see {src})")
                break
    return probs


CORRECTS = re.compile(r"Prior-art (?:wording )?correction.*?Corrects:\s*([A-Z0-9, ]+?)\.", re.I)


def corrected_ids():
    """Ids named in a 'Prior-art correction ... Corrects: X, Y.' row that itself carries a citation."""
    ids = set()
    for reg, rid, text in rows():
        m = CORRECTS.search(text)
        if m and CITE.search(text):
            ids.update(t.strip() for t in m.group(1).split(",") if t.strip())
    return ids


def scan():
    out = []
    fixed = corrected_ids()
    for reg, rid, text in rows():
        if rid in fixed:
            continue
        for p in check_text(text):
            out.append((reg, rid, p))
    return out


def load_baseline():
    if not BASELINE.exists():
        return set()
    return {ln.split("\t")[0] + "\t" + ln.split("\t")[1] for ln in BASELINE.read_text(encoding="utf-8").splitlines()
            if ln and not ln.startswith("#")}


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict", action="store_true", help="ignore the grandfather baseline")
    ap.add_argument("--write-baseline", action="store_true", help="rewrite the baseline from the current registers")
    a = ap.parse_args(argv)
    hits = scan()
    if a.write_baseline:
        lines = ["# Grok novelty gate baseline: rows grandfathered on creation of the gate (fix them, then delete the line)."]
        lines += sorted({f"{reg}\t{rid}\t{p}" for reg, rid, p in hits})
        BASELINE.write_text("\n".join(lines) + "\n", encoding="utf-8")
        print(f"baseline written: {len(lines)-1} entries")
        return 0
    base = set() if a.strict else load_baseline()
    new = [(reg, rid, p) for reg, rid, p in hits if f"{reg}\t{rid}" not in base]
    print(f"novelty gate: {len(hits)} hits in registers, {len(hits)-len(new)} grandfathered, {len(new)} new")
    for reg, rid, p in new:
        print(f"  {reg} {rid}: {p}")
    return 1 if new else 0


if __name__ == "__main__":
    sys.exit(main())
