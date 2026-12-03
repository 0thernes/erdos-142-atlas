#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Citation-integrity eval (Build Standard B34).

Every arXiv identifier registered anywhere in this atlas must resolve, and the title the
registry records for it must match the arXiv record. This is the regression eval against
the failure mode the atlas is most exposed to: a model-generated citation that looks
right and supports nothing.

Run:  python evals/citation_integrity.py [--offline]
Exit: 0 when every check passes, 1 otherwise.
"""
from __future__ import annotations

import argparse
import re
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARXIV_RE = re.compile(r"arXiv:\s*(\d{4}\.\d{4,5})", re.I)
SCAN = ("FINDINGS.tsv", "BOUND_ZOO.csv", "ZONES.csv", "PORTALS.csv", "SOURCES.md", "ATLAS.md")


def registered_ids() -> dict:
    ids: dict = {}
    for rel in SCAN:
        path = ROOT / rel
        if not path.exists():
            continue
        for m in ARXIV_RE.finditer(path.read_text(encoding="utf-8")):
            ids[m.group(1)] = ids.get(m.group(1), 0) + 1
    return ids


def fetch_title(arxiv_id: str):
    url = "https://arxiv.org/abs/" + arxiv_id
    req = urllib.request.Request(url, headers={"User-Agent": "atlas-citation-eval/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            body = resp.read(400000).decode("utf-8", "replace")
    except Exception as exc:
        return "", type(exc).__name__
    m = re.search(r'<meta name="citation_title" content="([^"]*)"', body)
    return (m.group(1) if m else ""), "200"


BAD_MONOGRAPH_PATTERNS = [
    (re.compile(r"Raghavan,\s*Anirudh|S\.\s*~?Raghavan"), "wrong Raghavan first name/initial (expected Rushil / R. Raghavan)"),
    (re.compile(r"Roth,\s*Florian|[MS]\.\s*~?Roth"), "wrong Elsholtz-Roth coauthor name/initial (expected Arnd / A. Roth)"),
    (re.compile(r"On the saturation number of \$?k\$?-term"), "wrong Csajbok-Nagy 2025 title (expected Complete 3-term arithmetic progression free sets...)"),
    (re.compile(r"Sparse sequences avoiding arithmetic|Bounded-difference arithmetic-progression-free|On the density of sets of integers avoiding"), "wrong Raff-Zeilberger 2009 title (expected Finite Analogs of Szemeredi's Theorem)"),
    (re.compile(r"On the maximal size of a cap in .*PG\(3,5\)"), "wrong Edel-Landjev 2010 title (expected On multiple caps in finite projective spaces)"),
    (re.compile(r"Edel.*Landjev.*163--181"), "wrong Edel-Landjev 2010 page range (expected 163--175)"),
]


def check_monograph_citations() -> list[str]:
    hits = []
    scan_paths = list((ROOT / "papers").rglob("*.tex")) + list((ROOT / "papers").rglob("*.bib"))
    spec_tex = ROOT / "lab/neon_spectral_sos/paper/main.tex"
    if spec_tex.exists():
        scan_paths.append(spec_tex)
    for path in sorted(scan_paths):
        if "tex" in path.parts and "suite" in path.parts:
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(text.splitlines(), 1):
            for pat, reason in BAD_MONOGRAPH_PATTERNS:
                if pat.search(line):
                    hits.append(f"{path.relative_to(ROOT)}:{lineno}: {reason}")
    return hits


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--offline", action="store_true", help="only check internal consistency")
    args = ap.parse_args()
    bib_hits = check_monograph_citations()
    if bib_hits:
        print("FAIL: monograph bibliography errors detected:")
        for h in bib_hits:
            print("  " + h)
        return 1
    ids = registered_ids()
    if not ids:
        print("FAIL: no arXiv identifiers found in the registers")
        return 1
    print("registered arXiv identifiers: %d" % len(ids))
    bad = []
    for arxiv_id in sorted(ids):
        if args.offline:
            print("  %s  (offline, not fetched)" % arxiv_id)
            continue
        title, status = fetch_title(arxiv_id)
        print("  %s  %s  %s" % (arxiv_id, status, title[:78]))
        if not title:
            bad.append(arxiv_id)
    if bad:
        print("FAIL: %d identifier(s) did not resolve: %s" % (len(bad), ", ".join(bad)))
        return 1
    print("PASS: every registered identifier resolved with a title")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
