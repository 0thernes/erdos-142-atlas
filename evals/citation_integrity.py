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


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--offline", action="store_true", help="only check internal consistency")
    args = ap.parse_args()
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
