#!/usr/bin/env python3
"""Automated pre-claim novelty & prior-art gate for Erdős #142 Atlas (Grok Round-6 Move #2).

Checks registers and markdown docs against known published/OEIS prior-art boundaries so no seat
accidentally labels a previously published value or theorem as a "first" or "new" discovery.

Prior-art boundaries encoded from verified primary sources:
  - Raff & Zeilberger (2009), arXiv:0907.2831v2:
      beta_3(D) for D <= 17, beta_4(D) for D <= 8, beta_5(D) for D <= 5, beta_6(D) for D <= 5
  - OEIS A003002-A003005: r_3(<=211), r_4(<=142), r_5(<=115), r_6(<=147)
  - OEIS A051013: I_3(N) for N <= 80
  - OEIS A262347: extremizer counts c_{N, r_3(N)} for N <= 140
  - OEIS A304884: cyclic cap_3(Z_n) for n <= 79
  - Csajbók & Nagy (2024/2025), arXiv:2401.06283 / JCTA 215, Thm 4.13: s_3(N) = Theta(sqrt(N))
  - Davis, Entringer, Graham & Simmons (1977), Acta Arith. 34: monotone 3-AP-free permutations exist for all N
  - Sanjeeb Dash (2001): LS+ / PSD N/2 lower bound on H_3(N)
  - Behrend (1946), EHPS (2024, 2.220039), 555tery (2026, 2.219010)
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

PRIOR_ART_RULES = [
    {
        "id": "PA01_RZ2009_BETA3",
        "source": "Raff-Zeilberger 2009 (arXiv:0907.2831v2): beta_3(D) published through D=17",
        "claim_re": re.compile(r"(first|new|past the published|extends).{0,80}(beta_?3|β_?3)\s*\(\s*(1[2-7]|[1-9])\b", re.I),
        "allow_re": re.compile(r"Raff|Zeilberger|0907\.2831|E01|prior|known|already|wrong", re.I),
    },
    {
        "id": "PA02_RZ2009_BETA4",
        "source": "Raff-Zeilberger 2009 (arXiv:0907.2831v2): beta_4(D) published through D=8",
        "claim_re": re.compile(r"(first|new|past the published|extends).{0,80}(beta_?4|β_?4)\s*\(\s*[1-8]\b", re.I),
        "allow_re": re.compile(r"Raff|Zeilberger|0907\.2831|E01|prior|known|already|wrong", re.I),
    },
    {
        "id": "PA03_RZ2009_BETA6",
        "source": "Raff-Zeilberger 2009 (arXiv:0907.2831v2, p. 2): beta_6(5) = 22/30",
        "claim_re": re.compile(r"(first|new|past the published|extends).{0,80}(beta_?6|β_?6|β₆)\s*\(\s*[1-5]\b", re.I),
        "allow_re": re.compile(r"Raff|Zeilberger|\bRZ ?2009\b|0907\.2831|E01|prior|known|already|wrong", re.I),
    },
    {
        "id": "PA04_OEIS_A051013",
        "source": "OEIS A051013 already gives I_3(N) through N=80",
        "claim_re": re.compile(r"(extends|new record|first).{0,60}I_?3\s*\(\s*([1-7]?\d|80)\s*\)", re.I),
        "allow_re": re.compile(r"A051013|E02|matches OEIS|already|prior|log-concav|wrong|false", re.I),
    },
    {
        "id": "PA05_OEIS_A262347",
        "source": "OEIS A262347 already gives extremizer counts through N=140",
        "claim_re": re.compile(r"extends.{0,40}A262347.{0,40}(1[0-3]\d|[1-9]?\d)\b", re.I),
        "allow_re": re.compile(r"E04|false|already|140|wrong", re.I),
    },
    {
        "id": "PA06_OEIS_A304884",
        "source": "OEIS A304884 already gives cap_3(Z_n) through n=79",
        "claim_re": re.compile(r"(new exact|extends).{0,50}cap_?3\s*\(\s*Z_?([1-7]?\d)\s*\)", re.I),
        "allow_re": re.compile(r"A304884|E03|already|known|prior|wrong", re.I),
    },
    {
        "id": "PA07_CSAJBOK_NAGY_S3",
        "source": "Csajbók-Nagy 2024/2025 (arXiv:2401.06283, Thm 4.13) already proved s_3(N) = Theta(sqrt(N))",
        "claim_re": re.compile(r"(new theorem|first proof|exact.*resolution of opposite).{0,90}s_?3|opposite.{0,40}Theta\s*\(\s*\\?sqrt", re.I),
        "allow_re": re.compile(r"Csajb|2401\.06283|formaliz|E05|known|prior", re.I),
    },
    {
        "id": "PA08_DEGS1977_PERM",
        "source": "Davis-Entringer-Graham-Simmons (1977) already proved monotone 3-AP-free permutations exist for all N",
        "claim_re": re.compile(r"(completely unstudied|new object|first).{0,80}(monotone.{0,20}3-?AP|r_?k\^?\{?perm\}?)", re.I),
        "allow_re": re.compile(r"Davis|Entringer|DEGS|1977|GR104|prior|not new|classical", re.I),
    },
    {
        "id": "PA09_555TERY_ATTRIBUTION",
        "source": "2.219010 is 555tery (2026); EHPS (2024) is 2.220039",
        "claim_re": re.compile(r"EHPS.{0,30}2\.2190?1?0?", re.I),
        "allow_re": re.compile(r"555tery|E10|C13|should be|instead of|not EHPS|wrong", re.I),
    },
]

DEFAULT_TARGETS = [
    "FINDINGS.tsv",
    "BOUND_ZOO.csv",
    "ATLAS.md",
    "MEGA_REPORT.md",
    "neon4-dossier/CLAIMS.md",
]


def scan_file(path: Path) -> list[dict]:
    hits = []
    if not path.exists():
        return hits
    for lineno, line in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
        for rule in PRIOR_ART_RULES:
            if rule["claim_re"].search(line) and not rule["allow_re"].search(line):
                hits.append({
                    "file": path.relative_to(ROOT).as_posix(),
                    "line": lineno,
                    "rule": rule["id"],
                    "source": rule["source"],
                    "excerpt": line[:180],
                })
    return hits


def main() -> int:
    ap = argparse.ArgumentParser(description="Run prior-art / novelty check against Erdős #142 registers and docs.")
    ap.add_argument("files", nargs="*", help="Files relative to repo root (default: core registers & reports)")
    ap.add_argument("--json", dest="json_out", help="Optional path to write JSON report")
    ap.add_argument("--strict", action="store_true", help="Exit 1 if any unattributed prior-art overlap is found")
    args = ap.parse_args()

    targets = [ROOT / f for f in (args.files or DEFAULT_TARGETS)]
    all_hits = []
    for t in targets:
        all_hits.extend(scan_file(t))

    summary = {
        "files_scanned": [t.relative_to(ROOT).as_posix() for t in targets if t.exists()],
        "rules_checked": len(PRIOR_ART_RULES),
        "hit_count": len(all_hits),
        "hits": all_hits,
    }
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(f"Novelty gate: scanned {len(summary['files_scanned'])} files across {len(PRIOR_ART_RULES)} prior-art rules -> {len(all_hits)} flagged lines.")
    for h in all_hits:
        print(f"  [{h['rule']}] {h['file']}:{h['line']} — {h['source']}")
        print(f"      {h['excerpt']}")

    if args.strict and all_hits:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
