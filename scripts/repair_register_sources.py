#!/usr/bin/env python3
"""Repair the generated-register sources and append the three GA rows promised by a3d5709."""
from __future__ import annotations

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
path = ROOT / "google-ai-search" / "FINDINGS.tsv"
rows = list(csv.DictReader(path.open(encoding="utf-8", newline=""), delimiter="\t"))
fields = ["id", "class", "zone", "finding", "evidence", "next", "status", "label"]
by_id = {r["id"]: r for r in rows}

by_id["GA06"].update({
    "class": "error",
    "finding": "The integer-dimension ripple psi(sqrt(log N)) is refuted: rounding the optimal Behrend dimension to an integer costs at most 0.102/sqrt(ln N) -> 0, so it cannot supply a bounded log-periodic correction.",
    "evidence": "GR97/98 (seats/grok-google-ai-findings.tsv); Neon NT04; grok-dossier/google-ai-verify",
    "next": "keep as a cautionary example; do not carry as a live lead",
    "status": "refuted",
    "label": "derived",
})
by_id["GA13"].update({
    "finding": "Google idea #6 (twin sets): the dump requires disjoint A, B of equal size m; then r_3(floor(N/2)) <= m(N) <= r_3(N), so its Behrend-growth question is answered. The A=B reading gives 2 r_3(N) and is not the dump's definition; the computed N=24 value 16 vs 2r_3=20 stands.",
    "evidence": "dump L1645-1656; GR103; lab/out/experiments_b.json E2b",
    "next": "state disjointness; study the exact finite values",
    "label": "derived",
})

new_rows = [
    {
        "id": "GA22", "class": "concern", "zone": "Creepy",
        "finding": "Entropy extended to N=60 (Neon4 Rust entropy_sat): I3(57)=5,786,237,222; I3(58)=7,797,127,824; I3(59)=10,479,056,060; I3(60)=14,052,658,778. The ratio log2 I3/r3 oscillates in [1.73,1.81] with no trend to 1. Log-concavity of the independence polynomial FAILS at N=58 and N=59 (index 18: c18^2 < c17 c19); it holds for N<=56 and at N=60. Single implementation, not replayed.",
        "evidence": "lab/out/entropy_57_60.jsonl; lab/EXPERIMENTS_2026-11-30.md E6",
        "next": "independent replay of the coefficient vector at N=58,59",
        "status": "open", "label": "computer-assisted",
    },
    {
        "id": "GA23", "class": "concern", "zone": "Uncanny Valley",
        "finding": "Mixed-radix search (types (4,2),(6,3),(8,4),(10,5); d<=12; 1,778 instances): best c per decade 1.749 (1e3), 2.032 (1e6), 2.193 (1e9, below EHPS 2.219), 2.236 (1e10, above), 2.328 (1e12). The finite-size crossing repeats, so it is not evidence that these families beat the sphere asymptotically.",
        "evidence": "lab/out/mixed_radix.json; lab/EXPERIMENTS_2026-11-30.md E7; GA20",
        "next": "compare at equal N with the exact Behrend sphere, not the asymptotic constant",
        "status": "open", "label": "computer-assisted",
    },
    {
        "id": "GA24", "class": "gap", "zone": "Unknown",
        "finding": "r3(212) MILP (all 3-AP plus window constraints; HiGHS; 600 s): time limit, incumbent 37, dual bound 44, gap 18.9%. It re-derives the trivial upper bound but does not decide 43 vs 44; the exact value stays r3(212) in {43,44}.",
        "evidence": "lab/out/r3_212_milp.json; lab/EXPERIMENTS_2026-11-30.md E8",
        "next": "warm-start from a 43-witness plus Ergezer witness-splitting/endpoint forcing",
        "status": "open", "label": "computer-assisted",
    },
]
rows.extend(new_rows)

with path.open("w", encoding="utf-8", newline="") as f:
    w = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
print(f"google-ai-search/FINDINGS.tsv: {len(rows)} rows (GA22-GA24 appended, GA06/GA13 repaired)")
