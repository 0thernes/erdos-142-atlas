#!/usr/bin/env python3
"""Register the phase-3 lane results: opposite-regime correction, complement census, SA_R2 limit."""
from __future__ import annotations

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
g = ROOT / "scripts" / "gen_tables.py"
t = g.read_text(encoding="utf-8")

anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
block = '''add("ABDY1", "error", "Illogical", "The one-deletion reading of the opposite regime is false at the boundary: at N=7,k=4 the step-one intervals share site 4, but the progression 1,3,5,7 misses it, so two deletions are necessary. Exact values for 1<=N<=2k: r_k(N)=N for N<k; N-1 for k<=N<=2k-2 (2k-N maximizers); N-1 for N=2k-1 with k odd (1 maximizer); N-2 for N=2k-1 with k=2m (3m(m+1)/2 maximizers); N-2 for N=2k (ceil(k/2)^2 maximizers). This replaces the earlier 'k>=ceil((N+1)/2) => N-1' claim at the boundary.", "seats/astra-short-intervals.md; lab/astra_boundary/check.py (2,544 interval/length pairs, 99 stored values)", "keep the boundary table separate from the clean interior theorem", "fixed", "computer-assisted")
add("ACMP1", "problem", "Weird", "The complement of a maximum 3-AP-free set can contain different numbers of ordinary triples at the same N: at N=7, the maximizer {1,2,4,5} has 0 complement triples and {1,2,6,7} has 1; at N=39 the range is 102..118 over 307 maximizers, and at N=40 it is 110..113 over 20. The identity T(A^c)=T-sum_{v in A}d(v)+sum_{{u,v} in A}d(u,v) explains the variation; the asymptotic finer-scale variation is open.", "lab/astra_complement/README.md; lab/astra_complement/census.tsv; lab/astra_complement/count.py --verify", "extend the census; study the asymptotic variation", "open", "computer-assisted")
add("AX12", "problem", "Uncanny Valley", "The round-2 Sherali-Adams bound transfers to the limit: subadditivity plus Fekete gives lim SA_R2(N)/N = inf_n SA_R2(n)/n <= 22829073/47500000 = 0.4806121 < 1/2, and the 19-block saving makes SA_R2(N) < N/2 for every N>=57. This yields the five-tier hierarchy LP1=2/3 > SA_R1=4/7 > SoS2=1/2 > SA_R2<=0.480612 > SoS4<=0.434860 >> r3=o(N). Pure linear level-2 SA breaks Dash's 1/2 barrier without PSD; priority unverified.", "neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md; neon4-dossier/lab/verify_sa_round2_certs.py; lab/astra_lasserre2", "locate the exact all-N SA_R2 threshold; compare with SoS4 at N=20+", "open", "derived")

'''
if "ABDY1" not in t:
    assert anchor in t
    t = t.replace(anchor, block + anchor)

# AX11: add the Python verifier and the two-implementation status.
old = 'lab/astra_prefix_crosscheck/README.md; lab/astra_prefix_crosscheck/check.cpp; lab/astra_prefix_crosscheck/receipt.tsv'
new = 'lab/astra_prefix_density/check.py --verify (Python); lab/astra_prefix_crosscheck/check.cpp (C++); lab/astra_prefix_crosscheck/receipt.tsv'
assert old in t
t = t.replace(old, new)
# AX07: point at the limit row.
old2 = '"compute SA_R2 for N=18..24; locate the all-N threshold; compare with SoS4"'
new2 = '"compute SA_R2 for N=20..30; the limit and the 5-tier hierarchy are AX12"'
assert old2 in t
t = t.replace(old2, new2)

g.write_text(t, encoding="utf-8")
print("ABDY1, ACMP1, AX12 added; AX11/AX07 cross-linked")

# GA18 correction in the Google-AI source.
p = ROOT / "google-ai-search" / "FINDINGS.tsv"
rows = list(csv.DictReader(p.open(encoding="utf-8", newline=""), delimiter="\t"))
fields = ["id", "class", "zone", "finding", "evidence", "next", "status", "label"]
for r in rows:
    if r["id"] == "GA18":
        r["finding"] = ("The white-whale page says the opposite regime fractures into mod-2/mod-6 casework. "
                        "At the clean interior k<=N<=2k-2 the answer is N-1; at the boundary N=2k-1 with k even, "
                        "and at N=2k, it is N-2 (ABDY1), so the one-deletion theorem needs a boundary correction.")
        r["evidence"] = "seats/astra-short-intervals.md; lab/astra_boundary/check.py"
        r["next"] = "keep the boundary table separate from the interior theorem"
with p.open("w", encoding="utf-8", newline="") as f:
    w = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
print("GA18 corrected")
