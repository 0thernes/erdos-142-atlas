#!/usr/bin/env python3
"""Register the five Astra lab results that landed on 2026-12-01, and cross-link GA22."""
from __future__ import annotations

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# 1. GA22 cross-reference in the Google-AI source.
p = ROOT / "google-ai-search" / "FINDINGS.tsv"
rows = list(csv.DictReader(p.open(encoding="utf-8", newline=""), delimiter="\t"))
fields = ["id", "class", "zone", "finding", "evidence", "next", "status", "label"]
for r in rows:
    if r["id"] == "GA22":
        r["evidence"] = ("lab/out/entropy_57_60.jsonl; lab/astra_entropy_tail (independent C++ replay, "
                          "c17/c18/c19 at N=58,59); lab/EXPERIMENTS_2026-11-30.md E6")
        r["next"] = "test unimodality; extend the coefficient tail"
with p.open("w", encoding="utf-8", newline="") as f:
    w = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
print("GA22 cross-linked")

# 2. AX01-AX05 in the generator.
g = ROOT / "scripts" / "gen_tables.py"
txt = g.read_text(encoding="utf-8")
anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
block = '''# --- Astra lab results landed 2026-12-01 (entropy tail, PSD cut, packing, Lasserre2, golden ratio) ---
add("AX01", "blindspot", "Creepy", "Independent C++ replay of the N=58,59 log-concavity failure (Astra astra_entropy_tail): at N=58, c17=34,226, c18=187, c19=2, so c18^2=34,969 < c17 c19=68,452; at N=59, c17=85,112, c18=500, c19=4, so 250,000 < 340,448. No sets of size >=20. This refutes universal log-concavity for the 3-AP-free independence polynomial; it does not decide unimodality.", "lab/astra_entropy_tail/README.md; count.cpp SHA-256 27258eced5ac9f038a5a8dd36e7ebda51e10ade5c0f55a9f121160ffe9da32b2; result.txt digest 1fbb9c9375a67c79c77fdb15a06306a5e38788b4ae4f31f2615bf86301e00f4a", "test unimodality; extend the coefficient tail", "open", "computer-assisted")
add("AX02", "gap", "Uncanny Valley", "Center-weighted PSD cut at 15 sites: 25/3 <= G(15) <= 433/51, interval width 8/51 (previous width 1/2). The upper certificate uses 114 positive multipliers over 120 columns (certificate SHA-256 017e875fd5544800465fa71528bb9d73a6cf07e0300331d90a4cee987f138a0a); a modular construction gives G(N) >= N/2 + N/(2q), q the least odd integer > floor((N-1)/2), hence liminf (G(N)-N/2) >= 1, refining the uniform (N+1)/2 bound. The upper window remains N/2+O(sqrt N) and the density still tends to 1/2.", "lab/astra_psd_cut/README.md; lab/astra_psd_cut/verify.py (runtime replay 2026-12-01)", "push the upper certificate past N=15; check historical priority", "open", "computer-assisted")
add("AX03", "conflict", "Weird", "Balanced two-colour packing census (Astra astra_packing; all k=3..5, N=1..16; 3,667 maximizer/window combinations): at N=16, k=3 has max_red=8, 14 optimal red sets, least_best_blue=5, two-colour max union=14; k=4 has 10/45/5/16; k=5 has 13/4/3/16. The balanced maxima for the dump's #24 and #6 first differ at N=6 (3 vs 2), so the two formulations are not the same finite object.", "lab/astra_packing/expected.txt; lab/astra_packing/check.py (runtime replay 2026-12-01)", "identify which formulation the dump intends; extend N", "open", "computer-assisted")
add("AX04", "gap", "Unknown", "Degree-four (order-two) Boolean moment upper bounds (Astra astra_lasserre2): N=17 upper 40007124496144471/5000000000000000 = 8.0014249 (per site 0.470672) against exact r3(17)=8; N=19 upper 41311698349313621/5000000000000000 = 8.2623397 (per site 0.434860) against exact r3(19)=8. The N=17 certificate is within 0.0015 of the integral optimum; neither bound decides the asymptotic density.", "lab/astra_lasserre2/block.json and block19.json; lab/astra_lasserre2/check.py (runtime replay 2026-12-01)", "tile the 19-site block into a global bound; test the 1/2 barrier", "open", "computer-assisted")
add("AX05", "conflict", "Bizarre", "The two golden-ratio predicates in the dump (object 19) define distinct hypergraphs: the floor-offset model forbids (1,3,4) and allows (1,3,6), while the tolerance-one model does the opposite; they first differ at N=4 (floor-offset optimum 2, tolerance optimum 3). At N=32 the floor-offset maximum is 10 (one set) and the tolerance maximum 11 (133 sets). Neither asymptotic density is determined.", "lab/astra_transcript_models/README.md; golden_ratio.tsv; check.py (runtime replay 2026-12-01)", "state which predicate the dump intends; study both asymptotics", "open", "computer-assisted")

'''
if "AX01" not in txt:
    assert anchor in txt
    txt = txt.replace(anchor, block + anchor)
    g.write_text(txt, encoding="utf-8")
    print("AX01-AX05 inserted")
else:
    print("AX rows already present")
