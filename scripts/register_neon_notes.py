#!/usr/bin/env python3
"""Register the Neon memory analysis (AX10) and the density form of the ratio separation (AX09)."""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
g = ROOT / "scripts" / "gen_tables.py"
t = g.read_text(encoding="utf-8")
anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
block = '''add("AX09", "gap", "Unknown", "Conditional on Raghavan's 1/6 upper bound, the ratio separation has positive upper density: for every epsilon>0 there is a fixed j in {3..64} with upper density of {N: r_j(N)/r_{j+1}(N) <= epsilon} at least 1/62. With Kelley-Meka 1/12 the bound is 1/4094 and j<=4096; with Bloom-Sisask 1/9 it is 1/510 and j<=512. The argument is pigeonhole on the product r3/r_m; it gives neither a full limit nor a named j.", "neon4-dossier/notes/RATIO_SEPARATION_NOTE.md; lab/RATIO_NOTE.md; Raghavan arXiv 2603.27045", "identify j along a subsequence; ask Bloom/Raghavan about priority", "open", "derived")
add("AX10", "issue", "Unknown", "Raw De Bruijn memory wall at D=27: |V|=I3(54)=2,353,123,228 and |E|=I3(55)=3,183,508,708, so a dense CSR plus Bellman-Ford needs about 50.38 GB (46.92 GiB) and a hash-indexed Rust solver about 88 GB, not the 16-30 GB originally estimated. The 8 GB and 4 GB allocation failures are expected. Exact beta_3(27)=2/7 was then proved by the strict-prefix theorem, not by the memory-heavy solver.", "neon4-dossier/notes/BETA_DECAY_AND_D27_MEMORY_ANALYSIS.md; lab/out/beta3_D27_attempts.md; lab/astra_cyclic27/README.md", "use the estimate for any D=28+ run; the strict prefix is cheaper", "fixed", "derived")

'''
if "AX09" not in t:
    assert anchor in t
    t = t.replace(anchor, block + anchor)
g.write_text(t, encoding="utf-8")
print("AX09, AX10 added")

# Attempts log: replace the 16-30 GB claim with the exact estimate.
p = ROOT / "lab" / "out" / "beta3_D27_attempts.md"
s = p.read_text(encoding="utf-8")
s = s.replace("either way it did not finish. Exact D=27 needs ~16-30 GB contiguous or a lower-memory formulation.",
              "either way it did not finish. Neon's state-count analysis shows why: `|V|=I3(54)=2,353,123,228` and `|E|=I3(55)=3,183,508,708`, so a dense CSR + Bellman-Ford needs ~50.38 GB (46.92 GiB) and a hash-indexed solver ~88 GB. The 16-30 GB estimate was too low. Exact D=27 was eventually proved as 2/7 by Astra's strict-prefix theorem (`lab/astra_cyclic27/`), not by this solver.")
p.write_text(s, encoding="utf-8")
print("attempts log updated")
