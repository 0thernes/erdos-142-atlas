#!/usr/bin/env python3
"""Register the round-2 SA break, the Lean fence audit, and the novelty gate; fix B047."""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
g = ROOT / "scripts" / "gen_tables.py"
t = g.read_text(encoding="utf-8")

old_b047 = '    ("B047", "k=3", "r_3 exact to N=152 (C solver); max-set counts = OEIS A262347 to N=108", "opus track", "exact", "extends OEIS 211? no: 152 < 211; counts extend A262347", "reported", "erdos142-opus-computation/results"),'
new_b047 = '    ("B047", "k=3", "r_3 exact to N=152 (C solver); max-set counts agree with OEIS A262347 through N=108", "opus track", "exact", "r_3(<=152) is below the OEIS A003002 bound 211, so it is not an extension; the counts agree with A262347 through 108, and A262347 already reaches 140, so they are not an extension either (E04)", "reported", "erdos142-opus-computation/results"),'
assert old_b047 in t
t = t.replace(old_b047, new_b047)

anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
block = '''add("AX07", "problem", "Uncanny Valley", "Round-2 Sherali-Adams (all rows of degree <=2 on the 3-AP hypergraph) is the first linear relaxation to break the 1/2 density barrier: at N=16 the exact integer certificate gives SA_R2(16) <= 8000009/1000000 = 8.000009 (per site 0.50000056, still >=1/2); at N=17 it gives SA_R2(17) <= 20715833/2500000 = 8.2863332 (per site 0.48743136, strictly <1/2). The verifier is zero-float integer arithmetic; runtime replay 2026-12-01. The asymptotic density and the all-N threshold are open.", "neon4-dossier/lab/results/sa_round2_cert_N16.json; neon4-dossier/lab/results/sa_round2_cert_N17.json; neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half", "compute SA_R2 for N=18..24; locate the all-N threshold; compare with SoS4", "open", "computer-assisted")
add("AX08", "gap", "Meta", "Lean fence audit (scripts/lean_sorry_fence_audit.py): 33 Lean files; 22 in the proved tier with 193 theorems and 0 sorries; 7 fenced open/draft files with 22 sorries; 0 axioms, 0 admits, 0 native_decide; 0 violations. Every sorry is now inside a named fence, and the proved tier is sorry-free.", "scripts/lean_sorry_fence_audit.py (runtime output 2026-12-01); lean/ tree", "keep the fence list in CI; finish or retire the 7 drafts", "fixed", "verified")
add("NOV01", "issue", "Meta", "Novelty gate (scripts/novelty_check.py, 9 prior-art rules; 5 files scanned): 4 flagged lines. GA16 is a false positive (the line says 555tery's 2.219010, but the rule's allow-window misses it). B047 is a real E04 error (counts extend A262347 while A262347 reaches 140); fixed in the generator. Neon C17/C18 are priority-language flags against RZ 2009 and Csajbok-Nagy (E01/E05), left visible in the seat file. The gate exits 1 under --strict, as intended.", "docs/NOVELTY_CHECKLIST.md; scripts/novelty_check.py (runtime 2026-12-01)", "add the gate to CI; fix the GA16 allow-window false positive", "open", "verified")

'''
if "AX07" not in t:
    assert anchor in t
    t = t.replace(anchor, block + anchor)
g.write_text(t, encoding="utf-8")
print("AX07, AX08, NOV01 added; B047 corrected")
