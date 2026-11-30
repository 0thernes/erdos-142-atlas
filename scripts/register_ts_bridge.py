#!/usr/bin/env python3
"""Register the Neon tsotchke-bridge results: D=39 -> 4/17, N=63..65 log-concavity,
five-kernel Lean audit, Eshkol exact-AD variational audit, Moonlab/QGT/MBL probe."""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
g = ROOT / "scripts" / "gen_tables.py"
t = g.read_text(encoding="utf-8")

# ASB14: tighten D=39.
old = '("ASB14", "beta_3(39)", "3/13 <= beta_3(39) <= 61/250", "Astra 2026-12-01 (strict prefix)", "two-sided", "width 43/3250; the 61/250 run checked 1,813,497 inequalities on 1,813,461 histories; the 17/70 trial hit LIMIT", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; receipt.tsv"),'
new = '("ASB14", "beta_3(39)", "3/13 <= beta_3(39) <= 4/17", "Astra strict prefix + Neon tsotchke bridge 2026-12-01", "two-sided", "width 1/221; five tightening steps 61/250 -> 17/70 -> 6/25 -> 5/21 -> 19/80 -> 4/17; the 4/17 run verified 5,926,046 inequalities; 7/30 hit the 7M-state limit", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; neon4-dossier/tsotchke-bridge/results/beta3_D39_4_over_17_receipt.tsv"),'
assert old in t
t = t.replace(old, new)

# AX11: update D=39 and evidence.
old11 = 'and 3/13 <= beta_3(39) <= 61/250 (width 43/3250). Each exact rung has a periodic witness and an upper certificate; the D=39 run checked 1,813,497 inequalities on 1,813,461 histories. The method bypasses the raw De Bruijn memory wall (AX10). Priority is unverified; D=39 is not exact.'
new11 = 'and 3/13 <= beta_3(39) <= 4/17 (width 1/221, tightened from 61/250 in five steps). Each exact rung has a periodic witness and an upper certificate; the 4/17 run verified 5,926,046 inequalities. The method bypasses the raw De Bruijn memory wall (AX10). Priority is unverified; D=39 is not exact.'
assert old11 in t
t = t.replace(old11, new11)
old_ev = 'lab/astra_prefix_density/check.py --verify (Python); lab/astra_prefix_crosscheck/check.cpp (C++); lab/astra_prefix_crosscheck/receipt.tsv'
new_ev = 'lab/astra_prefix_density/check.py --verify (Python); lab/astra_prefix_crosscheck/check.cpp (C++); neon4-dossier/tsotchke-bridge/results/beta3_D39_4_over_17_receipt.tsv'
assert old_ev in t
t = t.replace(old_ev, new_ev)

# New AX13-AX16.
anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
block = '''add("AX13", "blindspot", "Creepy", "The log-concavity failure of the 3-AP-free independence polynomial recurs at the next crystalline jump: at N=63 (r3 jumps 19->20), c_{r-2}=33,485, c_{r-1}=162, c_r=2, ratio 0.3919; N=64 ratio 0.4799; N=65 ratio 0.7323; N=66 passes. The failure window widens 0 (N<=57) -> 2 (58..59) -> 3 (63..65). The mechanism is a rigid 2-crystal shell pinching the sub-extremal coefficient. Single C++20 implementation; independent second-solver replay recommended.", "neon4-dossier/tsotchke-bridge/tail_logconcavity_probe.cpp; neon4-dossier/tsotchke-bridge/results/tail_logconcavity_58_66.csv; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md TS-1", "independent replay of N=61..65; test unimodality", "open", "computer-assisted")
add("AX14", "gap", "Meta", "Five-kernel Lean audit of Neon4Erdos142: all 40 audited theorems pass lake build --wfail, VerifyAxioms, leanchecker --fresh, leanchecker-paranoid --fresh, leanexport (18,560,493 bytes), con-leche (3,043 decls), con-ron (3,043 decls) and nanoda (3,307 decls, one pretty-printer warning); 0 sorry, 0 custom axioms, 0 native_decide, 29/40 zero Classical.choice; NegativeTamperTest rejected with exit 1.", "neon4-dossier/tsotchke-bridge/results/neon4_six_kernel_audit.txt; neon4-dossier/tsotchke-bridge/verify_neon4_six_kernels.py; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md TS-2", "keep the six-run audit in CI; extend to the fenced drafts", "fixed", "proof-checked")
add("AX15", "problem", "Uncanny Valley", "Eshkol exact-AD variational audit: at L=ln N=10,000 the Behrend dimension d*=169.86436, the AD derivative is 1.11e-16, and the second-order AD recovers the ripple coefficient 0.1020148/sqrt(ln N) -> 0 (GR97/NT04). On 1D Gaussian-tilted digits the uniform measure is the unique strict local minimum (grad 0, Hessian +357); at finite d=20 the optimum is a tiny tilt beta*=0.0024525 with objective 0.99575 -> 0.99473. Beating Behrend's 2.354820 requires 2D/4D geometric blocks (EHPS 2.220039, 555tery 2.219010), not 1D digit tilting.", "neon4-dossier/tsotchke-bridge/eshkol_behrend_variational.esk; neon4-dossier/tsotchke-bridge/results/eshkol_behrend_variational.txt; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md TS-3", "extend the exact-AD audit to 2D/4D blocks", "open", "computer-assisted")
add("AX16", "concern", "Bizarre", "Moonlab/QGTL/MBL probe of H_3AP(N): half-chain entanglement of the extremizer state oscillates from 0 bits (product, N=5,14) through 1 bit (GHZ, N=4,9,20,24,26) to 5.07 bits (N=23, Schmidt rank 65); the Pal-Huse ratio approaches the GOE value 0.5307 (0.5333 at N=9, 0.5183 at N=10, 0.5366 at N=11), not MBL/Poisson; the Fubini-Study susceptibility peaks at N=9,11,12 (g_ss=28.83,22.67,21.40). This is an empirical spectral probe, not a theorem about r3(N).", "neon4-dossier/tsotchke-bridge/moonlab_qgt_mbl_3ap.py; neon4-dossier/tsotchke-bridge/results/moonlab_qgt_mbl_3ap.json; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md TS-4", "extend N; test the GOE ratio and entanglement scaling", "open", "computer-assisted")

'''
if "AX13" not in t:
    assert anchor in t
    t = t.replace(anchor, block + anchor)

g.write_text(t, encoding="utf-8")
print("AX13-AX16 added; AX11/ASB14 tightened to 4/17")
