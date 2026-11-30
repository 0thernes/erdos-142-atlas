#!/usr/bin/env python3
"""Register the strict-prefix extension: exact beta_3(28..38) and the D=39 interval."""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
g = ROOT / "scripts" / "gen_tables.py"
t = g.read_text(encoding="utf-8")

anchor_bound = '    ("ASB10", "beta_3([27])", "beta_3([27]) = 2/7 exactly, with two maximizing period-28 orbits", "Astra 2026-12-01 (strict-prefix theorem; two independent checkers)", "exact", "all sequences; the 2/7 lower bound is attained and the strict-prefix upper bound closes the interval", "computer-assisted", "lab/astra_cyclic27/README.md; lab/astra_cyclic27/strict_prefix.py; lab/astra_cyclic27/orbits.py"),'
new_bounds = anchor_bound + '''
    ("ASB11", "beta_3(28)", "8/29", "Astra 2026-12-01 (strict prefix)", "exact", "periodic witness 11000000000000000110110000110; 45,380 states, 45,380 inequalities", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; receipt.tsv"),
    ("ASB12", "beta_3(29..36)", "10/37", "Astra 2026-12-01 (strict prefix)", "exact", "periodic witness of period 37; 84,848-84,914 states per cutoff", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; receipt.tsv"),
    ("ASB13", "beta_3(37..38)", "10/39", "Astra 2026-12-01 (strict prefix)", "exact", "periodic witness of period 39; 426,213 states, 426,212 inequalities", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; receipt.tsv"),
    ("ASB14", "beta_3(39)", "3/13 <= beta_3(39) <= 61/250", "Astra 2026-12-01 (strict prefix)", "two-sided", "width 43/3250; the 61/250 run checked 1,813,497 inequalities on 1,813,461 histories; the 17/70 trial hit LIMIT", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; receipt.tsv"),'''
assert anchor_bound in t
t = t.replace(anchor_bound, new_bounds)

anchor_find = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
ax11 = '''add("AX11", "problem", "Weird", "The strict-prefix method extends the exact cutoff ladder: beta_3(28)=8/29; beta_3(29..36)=10/37; beta_3(37)=beta_3(38)=10/39; and 3/13 <= beta_3(39) <= 61/250 (width 43/3250). Each exact rung has a periodic witness and an upper certificate; the D=39 run checked 1,813,497 inequalities on 1,813,461 histories. The method bypasses the raw De Bruijn memory wall (AX10). Priority is unverified; D=39 is not exact.", "lab/astra_prefix_crosscheck/README.md; lab/astra_prefix_crosscheck/check.cpp; lab/astra_prefix_crosscheck/receipt.tsv", "close D=39; push to D=40+; independent replay", "open", "computer-assisted")

'''
if "AX11" not in t:
    assert anchor_find in t
    t = t.replace(anchor_find, ax11 + anchor_find)

# AX10 now points at the prefix extension.
old_ax10_next = '"use the estimate for any D=28+ run; the strict prefix is cheaper"'
new_ax10_next = '"use the estimate for a raw D=28+ run; the strict-prefix method bypasses it and reaches D=38 (AX11)"'
assert old_ax10_next in t
t = t.replace(old_ax10_next, new_ax10_next)

g.write_text(t, encoding="utf-8")
print("ASB11-ASB14 and AX11 added; AX10 cross-linked")
