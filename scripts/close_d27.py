#!/usr/bin/env python3
"""Close beta_3(27): exact 2/7 by the strict-prefix theorem (Astra, 2026-12-01)."""
from __future__ import annotations

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# --- 1. gen_tables.py bound and finding rows ---------------------------------
g = ROOT / "scripts" / "gen_tables.py"
t = g.read_text(encoding="utf-8")

old_asb10 = '    ("ASB10", "beta_3([27])", "2/7 <= beta_3([27]) <= 517/1746 < 8/27", "Codex atlas 2026", "two-sided", "all sequences; quantitative strict drop", "computer-assisted", "lab/astra_step27/README.md; lab/astra_step27_lower/README.md"),'
new_asb10 = '    ("ASB10", "beta_3([27])", "beta_3([27]) = 2/7 exactly, with two maximizing period-28 orbits", "Astra 2026-12-01 (strict-prefix theorem; two independent checkers)", "exact", "all sequences; the 2/7 lower bound is attained and the strict-prefix upper bound closes the interval", "computer-assisted", "lab/astra_cyclic27/README.md; lab/astra_cyclic27/strict_prefix.py; lab/astra_cyclic27/orbits.py"),'
assert old_asb10 in t
t = t.replace(old_asb10, new_asb10)

old_as19 = 'add("AS19","gap","Unknown","Cutoff 27 has 2/7 <= beta_3([27]) <= 517/1746, strictly below the 8/27 plateau.",sparse_note+" A7; lab/astra_step27/README.md","exact value undetermined","open","computer-assisted")'
new_as19 = 'add("AS19","gap","Unknown","Cutoff 27 has beta_3([27]) = 2/7 exactly, strictly below the 8/27 plateau. The earlier interval 2/7 <= beta_3([27]) <= 517/1746 is closed by the strict-prefix upper bound.",sparse_note+" A7; lab/astra_cyclic27/README.md","the exact value is proved; classify the two orbits (AX06)","fixed","computer-assisted")'
assert old_as19 in t
t = t.replace(old_as19, new_as19)

old_aml2 = 'add("AML2", "gap", "Weird", "Conditioned markers give beta_3([19] union {21,27}) <= 384/1321. The exact consecutive cutoff-27 density stays between 2/7 and 384/1321.", "lab/astra_multilag/README.md", "gap 46/9247", "open", "computer-assisted")'
new_aml2 = 'add("AML2", "gap", "Weird", "Conditioned markers give beta_3([19] union {21,27}) <= 384/1321, a bound on that restricted step set. The exact consecutive cutoff-27 density is 2/7 (Astra strict prefix, 2026-12-01), so the full-cutoff gap is closed.", "lab/astra_multilag/README.md; lab/astra_cyclic27/README.md", "keep the restricted-step bound distinct from the full-cutoff value", "fixed", "computer-assisted")'
assert old_aml2 in t
t = t.replace(old_aml2, new_aml2)

anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
ax06 = '''add("AX06", "gap", "Weird", "beta_3(27) = 2/7 exactly: every legal word on steps 1..27 has 7|w|_1 - 2|w| <= 30, and the period-28 word with occupied residues {0,1,3,4,9,10,12,13} attains density 2/7. The two maximizing period-28 orbits are 0000000000000011011000011011 and 0000010001100010000010100101; multiplication by 23 mod 28 relates them, and every maximizing shift-invariant measure is a convex combination of their uniform measures.", "lab/astra_cyclic27/README.md; strict_prefix.py (79,685 words, level 63 empty, max score 30, hash d6085559b48b54dbf7773c01fbd529e3baa638af632d00caa644788805093e73); orbits.py (2,218 vertices, 1,693 edges, 56-cycle core, hash 00c987f38adcc8c3eb41f9cbd560381c75e90fc206eefa76ee1c5dab1d08f813)", "historical priority of the cutoff value and the orbit classification is unverified", "fixed", "computer-assisted")

'''
if "AX06" not in t:
    assert anchor in t
    t = t.replace(anchor, ax06 + anchor)
g.write_text(t, encoding="utf-8")
print("gen_tables.py: ASB10, AS19, AML2 updated; AX06 added")

# --- 2. GA21 in the Google-AI source TSV -------------------------------------
p = ROOT / "google-ai-search" / "FINDINGS.tsv"
rows = list(csv.DictReader(p.open(encoding="utf-8", newline=""), delimiter="\t"))
fields = ["id", "class", "zone", "finding", "evidence", "next", "status", "label"]
for r in rows:
    if r["id"] == "GA21":
        r["finding"] = ("D=27 exact beta via Neon4 Rust failed three times (two 8 GB allocations, one 4 GB), "
                        "but the exact value was then proved by Astra's strict-prefix theorem: beta_3(27) = 2/7, "
                        "with two maximizing period-28 orbits. The Rust run is no longer needed.")
        r["evidence"] = ("lab/out/beta3_D27_attempts.md; lab/astra_cyclic27/README.md; "
                         "lab/astra_cyclic27/strict_prefix.py; lab/astra_cyclic27/orbits.py")
        r["next"] = "historical priority of the cutoff value and orbit classification"
        r["status"] = "fixed"
with p.open("w", encoding="utf-8", newline="") as f:
    w = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
print("GA21 closed")

# --- 3. beta_decay.py: D=27 exact ------------------------------------------
b = ROOT / "lab" / "beta_decay.py"
s = b.read_text(encoding="utf-8")
s = s.replace("beta[27] = Fraction(384, 1321)  # certified upper bound; lower 2/7\nbeta_lower_27 = Fraction(2, 7)",
              "beta[27] = Fraction(2, 7)  # exact (Astra strict-prefix theorem, 2026-12-01)")
s = s.replace('fit_rows = [r for r in rows if 2 <= r["D"] <= 26]',
              'fit_rows = [r for r in rows if 2 <= r["D"] <= 27]')
s = s.replace('"beta27_upper": str(beta[27]), "beta27_lower": str(beta_lower_27),\n       "note": "D=19..26 is the exact 8/27 plateau; D=27 uses the certified upper bound 384/1321 (lower 2/7)."',
              '"beta27": str(beta[27]),\n       "note": "D=19..26 is the exact 8/27 plateau; D=27 is exact 2/7 (Astra strict prefix, 2026-12-01)."')
s = s.replace('"Exact values D=1..18 (canonical certificates), D=19..26 = 8/27 (Neon4/Astra), D=27 upper 384/1321 (lower 2/7).",',
              '"Exact values D=1..18 (canonical certificates), D=19..26 = 8/27 (Neon4/Astra), D=27 = 2/7 (Astra strict prefix, 2026-12-01).",')
s = s.replace('        bstr = f"≤ {r[\'beta\']}" if r["D"] == 27 else r["beta"]',
              '        bstr = r["beta"]')
s = s.replace('"## Fits over D=2..26"', '"## Fits over D=2..27"')
s = s.replace("Three one-parameter fits on D=2..26", "Three one-parameter fits on D=2..27")
s = s.replace("There are 9 strict drops and 10 plateaus in D=1..27", "There are 10 strict drops and 10 plateaus in D=1..27")
s = s.replace("the plateau transitions at D=13 (6/19 from 56/177, 0.19%) and D=19 (8/27 from 6/19, 6.2%) are much smaller.",
              "the plateau transitions at D=13 (6/19 from 56/177, 0.19%), D=19 (8/27 from 6/19, 6.2%) and D=27 (2/7 from 8/27, 3.7%) are much smaller.")
s = s.replace("the D=27 upper bound is a bound, not a value. Measuring the decay needs D substantially beyond 27 and a lower bound of comparable quality — #1 is the prerequisite, not a separate item.",
              "D=27 is now exact (2/7), which closes the last rung but does not by itself measure the rate; D substantially beyond 27 is still the prerequisite.")
b.write_text(s, encoding="utf-8")
print("beta_decay.py updated")
