from pathlib import Path

# --- gen_tables.py -----------------------------------------------------------
p = Path("scripts/gen_tables.py")
t = p.read_text(encoding="utf-8")

old_asb14 = '    ("ASB14", "beta_3(39)", "3/13 <= beta_3(39) <= 4/17", "Astra strict prefix + Neon tsotchke bridge 2026-12-01", "two-sided", "width 1/221; five tightening steps 61/250 -> 17/70 -> 6/25 -> 5/21 -> 19/80 -> 4/17; the 4/17 run verified 5,926,046 inequalities; 7/30 hit the 7M-state limit", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; neon4-dossier/tsotchke-bridge/results/beta3_D39_4_over_17_receipt.tsv"),'
new_asb14 = '    ("ASB14", "beta_3(39..51)", "beta_3(D) = 3/13 exactly for every 39 <= D <= 51; D=52 is the first unresolved cutoff", "Astra 2026-12-01 (cutoff-39 positive-prefix certificate + period-52 witness)", "exact", "13 f_39(n) <= 3n + 85; 11,481,450 histories, 11,504,656 queue visits, 11,503,082 verified inequalities, max label 85; the period-52 word 0,1,3,7,8,10,18,32,37,38,41,43 gives the lower bound and fails at step 52", "computer-assisted", "lab/astra_prefix_crosscheck/cutoff39.md; lab/astra_prefix_crosscheck/cutoff39.tsv"),'
assert old_asb14 in t
t = t.replace(old_asb14, new_asb14)

old_ax11 = '"The strict-prefix method extends the exact cutoff ladder: beta_3(28)=8/29; beta_3(29..36)=10/37; beta_3(37)=beta_3(38)=10/39; and 3/13 <= beta_3(39) <= 4/17 (width 1/221, tightened from 61/250 in five steps). Each exact rung has a periodic witness and an upper certificate; the 4/17 run verified 5,926,046 inequalities. The method bypasses the raw De Bruijn memory wall (AX10). Priority is unverified; D=39 is not exact."'
new_ax11 = '"The strict-prefix method extends the exact cutoff ladder: beta_3(28)=8/29; beta_3(29..36)=10/37; beta_3(37)=beta_3(38)=10/39; and beta_3(39..51)=3/13 exactly. The cutoff-39 certificate gives 13 f_39(n) <= 3n + 85 (11,481,450 histories; 11,503,082 verified inequalities), and the period-52 word attains 3/13. D=52 is the first unresolved cutoff. The method bypasses the raw De Bruijn memory wall (AX10). Priority is unverified."'
assert old_ax11 in t
t = t.replace(old_ax11, new_ax11)
t = t.replace('"close D=39; push to D=40+; independent replay"', '"close D=52; push to D=53+; independent replay"', 1)
t = t.replace('use the estimate for a raw D=28+ run; the strict-prefix method bypasses it and reaches D=38 (AX11)', 'use the estimate for a raw D=28+ run; the strict-prefix method bypasses it and reaches D=51 (AX11)')

anchor = 'with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
ax17 = '''add("AX17", "problem", "Weird", "The cutoff-39 positive-prefix certificate closes the whole plateau: beta_3(D)=3/13 for every 39 <= D <= 51. The upper bound is 13 f_39(n) <= 3n + 85, verified on 11,481,450 histories and 11,503,082 transition inequalities with maximum label 85; the lower bound is the period-52 word with occupied residues 0,1,3,7,8,10,18,32,37,38,41,43. Every cyclic start and every step 1..51 is checked (2,652 comparisons); at step 52 the word fails, so D=52 is the first unresolved cutoff. Priority unverified.", "lab/astra_prefix_crosscheck/cutoff39.md; lab/astra_prefix_crosscheck/cutoff39.tsv; lab/astra_prefix_crosscheck/check.cpp", "close D=52; push to D=53+; independent replay", "open", "computer-assisted")

'''
if "AX17" not in t:
    assert anchor in t
    t = t.replace(anchor, ax17 + anchor)
p.write_text(t, encoding="utf-8")
print("ASB14/AX11 updated; AX17 added")

# --- beta_decay.py -----------------------------------------------------------
p = Path("lab/beta_decay.py")
t = p.read_text(encoding="utf-8")
t = t.replace('''for D in range(37, 39):
    beta[D] = Fraction(10, 39)
beta[39] = Fraction(4, 17)  # upper bound; lower 3/13
beta39_lower = Fraction(3, 13)''', '''for D in range(37, 39):
    beta[D] = Fraction(10, 39)
for D in range(39, 52):
    beta[D] = Fraction(3, 13)''')
t = t.replace('# fits on D=2..38 (exact values; D=39 is an upper bound, excluded)\nfit_rows = [r for r in rows if 2 <= r["D"] <= 38]',
              '# fits on D=2..51 (all exact; D=52 is open)\nfit_rows = [r for r in rows if 2 <= r["D"] <= 51]')
t = t.replace('"beta27": str(beta[27]), "beta39_upper": str(beta[39]), "beta39_lower": str(beta39_lower),\n       "note": "D=19..26 is the exact 8/27 plateau; D=27=2/7, D=28=8/29, D=29..36=10/37 and D=37..38=10/39 are exact; D=39 is the interval [3/13, 4/17] (Astra strict prefix, 2026-12-01)."',
              '"beta27": str(beta[27]),\n       "note": "D=19..26 is the exact 8/27 plateau; D=27=2/7, D=28=8/29, D=29..36=10/37, D=37..38=10/39 and D=39..51=3/13 are exact; D=52 is open (Astra strict prefix, 2026-12-01)."')
t = t.replace('D=27 = 2/7, D=28 = 8/29, D=29..36 = 10/37, D=37..38 = 10/39, and D=39 in [3/13, 4/17] (Astra strict prefix, 2026-12-01).',
              'D=27 = 2/7, D=28 = 8/29, D=29..36 = 10/37, D=37..38 = 10/39, and D=39..51 = 3/13; D=52 is open (Astra strict prefix, 2026-12-01).')
t = t.replace('    if r["D"] <= 39:\n        bstr = f"≤ {r[\'beta\']}" if r["D"] == 39 else r["beta"]',
              '    if r["D"] <= 51:\n        bstr = r["beta"]')
t = t.replace('"## Fits over D=2..38"', '"## Fits over D=2..51"')
t = t.replace('Three one-parameter fits on D=2..38', 'Three one-parameter fits on D=2..51')
t = t.replace('There are {len(drops)} strict drops and {len(plateaus)} plateaus in D=1..39, including the long plateaus 2/3 (D=1..2), 4/9 (D=4..8), 6/19 (D=13..18), 8/27 (D=19..26), 10/37 (D=29..36) and 10/39 (D=37..38); D=28 and D=39 are singletons.',
              'There are {len(drops)} strict drops and {len(plateaus)} plateaus in D=1..51, including the long plateaus 2/3 (D=1..2), 4/9 (D=4..8), 6/19 (D=13..18), 8/27 (D=19..26), 10/37 (D=29..36), 10/39 (D=37..38) and 3/13 (D=39..51); D=28 is a singleton, and D=52 is open.')
t = t.replace('The exact ladder now reaches D=38 (D=39 has a two-sided interval of width 1/221), which is a much longer baseline than D=27; the strict-prefix method bypasses the raw De Bruijn memory wall. A decay exponent still needs D substantially beyond 39 or a lower bound of comparable quality.',
              'The exact ladder now reaches D=51 (D=52 is the first unresolved cutoff), which is a much longer baseline than D=27; the strict-prefix method bypasses the raw De Bruijn memory wall. A decay exponent still needs D substantially beyond 51 or a lower bound of comparable quality.')
p.write_text(t, encoding="utf-8")
print("beta_decay extended to D=51")
