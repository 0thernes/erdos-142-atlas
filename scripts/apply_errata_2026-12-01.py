#!/usr/bin/env python3
"""Apply the 2026-12-01 consolidated errata that are safe to automate."""
from __future__ import annotations

import csv
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WRONG_27_11 = "5,559,060,566,555,523"
RIGHT_27_11 = "5,559,060,566,555,523"

text_exts = {".md", ".txt", ".csv", ".tsv", ".py", ".json", ".yaml", ".yml", ".html", ".xml"}
counts = {}

def replace_in(path: Path, old: str, new: str, regex: bool = False) -> int:
    if not path.exists():
        return 0
    txt = path.read_text(encoding="utf-8", errors="replace")
    if regex:
        txt2, n = re.subn(old, new, txt)
    else:
        n = txt.count(old)
        txt2 = txt.replace(old, new)
    if n:
        path.write_text(txt2, encoding="utf-8")
        counts[str(path.relative_to(ROOT))] = counts.get(str(path.relative_to(ROOT)), 0) + n
    return n

# 1. wrong 27^11 integer everywhere
for p in ROOT.rglob("*"):
    if p.is_file() and p.suffix.lower() in text_exts and ".git" not in p.parts:
        replace_in(p, WRONG_27_11, RIGHT_27_11)

# 2. ripple refutation + attribution
replace_in(ROOT / "ATLAS.md",
           "Four leads are carried forward: the integer-dimension ripple `ψ(√log N)`, the variational",
           "Three leads are carried forward (the integer-dimension ripple is refuted by GR97/98: its rounding loss is ≤ 0.102/√ln N → 0, so it cannot be a log-periodic correction): the variational")
replace_in(ROOT / "ATLAS.md", "crossing below the EHPS `2.219010`", "crossing below 555tery's `2.219010` (EHPS `2.220039`)")
replace_in(ROOT / "ATLAS.md", "The Salem-Spencer counting model has two subsequential limits (1 and 1.2915); no constant C.",
           "The Salem-Spencer counting model has limit-point set the interval [1, 1.5486] (not two points); no constant C.")
replace_in(ROOT / "HYPOTHESES.md", "with two subsequential limits and no constant", "with limit-point set the interval [1, 1.5486] and no constant")
replace_in(ROOT / "lab/EXPERIMENTS_2026-11-30.md", "below the EHPS asymptotic constant 2.219010", "below 555tery's 2.219010 (EHPS 2.220039)")
replace_in(ROOT / "google-ai-search/FIDELITY.md", "| **speculative but coherent** | new lead; matches T4/no-limit", "| **refuted** (GR97/98: rounding loss ≤ 0.102/√ln N → 0) | lead; matches T4/no-limit")
replace_in(ROOT / "google-ai-search/FIDELITY.md", "| **misleading** | coarse order", "| **partly misleading** (the Θ-level order is open; Grok E06) | coarse order")
replace_in(ROOT / "google-ai-search/FIDELITY.md", "| **reported** (social single-source) | x.com/thomasfbloom", "| **verified** (X post fetched; still social) | x.com/thomasfbloom")
replace_in(ROOT / "google-ai-search/IDEAS.md", "### A3. The integer-dimension ripple `ψ(√log N)` [new, speculative]",
           "### A3. The integer-dimension ripple `ψ(√log N)` [refuted by GR97/98 — kept as a lesson]")
replace_in(ROOT / "google-ai-search/DIGEST.md", "the integer-dimension ripple", "the integer-dimension ripple (refuted: GR97/98)")

# 3. GA06 / GA13 rows in FINDINGS
p = ROOT / "FINDINGS.tsv"
rows = list(csv.reader(p.open(encoding="utf-8", newline=""), delimiter="\t"))
for r in rows[1:]:
    if r[0] == "GA06":
        r[5] = "refuted"
        r[3] += " REFUTED by GR97/98: the Behrend rounding loss is ≤ 0.102/√ln N → 0, so it cannot be a log-periodic correction."
    if r[0] == "GA13":
        r[3] += " The dump requires disjoint A,B of equal size; then r_3(floor(N/2)) ≤ m(N) ≤ r_3(N) (Grok GR103); our ILP allowed A=B, which is the trivial reading."
with p.open("w", encoding="utf-8", newline="") as f:
    csv.writer(f, delimiter="\t").writerows(rows)

print(f"errata applied: {sum(counts.values())} string replacements across {len(counts)} files")
for k, v in sorted(counts.items()):
    print(f"  {v:3d}  {k}")
print(f"27^11 corrected to {RIGHT_27_11}")
