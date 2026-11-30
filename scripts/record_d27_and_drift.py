#!/usr/bin/env python3
"""Record the D=27 memory wall (three attempts) and the register fixed-point drift."""
from __future__ import annotations

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# 1. GA21 in the Google-AI source TSV.
p = ROOT / "google-ai-search" / "FINDINGS.tsv"
rows = list(csv.DictReader(p.open(encoding="utf-8", newline=""), delimiter="\t"))
fields = ["id", "class", "zone", "finding", "evidence", "next", "status", "label"]
for r in rows:
    if r["id"] == "GA21":
        r["finding"] = ("D=27 exact beta via Neon4 Rust remains open after three attempts: two failed on an "
                        "8,589,934,592-byte allocation and the 2026-12-01 retry failed on a 4,294,967,296-byte "
                        "allocation with 8.1 GB free; beta_3(27) stays in [2/7, 384/1321].")
        r["evidence"] = ("lab/out/beta3_D27_rust.err (4 GB, 2026-12-01); lab/out/beta3_D27_attempts.md; "
                         "MEGA_REPORT.md sec 3.6 (8 GB attempts)")
        r["next"] = "16-30 GB contiguous or a lower-memory solver"
with p.open("w", encoding="utf-8", newline="") as f:
    w = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
print("GA21 updated (three attempts)")

# 2. GR40 in the generator, inserted before the Grok import block.
g = ROOT / "scripts" / "gen_tables.py"
txt = g.read_text(encoding="utf-8")
anchor = "# Grok deposited this round separately while other seats had the generator open."
row = ('add("REG01", "bug", "Meta", "The committed BOUND_ZOO.csv was not a fixed point of scripts/gen_tables.py: '
       'regeneration adds MCB08-MCB11 (4 rows) that were present in the generator but absent from the register. '
       'CI regenerates before hashing, so the drift was invisible to the manifest test.", '
       '"git diff BOUND_ZOO.csv, 2026-12-01; scripts/gen_tables.py MCB08-MCB11", '
       '"commit the regenerated register; add a CI git-diff fixed-point step", "fixed", "verified")\n\n')
if "REG01" not in txt:
    assert anchor in txt
    txt = txt.replace(anchor, row + anchor)
    g.write_text(txt, encoding="utf-8")
    print("REG01 inserted")
else:
    print("REG01 already present")

# 3. The attempt log (evidence).
log = ROOT / "lab" / "out" / "beta3_D27_attempts.md"
log.write_text(
    "# beta_3(27) exact: the memory wall\n\n"
    "The exact Rust solver `neon4-dossier/rust/beta_exact.exe 3 27` has not completed. Three attempts:\n\n"
    "| attempt | date | free RAM at launch | failure | evidence |\n"
    "|---:|---|---:|---|---|\n"
    "| 1 | 2026-11-30 | ~8.1 GB | `memory allocation of 8,589,934,592 bytes failed` | commit `2cfc42c`; MEGA_REPORT sec 3.6 |\n"
    "| 2 | 2026-11-30 | ~8.1 GB | `memory allocation of 8,589,934,592 bytes failed` | same |\n"
    "| 3 | 2026-12-01 | 8.1 GB | `memory allocation of 4,294,967,296 bytes failed` | `lab/out/beta3_D27_rust.err` |\n\n"
    "The output file is empty (0 bytes) after each failure. The certified interval stands: `2/7 <= beta_3(27) <= 384/1321` "
    "(also 25/86, 16/55, 517/1746). The retry's smaller allocation suggests the solver got further, not that the wall moved; "
    "either way it did not finish. Exact D=27 needs ~16-30 GB contiguous or a lower-memory formulation.\n",
    encoding="utf-8")
print("wrote lab/out/beta3_D27_attempts.md")
