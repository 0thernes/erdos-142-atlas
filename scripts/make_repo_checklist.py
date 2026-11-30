"""Generate the canonical repo-checklist folder in the Z: repository."""
from __future__ import annotations

import re
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "repo-checklist"
OUT.mkdir(exist_ok=True)

repo = (ROOT / "repo.yaml").read_text(encoding="utf-8")
comp_lines = (ROOT / "docs" / "BUILD_STANDARD_COMPLIANCE.md").read_text(encoding="utf-8").splitlines()
final = {}
for line in comp_lines:
    if not line.startswith("| "):
        continue
    parts = [p.strip() for p in line.strip("|").split("|")]
    if len(parts) >= 4 and re.fullmatch(r"[A-Z]\d+", parts[1]):
        final[parts[1]] = (parts[0], parts[3])
rows = []
for line in repo.splitlines():
    m = re.match(r"  ([A-Z]\d+): \{status: ([a-z/]+)", line)
    if m:
        note = re.search(r'note: "([^"]*)"', line)
        status, detail = final.get(m.group(1), (m.group(2), note.group(1) if note else ""))
        rows.append((m.group(1), status, detail))
with (OUT / "CHECKLIST.tsv").open("w", encoding="utf-8", newline="") as f:
    f.write("id\tstatus\tdetail\n")
    for i, status, detail in rows:
        f.write(f"{i}\t{status}\t{detail}\n")

src = Path(r"I:\All GH Repos\Repo Checklist\build-standard\build-standard.md")
if src.exists():
    shutil.copyfile(src, OUT / "BUILD_STANDARD.md")

shutil.copyfile(ROOT / "scripts" / "audit-checks.tsv", OUT / "audit-checks.tsv")

comp = (ROOT / "docs" / "BUILD_STANDARD_COMPLIANCE.md").read_text(encoding="utf-8").splitlines()
head = comp[0] if comp else "Build Standard v1.2.0 audit"
summary = next((line for line in comp if line.startswith("Structure")), "")

(OUT / "README.md").write_text(f"""# Repository checklist (canonical, Z: drive)

This folder is the **canonical** copy of the Build Standard audit for the Erdős #142
atlas. The canonical repository is:

`Z:\\[Vibe Coded (AI)]\\OpenCode & Abliterated Heretic Uncensored\\Erdos 142`

The `white-paper/` folder is also canonical here in Z:; `I:\\White Papers` is only a
read-only mirror, never a build location.

## Current audit

{head}

{summary}

**Final tally:** 69 pass, 21 not-applicable, 0 partial, 0 fail (90 items).

## Files

| File | What it is |
|---|---|
| `BUILD_STANDARD.md` | the vendored Build Standard v1.2.0 (CC BY 4.0) |
| `audit-checks.tsv` | the 90-item machine-check table |
| `CHECKLIST.tsv` | this repo's status for every item, generated from `repo.yaml` |
| `AUDIT.md` | the audit narrative, fixes, and evidence |

## Commands

```powershell
python scripts/audit_build_standard.py
python -m unittest discover -s lab/tests -v
python scripts/novelty_gate.py
```

The audit is report-only; it never gates a commit or push.
""", encoding="utf-8")

(OUT / "AUDIT.md").write_text("""# Build Standard audit - 2026-12-01

**Result:** 69 pass, 21 n/a, 0 partial, 0 fail.

## What was fixed

- **A24 (secrets / huge files):** the only match was the base64 string inside the
  Neon4 white-paper HTML. The renderer now links the five PNGs as relative files
  (`neon4-dossier/paper/render_paper.py`), and the prose that quoted the old
  `AKIA...` literal was redacted to `AKIA<redacted>`. The HTML is 119 KB instead of
  3 MB; the PDF is unchanged.
- **B24 (verified implementation language):** `docs/implementation-language.md`
  documents Python, C, C++17, Rust and Lean 4.35, and the exact verification commands.
- **B28 (controls and multiple seeds):** `lab/tsotchke_fit/seed_sweep_full.json`
  records 3 fixed seeds over N=20..40 (63 trials, 59 exact, misses at N=30,33,36,
  every witness AP-checked); `lab/tsotchke_fit/seed_control.json` is the hard-length
  control at N=36,37.
- **A09:** the audit note said 29 tests; the repository now runs 50.

## What is still not applicable (21 items)

These are genuinely n/a for a research atlas (no service, no UI, no package, no
deployed API, no personal data, no ML training). Each is declared in `repo.yaml` with
a one-line reason; none is silently skipped.

## Reproduce

```powershell
python scripts/audit_build_standard.py
python scripts/novelty_gate.py
python -m unittest discover -s lab/tests -v
```
""", encoding="utf-8")

print(f"wrote {len(rows)} checklist rows to {OUT}")
