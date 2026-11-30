# Build Standard audit - 2026-12-01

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
