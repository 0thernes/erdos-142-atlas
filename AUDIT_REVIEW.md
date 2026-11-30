# Audit review — every folder, every file

Generated 2026-11-30. Files: **981**, bytes: **51.85 MB**, text lines: **282,355**, tracked: **700**, untracked: **281**.

## Folder statistics

| Folder | Files | MB | Text lines | TODO | sorry | Binary | Untracked |
|---|---:|---:|---:|---:|---:|---:|---:|
| `neon4-dossier` | 77 | 16.01 | 23,705 | 309 | 29 | 22 | 2 |
| `research_notes` | 167 | 13.05 | 56,449 | 84 | 473 | 0 | 167 |
| `erdos142-opus-computation` | 309 | 6.04 | 78,814 | 0 | 40 | 93 | 73 |
| `opus-dossier` | 60 | 5.67 | 27,265 | 1 | 18 | 9 | 25 |
| `white-paper` | 12 | 4.00 | 22,345 | 0 | 122 | 3 | 0 |
| `(root)` | 66 | 2.48 | 14,020 | 15 | 47 | 12 | 0 |
| `lab` | 112 | 1.65 | 34,902 | 3 | 15 | 22 | 5 |
| `seats` | 35 | 0.84 | 3,441 | 0 | 14 | 2 | 0 |
| `grok-dossier` | 45 | 0.60 | 2,484 | 0 | 7 | 12 | 8 |
| `mcode-lab` | 44 | 0.56 | 10,647 | 0 | 0 | 1 | 0 |
| `scripts` | 12 | 0.29 | 2,829 | 32 | 19 | 2 | 0 |
| `reports` | 1 | 0.27 | 1,239 | 2 | 10 | 0 | 1 |
| `google-ai-search` | 8 | 0.20 | 1,000 | 0 | 1 | 0 | 0 |
| `docs` | 14 | 0.11 | 1,327 | 0 | 0 | 1 | 0 |
| `erdos142-codex-computation` | 6 | 0.04 | 1,370 | 0 | 0 | 0 | 0 |
| `.github` | 5 | 0.01 | 266 | 0 | 0 | 0 | 0 |
| `lean` | 5 | 0.01 | 159 | 0 | 5 | 1 | 0 |
| `evals` | 1 | 0.00 | 75 | 0 | 0 | 0 | 0 |
| `data` | 1 | 0.00 | 0 | 0 | 0 | 1 | 0 |
| `.cursor` | 1 | 0.00 | 18 | 0 | 0 | 0 | 0 |

## Registry state

```json
{
  "findings": {
    "rows": 389,
    "classes": {
      "bug": 14,
      "hole": 13,
      "issue": 59,
      "gap": 97,
      "error": 77,
      "conflict": 22,
      "blindspot": 42,
      "concern": 37,
      "dilemma": 9,
      "problem": 19
    },
    "labels": {
      "verified": 137,
      "proof-checked": 6,
      "reported": 60,
      "conjecture": 5,
      "derived": 122,
      "unverified": 2,
      "computer-assisted": 49,
      "paper-only": 1,
      "speculation": 7
    },
    "status": {
      "open": 319,
      "fixed": 31,
      "accepted": 29,
      "refuted": 9,
      "unknown": 1
    },
    "bad_class": 0,
    "bad_label": 0,
    "bad_status": 0
  },
  "bounds": {
    "rows": 96,
    "bad_label": 0
  }
}
```

## Duplicate-content groups (top 20 by wasted bytes)

| Wasted MB | Copies | Paths |
|---:|---:|---|
| 1.56 | 2 | `erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz`<br>`erdos142-opus-computation/plateau_d19/out/run2/h_D19_p8_q27.u8.gz` |
| 0.29 | 7 | `erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension.json`<br>`erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension_regen_timed.json`<br>`erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension_regenerated.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_extension.json`… |
| 0.21 | 2 | `mcode-lab/notes/pollard_codex.pdf`<br>`opus-dossier/round2/sources/pollard_codex_manuscript.pdf` |
| 0.09 | 2 | `erdos142-opus-computation/results/inductive_fits.json`<br>`erdos142-opus-computation/verify_rerun/results/inductive_fits.json` |
| 0.08 | 2 | `erdos142-opus-computation/rk_exact.exe`<br>`erdos142-opus-computation/src/rk_exact.exe` |
| 0.04 | 6 | `erdos142-codex-computation/finite_range.py`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_generate/finite_range.py`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_verify/finite_range.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_generate/finite_range.py`… |
| 0.04 | 2 | `erdos142-opus-computation/cross_model_audit/results_half_extension_independent.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/results_half_extension_independent.json` |
| 0.03 | 2 | `erdos142-opus-computation/results/k3_maxsets.csv`<br>`erdos142-opus-computation/verify_rerun/results/k3_maxsets.csv` |
| 0.03 | 2 | `erdos142-opus-computation/results/uncanny_bounds.json`<br>`erdos142-opus-computation/verify_rerun/results/uncanny_bounds.json` |
| 0.03 | 2 | `erdos142-opus-computation/results/k3_maxsets_raw.csv`<br>`erdos142-opus-computation/verify_rerun/results/k3_maxsets_raw.csv` |
| 0.03 | 5 | `erdos142-codex-computation/certificates.json`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_generate/certificates.json`<br>`erdos142-opus-computation/cross_model_audit/copies/codex_verify/certificates.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_generate/certificates.json`… |
| 0.03 | 6 | `erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension.py`<br>`erdos142-opus-computation/cross_model_audit/copies/period19_run/half_extension.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_extension.py`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/codex_p19/half_extension.py`… |
| 0.03 | 2 | `erdos142-opus-computation/plateau_d19/out/run1/h_D12_p56_q177.u16le.gz`<br>`erdos142-opus-computation/plateau_d19/out/run2/h_D12_p56_q177.u16le.gz` |
| 0.03 | 2 | `erdos142-opus-computation/cross_model_audit/results_sandwich_prefix.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/results_sandwich_prefix.json` |
| 0.03 | 2 | `erdos142-opus-computation/plateau_d19/out/run1/h_D13_p6_q19.u8.gz`<br>`erdos142-opus-computation/plateau_d19/out/run2/h_D13_p6_q19.u8.gz` |
| 0.02 | 2 | `erdos142-opus-computation/results/exact_values.csv`<br>`erdos142-opus-computation/verify_rerun/results/exact_values.csv` |
| 0.02 | 2 | `erdos142-opus-computation/cross_model_audit/results_constraint_cores_independent.json`<br>`erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/results_constraint_cores_independent.json` |
| 0.02 | 2 | `erdos142-opus-computation/results/k3_inductive_table.csv`<br>`erdos142-opus-computation/verify_rerun/results/k3_inductive_table.csv` |
| 0.02 | 2 | `erdos142-opus-computation/results/structure_checks.json`<br>`erdos142-opus-computation/verify_rerun/results/structure_checks.json` |
| 0.02 | 2 | `erdos142-opus-computation/src/rk_exact.c`<br>`erdos142-opus-computation/verify_rerun/src/rk_exact.c` |

Total redundant bytes: **2.95 MB** in **62** groups.

## Top 20 largest files

| MB | Lines | Path |
|---:|---:|---|
| 3.17 | 0 | `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.pdf` |
| 2.96 | 734 | `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.html` |
| 1.85 | 0 | `white-paper/ERDOS_142_ATLAS.pdf` |
| 1.56 | 0 | `erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz` |
| 1.56 | 0 | `erdos142-opus-computation/plateau_d19/out/run2/h_D19_p8_q27.u8.gz` |
| 1.54 | 0 | `neon4-dossier/rust/entropy_sat.pdb` |
| 1.51 | 0 | `opus-dossier/sources/preprints__Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026__paper.pdf` |
| 1.47 | 1,772 | `research_notes/Erdős 142 Opus research dossier/93_claims_ledger.csv` |
| 1.47 | 0 | `neon4-dossier/rust/beta_exact.pdb` |
| 1.40 | 0 | `neon4-dossier/rust/wave3_sat4_games.pdb` |
| 1.39 | 0 | `neon4-dossier/rust/verify_beta_independent.pdb` |
| 0.96 | 2,007 | `research_notes/Erdős 142 Opus research dossier/92_merge_log.csv` |
| 0.82 | 1,763 | `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv` |
| 0.73 | 2,226 | `opus-dossier/round2/sources/raghavan_2603.27045v3.html` |
| 0.72 | 2,016 | `research_notes/Erdős 142 Opus research dossier/93_CLAIMS.md` |
| 0.68 | 9,764 | `opus-dossier/sources/quasipoly_AP_paper.txt` |
| 0.59 | 0 | `neon4-dossier/lab/figures/neon4_wave4_transcript_audit_25.png` |
| 0.57 | 15,776 | `lab/out/dedupe.json` |
| 0.55 | 0 | `white-paper/ERDOS_142_ATLAS.xlsx` |
| 0.49 | 0 | `opus-dossier/round2/sources/mor_2607.17746v1.pdf` |

## TODO/FIXME hotspots

- `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.html` — 309 markers
- `scripts/audit_inventory.py` — 27 markers
- `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv` — 10 markers
- `AUDIT_REVIEW.md` — 7 markers
- `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.md` — 6 markers
- `scripts/audit_build_standard.py` — 5 markers
- `research_notes/Erdős 142 Opus research dossier/10_formalization_ai_and_database.md` — 4 markers
- `research_notes/Erdős 142 Opus research dossier/90_completeness_critique.md` — 4 markers
- `research_notes/Erdős 142 Opus research dossier/reconciled/FA_gaps.csv` — 4 markers
- `research_notes/Erdős 142 Opus research dossier/reconciled/merge_decisions.csv` — 4 markers

## Sorry hotspots

- `research_notes/Erdős 142 Opus research dossier/25_formal_variants_fidelity_bridge.md` — 48 lines
- `research_notes/Erdős 142 Opus research dossier/93_CLAIMS.md` — 33 lines
- `research_notes/Erdős 142 Opus research dossier/93_claims_ledger.csv` — 33 lines
- `research_notes/Erdős 142 Opus research dossier/reconciled/merge_decisions.csv` — 28 lines
- `research_notes/Erdős 142 Opus research dossier/10_formalization_ai_and_database.md` — 27 lines
- `white-paper/ERDOS_142_ATLAS.xml` — 25 lines
- `white-paper/ERDOS_142_ATLAS.yaml` — 25 lines
- `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv` — 23 lines
- `research_notes/Erdős 142 Opus research dossier/92_merge_log.csv` — 22 lines
- `research_notes/Erdős 142 Opus research dossier/X_other_opus_dossier.md` — 22 lines

## Audit findings

| ID | Class | Finding | Next |
|---|---|---|---|
| AU01 | issue | 121 generated artifacts (lab/out, *.err, *.log) are tracked; they can go stale against the generators | add a regeneration check or ignore list |
| AU02 | gap | 281 files untracked in the working tree | commit or ignore deliberately |
| AU03 | issue | 62 duplicate-content groups; 2.95 MB of redundant copies | keep one canonical copy; point the rest |
| AU04 | concern | several dossiers duplicate the same source PDFs/texts (opus-dossier/sources vs research_notes) | single source cache |
| AU06 | blindspot | 201 Markdown documents; the map is in AUDIT_DOC_MAP.md; no one has read them all in one place | triage by dossier; keep the map current |
| AU07 | issue | largest files are research_notes chapters (up to 3.17 MB); navigation cost is high | index research_notes with a chapter map |
| AU08 | hole | 800 'sorry' occurrences across 10 files; distinguish intentional conjectures from unfinished proofs | label each sorry as open-problem vs gap |
| AU09 | gap | 446 TODO/FIXME/XXX markers across 46 files | triage; do not delete |
| AU10 | dilemma | the user's canonical repo and the seats' parallel dossiers both claim 'canonical'; the merge rule is in DEDUPE.md but the live tree has 8 schema violations | enforce six-key merge; regenerate live outputs |
| AU11 | concern | white-paper pack not yet built in the I:/White Papers multi-format standard (md/html/pdf/csv/json/xlsx/xml/xsd/yaml) | build white-paper/ pack |
| AU12 | issue | AGENTS.md/README/INDEX counts drift as the registers grow (live counts should be generated, not hand-written) | generate counts in README/AGENTS from the tables |

## What this audit proves

- Every file has a size, line count, SHA-256, tracked flag, and generated flag in `AUDIT_INVENTORY.csv`.
- Every Markdown/text document has a title line in `AUDIT_DOC_MAP.md`.
- Duplicate-content groups are detected by full SHA-256, not by filename.
- Registry vocabularies are checked against `lab/dedupe.py`.
- The gaps are kept: untracked files, generated artifacts, TODOs, sorries, duplicates, schema violations.
