# Repository source audit

Source: d3a84cda2218667449de44d18a7ce5f2386cd99d.

**1,584 paths**, 53,841,352 bytes, 381,855 decoded text lines, 474,214 Python tokens. 4 file diagnostics. The registers contain 535 findings and 124 bounds.

Each row in [the inventory](AUDIT_INVENTORY.csv) names its parser and records the original SHA-256. Text-only entries received an encoding and line scan. Python was compiled and tokenized without executing it. CSV and TSV checks establish quoting syntax. The document pass parses YAML streams and walks the PDF page trees. Image assets receive byte hashes here. The [publication checks](docs/research/EDITION_CHECKS.md) and [Lean builds](FORMALIZATION.md) exercise those artifacts separately. A file passing these checks still needs mathematical review of its claims.

## Coverage by folder

| Folder | Paths | Bytes | Text lines |
|---|---:|---:|---:|
| (root) | 74 | 3,030,210 | 19,464 |
| .cursor | 1 | 754 | 18 |
| .github | 10 | 22,246 | 555 |
| LICENSES | 1 | 149 | 1 |
| data | 1 | 2,800 | 29 |
| docs | 34 | 249,938 | 2,412 |
| erdos142-codex-computation | 6 | 42,953 | 1,370 |
| erdos142-opus-computation | 263 | 5,420,278 | 84,430 |
| evals | 1 | 2,578 | 75 |
| examples | 1 | 1,142 | 16 |
| google-ai-search | 9 | 219,010 | 1,029 |
| grok-dossier | 223 | 2,337,815 | 16,296 |
| lab | 258 | 2,877,771 | 57,128 |
| lean | 14 | 54,977 | 1,230 |
| mcode-lab | 47 | 571,043 | 10,871 |
| neon4-dossier | 109 | 7,123,229 | 30,890 |
| opus-dossier | 35 | 273,300 | 8,046 |
| papers | 158 | 4,220,382 | 19,776 |
| repo-checklist | 7 | 179,715 | 3,692 |
| reports | 1 | 282,105 | 1,246 |
| research_notes | 186 | 13,803,145 | 67,719 |
| scripts | 48 | 524,920 | 6,402 |
| seats | 46 | 1,016,430 | 4,201 |
| tsotchke | 32 | 534,654 | 9,552 |
| white-paper | 19 | 11,049,808 | 35,407 |

## Coverage by check

| Check | Paths |
|---|---:|
| CSV | 143 |
| JSON | 218 |
| JSON lines | 20 |
| PDF page tree | 25 |
| Python compile+tokenize | 308 |
| TOML | 5 |
| TSV | 40 |
| XML | 4 |
| YAML | 14 |
| ZIP CRC | 5 |
| binary | 22 |
| gzip CRC | 6 |
| text | 774 |

## Diagnostics

- lab/out/beta3_D19.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- lab/out/beta3_D20.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- lab/out/beta3_D27_rust.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- mcode-lab/notes/pollard_codex_excerpt.txt — ValueError: NUL in text

The [field-level audit](docs/research/FIELD_AUDIT.md) identifies the failed-run logs and the transcription accompanying the preserved manuscript extraction.

## Duplicate bytes

64 groups of byte-identical files exceed 1 KiB. The grouped paths below are the ten largest by repeated bytes. Published and historical copies can have distinct provenance.

- erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz · erdos142-opus-computation/plateau_d19/out/run2/h_D19_p8_q27.u8.gz
- erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension.json · erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension_regen_timed.json · erdos142-opus-computation/cross_model_audit/copies/half_extension_run/half_extension_regenerated.json · erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_extension.json · erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_extension_regen.json · half_extension.json · mcode-lab/probe/half_extension.json · opus-dossier/lab/half_extension_rerun.json
- erdos142-opus-computation/results/inductive_fits.json · erdos142-opus-computation/verify_rerun/results/inductive_fits.json
- papers/local-density/ERDOS_142_WHITE_PAPER.md · papers/local-density/_source/ERDOS_142_LOCAL_DENSITY.md
- erdos142-codex-computation/finite_range.py · erdos142-opus-computation/cross_model_audit/copies/codex_generate/finite_range.py · erdos142-opus-computation/cross_model_audit/copies/codex_verify/finite_range.py · erdos142-opus-computation/cross_model_audit/verify_rerun/codex_generate/finite_range.py · erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/finite_range.py · mcode-lab/probe/finite_range.py
- erdos142-codex-computation/certificates.json · erdos142-opus-computation/cross_model_audit/copies/codex_generate/certificates.json · erdos142-opus-computation/cross_model_audit/copies/codex_verify/certificates.json · erdos142-opus-computation/cross_model_audit/verify_rerun/codex_generate/certificates.json · erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/certificates.json · mcode-lab/probe/certificates.json
- erdos142-opus-computation/results/k3_maxsets.csv · erdos142-opus-computation/verify_rerun/results/k3_maxsets.csv
- erdos142-opus-computation/cross_model_audit/results_half_extension_independent.json · erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/results_half_extension_independent.json
- erdos142-opus-computation/results/uncanny_bounds.json · erdos142-opus-computation/verify_rerun/results/uncanny_bounds.json
- erdos142-opus-computation/results/k3_maxsets_raw.csv · erdos142-opus-computation/verify_rerun/results/k3_maxsets_raw.csv
