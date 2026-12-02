# Repository source audit

Source: 15c39703e82a87890a783928c99eb2516dd089ee.

**1,835 paths**, 67,312,168 bytes, 443,349 decoded text lines, 578,497 Python tokens. 4 file diagnostics. The registers contain 583 findings and 139 bounds.

Each row in [the inventory](AUDIT_INVENTORY.csv) names its parser and records the original SHA-256. Text-only entries received an encoding and line scan. Python was compiled and tokenized without executing it. CSV and TSV checks establish quoting syntax. The document pass parses YAML streams and walks the PDF page trees. Image assets receive byte hashes here. The [publication checks](docs/research/EDITION_CHECKS.md) and [Lean builds](FORMALIZATION.md) exercise those artifacts separately. A file passing these checks still needs mathematical review of its claims.

## Coverage by folder

| Folder | Paths | Bytes | Text lines |
|---|---:|---:|---:|
| (root) | 75 | 3,482,151 | 21,936 |
| .cursor | 1 | 754 | 18 |
| .github | 12 | 31,382 | 756 |
| LICENSES | 1 | 149 | 1 |
| data | 1 | 2,800 | 29 |
| docs | 56 | 1,470,821 | 12,375 |
| erdos142-codex-computation | 6 | 42,953 | 1,370 |
| erdos142-opus-computation | 284 | 5,577,159 | 88,231 |
| evals | 1 | 2,578 | 75 |
| examples | 1 | 1,142 | 16 |
| google-ai-search | 9 | 219,010 | 1,029 |
| grok-dossier | 269 | 2,840,566 | 24,765 |
| lab | 365 | 10,376,812 | 67,285 |
| lean | 28 | 152,010 | 3,456 |
| mcode-lab | 48 | 574,763 | 10,883 |
| neon4-dossier | 110 | 7,035,439 | 30,909 |
| opus-dossier | 35 | 273,509 | 8,051 |
| papers | 164 | 5,080,793 | 21,367 |
| repo-checklist | 11 | 282,656 | 7,304 |
| reports | 1 | 283,878 | 1,252 |
| research_notes | 186 | 13,811,238 | 67,762 |
| scripts | 52 | 634,139 | 8,260 |
| seats | 46 | 1,021,059 | 4,221 |
| site | 21 | 1,290,041 | 14,463 |
| tsotchke | 33 | 545,536 | 9,825 |
| white-paper | 19 | 12,278,830 | 37,710 |

## Coverage by check

| Check | Paths |
|---|---:|
| CSV | 144 |
| JSON | 245 |
| JSON lines | 22 |
| PDF page tree | 25 |
| Python compile+tokenize | 370 |
| TOML | 5 |
| TSV | 56 |
| XML | 4 |
| XZ stream integrity | 5 |
| YAML | 16 |
| ZIP CRC | 5 |
| binary | 22 |
| gzip CRC | 11 |
| text | 905 |

## Diagnostics

- lab/out/beta3_D19.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- lab/out/beta3_D20.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- lab/out/beta3_D27_rust.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- mcode-lab/notes/pollard_codex_excerpt.txt — ValueError: NUL in text

The [field-level audit](docs/research/FIELD_AUDIT.md) identifies the failed-run logs and the transcription accompanying the preserved manuscript extraction.

## Duplicate bytes

62 groups of byte-identical files exceed 1 KiB. The grouped paths below are the ten largest by repeated bytes. Published and historical copies can have distinct provenance.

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
