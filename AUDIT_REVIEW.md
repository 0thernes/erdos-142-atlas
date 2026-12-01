# Repository source audit

Source: e57b5aefb1d164ef7469b3db83085304a37b62ef.

**1,808 paths**, 63,274,713 bytes, 432,027 decoded text lines, 572,202 Python tokens. 4 file diagnostics. The registers contain 578 findings and 137 bounds.

Each row in [the inventory](AUDIT_INVENTORY.csv) names its parser and records the original SHA-256. Text-only entries received an encoding and line scan. Python was compiled and tokenized without executing it. CSV and TSV checks establish quoting syntax. The document pass parses YAML streams and walks the PDF page trees. Image assets receive byte hashes here. The [publication checks](docs/research/EDITION_CHECKS.md) and [Lean builds](FORMALIZATION.md) exercise those artifacts separately. A file passing these checks still needs mathematical review of its claims.

## Coverage by folder

| Folder | Paths | Bytes | Text lines |
|---|---:|---:|---:|
| (root) | 75 | 3,468,148 | 21,923 |
| .cursor | 1 | 754 | 18 |
| .github | 12 | 30,750 | 745 |
| LICENSES | 1 | 149 | 1 |
| data | 1 | 2,800 | 29 |
| docs | 50 | 424,454 | 3,768 |
| erdos142-codex-computation | 6 | 42,953 | 1,370 |
| erdos142-opus-computation | 282 | 5,553,572 | 87,775 |
| evals | 1 | 2,578 | 75 |
| examples | 1 | 1,142 | 16 |
| google-ai-search | 9 | 219,010 | 1,029 |
| grok-dossier | 268 | 2,833,272 | 24,674 |
| lab | 348 | 7,486,536 | 65,741 |
| lean | 28 | 142,917 | 3,264 |
| mcode-lab | 48 | 574,763 | 10,883 |
| neon4-dossier | 110 | 7,035,439 | 30,909 |
| opus-dossier | 35 | 273,300 | 8,046 |
| papers | 164 | 5,074,257 | 21,324 |
| repo-checklist | 10 | 275,105 | 7,114 |
| reports | 1 | 283,878 | 1,252 |
| research_notes | 186 | 13,811,238 | 67,762 |
| scripts | 52 | 629,655 | 8,226 |
| seats | 46 | 1,021,059 | 4,221 |
| site | 21 | 1,286,060 | 14,441 |
| tsotchke | 33 | 545,536 | 9,825 |
| white-paper | 19 | 12,255,388 | 37,596 |

## Coverage by check

| Check | Paths |
|---|---:|
| CSV | 144 |
| JSON | 239 |
| JSON lines | 22 |
| PDF page tree | 25 |
| Python compile+tokenize | 365 |
| TOML | 5 |
| TSV | 51 |
| XML | 4 |
| XZ stream integrity | 5 |
| YAML | 16 |
| ZIP CRC | 5 |
| binary | 22 |
| gzip CRC | 6 |
| text | 899 |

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
