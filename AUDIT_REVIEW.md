# Repository source audit

Source: 19b251ba955560c2474137db12ee5db503b33e38.

**1,797 paths**, 63,035,253 bytes, 427,576 decoded text lines, 569,634 Python tokens. 4 file diagnostics. The registers contain 578 findings and 137 bounds.

Each row in [the inventory](AUDIT_INVENTORY.csv) names its parser and records the original SHA-256. Text-only entries received an encoding and line scan. Python was compiled and tokenized without executing it. CSV and TSV checks establish quoting syntax. The document pass parses YAML streams and walks the PDF page trees. Image assets receive byte hashes here. The [publication checks](docs/research/EDITION_CHECKS.md) and [Lean builds](FORMALIZATION.md) exercise those artifacts separately. A file passing these checks still needs mathematical review of its claims.

## Coverage by folder

| Folder | Paths | Bytes | Text lines |
|---|---:|---:|---:|
| (root) | 75 | 3,449,757 | 21,751 |
| .cursor | 1 | 754 | 18 |
| .github | 12 | 30,672 | 744 |
| LICENSES | 1 | 149 | 1 |
| data | 1 | 2,800 | 29 |
| docs | 50 | 423,790 | 3,766 |
| erdos142-codex-computation | 6 | 42,953 | 1,370 |
| erdos142-opus-computation | 278 | 5,525,702 | 87,271 |
| evals | 1 | 2,578 | 75 |
| examples | 1 | 1,142 | 16 |
| google-ai-search | 9 | 219,010 | 1,029 |
| grok-dossier | 262 | 2,728,623 | 22,764 |
| lab | 348 | 7,486,190 | 65,738 |
| lean | 28 | 142,917 | 3,264 |
| mcode-lab | 48 | 574,763 | 10,883 |
| neon4-dossier | 110 | 7,035,439 | 30,909 |
| opus-dossier | 35 | 273,300 | 8,046 |
| papers | 164 | 5,066,987 | 21,254 |
| repo-checklist | 9 | 229,895 | 5,438 |
| reports | 1 | 283,878 | 1,252 |
| research_notes | 186 | 13,811,238 | 67,762 |
| scripts | 52 | 629,847 | 8,228 |
| seats | 46 | 1,021,059 | 4,221 |
| site | 21 | 1,280,637 | 14,404 |
| tsotchke | 33 | 545,536 | 9,825 |
| white-paper | 19 | 12,225,637 | 37,518 |

## Coverage by check

| Check | Paths |
|---|---:|
| CSV | 144 |
| JSON | 236 |
| JSON lines | 22 |
| PDF page tree | 25 |
| Python compile+tokenize | 363 |
| TOML | 5 |
| TSV | 50 |
| XML | 4 |
| XZ stream integrity | 5 |
| YAML | 16 |
| ZIP CRC | 5 |
| binary | 22 |
| gzip CRC | 6 |
| text | 894 |

## Diagnostics

- lab/out/beta3_D19.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- lab/out/beta3_D20.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- lab/out/beta3_D27_rust.json — JSONDecodeError: Expecting value: line 1 column 1 (char 0)
- mcode-lab/notes/pollard_codex_excerpt.txt — ValueError: NUL in text

The [field-level audit](docs/research/FIELD_AUDIT.md) identifies the failed-run logs and the transcription accompanying the preserved manuscript extraction.

## Duplicate bytes

63 groups of byte-identical files exceed 1 KiB. The grouped paths below are the ten largest by repeated bytes. Published and historical copies can have distinct provenance.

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
