# Change in inventory coverage

Comparison with the inventory deposited at `d7a1286476afc34979504baac14299bba0b63aef`. [New inventory and source revision](AUDIT_REVIEW.md)

Added and removed paths describe the difference between the two inventories. Earlier working-tree inventories included local files outside the published Git snapshot. A change in coverage can also reflect the scanner's recognition of additional source formats.

| Metric | Previous inventory | New inventory | Delta |
|---|---:|---:|---:|
| Files | 981 | 1577 | +596 |
| MB | 51.85 | 53.41 | +1.56 |
| Text lines | 282,355 | 380,084 | +97,729 |
| Added paths | — | 681 | |
| Removed paths | — | 85 | |

## Added paths (first 80)

- `.github/ISSUE_TEMPLATE/question.yml`
- `.github/workflows/grok-lean-core.yml`
- `.github/workflows/grok-lean-mathlib.yml`
- `.github/workflows/grok-novelty-gate.yml`
- `.github/workflows/grok-papers-check.yml`
- `.gitleaks.toml`
- `.python-version`
- `.zenodo.json`
- `LICENSES/LicenseRef-Third-Party.txt`
- `MEGA_REPORT.md`
- `NOTICE`
- `REUSE.toml`
- `docs/DATA_DICTIONARY.md`
- `docs/ERRATA.md`
- `docs/GROK_COMPLIANCE_REPORT.md`
- `docs/NOTATION.md`
- `docs/NOVELTY_CHECKLIST.md`
- `docs/NOVELTY_GATE.md`
- `docs/implementation-language.md`
- `docs/index.md`
- `docs/privacy.md`
- `docs/research/ECOSYSTEM.md`
- `docs/research/EDITION_CHECKS.md`
- `docs/research/FIELD_AUDIT.md`
- `docs/research/LANGUAGE_CHECKS.md`
- `docs/research/RESEARCH_PROVENANCE.md`
- `docs/research/SCIENTIFIC_REVIEW.md`
- `docs/research/endpoint.esk`
- `docs/research/execution.json`
- `docs/research/verify_endpoint.py`
- `docs/verification.md`
- `erdos142-opus-computation/delta_d2rb/oeis/b304884.txt`
- `erdos142-opus-computation/delta_d2rb/oeis/b334187.txt`
- `erdos142-opus-computation/delta_d2rb/prefix_check.cpp`
- `erdos142-opus-computation/delta_d2rb/results.json`
- `erdos142-opus-computation/delta_d2rb/run_checks.py`
- `examples/README.md`
- `google-ai-search/DEFINITION_CROSSWALK.tsv`
- `grok-dossier/BETA_DECAY_GROK.md`
- `grok-dossier/OPEN_ISSUES_REGISTER.md`
- `grok-dossier/R3_RJ_REMARK.md`
- `grok-dossier/ROUND4_PROGRESS.md`
- `grok-dossier/ROUND5_PROGRESS.md`
- `grok-dossier/SEATS_TODAY.md`
- `grok-dossier/TSOTCHKE_MAP.md`
- `grok-dossier/WHITE_PAPER_edition1.md`
- `grok-dossier/WHITE_PAPER_edition1.pdf`
- `grok-dossier/WHITE_PAPER_edition2.0.md`
- `grok-dossier/WHITE_PAPER_edition2.0.pdf`
- `grok-dossier/WHITE_PAPER_edition2.1.md`
- `grok-dossier/WHITE_PAPER_edition2.1.pdf`
- `grok-dossier/alex_only.tsv`
- `grok-dossier/beta_decay_grok.json`
- `grok-dossier/beta_decay_grok.py`
- `grok-dossier/beta_ladder/K_LADDER.md`
- `grok-dossier/beta_ladder/README.md`
- `grok-dossier/beta_ladder/k_ladder.json`
- `grok-dossier/beta_ladder/ladder.json`
- `grok-dossier/beta_ladder/periodic_search.c`
- `grok-dossier/beta_ladder/periodic_search_k.c`
- `grok-dossier/beta_ladder/strict_prefix_k.c`
- `grok-dossier/beta_ladder/strict_prefix_states.c`
- `grok-dossier/beta_ladder/verify.py`
- `grok-dossier/beta_ladder/verify_k.py`
- `grok-dossier/errata_status.tsv`
- `grok-dossier/google-ai-verify/README.md`
- `grok-dossier/google-ai-verify/maker_breaker_3ap.py`
- `grok-dossier/google-ai-verify/v1.json`
- `grok-dossier/google-ai-verify/v1.py`
- `grok-dossier/google-ai-verify/v2.json`
- `grok-dossier/google-ai-verify/v2.py`
- `grok-dossier/google-ai-verify/v3.json`
- `grok-dossier/google-ai-verify/v3.py`
- `grok-dossier/google-ai-verify/v4.py`
- `grok-dossier/google-ai-verify/v4_more.txt`
- `grok-dossier/lab/prefix_cert/README.md`
- `grok-dossier/lab/prefix_cert/RESULTS.md`
- `grok-dossier/lab/prefix_cert/cyclic_lower.py`
- `grok-dossier/lab/prefix_cert/cyclic_lower_k4_D22.jsonl`
- `grok-dossier/lab/prefix_cert/grok_prefix.cpp`

## Removed paths

- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/constraint_cores_independent.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/doubling.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/half_ind.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/independent_density.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/oeis_crosscheck.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/p19.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/prefix_bruteforce_check.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/sandwich_and_prefix.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/uniqueness_check.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_generate/generate.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_py39.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/half_regen.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_half/verify_halves.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_p19/p19_py39.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_p19/period19.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/constraint_cores_verify.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/cores_py39.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/critical_orbit.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/critical_py39.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/codex_verify/verify.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_cores.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_density.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_enum.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_extras.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_half.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_notes_check.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_orbits.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_p19.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_p19ext.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_p19par.log`
- `erdos142-opus-computation/cross_model_audit/verify_rerun/v_sandwich.log`
- `erdos142-opus-computation/rk_exact.exe`
- `erdos142-opus-computation/src/rk_exact.exe`
- `erdos142-opus-computation/verify_rerun/out/k3_count_rerun.log`
- `erdos142-opus-computation/verify_rerun/out/k3_dec_O2.log`
- `erdos142-opus-computation/verify_rerun/out/k3_dec_rerun.log`
- `erdos142-opus-computation/verify_rerun/out/k3_noWa.log`
- `erdos142-opus-computation/verify_rerun/out/k4_dec_rerun.log`
- `erdos142-opus-computation/verify_rerun/out/k5_dec_O2.log`
- `erdos142-opus-computation/verify_rerun/out/k5_dec_rerun.log`

## Folder deltas

| Folder | Files then | Files now | Delta |
|---|---:|---:|---:|
| `(root)` | 66 | 74 | +8 |
| `.cursor` | 1 | 1 | +0 |
| `.github` | 5 | 10 | +5 |
| `LICENSES` | 0 | 1 | +1 |
| `data` | 1 | 1 | +0 |
| `docs` | 14 | 33 | +19 |
| `erdos142-codex-computation` | 6 | 6 | +0 |
| `erdos142-opus-computation` | 309 | 263 | -46 |
| `evals` | 1 | 1 | +0 |
| `examples` | 0 | 1 | +1 |
| `google-ai-search` | 8 | 9 | +1 |
| `grok-dossier` | 45 | 220 | +175 |
| `lab` | 112 | 258 | +146 |
| `lean` | 5 | 14 | +9 |
| `mcode-lab` | 44 | 47 | +3 |
| `neon4-dossier` | 77 | 109 | +32 |
| `opus-dossier` | 60 | 35 | -25 |
| `papers` | 0 | 155 | +155 |
| `repo-checklist` | 0 | 7 | +7 |
| `reports` | 1 | 1 | +0 |
| `research_notes` | 167 | 186 | +19 |
| `scripts` | 12 | 48 | +36 |
| `seats` | 35 | 46 | +11 |
| `tsotchke` | 0 | 32 | +32 |
| `white-paper` | 12 | 19 | +7 |

The [audit findings](AUDIT_FINDINGS.tsv) give the registry checks for the new inventory.
