# Audit delta — 2026-11-30 second pass

| Metric | First audit (committed) | Second audit (now) | Delta |
|---|---:|---:|---:|
| Files | 816 | 855 | +39 |
| MB | 35.58 | 38.04 | +2.47 |
| Text lines | 224,415 | 252,970 | +28,555 |
| Added paths | — | 206 | |
| Removed paths | — | 167 | |

## Added paths (first 80)

- `AUDIT_DOC_MAP.md`
- `AUDIT_FINDINGS.tsv`
- `AUDIT_INVENTORY.csv`
- `AUDIT_REVIEW.md`
- `lab/astra_audit/capture.py`
- `lab/astra_audit/catalog.py`
- `lab/astra_audit/check_diagonal.py`
- `lab/astra_audit/index_snapshot.py`
- `lab/astra_multilag/README.md`
- `lab/astra_multilag/local_result.json`
- `lab/astra_multilag/local_test.cpp`
- `lab/astra_multilag/replay.py`
- `lab/astra_multilag/replay_local.py`
- `lab/astra_multilag/result.json`
- `lab/tests/test_audit_dedupe.py`
- `mcode-lab/probe/mcode_atlas_section.py`
- `mcode-lab/probe/mcode_integrate.py`
- `mcode-lab/probe/mcode_seat.py`
- `neon4-dossier/lab/results/wave3_full_repo_inventory.json`
- `reports/Erdős 142 Opus research dossier.md`
- `research_notes/Erdős 142 Opus research dossier/00_user_playbook_standards.md`
- `research_notes/Erdős 142 Opus research dossier/01_primary_sources_history.md`
- `research_notes/Erdős 142 Opus research dossier/02_k3_upper_bounds.md`
- `research_notes/Erdős 142 Opus research dossier/03_k3_lower_bounds_constructions.md`
- `research_notes/Erdős 142 Opus research dossier/04_k_ge4_bounds_and_ratio_question.md`
- `research_notes/Erdős 142 Opus research dossier/05_exact_values_and_computation_literature.md`
- `research_notes/Erdős 142 Opus research dossier/06_analogues_comparative_landscape.md`
- `research_notes/Erdős 142 Opus research dossier/07_connections_portal_tunnels.md`
- `research_notes/Erdős 142 Opus research dossier/08a_meaning_wellposedness_logic.md`
- `research_notes/Erdős 142 Opus research dossier/08b_heuristics_beliefs_abduction_game_theory.md`
- `research_notes/Erdős 142 Opus research dossier/09_structure_counting_inverse_opposite_variants.md`
- `research_notes/Erdős 142 Opus research dossier/10_formalization_ai_and_database.md`
- `research_notes/Erdős 142 Opus research dossier/12_conceptual_blockbusting_divergent.md`
- `research_notes/Erdős 142 Opus research dossier/13_adversarial_critique_errors_inconsistencies.md`
- `research_notes/Erdős 142 Opus research dossier/14_openai_2026_quasipolynomial_preprint.md`
- `research_notes/Erdős 142 Opus research dossier/21_frontier_scan_2026.md`
- `research_notes/Erdős 142 Opus research dossier/22_asymptotic_existence_regular_variation.md`
- `research_notes/Erdős 142 Opus research dossier/23_ratio_question_and_erdos_sources.md`
- `research_notes/Erdős 142 Opus research dossier/24_construction_frontier_compute.md`
- `research_notes/Erdős 142 Opus research dossier/25_formal_variants_fidelity_bridge.md`
- `research_notes/Erdős 142 Opus research dossier/26a_imported_lower_bound_claims_novelty.md`
- `research_notes/Erdős 142 Opus research dossier/26b_imported_upper_structural_claims_novelty.md`
- `research_notes/Erdős 142 Opus research dossier/27_neon_plateau_certificate.md`
- `research_notes/Erdős 142 Opus research dossier/90_completeness_critique.md`
- `research_notes/Erdős 142 Opus research dossier/91_subproblems_attack_plans.md`
- `research_notes/Erdős 142 Opus research dossier/92_cross_model_dedup.md`
- `research_notes/Erdős 142 Opus research dossier/92_merge_log.csv`
- `research_notes/Erdős 142 Opus research dossier/93_CLAIMS.md`
- `research_notes/Erdős 142 Opus research dossier/93_claims_ledger.csv`
- `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv`
- `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.md`
- `research_notes/Erdős 142 Opus research dossier/95_conflicts_register.csv`
- `research_notes/Erdős 142 Opus research dossier/95_conflicts_register.md`
- `research_notes/Erdős 142 Opus research dossier/96_null_search_register.md`
- `research_notes/Erdős 142 Opus research dossier/97_synthesis_reasoning_modes.md`
- `research_notes/Erdős 142 Opus research dossier/C1_computation_experiments.md`
- `research_notes/Erdős 142 Opus research dossier/C2_cross_model_audit.md`
- `research_notes/Erdős 142 Opus research dossier/V_analogues.md`
- `research_notes/Erdős 142 Opus research dossier/V_beliefs-games.md`
- `research_notes/Erdős 142 Opus research dossier/V_blockbusting.md`
- `research_notes/Erdős 142 Opus research dossier/V_computation-lit.md`
- `research_notes/Erdős 142 Opus research dossier/V_computation.md`
- `research_notes/Erdős 142 Opus research dossier/V_connections.md`
- `research_notes/Erdős 142 Opus research dossier/V_critique.md`
- `research_notes/Erdős 142 Opus research dossier/V_cross-model-audit.md`
- `research_notes/Erdős 142 Opus research dossier/V_extra-asymptotic-existence-regular-variation.md`
- `research_notes/Erdős 142 Opus research dossier/V_extra-construction-frontier-compute.md`
- `research_notes/Erdős 142 Opus research dossier/V_extra-frontier-scan-2026.md`
- `research_notes/Erdős 142 Opus research dossier/V_extra-ratio-question-and-erdos-sources.md`
- `research_notes/Erdős 142 Opus research dossier/V_formal-ai.md`
- `research_notes/Erdős 142 Opus research dossier/V_k3-lower.md`
- `research_notes/Erdős 142 Opus research dossier/V_k3-upper.md`
- `research_notes/Erdős 142 Opus research dossier/V_k4plus.md`
- `research_notes/Erdős 142 Opus research dossier/V_meaning-logic.md`
- `research_notes/Erdős 142 Opus research dossier/V_openai-2026-preprint.md`
- `research_notes/Erdős 142 Opus research dossier/V_sources.md`
- `research_notes/Erdős 142 Opus research dossier/V_structure-variants.md`
- `research_notes/Erdős 142 Opus research dossier/X_codex_astra_top_level.md`
- `research_notes/Erdős 142 Opus research dossier/X_glm_5_3_atlas_repo.md`
- `research_notes/Erdős 142 Opus research dossier/X_mcode_lab.md`

## Removed paths

- `reports/ErdÅ‘s 142 Opus research dossier.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/00_user_playbook_standards.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/01_primary_sources_history.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/02_k3_upper_bounds.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/03_k3_lower_bounds_constructions.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/04_k_ge4_bounds_and_ratio_question.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/05_exact_values_and_computation_literature.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/06_analogues_comparative_landscape.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/07_connections_portal_tunnels.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/08a_meaning_wellposedness_logic.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/08b_heuristics_beliefs_abduction_game_theory.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/09_structure_counting_inverse_opposite_variants.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/10_formalization_ai_and_database.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/12_conceptual_blockbusting_divergent.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/13_adversarial_critique_errors_inconsistencies.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/14_openai_2026_quasipolynomial_preprint.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/21_frontier_scan_2026.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/22_asymptotic_existence_regular_variation.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/23_ratio_question_and_erdos_sources.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/24_construction_frontier_compute.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/25_formal_variants_fidelity_bridge.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/26a_imported_lower_bound_claims_novelty.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/26b_imported_upper_structural_claims_novelty.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/27_neon_plateau_certificate.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/90_completeness_critique.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/91_subproblems_attack_plans.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/92_cross_model_dedup.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/92_merge_log.csv`
- `research_notes/ErdÅ‘s 142 Opus research dossier/93_CLAIMS.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/93_claims_ledger.csv`
- `research_notes/ErdÅ‘s 142 Opus research dossier/94_gaps_registry.csv`
- `research_notes/ErdÅ‘s 142 Opus research dossier/94_gaps_registry.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/95_conflicts_register.csv`
- `research_notes/ErdÅ‘s 142 Opus research dossier/95_conflicts_register.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/96_null_search_register.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/97_synthesis_reasoning_modes.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/C1_computation_experiments.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/C2_cross_model_audit.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/V_analogues.md`
- `research_notes/ErdÅ‘s 142 Opus research dossier/V_beliefs-games.md`

## Folder deltas

| Folder | Files then | Files now | Delta |
|---|---:|---:|---:|
| `(root)` | 52 | 56 | +4 |
| `.cursor` | 1 | 1 | +0 |
| `.github` | 4 | 4 | +0 |
| `docs` | 3 | 3 | +0 |
| `erdos142-codex-computation` | 6 | 6 | +0 |
| `erdos142-opus-computation` | 309 | 309 | +0 |
| `grok-dossier` | 45 | 45 | +0 |
| `lab` | 60 | 71 | +11 |
| `lean` | 5 | 5 | +0 |
| `mcode-lab` | 31 | 34 | +3 |
| `neon4-dossier` | 51 | 52 | +1 |
| `opus-dossier` | 60 | 60 | +0 |
| `reports` | 1 | 1 | +0 |
| `research_notes` | 166 | 166 | +0 |
| `scripts` | 3 | 4 | +1 |
| `seats` | 19 | 26 | +7 |
| `white-paper` | 0 | 12 | +12 |

## Registry delta

- Findings: 257 -> 280 (+23). Bounds: 71 -> 78 (+7). Vocabulary violations: 0.
- Absorbed: Astra diagonal limits ADL1–ADL3; MCode MC01–MC12 + MCB01–MCB07 (Roth escape, k=4/5 extensions, period jumps, witness tightness); β₃(27) bounds; step-27 certificate; Grok GR rows; seat reports; white-paper pack.
- The second audit is a live snapshot; untracked files will be committed in the same turn.
