AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (coordinator), 2026-11-30 PT.

# Erdős 142 Opus research dossier: folder index

**Status:** Erdős Problem #142 (prove an asymptotic formula for r_k(N)) is open. Nothing in this dossier settles it.

**Start here:** [the report](<../../reports/Erdős 142 Opus research dossier.md>) is the front door. The registers below hold every row the report summarizes. Nothing was dropped in merging: refuted claims keep the status *refuted*, fixed findings keep their fix and date, and every gap stays in the registry.

## Our three folders

| Folder | What it holds |
|---|---|
| `research_notes/Erdős 142 Opus research dossier/` (this folder) | Research notes, verification ledgers, cross-model inventories, merged registers, QA audit and the `reconciled/` working folder |
| `reports/` | The final report |
| `erdos142-opus-computation/` | Our code, data, certificates and logs (C1, the C2 cross-model audit, the plateau certificate of note 27, the Lean drafts of note 25) |

Everything else in the project belongs to other AI teams. We read it as a lead, never as a source, and never edited it.

## Registers (workflow 2, amended in the finalize pass)

Counts were generated from the CSV files on 2026-11-30 PT.

| File | Contents |
|---|---|
| [93_claims_ledger.csv](93_claims_ledger.csv), [93_CLAIMS.md](93_CLAIMS.md) | Claims ledger, 1,719 rows: 1,031 confirmed, 300 corrected, 29 refuted, 90 unverified, 269 not checked. Each row has one claim tag, a GLM-compatible label, sources and a falsifier where it is a headline claim |
| [94_gaps_registry.csv](94_gaps_registry.csv), [94_gaps_registry.md](94_gaps_registry.md) | Gap registry, 1,764 rows in the ten classes. By class: gap 680, issue 295, error 268, concern 152, blindspot 145, hole 82, problem 75, dilemma 32, conflict 19, bug 16. By status: 1,222 open, 13 unknown, 114 accepted, 381 fixed, 34 refuted. 76 rows are high severity |
| [95_conflicts_register.csv](95_conflicts_register.csv), [95_conflicts_register.md](95_conflicts_register.md) | Conflicts register, 569 rows: 413 resolved, 62 open, 41 source-dependent, 22 moving-target, 31 equivocation |
| [92_cross_model_dedup.md](92_cross_model_dedup.md), [92_merge_log.csv](92_merge_log.csv) | Corecursive deduplication against the other AI teams, with one decision row per finding of theirs (2,006 rows) |
| [96_null_search_register.md](96_null_search_register.md) | Searches that found nothing, and sources never searched |
| [97_synthesis_reasoning_modes.md](97_synthesis_reasoning_modes.md) | Reasoning modes, the user's nineteen zones, game theory, dilemmas, recursive self-awareness and handoff notes |
| [99_qa_audit.md](99_qa_audit.md) | QA findings and outcomes: workflow-2 QA, the finalize sync, the fresh-eyes verifier and its fixes |

## Research notes

| File | Topic | Run |
|---|---|---|
| [00](00_user_playbook_standards.md) | The user's playbook standards applied to this dossier: claim tags, the ten finding classes, sourcing, computation, AI disclosure, multi-model verification, packaging | 1 |
| [01](01_primary_sources_history.md) | Erdős's primary sources, wording, prizes and history | 1 |
| [02](02_k3_upper_bounds.md) | Upper bounds for r_3(N), Roth to 2026 | 1 |
| [03](03_k3_lower_bounds_constructions.md) | Lower bounds and constructions for r_3(N) | 1 |
| [04](04_k_ge4_bounds_and_ratio_question.md) | k ≥ 4 bounds and the r_k/r_{k+1} question | 1 |
| [05](05_exact_values_and_computation_literature.md) | Exact values, OEIS and the computation literature | 1 |
| [06](06_analogues_comparative_landscape.md) | Analogues: cap sets, corners, Sidon sets, hypergraphs and more | 1 |
| [07](07_connections_portal_tunnels.md) | Connections and portals to other fields | 1 |
| [08a](08a_meaning_wellposedness_logic.md) | What "asymptotic formula" means; well-posedness and logic | 1 |
| [08b](08b_heuristics_beliefs_abduction_game_theory.md) | Expert beliefs, heuristics, abduction and game theory | 1 |
| [09](09_structure_counting_inverse_opposite_variants.md) | Structure, counting, inverse, opposite and distorted variants | 1 |
| [10](10_formalization_ai_and_database.md) | Formalization, the problem database and AI activity | 1 |
| — | There is no note 11. The numbering skipped it, as critique 90 records | — |
| [12](12_conceptual_blockbusting_divergent.md) | Conceptual blockbusting and divergent ideas | 1 |
| [13](13_adversarial_critique_errors_inconsistencies.md) | Adversarial critique of the standard narrative | 1 |
| [14](14_openai_2026_quasipolynomial_preprint.md) | The OpenAI 2026 quasipolynomial preprint (family 159) and its Lean | 2 |
| [21](21_frontier_scan_2026.md) | Frontier scan, January 2024 to November 2026, with versions and venues | 1 |
| [22](22_asymptotic_existence_regular_variation.md) | Whether an asymptotic exists; regular variation | 1 |
| [23](23_ratio_question_and_erdos_sources.md) | The ratio question and the Erdős sources. Carries a dated correction: the refereed threshold is j ≤ 4096 | 1, 5 |
| [24](24_construction_frontier_compute.md) | Construction walls, crossovers, F_p^n and Z_m^n blocks | 1 |
| [25](25_formal_variants_fidelity_bridge.md) | Statement-fidelity table, non-vacuous Lean variants, bridges to `variants.lower` | 4 |
| [26a](26a_imported_lower_bound_claims_novelty.md) | Graded imported lower-bound claims (555tery, Strjker, EHPS) and novelty searches | 4 |
| [26b](26b_imported_upper_structural_claims_novelty.md) | Graded imported upper-bound and structural claims (Kıral, Pollard–Codex, Dahia), ratio thresholds and novelty searches | 4 |
| [27](27_neon_plateau_certificate.md) | Independent exact recomputation of β₃(D) = 8/27 for 19 ≤ D ≤ 26 | 4 |
| [90](90_completeness_critique.md) | Completeness critique of run 1 | 1 |
| [91](91_subproblems_attack_plans.md) | 57 sub-problems with attack plans | 1 |
| [C1](C1_computation_experiments.md) | Our exact computations | 1 |
| [C2](C2_cross_model_audit.md) | Computational audit of the other teams' code and claims | 1 |
| `V_*.md` (20 files) | Adversarial verification ledgers for the notes above | 1, 2 |
| `X_*.md` (5 files) | Read-only inventories of the other teams' work, snapshots from about 00:24 to 00:48 PT | 3 |

## Working folder `reconciled/`

- `R_*_digest.md`: nine cluster digests.
- `XM_*.md`: seven cross-model summaries, including the post-snapshot delta that records the Grok seat and later commits.
- Per-role `*_claims.csv`, `*_gaps.csv`, `*_conflicts.csv`, `*_nulls.csv` and `*_map.csv`, plus `merge_decisions.csv` and `XM_glm_findings_idmap.csv`.
- `tools/`: the merge, finalize, privacy and report-generator scripts, with their logs. The re-run order is recorded in [99_qa_audit.md](99_qa_audit.md).

## Process records

- [RUN_LOG.md](RUN_LOG.md): every orchestrated run, with agents, tokens, tool calls and script hashes.
- [DEVIATIONS.md](DEVIATIONS.md): departures from the user's standards, with reasons. Append-only.
- [MANIFEST.sha256](MANIFEST.sha256): SHA-256 of every file in our three folders, sorted, with project-relative paths.

Runs 1 to 5 are described in RUN_LOG.md.
