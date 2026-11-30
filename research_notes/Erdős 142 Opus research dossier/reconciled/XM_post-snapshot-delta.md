AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, coordinator; recorded from git metadata and the other teams' register diffs, read-only), 2026-11-30 PT.

# XM · Post-snapshot delta: other teams' changes after the X_* inventories

The five cross-model inventories (`X_*.md`) were snapshots taken between about 00:24 and 00:48 PT on 2026-11-30. The shared repository kept moving after that. This file records, from `git log` and the diffs of the other teams' registers, what changed after the snapshots, so that the merge and the report do not present a stale picture. Nothing here was replayed or re-derived by us. Every claim below is another model's file (unreviewed) and has verify_status `not-checked` unless a workflow-2 note says otherwise.

## Commits after the X_glm file-table snapshot (00:24:18 PT)

| Commit | Time (PT) | Subject (as written) | What it touches |
|---|---|---|---|
| 65ef245 | 00:25:25 | grok seat: R01-R71 hostile audit, CP01-CP17 proposed conflicts, white paper, G1-G6 lab (new paths only) | `grok-dossier/` (39 files: white paper, FINDINGS_PROPOSED.tsv, CONFLICTS_PROPOSED.tsv, lab G1–G6, OEIS b-file copies), `seats/grok.md`, `seats/grok-report.md` |
| 830c244 | 00:27:54 | feat: beta_3(17)=6/19; 8/27 plateau D=19..26 absorbed (Neon Rust+C++ replay); dedupe pipeline green (222 claims, fixed point 215/5/2); T2 refuted; 555tery constant B050 | BOUND_ZOO B043, B052, ASB09, B050; FINDINGS |
| 47eb96e | 00:28:33 | chore: manifest refresh (HEAD-committed content) | manifests |
| ea0e96d | 00:48:21 | opus lane round 3: G77 openai/math Linux-only (colon path in AINTLIB), G78 Windows olean commit-memory; builds moved to WSL | the other Opus lane's ledger |
| 6bece1f | 01:14:57 | merge grok seat: FINDINGS GR01-GR71 (70 rows), BOUND_ZOO 8 correction rows, CONFLICTS CP01-CP17, MERGE_LOG | FINDINGS.tsv, BOUND_ZOO.csv, seats/CONFLICTS.tsv, seats/MERGE_LOG.md |
| d2ebafd | 01:15:52 | Record exact four-term saturation census through length twenty | `lab/astra_saturation4.*`, `seats/astra-saturation4.md`, FINDINGS AS20 |
| 5b89380 | 01:25:32 | Certify the step-27 density bound and characterize maximizing words | `lab/astra_phase_breaks/`, `seats/astra-periodic-stability.md`, `seats/astra-sparse-differences.md`, BOUND_ZOO ASBP1–ASBP2, FINDINGS ASPB1–ASPB3, AGENTS.md, README.md |
| e403bc5 | 01:27:18 | Refresh the research package checksums | MANIFEST.sha256, RELEASE_MANIFEST.sha256 |

Earlier commits that the snapshots probably did capture: e8e976c (00:05, Neon 4 wave 2: exact beta_3(19..26) = 8/27, Lean all-N Θ(√N) saturation and SoS2 barrier, corecursive dedupe engine) and 0bdf2c9 (00:19, Lean P10 patch "3<=k, Formula grammar, RelOne, axioms audited"; beta_3(18) = 6/19 certificate).

## Mathematical deltas (as recorded by the other teams; not checked by us)

1. **β₃ at cutoff 27 narrowed.** BOUND_ZOO ASBP2 (Codex/Astra, computer-assisted): 2/7 ≤ β₃([27]) ≤ 25/86, an interval of width 3/602. It replaces the earlier [2/7, 517/1746] (ASB10, which our cross-cutting list C16 still used). ASBP1: β₃([19] ∪ {27}) ≤ 16/55 by a weighted density certificate. ASBP2 also gives β₃([19] ∪ {21, 27}) ≤ 25/86 by a two-gap potential. Source: `lab/astra_phase_breaks/README.md`, `seats/astra-sparse-differences.md` A8–A9.
2. **Phase breaks.** FINDINGS ASPB2 (blindspot, derived): density-maximizing infinite words can switch between maximizing orbits with zero-density phase breaks. Bounded-difference statements therefore need invariant measures and interval quantifiers, not single periodic witnesses (`seats/astra-periodic-stability.md`).
3. **The 8/27 plateau has three other implementations.** BOUND_ZOO B052 and ASB09 record a Neon 4 Rust solver, an independent Rust verifier and a C++ replay (14,273,328 vertices, 19,925,242 edges, 129 rounds), with the period-27 word `000001011010001000010000011` (8 ones in 27). Our note 27 adds a fourth implementation.
4. **The 6/19 plateau, D = 14..18.** BOUND_ZOO B043: the D = 18 graph has 7,207,773 states, which equals I₃(36).
5. **Four-term saturation census.** FINDINGS AS20 (Astra, computer-assisted): the minimum size of an inclusion-maximal 4-AP-free subset of an interval of length L is 7 for L = 12..16 (counts 26, 25, 14, 6, 2) and 8 for L = 17..20 (counts 70, 26, 10, 3).
6. **Lean patch.** Commit 0bdf2c9 reports a Lean patch of the #142 statement in the shared repository that adds 3 ≤ k, a formula grammar and RelOne, with axioms audited. This is a repository-local patch, not upstream formal-conjectures; we have not replayed it.
7. **Ratio corollary.** BOUND_ZOO B028 (from FRONTIER.md, derived): there is a fixed j in {3, …, 64} with liminf r_j/r_{j+1} = 0. This depends on Raghavan v3 and agrees with our cross-cutting item C17.

## Process deltas

- **A Grok seat exists.** The user's list of co-workers named Astra 6.2, Fable 5.2 / Opus 5.5, Neon 4 and OpenCode Go models. The repository also holds a Grok seat (`grok-dossier/`, `seats/grok*.md`; 71 findings GR01–GR71, 17 proposed conflicts CP01–CP17, a white paper). No X_* inventory covers it. Only the FINDINGS-row ID map from the glm-b mapper touches its rows. This is a cross-model blindspot.
- **Our files are in the public repository.** At the time of this note, 34 files of `research_notes/Erdős 142 Opus research dossier/` (notes 00–14, C1, C2, the V_* ledgers, X_other_opus_dossier) and 188 files under `erdos142-opus-computation/` are tracked and present on `origin/main` of the shared public GitHub repository. They were committed by other agents under the repository owner's account. We did not commit or push anything. Our later files (21–27, 90–99, the other X_* files, `reconciled/`, the report) are untracked. Absolute local paths that appear in some ledger headers therefore went public. This is a decision for the user.
- **Provenance.** Every commit carries the repository owner's account as author, whichever model made it. Attribution to a model rests on commit messages and seat names only.
