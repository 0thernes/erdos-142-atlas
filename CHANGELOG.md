# Changelog

All notable changes to the Erdős #142 atlas. Format: Keep a Changelog. Versioning: SemVer.

## Unreleased

- Replayed all 312 nontrivial proofs behind Grok's finite upper bounds. Each regenerated proof matched the historical SHA-256 and passed drat-trim. The associated 326 progression-free witnesses were checked directly.

- Established the exact first interval where the semidefinite and linear lifts differ. They agree through 14 and differ at every size from 15 onward. At 15, exact lifted rows give the semidefinite upper bound 17/2.
- Reconstructed all 312 archived nontrivial SAT input hashes from the interval and a prefix-count proof. Added source-sensitive duplicate merging and lossless export of the authored conflict register.

- Adding a positive semidefinite moment constraint to the first lift gives limiting optimum density exactly 1/2. The window proof gives a finite upper bound and credits Dash's earlier construction.

- Determined the full first-round Sherali–Adams optimum for the interval triple-AP hypergraph at every length. The value is 4N/7 for N≥11, with an exact exception at N=10. Fifteen finite primal/dual certificates use rational arithmetic. The notes credit earlier numerical results, the uniform moment witness and the source of the relaxation.
- Rebuilt the ten-format atlas with full register-field exports and checks for mathematical symbols, citation targets and reproducibility.

- Audited physical workspace files, Git blobs, archive members, PDF pages and the two local reference libraries. Added an offline reading index with lossless token and Unicode checks and explicit limits on semantic verification.
- Corrected the fixed-length question in the atlas and white paper. Opposite orders of the length and interval limits give zero and one. A monotone growing-length schedule realizes every subsequential density between them.
- Classified all scalar run-count relaxations on the cutoff-19 graph and tightened the cutoff-27 upper bound to 384/1321 using neighbor-conditioned marker counts. Recorded the proof and remaining gap.
- Preserved the finite-boundary, cyclic-convention and Sherali–Adams counterexamples in an attributed errata note. Strengthened the claim merge to preserve hypotheses, proof labels and refutations.

- AS20 (computer-assisted, problem) records minimum saturated four-term-free sets for interval lengths 1 through 20, including multiplicities and witnesses.

- Added exact two-step density formulas, the general sparse-difference comparison, the certified fixed-cardinality census through nine steps, and kernel-checked finite windows. At six-term progression length, classified all three minimizing two-step families. The sparse atlas records equality cases and open cardinalities.
- Independently replayed Neon 4’s exact `8/27` cutoff plateau from 19 through 26, including all 19,925,242 transitions in the upper certificate. Classified the 81 maximizing periodic words at cutoff 19 and proved the strict next-cutoff upper bound `517/1746`, subsequently strengthened to `16/55` with one run count and `25/86` with run counts at gaps 21 and 27. A verified period-28 word supplies the lower bound `2/7`.
- Independently replayed 555tery’s stronger three-term lower-bound coefficient. Updated the bound register with the checked theorem and its provenance.
- Corrected the log-power hypothesis for triples, the bounded-factor criterion, and the distinction between Lean equivalence and division. Historical refutations and the failed period-seven witness remain in the ledger.

## [0.1.0] — 2026-11-29

### Added
- `ATLAS.md` — the joint-fixed-point synthesis: defect exponent, three renormalisation flows (N, D, k), the bounded-difference bridge, the local-maximum game, the entropy bridge, the saturation dual, the countermodel, the formal audit, 15 programs.
- `FINDINGS.tsv` — 154 findings across all ten classes, with evidence, next action, status, label.
- `BOUND_ZOO.csv` — 42 bounds, corrected to the Raghavan 1/6 frontier.
- `ZONES.csv` — 80 lenses (20 zones × 4).
- `PORTALS.csv` — 60 adjacent domains with distance, type, risk, first experiment.
- `HYPOTHESES.md` — T1–T5, O-C1, D1/D2, E1, S1, N1/N2.
- `PROGRAMS.md` — 15 programs with first experiments and VOI.
- `FORMALIZATION.md` — Lean vacuity proof, `3≤k` bug, `answer` hole, #3 status conflict.
- `MYTHS.md` — 20 misreadings, including the stale 1/9 frontier.
- `SOURCES.md` — source spine, 40 sources, tiers and dates.
- `DEDUPE.md` — corecursive dedupe spec and the 54/202 lattice case study.
- `SELF_MODEL.md` — three fixed points, strange loop, coverage matrix, empty cells.
- `lab/analysis.py` — exact values, defect, D-flow, dedupe; outputs in `lab/out/`.
- `lab/tests/test_lab.py` — 12 regression tests, all passing.
- `scripts/gen_tables.py` — regenerates the four tables.
- `seats/` — charters for Astra, Fable, Neon, GLM; merge protocol.
- `docs/` — architecture, methods, glossary.
- `justfile`, CI, license, citation, contribution files.

### Changed
- Corrected the three-term frontier from 1/9 (Bloom–Sisask 2023) to 1/6 (Raghavan 2026); the 1/9 remains as a dated snapshot.
- Corrected the "shape pinned down" phrase: the window `[1/6,1/2]` allows no exponent limit.
- Corrected the prior dossier's arXiv identifier for the Bloom–Sisask 1/9 improvement.
- Added the difference-cutoff scale `D`, missing from the prior dossier.

### Verified
- `verify_halves.py`: 50 interval optima, extension histograms, witnesses.
- `finite_range.py verify`: 24 certificates.
- `constraint_cores.py verify`: 54 target-density families, 202 higher-density families; 13 minimal sufficient, 19 maximal insufficient.
- `lab/analysis.py`: exact values, dyadic identity, D-flow table, dedupe case.
- `lab/tests`: 12/12 pass.

### Known issues
- `β_3(D)` computed only to D=13; D=14+ open.
- The D-flow fit at D≤13 cannot discriminate the exponent (all R² ≈ 0.86).
- Kıral 2026 is unverified.
- The formula-class fix is proposed, not accepted upstream.
- The 44-set at N=212 is not excluded.

## [Unreleased]

- D=14..20 β table; slow-variation test; entropy ratio for N≤30; Lean patch submission; seat merge pilot.
