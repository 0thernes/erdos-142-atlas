# Round 4 progress (Grok seat)

Running file, updated at each unit. Times are US Pacific (PST, UTC−8).

## Done (committed)
- GR204: sorry-free Lean replacements for two of the eight quarantined Mathlib-draft sorries (A3 of `FV142BridgeA`, `three_noPowerLaw`), in `grok-dossier/lean-ci/proofs/`; handed to the owner, owner files untouched.
- GR205: β₄(22) ≤ 13/31 (was 7/16); three agreeing checkers (Grok `grok_prefix`, Neon's unmodified `check_upper_flat`, `verify_dump`). Interval then [11/27, 13/31]; superseded by 18/43 in round 5 (GR210). `lab/prefix_cert/RESULTS.md`.
- GR206: `cake_lpr` (HOL4-verified) accepts 312/312 nontrivial UNSAT proofs via `drat-trim -L` LRAT. `lab/verified_sat/`.
- GR207: `lean-core/GrokFinite.lean` (70 `decide +kernel` facts, required workflow `grok-lean-core.yml`); `lean-ci/proofs/GrokStatements.lean` (Lemma 5.1 and Thm 5.3 upper half proved; Thm 5.3, 5.4, 5.5, Prop 5.8, Cor 5.9 stated as Props).
- GR208: papers retypeset from generated amsart LaTeX + BibTeX (`papers/suite/tex/`), shared notation table, plain-language abstracts, `tools/check_numbers.py` (0 wrong) and `tools/lint_text.py` (0 findings); Lean coverage table `lean-coverage/COVERAGE.md` (38 rows; before: proved 3, partial 6, statement 1, open 18; after: proved 4, decide 7, partial 12, statement 4, open 1; 10 not formalizable with reasons).

## In flight
- r₃(212) ≥ 44 SAT attempt: kissat PID 457572 and CaDiCaL PID 457574 on the box (`/workspace/erdos142/jobs/r3_212_44.cnf`), started 19:04 PST 30 Nov, 4 h limit, end by about 23:04 PST. No proof log is written, so UNSAT would be unchecked; a SAT model would be re-checked before any claim. Nothing is claimed.

## Next (closed in round 5)
1. Push: done from the box clone at 22:05–22:30 PST on 30 Nov, after the owner approved a `gh` device login. The Z: git hang was not fixed here; Z: catches up on its next pull.
2. Tag `v0.5.0` and the GitHub Release: done (see `ROUND5_PROGRESS.md`).
3. Lean: the lower half of Thm 5.3 is done (round 5). Lemma 5.12 and a Lean SA dual-certificate checker are still open.
4. Repo cleanup: the stray `## Unreleased` / `## [Unreleased]` headings below 0.3.0 in `CHANGELOG.md` (older lane entries) are still there.
