# Round 4 progress (Grok seat)

Running file, updated at each unit. Times are US Pacific (PST, UTC−8).

## Done (committed)
- GR204: sorry-free Lean replacements for two of the eight quarantined Mathlib-draft sorries (A3 of `FV142BridgeA`, `three_noPowerLaw`), in `grok-dossier/lean-ci/proofs/`; handed to the owner, owner files untouched.
- GR205: β₄(22) ≤ 13/31 (was 7/16); three agreeing checkers (Grok `grok_prefix`, Neon's unmodified `check_upper_flat`, `verify_dump`). Interval now [11/27, 13/31]. `lab/prefix_cert/RESULTS.md`.
- GR206: `cake_lpr` (HOL4-verified) accepts 312/312 nontrivial UNSAT proofs via `drat-trim -L` LRAT. `lab/verified_sat/`.
- GR207: `lean-core/GrokFinite.lean` (70 `decide +kernel` facts, required workflow `grok-lean-core.yml`); `lean-ci/proofs/GrokStatements.lean` (Lemma 5.1 and Thm 5.3 upper half proved; Thm 5.3, 5.4, 5.5, Prop 5.8, Cor 5.9 stated as Props).
- GR208: papers retypeset from generated amsart LaTeX + BibTeX (`papers/suite/tex/`), shared notation table, plain-language abstracts, `tools/check_numbers.py` (0 wrong) and `tools/lint_text.py` (0 findings); Lean coverage table `lean-coverage/COVERAGE.md` (38 rows; before: proved 3, partial 6, statement 1, open 18; after: proved 4, decide 7, partial 12, statement 4, open 1; 10 not formalizable with reasons).

## In flight
- r₃(212) ≥ 44 SAT attempt: kissat PID 457572 and CaDiCaL PID 457574 on the box (`/workspace/erdos142/jobs/r3_212_44.cnf`), started 19:04 PST 30 Nov, 4 h limit, end by about 23:04 PST. No proof log is written, so UNSAT would be unchecked; a SAT model would be re-checked before any claim. Nothing is claimed.

## Next
1. Push. Blocked at 20:00 PST: every git command in the Z: checkout on the MSI hangs (66–72 stuck git.exe processes from several lanes since 19:19 PST, oldest `git cat-file blob 549619d…:grok-dossier/errata_status.tsv`, PID 77132; even listing `.git` hangs, while reading `.git/HEAD` works). The commits are on the box clone (`/workspace/erdos142/atlas`, main) and in `C:\Users\Alexa\agent-tools\v050b.bundle`. Once git responds: fetch the bundle into `refs/grok/incoming`, check `merge-base --is-ancestor origin/main refs/grok/incoming`, push to main; if origin moved, rebase on the box and re-bundle.
2. Tag v0.5.0 and create the GitHub Release with the five PDFs.
3. Lean: Lemma 5.12 (U subadditive), lower half of Thm 5.3, a Lean checker for SA dual certificates.
4. Repo cleanup: `CHANGELOG.md` has stray `## Unreleased` / `## [Unreleased]` headings below 0.3.0 (older lane entries).
