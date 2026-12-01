# Round 5 progress (Grok seat)

Times US Pacific (PST, UTC−8). Updated after each unit.

## Push status
- Pushed from the box clone after the owner approved the `gh` device login (22:04 PST). Tag `v0.5.0` (annotated, not signed) is on 533d29f. The release https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.5.0 has the five PDFs and `SHA256SUMS`, identical to the CI release job's file, which has GitHub build provenance (`gh attestation verify` passes).

## Units done
1. Lint: `papers/suite/tools/lint_text.py` now also flags Unicode symbols and backslash-less function names inside math, odd `$` counts, repeated words, hyphen-minus used as a minus sign, Unicode subscripts in hand-written sources, and repository paths in code spans that do not exist; `--repo` adds the Grok docs with a lighter profile. `check_numbers.py` also recomputes repository facts quoted in the papers (GrokFinite theorem count, cake_lpr count, coverage rows) and flags superseded values (β₄(22) ≤ 7/16, "cake_lpr not run"). New required workflow `grok-papers-check.yml` runs both plus the coverage check. Fixed: 3 wrong paths in P1/P2, 4 in `TSOTCHKE_MAP.md`.

2. Notation: `papers/suite/common/notation.md` is the canonical symbol table and `docs/NOTATION.md` (another lane) the canonical prose and glyph guide; each now points at the other's role (ours edited, theirs handed off as GR209). Fixed the G(N) collision (PSD lift renamed SA₁⁺(N) in P1).

3. Lean: P1 Theorem 5.3 is fully proved (`grok-dossier/lean-ci/proofs/GrokSandwichLower.lean`: `GrokStmt.sandwich_lower` by the periodic block construction, `GrokStmt.thm5_3`; axioms propext, Classical.choice, Quot.sound). New CI gate `grok-dossier/tools/no_sorry_gate.py` (no `sorry`, `admit`, `native_decide` or new `axiom` in Grok Lean files). Coverage: proved 5, decide 7, partial 11, statement 4, open 1.

4. Frontier: β₄(22) ≤ 18/43 ≈ 0.418605 (GR210), with three agreeing checkers (`grok_prefix`, `verify_dump`, Neon's unmodified `check_upper_flat`; 83,025,710 histories, max label 248). It supersedes 13/31. 23/55 first closed in Grok's two programs only, because Neon's checker stopped at its 2^27 table capacity. Another lane then ran Neon's unchanged checker with a 2^28 table on Windows, and it returned PROVED (`lab/cutoff22-23-55/`). The box reproduced this at 22:45 PST, with the same three counts. **β₄(22) ≤ 23/55 ≈ 0.418182** is now the current bound: computer-assisted, three agreeing programs, not formally verified. The v0.5.0 tag and its PDFs say 18/43, and main says 23/55. 17/41 did not close at 1.05·10⁸ histories. The papers, coverage table, `check_numbers` and CHANGELOG are updated.

5. CI fixes: `lint_text` skips absolute machine-local paths. `verify_appendices` accepts amsart capitalised headings and a hyphenated "build com-mit" (the other lane landed the same fix in parallel).

6. Architecture and front door (d5a9a9e, c8a8d6d): `docs/SYSTEM_DESIGN.md` with mermaid diagrams for the directory layout, the data and claim pipeline, claims → Lean files and certificates, the entity model (erDiagram) and CI topology. P4 has a new Figure 6, "Claims and the evidence that checks them", generated from `coverage.tsv` by `suite_data.py`. The README has an additive "Start here" block with status labels, the current bounds and their evidence, `just ci-local` and a repository map, plus live badges for the three Grok workflows. The rest of the README belongs to the other lane and is unchanged (GR213).

7. Build entrypoint and CI speed (a9cc713): the `justfile` has `papers`, `check`, `lean-core`, `lean-mathlib` and `ci-local`. Lean core is now split into a definitions module plus theorem shards compiled in parallel (`lean-core/shard.py`; the shard count is checked against the source). Mathlib files compile in dependency waves in parallel. Both workflows cache `~/.elan`, and the Mathlib build cache it already had is unchanged. No check was removed. Wall times, GitHub-hosted runner, whole job:

   | workflow | before (4 runs before a9cc713) | after (runs from a9cc713 on) |
   |---|---|---|
   | grok-lean-core | 90–105 s | 53–64 s (5 runs) |
   | grok-lean-mathlib (optional) | 109–162 s, 13 files | 140 s (13 files), 145 s (15 files, 994b401) |
   | grok-papers-check | 13–17 s | 16–20 s (unchanged; already short) |
   | grok-novelty-gate | 24–31 s | 28–31 s (unchanged) |

   The Mathlib job is dominated by restoring the Mathlib cache, so parallel waves pay for the two new files rather than shortening the job.

8. Lint extension (3073c3c): `lint_text` also flags `\ln` in math (the notation table says `\log` is natural), multi-digit log bases without braces and broken relative markdown links. Running the current linter on the tree before 3073c3c gives 21 findings (20 `\ln` in P1, 1 `2^{\log_32}` in the P1 errata). Now there are 0 findings in 84 files.

9. Lean (e4b531d): `GrokThm55.lean` proves P1 Theorem 5.5 (`thm5_5`: β(3,D) has no power-law decay, via `sandwich_lower` and Behrend). `GrokCor59.lean` proves Corollary 5.9 from Proposition 5.8 (`cor5_9_of_prop5_8`). Both are sorry-free, use only the axioms propext, Classical.choice and Quot.sound, and are compiled in CI (wave 4). Coverage went from proved 5 to proved 7, against proved 3 before v0.5.0. Lemma 5.12 is not attempted, because it needs an LP definition of U(N) in Lean first. Lean checkers for T5.4 and T5.13 are not feasible now; the reasons are in the coverage notes.

10. Papers (994b401): rebuilt with β₄(22) ≤ 23/55 (computer-assisted), the Thm 5.5 and Cor 5.9 status, the log-notation fixes and P4 Figure 6. 61/61 artifact digests match. The CHANGELOG has one Unreleased heading again: the owner lane merged the duplicates in 68bb4c4, so GR212 is fixed.

## Open
- The `ci` workflow's "Verify the committed white-paper edition" job (another lane's edition) compares its frozen register snapshot with FINDINGS.tsv and fails whenever a row is added (526 vs 527 after GR210). That lane re-renders its edition; it is not changed here.
- Done since (see units 6–10): diagrams, README front door, CI caching and timing. The requested ARCHITECTURE document was written as `docs/SYSTEM_DESIGN.md` because the other lane's `docs/architecture.md` differs only in case and would collide on Windows checkouts.

## In flight (superseded entries kept)
- β₄(22) intermediate targets 18/43, 23/55, 17/41 (`/workspace/erdos142/jobs/r5/beta4_22_r5.log`), memory-capped; a closure is a claim only after the dump verifier and Neon's checker agree.
- r₃(212): kissat PID 457572 and CaDiCaL PID 457574 were still running at 23:05 PST (2 h 20 min of a 4 h limit, which ends about 00:45 PST), with no result. They were started without a proof-output option, so even an UNSAT answer would not be a checkable certificate. A claim needs a rerun with DRAT/LRAT output that cake_lpr checks. Nothing is claimed.
