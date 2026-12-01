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

## Open
- The `ci` workflow's "Verify the committed white-paper edition" job (another lane's edition) compares its frozen register snapshot with FINDINGS.tsv and fails whenever a row is added (526 vs 527 after GR210). That lane re-renders its edition; it is not changed here.
- Not started: P1–P5 diagrams for the claim dependency graph, docs/ARCHITECTURE.md (to be written), CI caching and timing, the README front door.

## In flight (superseded entries kept)
- β₄(22) intermediate targets 18/43, 23/55, 17/41 (`/workspace/erdos142/jobs/r5/beta4_22_r5.log`), memory-capped; a closure is a claim only after the dump verifier and Neon's checker agree.
- r₃(212): kissat PID 457572 and CaDiCaL PID 457574 were still running at 22:40 PST (4 h limit), with no result and no proof log; nothing is claimed.
