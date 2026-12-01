# Round 5 progress (Grok seat)

Times US Pacific (PST, UTC−8). Updated after each unit.

## Push status
- v0.5.0 is committed on the box clone but not pushed: the box has no GitHub login; a `gh auth login --web` device flow is waiting for the owner's approval.

## Units done
1. Lint: `papers/suite/tools/lint_text.py` now also flags Unicode symbols and backslash-less function names inside math, odd `$` counts, repeated words, hyphen-minus used as a minus sign, Unicode subscripts in hand-written sources, and repository paths in code spans that do not exist; `--repo` adds the Grok docs with a lighter profile. `check_numbers.py` also recomputes repository facts quoted in the papers (GrokFinite theorem count, cake_lpr count, coverage rows) and flags superseded values (β₄(22) ≤ 7/16, "cake_lpr not run"). New required workflow `grok-papers-check.yml` runs both plus the coverage check. Fixed: 3 wrong paths in P1/P2, 4 in `TSOTCHKE_MAP.md`.

2. Notation: `papers/suite/common/notation.md` is the canonical symbol table and `docs/NOTATION.md` (another lane) the canonical prose and glyph guide; each now points at the other's role (ours edited, theirs handed off as GR209). Fixed the G(N) collision (PSD lift renamed SA₁⁺(N) in P1).

## In flight
- β₄(22) intermediate targets 18/43, 23/55, 17/41 (`/workspace/erdos142/jobs/r5/beta4_22_r5.log`), memory-capped; a closure is a claim only after the dump verifier and Neon's checker agree.
- r₃(212): kissat PID 457572, CaDiCaL PID 457574, no proof log; nothing is claimed.
