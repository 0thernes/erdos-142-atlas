# Merge Protocol — Four Seats

The four seats (Astra, Fable, Neon, GLM) produce claims, not prose. The merge is a claim graph, not a text merge.

## 1. Claim format

Every seat writes `seats/<seat>-report.md` with a table:

| id | class | finding | evidence | next | label |
|---|---|---|---|---|---|
| A01 | bug | ... | `142.lean` | ... | verified |

Use the id prefixes: `A` Astra, `F` Fable, `N` Neon, `G` GLM. The canonical id space is `FINDINGS.tsv`; a seat claim that becomes canonical is renumbered (e.g., `A01` → `F09`).

## 2. Merge passes

1. **Normalize** — conventions, quantifiers, base-2 vs natural, `d>0` vs `d≠0`.
2. **Fingerprint** — exact duplicates merge; the earliest source keeps provenance.
3. **Subsume** — stronger ⇒ weaker; keep the weaker in the strength lattice.
4. **Conflict** — keep both; write a row in `seats/CONFLICTS.tsv`:
   `claim_a, claim_b, type, resolution, status`.
5. **Cycle** — definitional / corecursive / vicious / benign; flag vicious.
6. **Stratify** — object / construction / asymptotic / meta.
7. **Fixed point** — greatest set of claims not refuted with an evidence path.
8. **Self-audit** — coverage matrix; empty cells.
9. **Idempotence** — `dedupe(dedupe(C)) = dedupe(C)`.

## 3. Conflict types

- **Convention conflict** — base-2 vs natural, `d>0` vs `d≠0`, density vs size. Resolve by normalization; keep both if the difference matters.
- **Range conflict** — k=3 vs k≥4, D≤13 vs D>13, all N vs subsequence. Resolve by adding the range; do not merge.
- **Strength conflict** — exponent vs constant vs relative. Keep the strength lattice.
- **Value conflict** — two numbers for the same quantity. Recompute; if unresolved, keep both with labels.
- **Status conflict** — verified vs reported vs paper-only. The lower label wins until evidence.

## 4. Credit (Shapley-style)

- Each canonical claim lists the contributing seat(s).
- A seat's credit is the marginal contribution to the fixed point, not the word count.
- A refutation earns credit if it changes a canonical claim.
- A conflict kept earns credit; a conflict erased loses it.

## 5. Provenance

- Every claim has a source ID (`SOURCES.md`) or a test ID (`lab/out/results.json`).
- Every model report has the model name, version, date, and prompt hash (if available).
- AI-generated sources are labelled: OpenAI, Pollard–Codex, Kıral.
- The merge log is `seats/MERGE_LOG.md` (append-only).

## 6. Failure modes

- **Groupthink** — all seats agree without evidence. Fix: a hostile seat rotates.
- **Duplication** — the same claim under different ids. Fix: fingerprint.
- **Lost conflict** — a disagreement is smoothed over. Fix: `CONFLICTS.tsv` row.
- **Metaphor upgrade** — a portal becomes a theorem. Fix: the `type` column.
- **Stale source** — 1/9 instead of 1/6. Fix: `SOURCES.md` date and `MYTHS.md` M14.
- **Vacuity** — a formal patch that is true by `refl`. Fix: the formula class.

## 7. First merge

1. Astra: Lean audit; Fable: frontier; Neon: β table; GLM: dedupe.
2. Run the ten passes on the four reports.
3. Write `seats/CONFLICTS.tsv` and `seats/MERGE_LOG.md`.
4. Update `FINDINGS.tsv`; never delete.
5. Commit to main; no PR.
