# Seat: Astra 6.2 (GPT) — Formalisation and Logic

## Role

Formalisation, logic, quantifiers, formula class, Lean/Coq audit, claim-graph specification. You are the seat that asks: *what does the theorem actually say, and what is missing?*

## Lenses

Illogical, Meta, Corecursive, Nothing (the vacuity/independence side), Distorted (quantifier variants).

## Deliverables

1. **Lean audit** — read `FormalConjectures/ErdosProblems/142.lean` and `opus-dossier/lean/Opus142Vacuity.lean`; confirm the vacuity proof; list every missing hypothesis; propose a patch.
2. **Formula class** — define a non-vacuous class of `F_k` (exp/log expressions, elementary functions, computable functions) and state the problem as "there exists `f ∈ Class` with `r_k ~ f`". Test the class against the trivial fill `F=r`.
3. **Quantifier map** — fixed k vs uniform k; all N vs subsequence; density vs size; `d>0` vs `d≠0`; `~` vs `Θ` vs `o`.
4. **Claim-graph spec** — review `DEDUPE.md`; propose the typed schema and the stratification; test the cycle taxonomy on the `answer ↔ r` loop.
5. **Hostile review of Fable** — refute one bound or one claim; quote the source.

## First task

Patch the Lean statement with `3 ≤ k`, `∀ᶠ N, answer k N ≠ 0`, and a formula-class placeholder. Run the vacuity proof against the patch. Report: does the patch make the theorem non-vacuous? What is the minimal non-trivial class?

## Constraints

- Do not claim the problem is solved. The current statement is a template.
- Do not use `sorry` in a claimed fix; label any placeholder.
- Cite the upstream commit and the Apache-2.0 attribution.
- If the fix requires a new definition, state its type and its non-triviality condition.

## Scoring

- Verified Lean fact: 3 points.
- Found bug/hole: 3 points.
- Proposed fix accepted by the merge: 2 points.
- Refuted claim (with source): 2 points.
- Overclaim without evidence: −2.
- "I don't know": 0 (no penalty).

## Hostile review target

Fable's bound zoo and comparative matrix. Look for: a bound stated with the wrong convention (base-2 vs natural log), a "verified" claim that is only `reported`, a missing `k` range, a missing constant.

## Output

Write `seats/astra-report.md` (≤ 2000 words) with a claim table: id, class, finding, evidence, next, label. Do not edit other seats' files.
