# Corecursive deduplication — Erdős #142

The multi-model collaboration produces overlapping claims. The merge is not a text merge; it is a **fixed-point computation on a typed claim graph**. This file specifies the schema, the ten passes, the cycle taxonomy, the fixed-point theorem, and the 54/202 case study.

---

## 1. Why "corecursive"

The problem's answer function is defined by the theorem that is proved by finding the answer:

```lean
def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k
```

The loop `answer → r → answer` is the problem's self-reference. The "gauge freedom" is asymptotic equivalence; the "gauge fixing" is the formula class. The claim graph contains a node for the answer function and an edge "is defined by" back to the theorem; the fixed point is the final coalgebra of the asymptotic-equivalence functor. The self-model is the greatest fixed point of the "claims about claims" operator, stratified to avoid paradox.

---

## 2. The claim schema

```json
{
  "id": "string",
  "seat": "Astra|Fable|Neon|GLM|human",
  "zone": "Everything|...|Meta",
  "class": "bug|error|issue|problem|concern|dilemma|conflict|gap|hole|blindspot",
  "statement": "string",
  "quantifiers": "string",
  "conditions": "string",
  "proof_status": "verified|proof-checked|paper-only|computer-assisted|conjecture|speculation|reported|derived|unverified",
  "evidence": ["src:S09", "test:lab/out/results.json", "lean:Opus142Vacuity"],
  "confidence": 0.0,
  "supports": ["id"],
  "contradicts": ["id"],
  "dual_of": "id|null",
  "subsumes": ["id"],
  "status": "open|fixed|accepted|refuted|unknown"
}
```

---

## 3. Ten passes

1. **Ingest** — claims only; no prose-only claims. Each claim has a source or a test.
2. **Normalize** — notation, quantifiers, "eventually", `O/Ω/Θ/~`, `d>0` vs `d≠0`, non-trivial conventions, base-2 vs natural logs, `r_k` vs `r(k,N)`.
3. **Fingerprint** — hash the normalized statement and typed scope and assessment fields. Preserve explicitly contested identities. The implementation uses a deterministic text normalization.
4. **Subsume** — stronger ⇒ weaker; keep the weaker in the strength lattice (T-exponent > T-constant > T-multiplicative > T-relative? No: relative is strongest; the lattice is `relative ⇒ multiplicative ⇒ constant ⇒ exponent`).
5. **Contradict** — create conflict nodes; never delete. A conflict is a finding, not an error.
6. **Cycle detection** — strongly connected components; classify definitional / corecursive / vicious / benign.
7. **Stratify** — object (sets, numbers) / construction (digit systems, forbidding families) / asymptotic (formulas, exponents) / meta (claims about claims). Edges go upward or are marked "reflection"; this avoids Russell-style paradox in the self-model.
8. **Evidence closure** — propagate from direct evidence and definitional seeds along outgoing support edges. Exclude refutations and rejected cycles. Preserve conflicts and ungrounded claims in the output.
9. **Self-audit** — coverage matrix (zones × sources); empty cells = unknown unknowns; the self-model is the graph's meta-node.
10. **Re-dedupe** — re-ingest the emitted claims. Compare claims, evidence closure, conflicts and cycles across both runs.

---

## 4. Cycle taxonomy

| Type | Example | Handling |
|---|---|---|
| Definitional | `r` ↔ AP-free | keep; no evidence needed |
| Corecursive | `answer` ↔ `r` | gauge; require formula class |
| Vicious | A supports B, B supports A, no external evidence | flag; require external evidence |
| Benign | mutual support with external evidence | keep; mark |

The `answer := r` loop is corecursive and **trivial**; the trivial fill is a "zero mode" that must be excluded by the formula class.

---

## 5. Evidence reachable in the claim graph

After excluding refuted and disallowed cyclic entries, start with the direct-evidence and definitional seeds. Repeatedly add eligible targets of outgoing support edges from reached entries. This computes the least closed set containing the seeds. A finite graph guarantees termination. A path records the submitted support relationship. The truth of the mathematical claim still depends on its evidence. Conflict and unknown states remain visible.

**Idempotence.** The dedupe of the dedupe is the same fixed point. The test `dedupe(dedupe(C)) == dedupe(C)` is the convergence criterion.

---

## 6. The 54/202 case study

At `k=3`, `D≤8`, the 256 subsets of `{1..8}` split:
- **54** force density `4/9`; **202** admit a higher density.
- **13** inclusion-minimal sufficient families; **19** inclusion-maximal insufficient families.
- The two four-step sufficient families are `{1,2,3,4}` and `{2,4,6,8}` (dilates); the other eleven have five steps.
- The 19 maximal insufficient families are the boundary of the "higher density" region.

The 13 minimal sufficient families:

```
(1,2,3,4) (2,4,6,8)
(1,3,4,5,6) (1,3,4,5,7) (2,3,4,5,7) (1,3,4,6,7) (2,3,4,6,7)
(1,4,5,6,7) (1,2,3,5,8) (2,3,5,6,8) (1,2,3,7,8) (2,3,5,7,8) (1,2,6,7,8)
```

The naive merge by value collapses all 13 into one node "4/9" and loses 12 witnesses. The correct merge key is:

```
(host group, length regime, forbidden steps, normalization, error guarantee,
 witness or proof dependency)
```

The dilates `{1,2,3,4}` and `{2,4,6,8}` have the same density but different constraint sets; they are **dual**, not duplicate. This is the concrete implementation of "keep all gaps": same value, different constraints, different witnesses, different claims.

---

## 7. The merge rule

Merge two claims only if:
1. the host group is the same (integers, `Z/NZ`, `F_p^n`, `Z_m^d`);
2. the length regime is the same (fixed k, growing k, k=3);
3. the forbidden steps are the same (`D`, `S`, all steps);
4. the normalization is the same (base-2 vs natural logs; density vs size; `d>0` vs `d≠0`);
5. the error guarantee is the same (exponent, constant, multiplicative, relative);
6. the witness/proof dependencies are compatible.

The implementation also checks normalized quantifiers and hypotheses, assessment and proof status, formula guards, cycle hints, and case-sensitive mathematical symbols. Incompatible assessments remain separate rows even when the words match. The audit regression reverses the input order and checks that the refutation survives both passes.

If any differs, keep both and link with `dual_of`, `subsumes`, or `contradicts`.

---

## 8. The self-audit

The coverage matrix is `zones × sources`. Empty cells are the unknown unknowns. The meta-claim "this atlas is complete relative to the source set" is itself a claim; its falsification is a missing zone/source. The current empty cells:

- large-D `β_k(D)` (D>13);
- the exact `α_{3,19}` value;
- the all-N entropy ratio;
- the Kıral verification;
- the Raghavan constant;
- the k≥4 1/6 transfer;
- the no-limit theorem;
- the formula-class definition.

The self-portrait is the heatmap of these cells. The atlas is judged by the quality of its holes.

---

## 9. Implementation plan

`lab/dedupe.py` (to build):
- `Claim` dataclass; `normalize`; `fingerprint`; `subsumes`; `conflict`; `scc`; `stratify`; `fixed_point`; `self_audit`.
- Tests: duplicate merge; subsumption; conflict retention; cycle classification; idempotence; self-loop; trivial-fill detection; gauge check; 54/202 merge.
- The demo uses the 13 minimal sufficient families and the 19 maximal insufficient families; it shows the naive vs correct merge.
- The fixed point is written to `lab/out/dedupe.json`; the self-audit matrix to `lab/out/coverage.csv`.
