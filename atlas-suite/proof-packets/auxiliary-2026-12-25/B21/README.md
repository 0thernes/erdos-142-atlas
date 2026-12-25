# B21 / OP13B: exact additive headroom and variable-round composition

**Status:** private research receipt; Lean 4.35.0 elaboration passed. Not a stronger AP bound or a closure of M03/M04.

Define `loss L es` as the sum of the natural-number powers `L^e` over a list of phase exponents. The following are proved in `ExponentComposition.lean`:

* `upper_uniform`: for L>0 and e≤a for every e in es, loss≤length(es)·L^a.
* `variable_round_budget`: for L>0, length(es)≤L^b and each exponent≤a imply loss≤L^(a+b). This supports heterogeneous bounded per-round exponents under a *separately established* round-count bound.
* `member_lt_loss`: if L>0 and at least two phases occur, each member power is strictly less than their total cost.
* `exact_additive_headroom`: given L≥2 and 2≤length(es)≤L, loss≤L^E iff every e in es satisfies e<E. Necessity: each phase contributes at least one; a phase already using the full budget cannot coexist with another. Sufficiency: each e≤E−1, so at most L terms each≤L^(E−1) sum to at most L^E. E=0 is impossible under the nonempty assumptions. This is an exact **unit-coefficient, non-overlapping additive cost model**. It does not forbid a big-O bound with exponent max(e), where constants are allowed, or establish any one-unit loss for an actual density-increment algorithm. If a proof can reuse codimension or exploit amortization, the sum model must first be justified.
* `multiply_budget_iff`: given L≥2, L^a·L^b≤L^E iff a+b≤E.
* `controls`: five conjunctions give exact numeric positive/negative controls, including L=2, es=[3,3], E=3 (16>8); L=2, es=[2,2,2], E=3 (12>8) when length≤L fails; three phases at base 3 and exponent 2 exactly fill exponent 3; zero coefficient makes exponent inference invalid.

`source-and-replay.json` binds four pinned local Git source blobs (SHA-1 Git blob hash recalculated and SHA-256) and their exact theorem headers. The older B21 arithmetic law assumes L^a L^b≤logN; the campaign product law assumes (cR L)(cD L^a)≤n; the all-order law instead assumes logN≤C L^a L^b. These are arithmetic implications, not evidence that an analytic monolithic or variable-round proof actually attains a targeted asymptotic exponent. The old hypothetical real exponent comparison is scope-distinct from the new exact budget result.

Independent Python replay covers 170,625 exact headroom cases, 21,032 variable-round feasible cases and 2,560 multiplicative cases, 194,217 checks total, plus direct negative controls. Build axiom reports: six printed results; controls have no axioms, others use only standard Lean propext, Quot.sound, and/or Classical.choice. No Mathlib, no sorry, no native_decide. No external push. Next prerequisite for M03/M04 is to express the actual increment process as an accounting sequence with proved round/cost/ambient-budget inequalities; this packet does not assert such a process exists.

Fresh replay: `leanchecker --fresh ExponentComposition` with LEAN_PATH set to this private packet completed exit 0 (empty `kernel.log`); same local Lean toolchain.
