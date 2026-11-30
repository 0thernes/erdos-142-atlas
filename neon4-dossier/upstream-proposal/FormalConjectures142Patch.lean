/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.

PROPOSED NON-VACUOUS SPECIFICATION PATCH FOR `FormalConjectures/ErdosProblems/142.lean`
(Draft proposal artifact; NOT an unsolicited upstream PR.)

Fixes four audited defects in upstream `142.lean`:
  1. Adds `(hk : 3 ≤ k)` to `erdos_142` and `erdos_142.variants.isTheta`.
  2. Replaces `def answer := sorry` with an inductive Hardy logarithmico-exponential AST
     `HardyLETerm` (class F1), syntactically blocking the tautological `answer := r` fill.
  3. Bundles eventual positivity `∀ᶠ N in atTop, 0 < f N` as a proposition (ZERO custom axioms!).
  4. Flags `erdos_142.variants.lower` (misnamed upper bound `o(N / log N)`) as cross-referenced
     against `3.lean` (`openai/math` Lean bound `(log log N)^{1+η}` for `k ≥ 3`, trivial `r 2 N = 1`).
-/

-- Below is the drop-in FormalConjectures / Mathlib-compatible specification patch:
/-
module

public import FormalConjecturesUtil

@[expose] public section

open Asymptotics Filter

namespace Erdos142

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

/-- Inductive syntactic class F1 of closed-form Hardy logarithmico-exponential expressions
    in `N : ℕ` (with explicit real parameters). Because this is a finite inductive syntax tree
    with no opaque `r`-oracle constructor, `answer := r` is syntactically unexpressible. -/
inductive HardyLETerm : Type
  | const (c : ℝ) : HardyLETerm
  | varN : HardyLETerm
  | add (e₁ e₂ : HardyLETerm) : HardyLETerm
  | sub (e₁ e₂ : HardyLETerm) : HardyLETerm
  | mul (e₁ e₂ : HardyLETerm) : HardyLETerm
  | div (e₁ e₂ : HardyLETerm) : HardyLETerm
  | exp (e : HardyLETerm) : HardyLETerm
  | log (e : HardyLETerm) : HardyLETerm
  | rpow (e : HardyLETerm) (α : ℝ) : HardyLETerm

/-- Denotational semantics of a closed-form `HardyLETerm` evaluated at `N : ℕ`. -/
noncomputable def HardyLETerm.eval : HardyLETerm → ℕ → ℝ
  | .const c, _ => c
  | .varN, N => (N : ℝ)
  | .add e₁ e₂, N => e₁.eval N + e₂.eval N
  | .sub e₁ e₂, N => e₁.eval N - e₂.eval N
  | .mul e₁ e₂, N => e₁.eval N * e₂.eval N
  | .div e₁ e₂, N => e₁.eval N / e₂.eval N
  | .exp e, N => Real.exp (e.eval N)
  | .log e, N => Real.log (e.eval N)
  | .rpow e α, N => (e.eval N) ^ α

/-- Non-vacuous F1 formulation of Erdős #142 (asymptotic formula for `k ≥ 3`):
    there exists a closed-form `HardyLETerm` `e` that is eventually strictly positive
    and satisfies `r_k(N) ~ e.eval N` as `N → ∞`. -/
@[category research open, AMS 11]
theorem erdos_142_nonvacuous_F1 (k : ℕ) (hk : 3 ≤ k) :
    ∃ e : HardyLETerm,
      (∀ᶠ N in atTop, 0 < e.eval N) ∧
      (fun N => (r k N : ℝ)) ~[atTop] e.eval := by
  sorry

/-- Non-vacuous F1 formulation of the order-of-magnitude variant (`k ≥ 3`). -/
@[category research open, AMS 11]
theorem erdos_142_isTheta_nonvacuous_F1 (k : ℕ) (hk : 3 ≤ k) :
    ∃ e : HardyLETerm,
      (∀ᶠ N in atTop, 0 < e.eval N) ∧
      (fun N => (r k N : ℝ)) =Θ[atTop] e.eval := by
  sorry

/-- Non-vacuous defect-exponent existence question for `k = 3`:
    does `G_3(N) = log(N / r_3(N))` admit a limiting exponent `β ∈ [1/6, 1/2]`
    such that `log G_3(N) / log log N → β`? (Open; allows non-existence!) -/
@[category research open, AMS 11]
theorem erdos_142_defect_exponent_exists_three :
    ∃ β : ℝ, (1 / 6 : ℝ) ≤ β ∧ β ≤ (1 / 2 : ℝ) ∧
      Tendsto (fun N : ℕ => Real.log (Real.log ((N : ℝ) / (r 3 N : ℝ))) / Real.log (Real.log N))
        atTop (nhds β) := by
  sorry

/-- Audit note on existing `erdos_142.variants.lower`:
    1. States an UPPER bound `r_k(N) = o(N / log N)` despite being named `lower`.
    2. For `k = 2`, `r 2 N = 1 = o(N / log N)` trivially.
    3. For `k ≥ 3`, implied by `openai/math` Lean-checked `QuantitativeDensityTheorem`
       (`r_k(N) ≤ N * exp(-c_k * (log log N)^{1+η})`), already accepted in `3.lean`
       (`erdos_3`), subject to independent human review and `k ≥ 2` bridge between
       `OAI.Erdos3.APFree` and `FormalConjectures.IsAPOfLengthFree`. -/
end Erdos142
-/
