import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Local audit of candidate formula specifications. None of these statements assumes
the open Erdős conjecture or imports its placeholder answer. -/

open Asymptotics Filter
open scoped Topology

namespace Erdos142FormulaAudit

/-- A singleton in the actual upstream extremal model works at every positive length. -/
theorem maxCard_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 < Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply Nat.lt_of_succ_le
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro n ⟨s, hs, _, rfl⟩
    exact Finset.card_le_card hs
  · refine ⟨{1}, ?_, ?_, by simp⟩
    · simpa using hN
    · intro t ht hap
      rw [← hap.card]
      change t.encard ≤ 1
      exact (Set.encard_mono ht).trans (by simp)

/-- Positivity follows from equivalence whenever the target is eventually positive. -/
theorem candidate_nonzero {r f : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (h : r ~[atTop] f) : ∀ᶠ n in atTop, f n ≠ 0 :=
  (h.symm.eventually_pos hr).mono fun _ hn => hn.ne'

theorem maxCard_candidate_nonzero (k : ℕ) (f : ℕ → ℝ)
    (h : (fun n => (Set.IsAPOfLengthFree.maxCard k n : ℝ)) ~[atTop] f) :
    ∀ᶠ n in atTop, f n ≠ 0 := by
  apply candidate_nonzero _ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact_mod_cast maxCard_pos hn k

theorem zero_equivalent_zero : (0 : ℕ → ℝ) ~[atTop] 0 := IsEquivalent.refl

/-- A quantitative little-o estimate excludes the proposed scale from equivalence. -/
theorem exclude_littleO_scale {r f : ℕ → ℝ} (hsmall : r =o[atTop] f)
    (hf : ∀ᶠ n in atTop, f n ≠ 0) : ¬ (r ~[atTop] f) := by
  intro h
  have hone := (isEquivalent_iff_tendsto_one hf).1 h
  exact zero_ne_one (tendsto_nhds_unique hsmall.tendsto_div_nhds_zero hone)

/-- A finite expression tree, with rational literals and no sequence parameter. -/
inductive Formula where
  | argument
  | lit (value : ℚ)
  | add (lhs rhs : Formula)
  | mul (lhs rhs : Formula)
  | inv (value : Formula)
  | log (value : Formula)
  | exp (value : Formula)
  deriving Inhabited, Countable

noncomputable def Formula.eval : Formula → ℕ → ℝ
  | .argument, n => n
  | .lit q, _ => q
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n
  | .inv a, n => (a.eval n)⁻¹
  | .log a, n => Real.log (a.eval n)
  | .exp a, n => Real.exp (a.eval n)

def HasFormula (f : ℕ → ℝ) : Prop := ∃ e : Formula, f ~[atTop] e.eval

/-- On the cofinal slice n = pair j t, choose the less compatible of 1 and 2
for the j-th candidate at that n. -/
private noncomputable def spike (g : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if g n.unpair.1 n < 3 / 2 then 2 else 1

theorem positive_diagonal (g : ℕ → ℕ → ℝ) :
    ∃ f : ℕ → ℝ, (∀ n, f n = 1 ∨ f n = 2) ∧ ∀ j, ¬ (f ~[atTop] g j) := by
  refine ⟨spike g, ?_, ?_⟩
  · intro n
    unfold spike
    split <;> simp
  · intro j h
    have hb := h.symm.isLittleO.bound (show (0 : ℝ) < 1/5 by norm_num)
    obtain ⟨t, ht⟩ := eventually_atTop.1 hb
    specialize ht (Nat.pair j t) (Nat.right_le_pair _ _)
    simp only [Pi.sub_apply, Real.norm_eq_abs, spike, Nat.unpair_pair] at ht
    split at ht <;> rename_i hx
    · norm_num at ht
      linarith [neg_le_abs (g j (Nat.pair j t) - 2)]
    · norm_num at ht
      linarith [le_abs_self (g j (Nat.pair j t) - 1)]

/-- The concrete grammar represents some targets and misses a bounded, positive one. -/
theorem grammar_nonvacuity :
    HasFormula (fun n => (n : ℝ)) ∧
      ∃ f : ℕ → ℝ, (∀ n, f n = 1 ∨ f n = 2) ∧ ¬ HasFormula f := by
  refine ⟨⟨Formula.argument, IsEquivalent.refl⟩, ?_⟩
  obtain ⟨codes, hcodes⟩ := exists_surjective_nat Formula
  obtain ⟨f, hvals, hexcl⟩ := positive_diagonal (fun j => (codes j).eval)
  refine ⟨f, hvals, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨j, rfl⟩ := hcodes e
  exact hexcl j he

/-- Equivalent exponentiated deficits require additive error tending to zero. -/
theorem equivalent_exp_iff_defect (D E : ℕ → ℝ) :
    (fun n => Real.exp (-D n)) ~[atTop] (fun n => Real.exp (-E n)) ↔
      Tendsto (fun n => D n - E n) atTop (𝓝 0) := by
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ => (Real.exp_pos _).ne')]
  have hdiv : (fun n => Real.exp (-D n)) / (fun n => Real.exp (-E n)) =
      (fun n => Real.exp (-(D n - E n))) := by
    funext n
    simp [← Real.exp_sub, sub_eq_add_neg, add_comm]
  rw [hdiv]
  constructor
  · intro h
    simpa using (h.log one_ne_zero).neg
  · intro h
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (-(0 : ℝ))).comp h.neg

/-- A fixed nonzero error is bounded, yet already changes the multiplicative asymptotic. -/
theorem bounded_gap_example :
    ¬ ((fun _ : ℕ => Real.exp (-(1 : ℝ))) ~[atTop] (fun _ : ℕ => Real.exp (-(0 : ℝ)))) := by
  rw [equivalent_exp_iff_defect]
  simp

#print axioms maxCard_pos
#print axioms candidate_nonzero
#print axioms maxCard_candidate_nonzero
#print axioms zero_equivalent_zero
#print axioms exclude_littleO_scale
#print axioms positive_diagonal
#print axioms grammar_nonvacuity
#print axioms equivalent_exp_iff_defect
#print axioms bounded_gap_example

end Erdos142FormulaAudit
