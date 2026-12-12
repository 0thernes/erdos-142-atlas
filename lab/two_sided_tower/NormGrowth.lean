-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Operator norm comparison on the actual space of continuous functions. -/
set_option autoImplicit false
namespace TwoSided
open Filter Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
local notation "Op" => C(X, ℝ) →L[ℝ] C(X, ℝ)

/-- Order preservation on continuous functions, expressed pointwise. -/
def PreservesOrder (T : Op) : Prop :=
  ∀ g h, (∀ x, g x ≤ h x) → ∀ x, T g x ≤ T h x

theorem preservesOrder_pow (T : Op) (mono : PreservesOrder T) (n : ℕ) :
    PreservesOrder (T ^ n) := by
  induction n with
  | zero => intro g h gh x; simpa using gh x
  | succ n ih =>
    intro g h gh x
    rw [pow_succ']
    exact mono _ _ (ih g h gh) x

theorem witness_pow (T : Op) (mono : PreservesOrder T) (f : C(X, ℝ))
    (l u : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (test : ∀ x, l * f x ≤ T f x ∧ T f x ≤ u * f x) (n : ℕ) (x : X) :
    l^n * f x ≤ (T^n) f x ∧ (T^n) f x ≤ u^n * f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have a := mono ((l^n) • f) ((T^n) f) (fun y => (ih y).1) x
    have b := mono ((T^n) f) ((u^n) • f) (fun y => (ih y).2) x
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at a b
    rw [pow_succ' T, pow_succ l, pow_succ u, mul_assoc, mul_assoc]
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (test x).1 (pow_nonneg hl n)) a,
      le_trans b (mul_le_mul_of_nonneg_left (test x).2 (pow_nonneg hu n))⟩

variable [Nonempty X]

/-- The operator norm is trapped at every finite power. -/
theorem norm_growth (T : Op) (mono : PreservesOrder T) (f : C(X, ℝ))
    (m M l u : ℝ) (hm : 0 < m) (hf : ∀ x, m ≤ f x ∧ f x ≤ M)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (test : ∀ x, l * f x ≤ T f x ∧ T f x ≤ u * f x) (n : ℕ) :
    l^n ≤ ‖T^n‖ ∧ ‖T^n‖ ≤ u^n * (M / m) := by
  have w := witness_pow T mono f l u hl hu test n
  obtain ⟨z⟩ := ‹Nonempty X›
  have hM := hm.trans_le ((hf z).1.trans (hf z).2)
  have hpos := hm.trans_le ((hf z).1.trans (f.apply_le_norm z))
  constructor
  · apply le_of_mul_le_mul_right _ hpos
    have a : ‖(l^n) • f‖ ≤ ‖(T^n) f‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      rw [ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg hl n) (hm.le.trans (hf x).1))]
      exact (w x).1.trans (((T^n) f).apply_le_norm x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl n)] at a
    exact a.trans ((T^n).le_opNorm f)
  · apply (T^n).opNorm_le_bound (by positivity)
    intro g
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    let c := ‖g‖ / m
    have hc : 0 ≤ c := by unfold c; positivity
    have cg (y : X) : ‖g‖ ≤ c * f y := by
      calc
        ‖g‖ = c * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ c * f y := mul_le_mul_of_nonneg_left (hf y).1 hc
    have ma := preservesOrder_pow T mono n
    have a := ma (-(c • f)) g (fun y => (neg_le_neg (cg y)).trans (g.neg_norm_le_apply y)) x
    have b := ma g (c • f) (fun y => (g.apply_le_norm y).trans (cg y)) x
    rw [map_neg, ContinuousMap.neg_apply] at a
    have cap : (T^n) (c • f) x ≤ u^n * (M / m) * ‖g‖ := by
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      calc
        _ ≤ c * (u^n * M) := mul_le_mul_of_nonneg_left
          ((w x).2.trans (mul_le_mul_of_nonneg_left (hf x).2 (pow_nonneg hu n))) hc
        _ = _ := by unfold c; ring
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(neg_le_neg cap).trans a, b.trans cap⟩

/-- The asymptotic norm growth exists and lies between the test constants. -/
theorem rate_bounds (T : Op) (mono : PreservesOrder T) (f : C(X, ℝ))
    (m M l u : ℝ) (hm : 0 < m) (hf : ∀ x, m ≤ f x ∧ f x ≤ M)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (test : ∀ x, l * f x ≤ T f x ∧ T f x ≤ u * f x) :
    ∃ r : ℝ, Tendsto (fun n : ℕ => ‖T^n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 r) ∧ l ≤ r ∧ r ≤ u := by
  have h : Submultiplicative (fun n : ℕ => ‖T^n‖) := by
    intro i j
    dsimp
    rw [pow_add]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have lim := h.tendsto_lim (fun n => (T^n).opNorm_nonneg)
  have bn := norm_growth T mono f m M l u hm hf hl hu test
  refine ⟨h.lim, lim, ?_, ?_⟩
  · apply ge_of_tendsto lim
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have a := Real.rpow_le_rpow (pow_nonneg hl n) (bn n).1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast hl hn] at a
    exact a
  · obtain ⟨z⟩ := ‹Nonempty X›
    have hM := hm.trans_le ((hf z).1.trans (hf z).2)
    have hq := div_pos hM hm
    have hc : Tendsto (fun n : ℕ => u * (M/m) ^ (n : ℝ)⁻¹) atTop (𝓝 u) := by
      have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (((Real.continuous_const_rpow hq.ne').tendsto 0).comp h0).const_mul u
    apply le_of_tendsto_of_tendsto lim hc
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have a := Real.rpow_le_rpow (T^n).opNorm_nonneg (bn n).2 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    rw [Real.mul_rpow (pow_nonneg hu n) hq.le, Real.pow_rpow_inv_natCast hu hn] at a
    exact a

/-- A uniform absolute error on the single witness controls the perturbed rate.
No bound on the norm of the difference of the operators is required. -/
theorem perturbed_rate (T S : Op) (mono : PreservesOrder S) (f : C(X, ℝ))
    (m M l u e : ℝ) (hm : 0 < m) (hf : ∀ x, m ≤ f x ∧ f x ≤ M)
    (hu : 0 ≤ u) (he : 0 ≤ e)
    (test : ∀ x, l * f x ≤ T f x ∧ T f x ≤ u * f x)
    (err : ∀ x, |S f x - T f x| ≤ e) :
    ∃ r : ℝ, Tendsto (fun n : ℕ => ‖S^n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 r) ∧
      max 0 (l - e/m) ≤ r ∧ r ≤ u + e/m := by
  apply rate_bounds S mono f m M _ _ hm hf (le_max_left _ _) (by positivity)
  intro x
  have hx := hm.le.trans (hf x).1
  have hh : e ≤ e/m * f x := by
    calc
      e = e/m * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf x).1 (div_nonneg he hm.le)
  obtain ⟨ha, hb⟩ := abs_le.mp (err x)
  have hz : 0 ≤ S f x := by
    have z := mono 0 f (fun y => hm.le.trans (hf y).1) x
    simpa using z
  rw [max_mul_of_nonneg _ _ hx, zero_mul, max_le_iff]
  exact ⟨⟨hz, by linarith only [hh, ha, (test x).1]⟩, by linarith only [hh, hb, (test x).2]⟩

#print axioms preservesOrder_pow
#print axioms witness_pow
#print axioms norm_growth
#print axioms rate_bounds
#print axioms perturbed_rate
end TwoSided
