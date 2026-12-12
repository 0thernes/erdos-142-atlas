-- SPDX-License-Identifier: Apache-2.0
import GreenWolfTorus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Amplification of a fixed measurable block

The radius and number of slices are chosen explicitly in the real-valued
corollary. No independence or limiting estimate is assumed.
-/
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace GreenWolfMeasure
noncomputable section

set_option synthInstance.maxSize 2048 in
theorem product_transfer {d k : ℕ} (N : ℕ) {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {m : ℕ} (hm : 0 < m) {w δ K slack : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K)
    (hbudget : (k : ℝ)*K < (m : ℝ)*w)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖z-x‖ ^ 2 ≤ p x + p z + slack)
    (hscale : 2*w + (k : ℝ)*slack ≤ δ^2)
    (small : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (min 1 (2 * δ))) ^ (k*d) < 1) :
    ∃ S, Admissible N S ∧ (N : ℝ≥0∞) * volume A ^ k ≤ (m : ℝ≥0∞) * S.length := by
  let B := Set.pi (univ : Set (Fin k)) (fun _ => A)
  let q : (Fin k → Torus d) → ℝ := fun x => ∑ i, p (x i)
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ => hA)
  have hq : Measurable q := by
    exact Finset.measurable_fun_sum (f := fun (i : Fin k) (x : Fin k → Torus d) => p (x i)) Finset.univ fun i _ => hp.comp (measurable_pi_apply i)
  have hb (x) (hx : x ∈ B) : 0 ≤ q x ∧ q x < (m : ℝ)*w := by
    constructor
    · exact Finset.sum_nonneg fun i _ => (hbound _ (hx i (mem_univ i))).1
    · refine lt_of_le_of_lt ?_ hbudget
      simpa only [Finset.card_fin,nsmul_eq_mul,q] using Finset.sum_le_card_nsmul
        Finset.univ (fun i => p (x i)) K (fun i _ => (hbound _ (hx i (mem_univ i))).2)
  have hc : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z = y+y →
      2*q y + ‖z-x‖^2 ≤ q x + q z + (k : ℝ)*slack := by
    intro x hx y hy z hz he
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      hconv _ (hx i (mem_univ i)) _ (hy i (mem_univ i)) _ (hz i (mem_univ i))
        (congrFun he i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    apply le_trans _ hsum
    refine add_le_add le_rfl ?_
    have hnorm : ‖z-x‖ ≤ Real.sqrt (∑ i, ‖z i - x i‖ ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun j => ‖z j - x j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)).mp hnorm
  have hv : volume (univ : Set (Fin k → Torus d)) = 1 := by
    have ht : volume (univ : Set (Torus d)) = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp [AddCircle.measure_univ]
    rw [volume_pi, Measure.pi_univ]
    simp only [ht, Finset.prod_const_one]
  have hsmall : (((N-1)/2 : ℕ) : ℝ≥0∞) *
      volume (Metric.closedBall (0 : Fin k → Torus d) δ) < 1 := by
    rw [volume_pi_closedBall _ hδ]
    simpa only [Pi.zero_apply, box_volume hδ, Finset.prod_const, Finset.card_fin,
        ← pow_mul, Nat.mul_comm d k] using small
  let _ : IsAddHaarMeasure (volume : Measure (Torus d)) := inferInstance
  let _ : SigmaFinite (volume : Measure (Torus d)) := inferInstance
  have h := shell_transfer (G := Fin k → Torus d) hv N hB hq hm hw hδ hb hc hscale hsmall
  simpa only [B, volume_pi_pi, Finset.prod_const, Finset.card_fin] using h

#print axioms product_transfer

/-- A concrete choice of parameters for a block of dimension d, repeated k times.
The positive endpoint margin uses floor((N−1)/2) < N. -/
theorem finite_bound {d : ℕ} {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {K : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖z-x‖ ^ 2 ≤ p x + p z)
    (N k : ℕ) (hN : 2 ≤ N) (hk : 1 ≤ k) :
    ∃ S, Admissible N S ∧ (N : ℝ) * (volume A).toReal^k *
        Real.exp (-2 * Real.log N / (k * (d : ℝ))) /
        (16 * (2 * (k : ℝ) * K + 1)) ≤ (S.length : ℝ) := by
  let t := - Real.log N / (k * (d : ℝ))
  let a := Real.exp t
  let δ := a / 4
  let w := δ^2 / 2
  let m := ⌊(k : ℝ)*K/w⌋₊ + 1
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hkd : 0 < (k : ℝ) * d := by positivity
  have ha : 0 < a := Real.exp_pos _
  have ha' : a ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.log_nonneg hn')) hkd.le)
  have hδ : 0 < δ := by unfold δ; positivity
  have hw : 0 < w := by unfold w; positivity
  have hpow : a ^ (k*d) = (N : ℝ)⁻¹ := by
    rw [show a = Real.exp t from rfl, ← Real.exp_nat_mul, Nat.cast_mul]
    have ht : (k : ℝ)*d*t = -Real.log N := by unfold t; field_simp
    rw [ht, Real.exp_neg, Real.exp_log hn]
  have hs : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (min 1 (2 * δ))) ^ (k*d) < 1 := by
    have hne : ((((N - 1) / 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (min 1 (2 * δ))) ^ (k*d)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    apply (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).mp
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)]
    have hq : (((N-1)/2 : ℕ) : ℝ) < N := by
      exact_mod_cast (show (N-1)/2 < N by omega)
    have hrad : min 1 (2 * δ) ≤ a := (min_le_right _ _).trans (by unfold δ; linarith)
    calc
      _ ≤ (((N-1)/2 : ℕ) : ℝ) * a^(k*d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad _) (by positivity)
      _ < (N : ℝ) * a^(k*d) := mul_lt_mul_of_pos_right hq (by positivity)
      _ = 1 := by rw [hpow, mul_inv_cancel₀ hn.ne']
  have hm : 0 < m := Nat.succ_pos _
  have hbudget : (k : ℝ)*K < (m : ℝ)*w := by
    apply (div_lt_iff₀ hw).mp
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((k : ℝ)*K/w)
  obtain ⟨S,hS,hsize⟩ := product_transfer (k := k) (slack := 0) N hA hp hm hw hδ.le
    hbound hbudget (by simpa using hconv) (by unfold w; linarith) hs
  have hcard : (N : ℝ) * (volume A).toReal ^ k ≤ (m : ℝ) * S.length := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) hsize
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow] using h
  have hm' : (m : ℝ) * w ≤ (k : ℝ) * K + w := by
    have h := (le_div_iff₀ hw).mp (Nat.floor_le (show 0 ≤ (k : ℝ)*K/w by positivity))
    simp only [m, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add_left h _
  have hm'' : (m : ℝ) * a^2 ≤ 16 * (2 * (k : ℝ) * K + 1) := by
    unfold w δ at hm'
    have hsq : a^2 ≤ 1 := by nlinarith
    linarith
  have he : Real.exp (-2 * Real.log N / (k * (d : ℝ))) = a^2 := by
    have h : -2 * Real.log N / (k * (d : ℝ)) = 2*t := by unfold t; ring
    rw [h, two_mul, Real.exp_add, pow_two]
  refine ⟨S,hS,?_⟩
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < 16 * (2 * (k : ℝ) * K + 1))).mpr
  calc
    _ ≤ (m : ℝ) * S.length * a^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = (S.length : ℝ) * ((m : ℝ) * a^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm'' (by positivity)

#print axioms finite_bound
/-- A maximizer exists because the lengths are bounded by N and the
empty list is admissible. The admissible lists themselves need no enumeration. -/
theorem maximum_exists (N : ℕ) :
    ∃ S, Admissible N S ∧ ∀ T, Admissible N T → T.length ≤ S.length := by
  let X := {S : List ℕ // Admissible N S}
  let z : X := ⟨[], by simp [Admissible]⟩
  have bound (T : X) : T.val.length ≤ N := by
    have hsub : T.val.toFinset ⊆ Finset.range N := by
      intro i hi
      exact Finset.mem_range.mpr (T.property.2.1 i (List.mem_toFinset.mp hi))
    simpa only [List.toFinset_card_of_nodup T.property.1, Finset.card_range]
      using Finset.card_le_card hsub
  obtain ⟨S,hS⟩ := bounded_max (f := fun T : X => T.val.length) z N bound
  exact ⟨S.val,S.property,fun T hT => hS ⟨T,hT⟩⟩

/-- Exact integer-interval extremum in real units. -/
def r3 (N : ℕ) : ℝ := ((Classical.choose (maximum_exists N)).length : ℝ)

theorem le_r3 {N : ℕ} {T : List ℕ} (hT : Admissible N T) : (T.length : ℝ) ≤ r3 N :=
  Nat.cast_le.mpr ((Classical.choose_spec (maximum_exists N)).2 T hT)

theorem r3_attained (N : ℕ) :
    ∃ T, Admissible N T ∧ r3 N = (T.length : ℝ) :=
  ⟨_, (Classical.choose_spec (maximum_exists N)).1, rfl⟩

#print axioms maximum_exists
#print axioms le_r3
#print axioms r3_attained
end
end GreenWolfMeasure
