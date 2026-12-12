-- SPDX-License-Identifier: Apache-2.0
import GreenWolfMeasure
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Green–Wolf transfer for the continuous torus

The two invariance statements are derived from the normalized Haar measure.
The geometric seed and its small endpoint set remain explicit inputs.
-/
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace GreenWolfMeasure
noncomputable section

local instance : Mass ℝ≥0∞ where
  assoc := add_assoc
  comm := add_comm
  addZero := add_zero
  refl := le_refl
  trans := le_trans
  addMono := add_le_add

def contentOfMeasure {G : Type} [MeasurableSpace G] (μ : Measure G) : Content G ℝ≥0∞ where
  meas := MeasurableSet
  μ := μ
  full := MeasurableSet.univ
  inter := fun hs ht => hs.inter ht
  diff := fun hs ht => hs.diff ht
  empty := measure_empty
  nonneg := fun _ => zero_le
  split := fun _ ht => (measure_inter_add_sdiff _ ht).symm

theorem copies_eq_nsmul {G : Type} [AddMonoid G] (n : ℕ) (x : G) :
    copies n x = n • x := by
  induction n with
  | zero => rw [copies, zero_smul]
  | succ n ih => rw [copies, ih, succ_nsmul]

theorem haar_transfer {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [DivisibleBy G ℤ] (μ : Measure G) [μ.IsAddHaarMeasure]
    (N : ℕ) {A D : Set G} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (robust : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y → z-x ∈ D)
    (small : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * μ D < μ univ) :
    ∃ S, Admissible N S ∧ (N : ℝ≥0∞) * μ A ≤ S.length * μ univ := by
  have ht (t : G) := measurePreserving_add_right μ t
  have hd (k : ℕ) (hk : 0 < k) : MeasurePreserving (fun x => copies k x) μ μ := by
    have h : (k : ℤ) ≠ 0 := by omega
    simpa only [copies_eq_nsmul, natCast_zsmul] using measurePreserving_zsmul μ h
  have h := transfer (contentOfMeasure μ) add_zero N A D
    (by
      intro x y z v hx hy hz hm hv
      have h := robust x hx y hy z hz hm
      rwa [hv, add_sub_cancel_left] at h)
    (fun t => ⟨hA.preimage (ht t).measurable, (ht t).measure_preimage hA.nullMeasurableSet⟩)
    (fun d hpos _ => by
      have m := hd (d+d) (by omega)
      exact ⟨hD.preimage m.measurable, m.measure_preimage hD.nullMeasurableSet⟩)
    (by
      change ¬ μ univ ≤ copies _ (μ D)
      rw [copies_eq_nsmul, nsmul_eq_mul]
      exact not_le.mpr small)
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,?_⟩
  change copies N (μ A) ≤ copies S.length (μ univ) at hs
  simpa only [copies_eq_nsmul, nsmul_eq_mul] using hs

abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

theorem torus_transfer {d : ℕ} (N : ℕ) {A D : Set (Torus d)}
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (robust : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y → z-x ∈ D)
    (small : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * volume D < 1) :
    ∃ S, Admissible N S ∧ (N : ℝ≥0∞) * volume A ≤ S.length := by
  have hvol : volume (univ : Set (Torus d)) = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]
  have h := haar_transfer volume N hA hD robust (hvol.symm ▸ small)
  simpa only [hvol, mul_one] using h

/-- Supremum metric on a finite product of unit circles. -/
theorem box_volume {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (Metric.closedBall (0 : Torus d) δ) =
      (ENNReal.ofReal (min 1 (2 * δ))) ^ d := by
  rw [volume_pi_closedBall _ hδ]
  simp [AddCircle.volume_closedBall]

theorem box_transfer {d : ℕ} (N : ℕ) {A : Set (Torus d)}
    (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (robust : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y → ‖z-x‖ ≤ δ)
    (small : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (min 1 (2 * δ))) ^ d < 1) :
    ∃ S, Admissible N S ∧ (N : ℝ≥0∞) * volume A ≤ S.length := by
  apply torus_transfer N (D := Metric.closedBall (0 : Torus d) δ) hA
    Metric.isClosed_closedBall.measurableSet
  · simpa only [Metric.mem_closedBall, dist_zero_right] using robust
  · rwa [box_volume hδ]

theorem slice_index {w x : ℝ} {k : ℕ} (x₀ : 0 ≤ x) (h : x < (k : ℝ) * w) :
    ∃ j : Fin k, (j.val : ℝ)*w ≤ x ∧ x < ((j.val : ℝ)+1)*w := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_mul] at h; exact (not_lt.mpr x₀ h).elim
  | succ k ih =>
    by_cases e : x < (k : ℝ)*w
    · obtain ⟨j,hj⟩ := ih e
      exact ⟨⟨j.val, by omega⟩,hj⟩
    · exact ⟨⟨k, by omega⟩,not_lt.mp e,by simpa only [Nat.cast_succ] using h⟩

#print axioms haar_transfer
#print axioms torus_transfer
#print axioms box_transfer
/-- A bounded measurable approximate convex potential yields an actual
progression-free interval subset. Width, slack and endpoint radius are
explicit. The sum of k windows pays for one translate. -/
theorem shell_transfer {G : Type} [NormedAddCommGroup G] [MeasureSpace G]
    [BorelSpace G] [CompactSpace G] [DivisibleBy G ℤ] [IsAddHaarMeasure (volume : Measure G)]
    (huniv : volume (univ : Set G) = 1) (N : ℕ) {A : Set G}
    (hA : MeasurableSet A) {p : G → ℝ} (hp : Measurable p)
    {k : ℕ} (hk : 0 < k) {w δ slack : ℝ} (_hw : 0 < w) (hδ : 0 ≤ δ)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x < (k : ℝ) * w)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖z-x‖ ^ 2 ≤ p x + p z + slack)
    (hscale : 2*w + slack ≤ δ^2)
    (small : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * volume (Metric.closedBall (0 : G) δ) < 1) :
    ∃ S, Admissible N S ∧ (N : ℝ≥0∞) * volume A ≤ (k : ℝ≥0∞) * S.length := by
  let B : Fin k → Set G := fun j =>
    A ∩ p ⁻¹' Ico ((j.val : ℝ)*w) (((j.val : ℝ)+1)*w)
  have hcover : A ⊆ ⋃ j, B j := by
    intro x hx
    obtain ⟨j,hj⟩ := slice_index (hbound x hx).1 (hbound x hx).2
    exact mem_iUnion.mpr ⟨j,hx,hj⟩
  have ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => volume (B i)) ne
  have hmass : volume A ≤ (k : ℝ≥0∞) * volume (B j) := by
    apply (measure_mono hcover).trans
    apply (measure_iUnion_fintype_le volume B).trans
    simpa only [Finset.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => volume (B i)) (volume (B j)) hj
  have hB : MeasurableSet (B j) := hA.inter (measurableSet_Ico.preimage hp)
  have hrob : ∀ x ∈ B j, ∀ y ∈ B j, ∀ z ∈ B j, x+z = y+y → ‖z-x‖ ≤ δ := by
    rintro x ⟨hx,_,hx'⟩ y ⟨hy,hy',_⟩ z ⟨hz,_,hz'⟩ hm
    have hc := hconv x hx y hy z hz hm
    have sq : ‖z-x‖ ^ 2 ≤ δ^2 := by linarith
    nlinarith
  obtain ⟨S,hS,hcard⟩ := haar_transfer volume N (D := Metric.closedBall (0 : G) δ)
    hB Metric.isClosed_closedBall.measurableSet
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hrob)
    (by rwa [huniv])
  rw [huniv, mul_one] at hcard
  refine ⟨S,hS,?_⟩
  calc
    _ ≤ (N : ℝ≥0∞) * ((k : ℝ≥0∞) * volume (B j)) :=
        mul_le_mul_of_nonneg_left hmass zero_le
    _ = (k : ℝ≥0∞) * ((N : ℝ≥0∞) * volume (B j)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard zero_le

/-- A bounded measurable approximate convex potential yields an actual
progression-free interval subset. Width, slack and endpoint radius are
explicit. The sum of k windows pays for one translate. -/
theorem potential_transfer {d : ℕ} (N : ℕ) {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {k : ℕ} (hk : 0 < k) {w δ slack : ℝ} (_hw : 0 < w) (hδ : 0 ≤ δ)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x < (k : ℝ) * w)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖z-x‖ ^ 2 ≤ p x + p z + slack)
    (hscale : 2*w + slack ≤ δ^2)
    (small : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (min 1 (2 * δ))) ^ d < 1) :
    ∃ S, Admissible N S ∧ (N : ℝ≥0∞) * volume A ≤ (k : ℝ≥0∞) * S.length := by
  apply shell_transfer _ N hA hp hk _hw hδ hbound hconv hscale
  · rwa [box_volume hδ]
  · rw [volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]

#print axioms potential_transfer
end
end GreenWolfMeasure
