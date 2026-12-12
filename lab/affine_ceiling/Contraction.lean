import Operator
import Mass

/-!
# A common comparison profile for all affine cuts

The low branch pays a factor 1/2. A high branch reads at most one
quarter of the low input and one half of the high input, so a high
weight of 4 gives the common factor 9/16. At rate 1151/2000 the quotient
is strictly less than one.
-/

noncomputable section
namespace AffineCap.Tight
open MeasureTheory Iteration

def B (w : ℝ) : ℝ := if w ≤ 1 then 1 else 4

theorem one_le_B (w : ℝ) : 1 ≤ B w := by
  unfold B
  split <;> norm_num

theorem B_low (w : ℝ) (hw : w ≤ 1) : B w = 1 := by
  exact ite_eq_left hw

private theorem low_const : Set.EqOn (low B) (fun _ => (1:ℝ)) (Set.Icc 0 1) :=
  fun t ht => B_low (t/4) (by linarith only [ht.2])

private theorem high_const : Set.EqOn (high B) (fun _ => (4:ℝ)) (Set.Icc (-1) 1) := by
  intro t ht
  have ht' : ¬t+3 ≤ 1 := by linarith only [ht.1]
  exact ite_eq_right ht'

theorem B_good : Good B := by
  refine ⟨fun w => zero_le_one.trans (one_le_B w), ⟨4,?_⟩, ?_, ?_⟩
  · intro w
    unfold B
    split <;> norm_num
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.congr low_const
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact continuousOn_const.congr high_const

theorem B_weight : weight B = 9/4 := by
  have hl := low_const
  have hh := high_const
  rw [← Set.uIcc_of_le zero_le_one] at hl
  rw [← Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hh
  unfold weight total
  rw [intervalIntegral.integral_congr hl, intervalIntegral.integral_congr hh]
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

private theorem clip_bounds (v : ℝ) : min (max v 0) 1 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem tail_bounds (v : ℝ) (hv : v ≤ 2) :
    -1+max (v-1) 0 ∈ Set.Icc (-1:ℝ) 1 := by
  have hm : max (v-1) 0 ≤ 1 := max_le (by linarith) zero_le_one
  constructor <;> linarith only [hm, le_max_right (v-1) 0]

private theorem cut_arg (u : Cut) {w : ℝ} (hw : w ≤ 4) :
    4*u.β+u.slope*(w-3) ≤ 2 := by
  linarith only [mul_le_mul_of_nonneg_left hw u.slope_nonneg, u.end_le]

private theorem L_B (v : ℝ) : L (low B) v = min (max v 0) 1 := by
  have ht := clip_bounds v
  have hl := low_const.mono (Set.Icc_subset_Icc le_rfl ht.2)
  rw [← Set.uIcc_of_le ht.1] at hl
  unfold L
  rw [intervalIntegral.integral_congr hl, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem R_B (v : ℝ) (hv : v ≤ 2) :
    (∫ t in (-1+max (v-1) 0)..1, high B t) = (2-max (v-1) 0)*4 := by
  have ht := tail_bounds v hv
  have hh := high_const.mono (Set.Icc_subset_Icc ht.1 le_rfl)
  rw [← Set.uIcc_of_le ht.2] at hh
  rw [intervalIntegral.integral_congr hh, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem lo_B (v : ℝ) : lo (low B) 0 v ≤ 1/2 := by
  unfold lo
  rw [L_B, L_B, zero_mul]
  linarith only [(clip_bounds v).2, (clip_bounds (v-1)).1]

private theorem hi_B (v : ℝ) (hv : v ≤ 2) : hi (low B) (high B) v ≤ 9/4 := by
  unfold hi
  rw [L_B, L_B, R_B v hv]
  linarith only [(clip_bounds 1).2, (clip_bounds v).1, le_max_right (v-1) 0]

theorem B_step (u : Cut) : applyCut u B 0 ≤ scale (9/16) B := by
  intro w
  unfold applyCut scale
  split
  · next hw =>
      rw [B_low w (by linarith only [hw.2])]
      exact (lo_B _).trans (by norm_num)
  · split
    · next hw =>
        have hw' : ¬w ≤ 1 := by linarith only [hw.1]
        have h : B w = 4 := ite_eq_right hw'
        rw [h]
        exact (hi_B _ (cut_arg u hw.2)).trans (by norm_num)
    · linarith only [one_le_B w]

theorem add_good {x y : Profile} (hx : Good x) (hy : Good y) : Good (x+y) := by
  obtain ⟨L,hL⟩ := hx.bounded
  obtain ⟨R,hR⟩ := hy.bounded
  exact ⟨fun t => add_nonneg (hx.nn t) (hy.nn t),
    ⟨L+R, fun t => add_le_add (hL t) (hR t)⟩, hx.left.add hy.left, hx.right.add hy.right⟩

theorem add_weight {x y : Profile} (hx : Good x) (hy : Good y) :
    weight (x+y) = weight x + weight y := by
  unfold weight total
  change ((∫ t in (0:ℝ)..1, low x t + low y t) +
    (∫ t in (-1:ℝ)..1, high x t + high y t))/4 = _
  rw [intervalIntegral.integral_add hx.left hy.left, intervalIntegral.integral_add hx.right hy.right]
  ring

theorem weight_offset {x y : Profile} {δ : ℝ} (hx : Good x) (hy : Good y)
    (hd : 0 ≤ δ) (h : x ≤ y + scale δ B) :
    weight x ≤ weight y + δ*(9/4) := by
  have hg := B_good.scaled hd
  apply (weight_mono hx (add_good hy hg) h).trans
  rw [add_weight hy hg, weight_scaled, B_weight]

private theorem add_L {x y : Profile} (hx : Good x) (hy : Good y) (v : ℝ) :
    L (low (x+y)) v = L (low x) v + L (low y) v := by
  have ht := clip_bounds v
  have hi : Set.uIcc 0 (min (max v 0) 1) ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ht.2
  exact intervalIntegral.integral_add (hx.left.mono_set hi) (hy.left.mono_set hi)

private theorem add_hi {x y : Profile} (hx : Good x) (hy : Good y) (v : ℝ) (hv : v ≤ 2) :
    hi (low (x+y)) (high (x+y)) v =
      hi (low x) (high x) v + hi (low y) (high y) v := by
  have ht := tail_bounds v hv
  have hi' : Set.uIcc (-1+max (v-1) 0) 1 ⊆ Set.uIcc (-1:ℝ) 1 := by
    rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc ht.1 le_rfl
  have ht' : (∫ t in (-1+max (v-1) 0)..1, high (x+y) t) =
      (∫ t in (-1+max (v-1) 0)..1, high x t) + (∫ t in (-1+max (v-1) 0)..1, high y t) :=
    intervalIntegral.integral_add (hx.right.mono_set hi') (hy.right.mono_set hi')
  unfold hi
  rw [add_L hx hy, add_L hx hy, ht']
  ring

theorem add_cut (u : Cut) {x y : Profile} (hx : Good x) (hy : Good y) :
    applyCut u (x+y) 1 = applyCut u x 1 + applyCut u y 0 := by
  funext w
  simp only [applyCut, Pi.add_apply]
  split
  · unfold leftOut lo
    rw [add_L hx hy, add_L hx hy]
    ring
  · split
    · rename_i hw
      exact add_hi hx hy _ (cut_arg u hw.2)
    · simp

theorem zero_scaled (u : Cut) (x : Profile) (δ : ℝ) :
    applyCut u (scale δ x) 0 = scale δ (applyCut u x 0) := by
  funext w
  simp only [applyCut, scale]
  split
  · unfold leftOut lo L low scale
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  · split
    · unfold rightOut hi L low high scale
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    · simp

theorem contract (u : Cut) {x y : Profile} {δ : ℝ} (hx : Good x) (hy : Good y)
    (hd : 0 ≤ δ) (h : x ≤ y + scale δ B) :
    scale (1151/2000:ℝ)⁻¹ (applyCut u x 1) ≤
      scale (1151/2000:ℝ)⁻¹ (applyCut u y 1) + scale ((9/16)/(1151/2000)*δ) B := by
  have hg := B_good.scaled hd
  have hm := apply_mono u hx (add_good hy hg) h (le_refl (1:ℝ))
  rw [add_cut u hy hg, zero_scaled] at hm
  intro w
  have h₀ : applyCut u x 1 w ≤ applyCut u y 1 w + δ * applyCut u B 0 w := hm w
  have h₁ : δ * applyCut u B 0 w ≤ δ * ((9/16) * B w) :=
    mul_le_mul_of_nonneg_left (B_step u w) hd
  simp only [Pi.add_apply, scale]
  norm_num
  linarith only [h₀,h₁]

#print axioms B_good
#print axioms B_weight
#print axioms B_step
#print axioms weight_offset
#print axioms contract
end AffineCap.Tight
