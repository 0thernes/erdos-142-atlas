import Setup

/-!
# Shape inequalities for the affine volume operator

The truncated primitive of the low profile is nondecreasing and
1-Lipschitz in the clipped endpoint. This controls the sliding window
even at both breakpoints. The integral on the upper half decreases
as its lower endpoint moves to the right.
-/

open MeasureTheory
namespace AffineCap.Tight

private theorem diff_L (F : ℝ → ℝ) (hf : MonotoneOn F (Set.Icc 0 1))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t ∧ F t ≤ 1000/1151)
    {u v : ℝ} (huv : u ≤ v) :
    0 ≤ L F v - L F u ∧
      L F v - L F u ≤ min (max v 0) 1 - min (max u 0) 1 := by
  let x := min (max u 0) 1
  let y := min (max v 0) 1
  have hx : 0 ≤ x := le_min (le_max_right _ _) (by norm_num)
  have hy : y ≤ 1 := min_le_right _ _
  have hxy : x ≤ y := min_le_min (max_le_max huv le_rfl) le_rfl
  have hfi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ 1) :
      IntervalIntegrable F volume a b := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hf.mono (Set.Icc_subset_Icc ha hb')
  have ht : L F v - L F u = ∫ t in x..y, F t :=
    intervalIntegral.integral_interval_sub_left
      (hfi le_rfl (hx.trans hxy) hy) (hfi le_rfl hx (hxy.trans hy))
  rw [ht]
  constructor
  · apply intervalIntegral.integral_nonneg hxy
    exact fun t h => (hb t ⟨hx.trans h.1, h.2.trans hy⟩).1
  · have hl : (∫ t in x..y, F t) ≤ ∫ _ in x..y, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on hxy (hfi hx hxy hy) intervalIntegrable_const
      exact fun t h => (hb t ⟨hx.trans h.1, h.2.trans hy⟩).2.trans (by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hl
    exact hl

theorem lo_shape (F : ℝ → ℝ) (hf : MonotoneOn F (Set.Icc 0 1))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t ∧ F t ≤ 1000/1151) :
    MonotoneOn (lo F 1) (Set.Icc 0 2) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 2, 0 ≤ lo F 1 t ∧ lo F 1 t ≤ 1/2 := by
  have hm : MonotoneOn (lo F 1) (Set.Icc 0 2) := by
    intro u hu v hv huv
    have h₀ := (diff_L F hf hb huv).1
    have h₁ := (diff_L F hf hb (show u-1 ≤ v-1 by linarith)).2
    have hu1 : max (u-1) 0 ≤ (1:ℝ) := max_le (by linarith [hu.2]) (by norm_num)
    have hv1 : max (v-1) 0 ≤ (1:ℝ) := max_le (by linarith [hv.2]) (by norm_num)
    rw [min_eq_left hu1, min_eq_left hv1] at h₁
    unfold lo
    linarith only [h₀, h₁]
  refine ⟨hm, ?_⟩
  intro t ht
  have h₀ : lo F 1 0 = 0 := by norm_num [lo, L]
  have h₂ : lo F 1 2 = 1/2 := by norm_num [lo, L]
  exact ⟨h₀.ge.trans (hm ⟨le_rfl, by norm_num⟩ ht ht.1),
    (hm ht ⟨by norm_num, le_rfl⟩ ht.2).trans h₂.le⟩

theorem hi_shape (F g : ℝ → ℝ) (hf : MonotoneOn F (Set.Icc 0 1))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t ∧ F t ≤ 1000/1151)
    (hg : AntitoneOn g (Set.Icc (-1:ℝ) 1)) (hn : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ g t) :
    AntitoneOn (hi F g) (Set.Icc (-2:ℝ) 2) ∧
      ∀ t ∈ Set.Icc (-2:ℝ) 2, 0 ≤ hi F g t := by
  have hm : AntitoneOn (hi F g) (Set.Icc (-2:ℝ) 2) := by
    intro u _ v hv huv
    let x := -1 + max (u-1) 0
    let y := -1 + max (v-1) 0
    have hx : -1 ≤ x := by
      unfold x
      linarith only [le_max_right (u-1) 0]
    have hy : y ≤ 1 := by
      have hbnd : max (v-1) 0 ≤ (1:ℝ) := max_le (by linarith [hv.2]) (by norm_num)
      unfold y
      linarith
    have hxy : x ≤ y :=
      by
        unfold x y
        linarith only [max_le_max (show u-1 ≤ v-1 by linarith) (le_refl (0:ℝ))]
    have hgi {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb' : b ≤ 1) :
        IntervalIntegrable g volume a b := by
      apply AntitoneOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact hg.mono (Set.Icc_subset_Icc ha hb')
    have hl : 0 ≤ ∫ t in x..y, g t := by
      apply intervalIntegral.integral_nonneg hxy
      exact fun t ht => hn t ⟨hx.trans ht.1, ht.2.trans hy⟩
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (hgi hx hxy hy) (hgi (hx.trans hxy) hy le_rfl)
    change (L F 1 - L F v + (∫ t in y..1, g t))/4 ≤
      (L F 1 - L F u + (∫ t in x..1, g t))/4
    linarith only [hl, hs, (diff_L F hf hb huv).1]
  refine ⟨hm, ?_⟩
  intro t ht
  have h₂ : 0 ≤ hi F g 2 := by
    have h0 : 0 ≤ ∫ t in (0:ℝ)..1, g t := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      exact fun t ht => hn t ⟨by linarith [ht.1], ht.2⟩
    norm_num [hi, L]
    linarith only [h0]
  exact h₂.trans (hm ht ⟨by norm_num, le_rfl⟩ ht.2)

theorem shape_bound : ShapeBound := by
  intro F g b s hb hs hu hf hg hF hG
  obtain ⟨hl, hq⟩ := lo_shape F hf hF
  have hh := (hi_shape F g hf hF hg hG).1
  have low_arg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : b+s*t ∈ Set.Icc (0:ℝ) 2 := by
    exact ⟨add_nonneg hb (mul_nonneg hs ht.1),
      by linarith only [hu, mul_le_mul_of_nonneg_left ht.2 hs]⟩
  have high_arg (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : b+s*t ∈ Set.Icc (-2:ℝ) 2 := by
    exact ⟨by linarith only [hb, hu, mul_le_mul_of_nonneg_left ht.1 hs],
      by linarith only [hu, mul_le_mul_of_nonneg_left ht.2 hs]⟩
  refine ⟨?_, ?_, fun t ht => (hq _ (low_arg t ht)).2⟩
  · intro x hx y hy hxy
    exact hl (low_arg x hx) (low_arg y hy)
      (by linarith only [mul_le_mul_of_nonneg_left hxy hs])
  · intro x hx y hy hxy
    exact hh (high_arg x hx) (high_arg y hy)
      (by linarith only [mul_le_mul_of_nonneg_left hxy hs])

#print axioms lo_shape
#print axioms hi_shape
#print axioms shape_bound
end AffineCap.Tight
