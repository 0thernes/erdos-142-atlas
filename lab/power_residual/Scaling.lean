import Envelope
import Harmonic

/-!
# Normalization of a monotone fixed point

Dividing by the square root of the logarithm makes both weights equal.
To prove boundedness, keep taking a child of no greater normalized value
until the chosen index crosses a given target. Its logarithm overshoots
that of the target by a factor of at most nine.
-/

namespace Defect142

private noncomputable def radius (n : ℕ) : ℝ := Real.sqrt (Real.log (n : ℝ))

private theorem radius4 (n : ℕ) : radius (n ^ 4) = 2 * radius n := by
  unfold radius
  rw [Nat.cast_pow, Real.log_pow, Real.sqrt_mul (by positivity)]
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem radius9 (n : ℕ) : radius (n ^ 9) = 3 * radius n := by
  unfold radius
  rw [Nat.cast_pow, Real.log_pow, Real.sqrt_mul (by positivity)]
  rw [show ((9 : ℕ) : ℝ) = (3 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem radius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < radius n :=
  Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast (show 1 < n from hn)))

private theorem crossing (q : ℕ → ℝ)
    (hav : ∀ n, q n = (q (n ^ 4) + q (n ^ 9)) / 2)
    (n : ℕ) (hn : 2 ≤ n) : ∃ m : ℕ, n ≤ m ∧ m ≤ n ^ 9 ∧ q m ≤ q 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨2, le_rfl, by decide, le_rfl⟩
  | succ n hn ih =>
    obtain ⟨m, hm, hm', hq⟩ := ih
    have upper := Nat.pow_le_pow_left (Nat.le_succ n) 9
    rcases hm.eq_or_lt with he | hlt
    · subst n
      have lt4 : m < m ^ 4 := by
        simpa using Nat.pow_lt_pow_right (show 1 < m from hn) (show 1 < 4 by decide)
      have le9 : m ^ 4 ≤ m ^ 9 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      by_cases h : q (m ^ 4) ≤ q m
      · exact ⟨m ^ 4, lt4, le9.trans upper, h.trans hq⟩
      · exact ⟨m ^ 9, lt4.trans_le le9, upper, by linarith [hav m]⟩
    · exact ⟨m, hlt, hm'.trans upper, hq⟩

/-- A monotone fixed point of the weighted averaging operator satisfies
both exact dilation identities. -/
theorem scaling (v : ℕ → ℝ) (hm : Monotone v) (h : ∀ n, v n = step v n) :
    (∀ n, v (n ^ 4) = 2 * v n) ∧ (∀ n, v (n ^ 9) = 3 * v n) := by
  let q : ℕ → ℝ := fun n => v n / radius n
  have hz : v 0 = 0 := by
    have hz := h 0
    norm_num [step] at hz
    linarith
  have h1 : v 1 = 0 := by
    have h1 := h 1
    norm_num [step] at h1
    linarith
  have hq (n : ℕ) : 0 ≤ q n :=
    div_nonneg (hz ▸ hm (Nat.zero_le n) : 0 ≤ v n) (Real.sqrt_nonneg _)
  have hv (n : ℕ) : v n = q n * radius n := by
    by_cases hn : 2 ≤ n
    · exact (div_mul_cancel₀ (v n) (radius_pos hn).ne').symm
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [q, hz, h1]
  have ha (n : ℕ) : q n = (q (n ^ 4) + q (n ^ 9)) / 2 := by
    by_cases hn : 2 ≤ n
    · apply mul_right_cancel₀ (radius_pos hn).ne'
      have hh := h n
      unfold step at hh
      rw [hv n, hv (n ^ 4), hv (n ^ 9), radius4, radius9] at hh
      linarith only [hh]
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> norm_num
  have hb : ∃ B : ℝ, ∀ n, |q n| ≤ B := by
    refine ⟨3 * q 2, fun n => ?_⟩
    rw [abs_of_nonneg (hq n)]
    by_cases hn : 2 ≤ n
    · obtain ⟨m, lo, hi, small⟩ := crossing q ha n hn
      have hr : radius m ≤ 3 * radius n := by
        rw [← radius9]
        apply Real.sqrt_le_sqrt
        exact Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hi)
      apply le_of_mul_le_mul_right _ (radius_pos hn)
      calc
        q n * radius n = v n := (hv n).symm
        _ ≤ v m := hm lo
        _ = q m * radius m := hv m
        _ ≤ q 2 * (3 * radius n) := mul_le_mul small hr (Real.sqrt_nonneg _) (hq 2)
        _ = _ := by ring
    · have b := hq 2
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp only [q, hz, h1, zero_div] <;> exact mul_nonneg (by norm_num) b
  have h4 := harmonic_constant q hb ha
  have h9 (n : ℕ) : q (n ^ 9) = q n := by linarith only [ha n, h4 n]
  constructor
  · intro n
    rw [hv (n ^ 4), h4, radius4, hv n]
    ring
  · intro n
    rw [hv (n ^ 9), h9, radius9, hv n]
    ring

#print axioms scaling

end Defect142
