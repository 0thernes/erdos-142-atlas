import Extrema
import Windows
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A loss bound independent of the starting scale

The product construction, followed by subadditivity, controls the ratio
of the two endpoint averages in terms of the length multiplier alone.
-/

noncomputable section
namespace APBudget

def actual (k : ℕ) (n : ℕ) : ℝ := rk k n

theorem actual_profile {k : ℕ} (hk : 3 ≤ k) : Profile (actual k) where
  zero := by simp [actual]
  pos := by
    intro n hn
    unfold actual
    exact_mod_cast rk_pos hk hn
  mono := by
    intro m n h
    unfold actual
    exact_mod_cast rk_mono k h
  add := by
    intro m n
    unfold actual
    exact_mod_cast rk_add k m n
  triple := by
    intro n
    unfold actual
    exact_mod_cast rk_three hk n

theorem actual_product {k : ℕ} (hk : 3 ≤ k) (m n : ℕ) :
    actual k m * actual k n ≤ 2 * actual k (m*n) := by
  have h := rk_mul hk m n
  rw [show m*(2*n) = m*n + m*n by ring] at h
  have h' := h.trans (rk_add k (m*n) (m*n))
  rw [two_mul]
  unfold actual
  exact_mod_cast h'

/-- A bound for the smoothed density ratio on every pair of nested scales
with integral multiplier. Both lengths are explicitly positive. -/
theorem actual_ratio {k m n : ℕ} (hk : 3 ≤ k) (hm : 0 < m) (hn : 0 < n) :
    B (actual k) m / B (actual k) (m*n) ≤ 4 * (n : ℝ) / actual k n := by
  have p := actual_profile hk
  have hr := p.pos n hn
  have hmn := Nat.mul_pos hm hn
  have hu := upper p hmn
  have hb : 0 < B (actual k) (m*n) :=
    pos_of_mul_pos_right ((p.pos _ hmn).trans_le hu) (by positivity)
  apply (div_le_div_iff₀ hb hr).mpr
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by positivity)
  rw [Nat.cast_mul] at hu
  calc
    (m : ℝ) * (B (actual k) m * actual k n)
        = ((m : ℝ) * B (actual k) m) * actual k n := (mul_assoc _ _ _).symm
    _ ≤ (2 * actual k m) * actual k n := mul_le_mul_of_nonneg_right (lower p hm) hr.le
    _ = 2 * (actual k m * actual k n) := mul_assoc _ _ _
    _ ≤ 2 * (2 * actual k (m*n)) :=
      mul_le_mul_of_nonneg_left (actual_product hk m n) (by norm_num)
    _ ≤ 2 * (2 * ((m : ℝ) * n * B (actual k) (m*n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by norm_num)) (by norm_num)
    _ = (m : ℝ) * (4 * n * B (actual k) (m*n)) := by ring

theorem bound_actual {k : ℕ} (hk : 3 ≤ k) (H J : ℕ) :
    Real.log (b (actual k) J) - Real.log (b (actual k) (J+H)) ≤
      Real.log (4 * (3 : ℝ)^H / actual k (3^H)) := by
  have p := actual_profile hk
  have posB (i : ℕ) : 0 < b (actual k) i := by
    have h : 0 < (3 : ℕ)^i := by positivity
    exact pos_of_mul_pos_right ((p.pos _ h).trans_le (upper p h)) (by positivity)
  rw [← Real.log_div (posB J).ne' (posB (J+H)).ne']
  apply Real.log_le_log (div_pos (posB J) (posB (J+H)))
  unfold b
  rw [pow_add]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using actual_ratio hk
    (show 0 < (3 : ℕ)^J by positivity) (show 0 < (3 : ℕ)^H by positivity)

#print axioms actual_profile
#print axioms actual_product
#print axioms actual_ratio
#print axioms bound_actual

end APBudget
