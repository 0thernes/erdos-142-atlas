import Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic bound for cells of arbitrary length
The normalising factor in scale j is r(3^j)^2 / 3^j.
The inequality r(3n) ≥ 2r(n) makes the old additive error contract by 3/4.
-/

noncomputable section
open Real Finset
namespace APBudget

variable {r : ℕ → ℝ}

theorem Bpos (p : Profile r) {n : ℕ} (hn : 0 < n) : 0 < B r n := by
  have h := lt_of_lt_of_le (p.pos n hn) (upper p hn)
  exact pos_of_mul_pos_right h (by positivity)

theorem bpos (p : Profile r) (j : ℕ) : 0 < b r j :=
  Bpos p (by positivity)

theorem loss_nn (p : Profile r) (j : ℕ) : 0 ≤ loss r j :=
  sub_nonneg.mpr (log_le_log (bpos p _)
    (anti p (by positivity) (Nat.pow_le_pow_right (by decide) (by omega))))

theorem carry_nn (p : Profile r) (j : ℕ) : 0 ≤ carry r j := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    rw [carry]
    have := loss_nn p j
    positivity

def scale (r : ℕ → ℝ) (j : ℕ) := r (3^j)^2 / ((3^j : ℕ) : ℝ)

theorem scale_pos (p : Profile r) (j : ℕ) : 0 < scale r j := by
  have := p.pos (3^j) (by positivity)
  unfold scale
  positivity

lemma scale_step (p : Profile r) (j : ℕ) : scale r j ≤ 3/4 * scale r (j+1) := by
  unfold scale
  rw [show 3^(j+1) = 3*3^j by rw [pow_succ, Nat.mul_comm], Nat.cast_mul, Nat.cast_ofNat]
  have hp : 0 < ((3^j : ℕ) : ℝ) := by positivity
  have h := p.triple (3^j)
  have hr := p.pos (3^j) (by positivity)
  have hh := mul_self_le_mul_self (by positivity) h
  field_simp
  nlinarith only [hh]

lemma rel_drop {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ (log x - log y) * x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
  linarith only [h]

lemma pay (p : Profile r) (j : ℕ) :
    r (3^(j+1)) * (b r j - b r (j+1)) ≤ 6 * loss r j * scale r (j+1) := by
  have hn := p.pos (3^(j+1)) (by positivity)
  have hx : ((3^(j+1) : ℕ) : ℝ) * b r j ≤ 6 * r (3^(j+1)) := by
    have h := lower p (show 0 < 3^j by positivity)
    have hg := p.mono (show 3^j ≤ 3^(j+1) from Nat.pow_le_pow_right (by decide) (by omega))
    change ((3^(j+1) : ℕ) : ℝ) * B r (3^j) ≤ _
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    rw [pow_succ] at hg
    linarith only [h,hg]
  have hc : r (3^(j+1)) * b r j ≤ 6 * scale r (j+1) := by
    unfold scale
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hx hn.le]
  have h := rel_drop (bpos p j) (bpos p (j+1))
  change _ ≤ loss r j * b r j at h
  linarith only [mul_le_mul_of_nonneg_left h hn.le,
    mul_le_mul_of_nonneg_left hc (loss_nn p j)]

/-- Pointwise cell bound. No lower bound on the length other than positivity. -/
theorem cell (p : Profile r) (j : ℕ) {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : 0 ≤ x) (hr : x ≤ r m) :
    x^2 / m ≤ x * b r j + carry r j * scale r j := by
  have easy (i : ℕ) (hi : 3^i ≤ m) : x^2 / m ≤ x * b r i + carry r i * scale r i := by
    have h : x ≤ m * b r i :=
      hr.trans ((upper p hm).trans
        (mul_le_mul_of_nonneg_left (anti p (by positivity) hi) (by positivity)))
    apply le_add_of_le_of_nonneg _ (mul_nonneg (carry_nn p i) (scale_pos p i).le)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h hx]
  induction j with
  | zero => exact easy 0 (by rw [pow_zero]; omega)
  | succ j ih =>
    by_cases hi : 3^(j+1) ≤ m
    · exact easy (j+1) hi
    have hb : 0 ≤ b r j - b r (j+1) := sub_nonneg.mpr
      (anti p (by positivity) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hs := mul_le_mul_of_nonneg_left (scale_step p j) (carry_nn p j)
    have hx' := (mul_le_mul_of_nonneg_right (hr.trans (p.mono (le_of_not_ge hi))) hb).trans (pay p j)
    rw [carry]
    linarith only [ih,hs,hx']

#print axioms APBudget.cell
end APBudget
