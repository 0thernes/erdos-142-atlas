import Charge
import LogStep
import Ratios

/-! # The dyadic block estimate and the limits of linear charging -/

namespace Triple
open Finset Real Extremal
noncomputable section
variable {k : ℕ}

def ell (k j : ℕ) : ℝ :=
  log 2 + log (r k (2^j)) - log (r k (2^(j+1)))

theorem log_lower (hk : 3 ≤ k) (j : ℕ) :
    2 * Moment.d k j / (4 - Moment.d k j) ≤ ell k j := by
  apply log_step (Moment.pos hk j) (Moment.pos hk (j+1))
  rw [pow_succ']
  exact_mod_cast doubled k (2^j)

theorem d_lt (hk : 3 ≤ k) (j : ℕ) : Moment.d k j < 2 := by
  unfold Moment.d
  exact sub_lt_self _ (div_pos (Moment.pos hk (j+1)) (Moment.pos hk j))

theorem pointwise (hk : 3 ≤ k) (j : ℕ) :
    Energy.L k j ≤ 2 * (b hk j - b hk (j+1)) + 7 * ell k j := by
  have z := envelope hk j
  have t := charge (Moment.d_nonneg hk j) (d_lt hk j) (b_bounds hk (j+1)).2
    (normalized hk j) z.1 z.2
  linarith only [t, log_lower hk j]

theorem telescope (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, Energy.L k (a+i) ≤
      2 * (b hk a - b hk (a+h)) + 7 * Energy.delta k a h := by
  unfold Energy.delta
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, Nat.cast_succ, ← Nat.add_assoc]
    have p := pointwise hk (a+h)
    unfold ell at p
    linarith only [ih,p]

theorem block (hk : 3 ≤ k) (a h : ℕ) :
    Energy.delta k a h ≤ ∑ i ∈ range h, Energy.L k (a+i) ∧
    ∑ i ∈ range h, Energy.L k (a+i) ≤ 2 + 7 * Energy.delta k a h := by
  refine ⟨Energy.lower hk a h, ?_⟩
  linarith only [telescope hk a h, (b_bounds hk a).2, (b_bounds hk (a+h)).1]

/-- Necessary coefficients for a one-step inequality with this rational
logarithm bound and only these scalar constraints. -/
theorem sharp_linear {A C : ℝ}
    (h : ∀ b c d l : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 →
      0 ≤ l → l ≤ 1 → l ≤ b+d → (2-d)*c ≤ b+2*d →
      l ≤ A*(b-c) + C*(2*d/(4-d))) :
    2 ≤ A ∧ 7 ≤ C := by
  have h₀ := h 1 (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h₁ := h (1/2) 1 (1/2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  constructor <;> linarith only [h₀, h₁]

/-- Savings available on the first shell, stated with a free local bound. -/
theorem first (hk : 3 ≤ k) (j : ℕ) :
    2 * b hk (j+1) ≤ 1 + 7 * ell k j := by
  have hd := Moment.d_nonneg hk j
  have hp := d_lt hk j
  have hn := (b_bounds hk (j+1)).2
  have hr := normalized hk j
  have hs := (b_bounds hk j).2
  have u : 2 * b hk (j+1) ≤ 1 + 3 * Moment.d k j := by
    linarith only [hr, hs, mul_le_mul_of_nonneg_left hn hd]
  have v : 3 * Moment.d k j ≤ 7 * (2 * Moment.d k j / (4 - Moment.d k j)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hp] : 0 < 4 - Moment.d k j)]
    linarith only [hd, sq_nonneg (Moment.d k j)]
  linarith only [u,v,log_lower hk j]

theorem initial (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range (h+1), Energy.L k (a+i) ≤
      1 + Energy.L k a - 2 * b hk (a+(h+1)) + 7 * Energy.delta k a (h+1) := by
  have t := telescope hk (a+1) h
  have u := first hk a
  unfold ell at u
  unfold Energy.delta at t ⊢
  rw [sum_range_succ', Nat.cast_add, Nat.cast_one, Nat.add_zero]
  have change_sum : ∑ i ∈ range h, Energy.L k (a+(i+1)) =
      ∑ i ∈ range h, Energy.L k (a+1+i) := by
    apply sum_congr rfl
    intro i _
    rw [show a+(i+1)=a+1+i by omega]
  rw [change_sum, show a+(h+1)=a+1+h by omega]
  linarith only [t, u]

#print axioms pointwise
#print axioms telescope
#print axioms block
#print axioms sharp_linear
#print axioms initial
end
end Triple
