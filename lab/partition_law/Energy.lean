import Cell
noncomputable section
open Real Finset
namespace APBudget
variable {r : ℕ → ℝ}

theorem at_length (p : Profile r) {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) + log (B r n) - log (r n) ≤
      6 * (log (B r n) - log (B r (2*n))) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hr := p.pos n hn
  have hb := Bpos p hn
  have hc := Bpos p (show 0 < 2*n by omega)
  have hd := rel_drop hb hc
  have hz := sub_nonneg.mpr (log_le_log hc (anti p hn (by omega)))
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hn' hb) hr)
  rw [log_div (mul_pos hn' hb).ne' hr.ne', log_mul hn'.ne' hb.ne',
    le_sub_iff_add_le, le_div_iff₀ hr] at h
  apply le_of_mul_le_mul_right _ hr
  linarith only [h, smooth p hn, mul_le_mul_of_nonneg_left hd hn'.le,
    mul_le_mul_of_nonneg_left (lower p hn) hz]

theorem at_shell (p : Profile r) {n u : ℕ} (lo : 3^u ≤ n) (hi : n ≤ 3^(u+1)) :
    log (n : ℝ) + log (b r u) - log (r n) ≤
      6 * (log (b r u) - log (b r (u+2))) := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) lo
  have hh : 2*n ≤ 3^(u+2) := by rw [pow_succ]; omega
  have h1 : log (B r n) ≤ log (b r u) :=
    log_le_log (Bpos p hn) (anti p (by positivity) lo)
  have h2 : log (b r (u+2)) ≤ log (B r (2*n)) :=
    log_le_log (bpos p _) (anti p (by omega) hh)
  linarith only [at_length p hn,h1,h2]

theorem scale_cap (p : Profile r) {n j L : ℕ} (lo : 3^(j+L) ≤ n) :
    (3:ℝ)^L * scale r j ≤ n * b r j ^ 2 := by
  have hh : (3:ℝ)^L * ((3^j : ℕ) : ℝ) ≤ n := by
    rw [pow_add, Nat.mul_comm] at lo
    exact_mod_cast lo
  have hu : r (3^j) ≤ ((3^j : ℕ) : ℝ) * b r j := upper p (by positivity)
  have h : scale r j ≤ ((3^j : ℕ) : ℝ) * b r j ^ 2 := by
    rw [scale, div_le_iff₀ (by positivity)]
    have hp := p.pos (3^j) (by positivity)
    nlinarith only [mul_self_le_mul_self hp.le hu]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (3:ℝ)^L by positivity),
    mul_le_mul_of_nonneg_right hh (sq_nonneg (b r j))]

variable {ι : Type*}

def energy (I : Finset ι) (m : ι → ℕ) (w x : ι → ℝ) :=
  ∑ i ∈ I, w i * (x i ^ 2 / m i)

theorem weighted (p : Profile r) {n j L : ℕ} (lo : 3^(j+L) ≤ n)
    (I : Finset ι) (m : ι → ℕ) (w x : ι → ℝ)
    (hm : ∀ i ∈ I, 0 < m i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ r (m i))
    (mass : ∑ i ∈ I, w i * x i ≤ r n) (size : ∑ i ∈ I, w i ≤ 3^L) :
    energy I m w x ≤ (1 + carry r j) * n * b r j ^ 2 := by
  have h : energy I m w x ≤
      ∑ i ∈ I, ((w i * x i) * b r j + w i * (carry r j * scale r j)) := by
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (cell p j (hm i hi) (hx i hi).1 (hx i hi).2) (hw i hi)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul] at h
  have h1 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show j ≤ j+L by omega)) lo
  have hn : 0 < n := lt_of_lt_of_le (by positivity) h1
  have h2 : r n ≤ n * b r j := (upper p hn).trans
    (mul_le_mul_of_nonneg_left (anti p (by positivity) h1) (by positivity))
  have h3 := mul_le_mul_of_nonneg_right (mass.trans h2) (bpos p j).le
  have h4 := mul_le_mul_of_nonneg_right size (mul_nonneg (carry_nn p j) (scale_pos p j).le)
  have h5 := mul_le_mul_of_nonneg_left (scale_cap p lo) (carry_nn p j)
  linarith only [h,h3,h4,h5]

def charge (r : ℕ → ℝ) (n : ℕ) (Y : ℝ) := log (max 1 (n * Y / (r n)^2))

theorem charge_le (p : Profile r) {n j L : ℕ} (lo : 3^(j+L) ≤ n) (hi : n ≤ 3^(j+L+1))
    {Y : ℝ} (hy : Y ≤ (1 + carry r j) * n * b r j ^ 2) :
    charge r n Y ≤ cost r j L := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) lo
  have hn' : 0 < (n : ℝ) := by positivity
  have hr := p.pos n hn
  have hb := bpos p j
  have hf := carry_nn p j
  have ht : 0 < 1 + carry r j := by positivity
  have hl : r n ≤ n * b r j := (upper p hn).trans
    (mul_le_mul_of_nonneg_left (anti p (by positivity)
      ((Nat.pow_le_pow_right (by decide) (show j ≤ j+L by omega)).trans lo)) hn'.le)
  have hmax : max 1 (n * Y / (r n)^2) ≤ (1 + carry r j) * (n * b r j)^2 / (r n)^2 := by
    refine max_le ((le_div_iff₀ (by positivity)).mpr ?_) ?_
    · nlinarith only [mul_self_le_mul_self hr.le hl, mul_nonneg hf (sq_nonneg (n * b r j))]
    · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hy hn'.le]
  have h := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
  rw [log_div (by positivity) (by positivity), log_mul ht.ne' (by positivity),
    log_pow, log_mul hn'.ne' hb.ne', log_pow, Nat.cast_ofNat] at h
  unfold charge cost
  linarith only [h, log_le_sub_one_of_pos ht, at_shell p lo hi]

#print axioms APBudget.weighted
#print axioms APBudget.charge_le
end APBudget
