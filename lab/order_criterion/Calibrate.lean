import Criterion

open Real
namespace Order142

private theorem iterate_scale (v : ℕ → ℝ) (a : ℕ) (A : ℝ)
    (ha : ∀ m : ℕ, v (m^a) = A * v m) (n i : ℕ) :
    v (n^(a^i)) = A^i * v n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ha, ih, pow_succ]
    ring

/-- The order of natural powers transfers to the order of scaling factors. -/
private theorem compare_rates (v : ℕ → ℝ) (hm : Monotone v) (n : ℕ)
    (hn : 2 ≤ n) (hv : 0 < v n)
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (A B : ℝ) (hA : 1 < A) (hB : 1 < B)
    (pa : ∀ m : ℕ, v (m^a) = A * v m)
    (pb : ∀ m : ℕ, v (m^b) = B * v m) :
    log B / log A ≤ log (b : ℝ) / log (a : ℝ) := by
  have a1 : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have b1 : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have la := log_pos a1
  have lb := log_pos b1
  have lA := log_pos hA
  have a0 : 0 < (a : ℝ) := by linarith
  have b0 : 0 < (b : ℝ) := by linarith
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  let x := log (b : ℝ) / log (a : ℝ)
  let y := log B / log A
  by_contra! h
  have gap : 0 < y-x := sub_pos.mpr h
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (y-x))
  have sep := (div_lt_iff₀ gap).mp hj
  let i := ⌊(j : ℝ) * x⌋₊ + 1
  have xi : (j : ℝ) * x < i := by
    simpa only [i, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((j : ℝ)*x)
  have iy : (i : ℝ) < (j : ℝ) * y := by
    have hx : 0 ≤ x := (div_pos lb la).le
    have H := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hx)
    rw [show (i : ℝ) = (⌊(j : ℝ) * x⌋₊ : ℝ) + 1 by simp [i]]
    linarith
  have rel : b^j ≤ a^i := by
    have t : (b : ℝ)^j ≤ (a : ℝ)^i := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow, log_pow]
      unfold x at xi
      rw [← mul_div_assoc] at xi
      exact ((div_lt_iff₀ la).mp xi).le
    exact_mod_cast t
  have comp := hm (Nat.pow_le_pow_right (show 0 < n by omega) rel)
  rw [iterate_scale v b B pb, iterate_scale v a A pa] at comp
  have sub := le_of_mul_le_mul_right comp hv
  have logsub := log_le_log (by positivity) sub
  rw [log_pow, log_pow] at logsub
  unfold y at iy
  rw [← mul_div_assoc] at iy
  exact (not_lt.mpr logsub) ((lt_div_iff₀ lA).mp iy)

theorem calibrate (v : ℕ → ℝ) (hm : Monotone v) (n : ℕ)
    (hn : 2 ≤ n) (hv : 0 < v n) (A B : ℝ) (hA : 1 < A) (hB : 1 < B)
    (pa : ∀ m : ℕ, v (m^2) = A * v m)
    (pb : ∀ m : ℕ, v (m^3) = B * v m) :
    ∃ t : ℝ, 0 < t ∧ (2 : ℝ)^t = A ∧ (3 : ℝ)^t = B := by
  have r := compare_rates v hm n hn hv 2 3 (by decide) (by decide) A B hA hB pa pb
  have s := compare_rates v hm n hn hv 3 2 (by decide) (by decide) B A hB hA pb pa
  norm_num only [Nat.cast_ofNat] at r s
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have lA := log_pos hA
  have lB := log_pos hB
  rw [div_le_div_iff₀ lA l2] at r
  rw [div_le_div_iff₀ lB l3] at s
  refine ⟨log A / log 2, div_pos lA l2, ?_, ?_⟩
  · rw [rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ l2.ne', exp_log (by linarith)]
  · have eq : log 3 * (log A / log 2) = log B := by
      rw [← mul_div_assoc, div_eq_iff l2.ne']
      linarith
    rw [rpow_def_of_pos (by norm_num), eq, exp_log (by linarith)]

#print axioms calibrate
end Order142
