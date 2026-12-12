import Power

/-! Total positive deviation of any finite family of arithmetic segments. -/
namespace Shell
noncomputable section
open Real
variable {k : ℕ} (hk : 3 ≤ k)

theorem one_cell {p u s : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hp1 : p ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hb : p ≤ u * exp (s*(2*log 2 - log u))) :
    (1-s)*max 0 (p-u) ≤ s*(p*(2*log 2 - log p)) := by
  by_cases h : p ≤ u
  · rw [max_eq_left (sub_nonpos.mpr h), mul_zero]
    have hlog : log p ≤ 0 := Real.log_nonpos hp hp1
    exact mul_nonneg hs (mul_nonneg hp (by linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]))
  have hp' : 0 < p := by linarith
  have he := log_le_log hp' hb
  rw [log_mul hu.ne' (exp_pos _).ne', log_exp] at he
  have hl := log_le_sub_one_of_pos (div_pos hu hp')
  rw [log_div hu.ne' hp'.ne'] at hl
  have hi := mul_le_mul_of_nonneg_right hl hp'.le
  rw [sub_mul (u/p), div_mul_cancel₀ _ hp'.ne', one_mul] at hi
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  linarith [mul_le_mul_of_nonneg_left he hp'.le,
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hs1)]

theorem cells {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {j n : ℕ} (good : Good hk s j)
    (hn : InShell (j+1) n) {f : ℕ → ℕ} (hf : Free k f)
    (I : Finset ℕ) (a d t : ℕ → ℕ)
    (len : ∀ i ∈ I, 0 < t i ∧ t i ≤ n ∧ 0 < d i) :
    let p := fun i => (count (fun v => f (a i+v*d i)) (t i):ℝ)/R hk n
    let u := fun i => (t i:ℝ)/n
    (1-s)*(∑ i ∈ I, max 0 (p i-u i)) ≤ s*(∑ i ∈ I, p i*(2*log 2 - log (p i))) := by
  intro p u
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨ht,hu,hd⟩ := len i hi
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (shell_pos hn)
  have ht' : (0:ℝ) < t i := Nat.cast_pos.mpr ht
  have hR := R_pos hk (shell_pos hn)
  have hp : p i ≤ 1 := by
    unfold p
    rw [div_le_one hR]
    exact le_trans (Nat.cast_le.mpr (maximal hk (t i) (freeAP hf (a i) (d i) hd))) (R_mono hk hu)
  apply one_cell (by unfold p; positivity) (div_pos ht' hn') hp hs hs1
  have hb := power_AP hk hs good hn ht hu hf (a i) (d i) hd
  unfold p
  rw [log_div ht'.ne' hn'.ne', show 2*log 2 - (log (t i) - log n) =
    2*log 2 + log n - log (t i) by ring]
  field_simp
  linarith

end
end Shell
#print axioms Shell.cells
