import Converse

open Filter Topology
namespace Order142

/-- A positive power lower bound forces divergence and uniform relative
growth at arbitrarily late square dilations. -/
theorem of_lower (f : ℕ → ℝ)
    (hl : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.log (n : ℝ) ^ a ≤ f n) :
    Tendsto f atTop atTop ∧
    (∃ c : ℝ, 1 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * f n ≤ f (n^2)) := by
  obtain ⟨c,a,hc,ha,hl⟩ := hl
  let w (n : ℕ) := Real.log (n : ℝ) ^ a
  have grow : Tendsto (fun n => c * w n) atTop atTop :=
    escape _ c a hc ha (by simpa only [w, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  constructor
  · apply tendsto_atTop.2
    intro b
    filter_upwards [grow.eventually_ge_atTop b, hl] with n hb hn
    exact hb.trans hn
  let A := (2 : ℝ)^a
  have hA : 1 < A := Real.one_lt_rpow (by norm_num) ha
  have Ap : 0 < A := by linarith
  obtain ⟨b,hb,hbA⟩ := exists_between hA
  refine ⟨b,hb,?_⟩
  intro N
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max N 2)).and hl)
  let q (n : ℕ) := f n / w n
  have wp (n : ℕ) (hn : K ≤ n) : 0 < w n := by
    have lo : 1 < n := (le_max_right N 2).trans (hK n hn).1
    exact Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast lo)) a
  have lower (n : ℕ) (hn : K ≤ n) : c ≤ q n :=
    (le_div_iff₀ (wp n hn)).mpr (hK n hn).2
  let δ := (A-b)*c/A
  have dp : 0 < δ := div_pos (mul_pos (sub_pos.mpr hbA) hc) Ap
  have eq : A * δ = (A-b)*c := mul_div_cancel₀ _ Ap.ne'
  by_contra fail
  have drop (n : ℕ) (hn : K ≤ n) : q (n^2) + δ ≤ q n := by
    have bad : f (n^2) < b * f n := lt_of_not_ge fun e =>
      fail ⟨n,(le_max_left N 2).trans (hK n hn).1,e⟩
    have nn := hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    have logpos : 0 < Real.log (n : ℝ) := Real.log_pos
      (by exact_mod_cast (show 1 < n from (le_max_right N 2).trans (hK n hn).1))
    have weight : w (n^2) = A * w n := by
      unfold w A
      rw [Nat.cast_pow, Real.log_pow, Real.mul_rpow (Nat.cast_nonneg _) logpos.le]
      norm_num
    have value (m : ℕ) (hm : K ≤ m) : f m = q m * w m :=
      (div_mul_cancel₀ _ (wp m hm).ne').symm
    rw [value (n^2) nn, value n hn, weight] at bad
    have r : A*q (n^2) < b*q n := by
      apply lt_of_mul_lt_mul_right _ (wp n hn).le
      linarith only [bad]
    apply le_of_mul_le_mul_left _ Ap
    rw [mul_add, eq]
    linarith only [r, mul_le_mul_of_nonneg_left (lower n hn) (sub_nonneg.mpr hbA.le)]
  have walk (j : ℕ) : ∃ m : ℕ, K ≤ m ∧ q m + (j : ℝ)*δ ≤ q K := by
    induction j with
    | zero => exact ⟨K,le_rfl,by simp⟩
    | succ j ih =>
      obtain ⟨m,hm,lim⟩ := ih
      refine ⟨m^2,hm.trans (Nat.le_self_pow (by decide) m),?_⟩
      rw [Nat.cast_succ]
      linarith only [lim, drop m hm]
  obtain ⟨j,hj⟩ := exists_nat_gt (q K/δ)
  obtain ⟨m,hm,hq⟩ := walk j
  linarith only [lower m hm, hc, hq, (div_lt_iff₀ dp).mp hj]

#print axioms of_lower
end Order142
