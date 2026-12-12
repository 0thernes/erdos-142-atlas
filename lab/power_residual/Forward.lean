import Envelope

open Filter Topology

namespace Defect142

private noncomputable def rootLog (n : ℕ) := Real.sqrt (Real.log (n : ℝ))

private theorem rootLog_four (n : ℕ) : rootLog (n ^ 4) = 2 * rootLog n := by
  unfold rootLog
  rw [Nat.cast_pow, Real.log_pow, Real.sqrt_mul (by positivity)]
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem rootLog_nine (n : ℕ) : rootLog (n ^ 9) = 3 * rootLog n := by
  unfold rootLog
  rw [Nat.cast_pow, Real.log_pow, Real.sqrt_mul (by positivity)]
  rw [show ((9 : ℕ) : ℝ) = (3 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The defect reaches seven times the initial value on every forward orbit. -/
theorem forward_defect (f : ℕ → ℝ)
    (hs : Tendsto (fun n => f n / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0))
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : ℕ, n ≤ m ∧ (∃ a b : ℕ, m = n ^ (4^a * 9^b)) ∧ 7 * f n ≤ defectOp f m := by
  let P (m : ℕ) := n ≤ m ∧ ∃ a b : ℕ, m = n ^ (4^a * 9^b)
  let q (m : ℕ) := (f m - f n) / rootLog m
  have div : Tendsto rootLog atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have lim : Tendsto q atTop (𝓝 0) := by
    have hh := hs.sub (div.const_div_atTop (f n))
    simpa only [q, sub_div, sub_zero, rootLog] using hh
  by_contra fail
  have advance (m : ℕ) (hm : P m) : ∃ r : ℕ, m < r ∧ P r ∧ q m < q r := by
    have st : defectOp f m < 7 * f n :=
      lt_of_not_ge fun hh => fail ⟨m, hm.1, hm.2, hh⟩
    have hm1 : 1 < m := hn.trans hm.1
    have pos : 0 < rootLog m := Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hm1))
    have grow : m < m ^ 4 := by
      simpa using Nat.pow_lt_pow_right hm1 (show 1 < 4 by decide)
    have grow' : m < m ^ 9 := by
      simpa using Nat.pow_lt_pow_right hm1 (show 1 < 9 by decide)
    obtain ⟨a,b,e⟩ := hm.2
    by_cases h4 : q m < q (m ^ 4)
    · refine ⟨m^4,grow,⟨hm.1.trans grow.le,a+1,b,?_⟩,h4⟩
      rw [e, ← pow_mul, pow_succ]
      congr 1
      ring
    · refine ⟨m^9,grow',⟨hm.1.trans grow'.le,a,b+1,?_⟩,?_⟩
      · rw [e, ← pow_mul, pow_succ]
        congr 1
        ring
      · unfold q at *
        rw [rootLog_four, div_lt_div_iff₀ pos (by positivity)] at h4
        rw [rootLog_nine, div_lt_div_iff₀ pos (by positivity)]
        unfold defectOp at st
        linarith only [h4, mul_lt_mul_of_pos_right st pos]
  obtain ⟨r,_,hr,g⟩ := advance n ⟨le_rfl,0,0,by simp⟩
  have pr : 0 < q r := by simpa only [q, sub_self, zero_div] using g
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds pr))
  have walk (i : ℕ) : ∃ m : ℕ, i ≤ m ∧ P m ∧ q r ≤ q m := by
    induction i with
    | zero => exact ⟨r,Nat.zero_le _,hr,le_rfl⟩
    | succ i ih =>
      obtain ⟨m,hi,hm,hq⟩ := ih
      obtain ⟨l,hl,pl,gl⟩ := advance m hm
      exact ⟨l,by omega,pl,hq.trans gl.le⟩
  obtain ⟨m,hm,_,he⟩ := walk N
  exact (hN m hm).not_ge he

/-- Under sub-root growth and divergence the defect is unbounded on every tail. -/
theorem unbounded_defect (f : ℕ → ℝ) (h : Tendsto f atTop atTop)
    (hs : Tendsto (fun n => f n / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0)) :
    ∀ (B : ℝ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ B < defectOp f n := by
  intro B N
  obtain ⟨n,hn,hn'⟩ := ((h.eventually_gt_atTop (B/7)).and (eventually_ge_atTop (max N 2))).exists
  obtain ⟨m,hm,_,he⟩ := forward_defect f hs n (by omega)
  exact ⟨m,by omega,by linarith⟩

#print axioms forward_defect
#print axioms unbounded_defect

end Defect142
