import Uniform
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

set_option autoImplicit false

namespace Uniform
open Real

/-- The initial segment ending just before the next block is exactly the old stage. -/
theorem stage_exact (j : Nat) : count allStages (2*3^j) = (stage j).length := by
  classical
  apply Nat.le_antisymm _ (prefix_le (by omega : 3^j ≤ 2*3^j))
  unfold count
  apply (List.nodup_range.sublist (List.filter_sublist ..)).length_le_of_subset
  intro x hx
  obtain ⟨hx, h⟩ := List.mem_filter.mp hx
  have xlt := List.mem_range.mp hx
  obtain ⟨k, hk⟩ := (of_decide_eq_true h : allStages x)
  induction k with
  | zero => exact nested (Nat.zero_le j) hk
  | succ k ih =>
    by_cases hkj : k+1 ≤ j
    · exact nested hkj hk
    rw [stage, joinBlock] at hk
    rcases List.mem_append.mp hk with hk|hk
    · exact ih hk
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hk
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j ≤ k)
    omega

/-- Transfer the finite extremal lower bound to the list definition. -/
theorem roth_le_r (n : Nat) : rothNumberNat n ≤ r n := by
  obtain ⟨s,hsub,hcard,hs⟩ := rothNumberNat_spec n
  rw [← hcard, ← Finset.length_toList]
  apply upper
  refine ⟨s.nodup_toList, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_range.mp (hsub (Finset.mem_toList.mp hx))
  · intro x hx y hy z hz hxy hyz eq
    have h := threeAPFree_iff_eq_right.mp hs
      (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy) (Finset.mem_toList.mp hz) (by omega)
    omega

/-- Behrend beats every strictly smaller exponential base along the ternary lengths. -/
theorem beats (q C : ℝ) (hq : 0 < q) (ht : q < 3) (hc : 0 < C) (J : Nat) :
    ∃ j ≥ J, C * q^j < (r (3^j) : ℝ) := by
  let t := log 3 - log q
  have hp : 0 < t := sub_pos.mpr (Real.log_lt_log hq ht)
  obtain ⟨j,hj⟩ := exists_nat_gt (max (J : ℝ) (max (2*log C / t) (64*log 3 / t^2)))
  obtain ⟨ja,jb⟩ := max_lt_iff.mp hj
  obtain ⟨jc,jd⟩ := max_lt_iff.mp jb
  have jpos : (0 : ℝ) < j := lt_of_le_of_lt (Nat.cast_nonneg J) ja
  have log3 : 0 < log 3 := Real.log_pos (by norm_num)
  have u := (div_lt_iff₀ hp).mp jc
  have v := mul_lt_mul_of_pos_left ((div_lt_iff₀ (pow_pos hp 2)).mp jd) jpos
  have k : 8 * √((j:ℝ)*log 3) < (j:ℝ)*t := by
    have h := Real.sq_sqrt (mul_pos jpos log3).le
    apply lt_of_pow_lt_pow_left₀ 2 (mul_pos jpos hp).le
    nlinarith only [h,v]
  refine ⟨j, (show J < j by exact_mod_cast ja).le, ?_⟩
  have lower := @Behrend.roth_lower_bound (3^j)
  refine lt_of_lt_of_le ?_ (lower.trans (by exact_mod_cast (roth_le_r (3^j))))
  push_cast
  rw [← Real.log_lt_log_iff (by positivity : 0 < C * q ^ j) (by positivity)]
  rw [Real.log_mul hc.ne' (pow_pos hq _).ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow, Real.log_pow]
  unfold t at u k
  linarith only [u,k]

noncomputable def potential (j : Nat) : ℝ :=
  (r (3^j) : ℝ) + 2 * (stage j).length

theorem step (ε : ℝ) (hε : 0 < ε) (j : Nat)
    (h : (1/4+ε) * (r (2*3^j) : ℝ) ≤ count allStages (2*3^j)) :
    potential (j+1) ≤ (2 + 1/(1+4*ε))*potential j := by
  rw [stage_exact] at h
  have sub := subadd (2*3^j) (3^j)
  rw [show 2*3^j+3^j=3^(j+1) by rw [Nat.pow_succ]; omega] at sub
  have a : (r (3^(j+1)) : ℝ) ≤ r (2*3^j) + (r (3^j) : ℝ) := by exact_mod_cast sub
  have b : (r (3^j) : ℝ) ≤ 2 * (stage j).length := by exact_mod_cast (valid j).2
  have len : (stage (j+1)).length = (stage j).length + r (3^j) := by
    simp only [stage, joinBlock, List.length_append, List.length_map, (extremal_spec (3^j)).2]
  unfold potential
  rw [len, Nat.cast_add, add_mul, one_div, ← div_eq_inv_mul, ← sub_le_iff_le_add',
      le_div_iff₀ (by positivity)]
  nlinarith only [h, a, b, mul_le_mul_of_nonneg_left a hε.le, mul_le_mul_of_nonneg_left b hε.le]

theorem sharp (ε : ℝ) (hε : 0 < ε) (J : Nat) :
    ∃ j ≥ J, (count allStages (2*3^j) : ℝ) < (1/4+ε) * r (2*3^j) := by
  by_contra! h
  let q := 2 + 1/(1+4*ε)
  have hq : 1 < q := by unfold q; linarith [show 0 < 1/(1+4*ε) by positivity]
  have ht : q < 3 := by
    have hdiv : 1/(1+4*ε) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    unfold q
    linarith
  have hc : 0 < potential J := by
    unfold potential
    have hp := r_pos (3^J) (by positivity)
    positivity
  obtain ⟨j,hj,big⟩ := beats q (potential J) (by linarith) ht hc J
  have v : ∀ i ≥ J, potential i ≤ potential J * q^i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_mul_of_one_le_right hc.le (one_le_pow₀ hq.le)
    | succ i hi ih =>
      calc
        potential (i+1) ≤ q * potential i := step ε hε i (h i hi)
        _ ≤ q * (potential J * q^i) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = potential J * q^(i+1) := by ring
  have vv := v j hj
  have l : (r (3^j) : ℝ) ≤ potential j := by unfold potential; simp
  exact (not_lt_of_ge (l.trans vv)) big

#print axioms sharp

end Uniform
