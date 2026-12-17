-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The high-degree Bernoulli test for every constant strictly below 128/9. -/
set_option autoImplicit false
open Filter Topology
namespace SharpCopies

/-- Uniform estimates for the diagonal and off-diagonal entries on the
last k layers. The upper layer does not need its outgoing edge. -/
theorem jacobi_entries (c t k r j : ℝ) (hc : 0 < c) (hcr : c < r)
    (hkr : k < r) (hj : 0 ≤ j) (hj₀ : 2*r-k ≤ j) (hj₁ : j ≤ 2*r-1)
    (hr : 2 < r) (ht : t^2 < (1-2/r)*(2-k/r)*c*(1-c/r)) :
    (r^2-j)*(c/r)+j*(1-c/r) ≤ (c+2)*r ∧
    t*r ≤ Real.sqrt ((r^2-j)*(j+1)*(c/r)*(1-c/r)) := by
  have hr' : 0 < r := by linarith
  have hp : 0 ≤ c/r := by positivity
  have hq : 0 ≤ 1-c/r := sub_nonneg.mpr ((div_le_one hr').mpr hcr.le)
  have hc' : r^2*(c/r) = r*c := by field_simp
  constructor
  · linarith only [hc',mul_nonneg hj hp,hj₁]
  · have ha : 0 ≤ r^2-2*r := by nlinarith
    have hb : 0 ≤ 2*r-k := by linarith
    have hprod := mul_le_mul
      (show r^2-2*r ≤ r^2-j by linarith)
      (show 2*r-k ≤ j+1 by linarith) hb
      (show 0 ≤ r^2-j by linarith)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hp) hq
    have he : (1-2/r)*(2-k/r)*c*(1-c/r)*r^2 =
        (r^2-2*r)*(2*r-k)*(c/r)*(1-c/r) := by
      field_simp
    have h₂ := mul_lt_mul_of_pos_right ht (sq_pos_of_pos hr')
    rw [he, ← mul_pow] at h₂
    exact Real.le_sqrt_of_sq_le (h₂.le.trans h₁)

/-- One fixed window width suffices for all large r. -/
theorem window_parameters (c : ℝ) (hc : 8 < c) (hmax : c < 128/9) :
    ∃ t : ℝ, 0 < t ∧ ∃ k : ℕ, 2 ≤ k ∧
      ∀ᶠ r : ℕ in atTop, (k : ℝ) < r ∧ 15 < (r : ℝ) ∧
        t^2 < (1-2/(r : ℝ))*(2-(k : ℝ)/r)*c*(1-c/r) ∧
        (3*c/4)*k*r + k < 2*((k : ℝ)-1)*t*r := by
  have hc' : 0 < c := by linarith
  have hgap : 3*c/8 < Real.sqrt (2*c) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith only [mul_lt_mul_of_pos_left hmax hc']
  obtain ⟨t,ht,hT⟩ := exists_between hgap
  have ht' : 0 < t := by linarith
  have ht₂ : t^2 < 2*c := by
    have h := mul_self_lt_mul_self ht'.le hT
    rw [Real.mul_self_sqrt (by positivity : 0 ≤ 2*c)] at h
    simpa only [sq] using h
  have hv : 0 < 2*t-3*c/4 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (2*t/(2*t-3*c/4)))
  have hk₁ : 1 < k := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk : (1:ℝ) < k)
  have hk₂ := (div_lt_iff₀ hv).mp (lt_of_le_of_lt (le_max_right _ _) hk)
  let margin := 2*((k : ℝ)-1)*t - (3*c/4)*k
  have hm : 0 < margin := by unfold margin; linarith only [hk₂]
  refine ⟨t,ht',k,hk₁,?_⟩
  have van (z : ℝ) : Tendsto (fun r : ℕ => z/(r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto
      (fun r : ℕ => (1-2/(r : ℝ))*(2-(k : ℝ)/r)*c*(1-c/r)) atTop (𝓝 (2*c)) := by
    have h := (((van 2).const_sub 1).mul ((van k).const_sub 2)).mul_const c
    simpa using h.mul ((van c).const_sub 1)
  have big := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [big.eventually (eventually_gt_atTop (k : ℝ)),
    big.eventually (eventually_gt_atTop 15), lim.eventually (lt_mem_nhds ht₂),
    big.eventually (eventually_gt_atTop ((k : ℝ)/margin))] with r h₁ h₂ h₃ h₄
  have hj := (div_lt_iff₀ hm).mp (show (k : ℝ)/margin < r from h₄)
  unfold margin at hj
  exact ⟨h₁,h₂,h₃,by linarith only [hj]⟩

open Finset

noncomputable def diagonal (c r j : ℝ) := (r^2-j)*(c/r)+j*(1-c/r)
noncomputable def coupling (c r j : ℝ) := Real.sqrt ((r^2-j)*(j+1)*(c/r)*(1-c/r))

/-- The alternating vector on the last k layers has squared norm k.
The sum of its diagonal terms minus twice the internal couplings lies
strictly below k times the desired threshold, even allowing rounding. -/
theorem window_sharp (c : ℝ) (hc : 8 < c) (hmax : c < 128/9) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ r : ℕ in atTop, k < r ∧ 15 < r ∧
      (∑ i ∈ range k, diagonal c r (2*(r : ℝ)-k+i)) -
      2*(∑ i ∈ range (k-1), coupling c r (2*(r : ℝ)-k+i)) <
        k*(c*r/4-1+2*r) := by
  obtain ⟨t,_,k,hk,h⟩ := window_parameters c hc hmax
  refine ⟨k,hk,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨hkr,hr',ht,gap⟩ := hr
  have entry (i : ℕ) (hi : i ∈ range k) :
      diagonal c r (2*(r : ℝ)-k+i) ≤ (c+2)*r ∧
      t*r ≤ coupling c r (2*(r : ℝ)-k+i) := by
    have h₁ : (i : ℝ)+1 ≤ k := by exact_mod_cast (mem_range.mp hi : i+1 ≤ k)
    have h₂ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    apply jacobi_entries c t k r _ (by linarith) (by linarith) hkr
      (by linarith) (by linarith) (by linarith) (by linarith) ht
  have a := sum_le_sum (fun i hi => (entry i hi).1)
  have b := sum_le_sum (s := range (k-1))
    (fun i hi => (entry i (mem_range.mpr ((mem_range.mp hi).trans_le (Nat.sub_le k 1)))).2)
  rw [sum_const,card_range,nsmul_eq_mul] at a
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at b
  exact ⟨by exact_mod_cast hkr, by exact_mod_cast hr', by linarith only [a,b,gap]⟩

#print axioms jacobi_entries
#print axioms window_parameters
#print axioms window_sharp
end SharpCopies
