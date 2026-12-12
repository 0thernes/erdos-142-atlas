/-
Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0
-/
import Frontier
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Filter Topology
namespace EdgeTransfer

/-- A direct lower bound from the ternary construction. -/
theorem size_ternary {k n h : ℕ} (hk : 3 ≤ k) (hn : 2*k + 3^h ≤ n) :
    2^h ≤ size k n := by
  obtain ⟨Y, hc, hd, inside, isolated⟩ := context_bounded k (2^h) h hk le_rfl
  have hl : contextLength k h ≤ n := by
    have hp : 1 ≤ 3^h := Nat.one_le_pow _ _ (by decide)
    unfold contextLength startY
    dsimp only
    split <;> omega
  have sub : Y ⊆ Finset.range k ∪ Y := Finset.subset_union_right
  have free : Free k Y := by
    apply (isolated Y sub).mpr
    intro bad
    have z : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    exact Finset.disjoint_left.mp hd z (bad z)
  have allowed : Allowed k n Y :=
    ⟨fun _ hx => Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp (inside (sub hx))) hl), free⟩
  rw [← hc]
  exact size_le allowed

theorem squared_bound {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n) :
    (n : ℝ) / (size k n : ℝ)^2 ≤
      (2*(k : ℝ) + 3) * ((3:ℝ)/4) ^ (Nat.log 3 (n-2*k)) := by
  let h := Nat.log 3 (n-2*k)
  have hl : 3^h ≤ n-2*k := Nat.pow_log_le_self 3 (by omega)
  have lower := size_ternary (n := n) (h := h) hk (by omega)
  have hu : n-2*k < 3^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [Nat.pow_succ] at hu
  have huv : n ≤ (2*k+3)*3^h := by
    have hp : 1 ≤ 3^h := Nat.one_le_pow _ _ (by decide)
    have hm := Nat.mul_le_mul_left (2*k) hp
    rw [Nat.add_mul]
    omega
  have sq : (4:ℝ)^h ≤ (size k n : ℝ)^2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast lower) 2
  have up : (n : ℝ) ≤ (2*(k : ℝ)+3)*3^h := by exact_mod_cast huv
  calc
    _ ≤ (2*(k : ℝ)+3)*3^h / 4^h := div_le_div₀ (by positivity) up (by positivity) sq
    _ = _ := by rw [div_pow, ← mul_div_assoc]

/-- The deterministic maximum grows faster than the square-root scale. -/
theorem squared (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ => (n : ℝ) / (size k n : ℝ)^2) atTop (𝓝 0) := by
  have growth : Tendsto (fun n : ℕ => Nat.log 3 (n-2*k)) atTop atTop := by
    refine tendsto_atTop.2 (fun h => ?_)
    filter_upwards [eventually_ge_atTop (2*k+3^h)] with n hn
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have decay : Tendsto (fun h : ℕ => ((3:ℝ)/4)^h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have upper : Tendsto (fun n : ℕ =>
      (2*(k : ℝ)+3) * ((3:ℝ)/4)^(Nat.log 3 (n-2*k))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (decay.comp growth).const_mul (2*(k : ℝ)+3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_gt_atTop (2*k)] with n hn
    exact squared_bound hk hn

#print axioms size_ternary
#print axioms squared_bound
#print axioms squared
end EdgeTransfer
