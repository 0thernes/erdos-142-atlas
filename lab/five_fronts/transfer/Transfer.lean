-- SPDX-License-Identifier: Apache-2.0
import SignedHeight
import RowMemoryBehrend.LatticeBridge

/-! Integer transfer from compact row data, with a fixed multiplicative loss
in all dimensions. The accompanying manuscript supplies the analytic data. -/
namespace SignedHeight
open RowMemoryBehrend MeasureTheory Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

structure RowData (n c : ℕ) where
  T : Set (Vec n)
  w : Vec n → Vec n
  E : Fin n → Set (Triple n)
  subset : T ⊆ Set.pi univ (fun _ => Ico (0:ℝ) 1)
  meas : MeasurableSet T
  measW : Measurable w
  bound : ∀ x ∈ T, ∀ i, |w x i| ≤ 1
  comp : ∀ k, IsCompact (E k)
  cont : ∀ k, ContinuousOn (energy w k) (E k)
  pos : ∀ k, ∀ t ∈ E k, 0 < energy w k t
  rows : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, (∀ i, ∃ m : ℤ, x i + z i - 2*y i = m) →
    (∀ i, dist2 c x z i ≤ (c:ℝ)^2 * gap w (x,y,z) i ∧ 0 ≤ gap w (x,y,z) i) ∨
    ∃ k, (x,y,z) ∈ E k ∧ ∀ i ≤ k, 0 ≤ gap w (x,y,z) i

theorem remove_constant {K L C : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hC : 2 * Real.sqrt (2 * Real.logb 2 (1 / L)) < C) :
    ∃ n : ℕ, 0 < n ∧ 2 * Real.sqrt (2 / n * Real.logb 2 (1 / (K * L ^ n))) < C := by
  have hzero : Tendsto (fun n : ℕ => 2 * Real.logb 2 (1 / K) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * Real.logb 2 (1 / K))
  have hsum := hzero.add_const (2 * Real.logb 2 (1 / L))
  rw [zero_add] at hsum
  have ht := (hsum.sqrt).const_mul 2
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hC))).exists
  refine ⟨n, hn, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have heq : 2 / (n : ℝ) * Real.logb 2 (1 / (K * L ^ n)) =
      2 * Real.logb 2 (1 / K) / n + 2 * Real.logb 2 (1 / L) := by
    rw [one_div, Real.logb_inv, Real.logb_mul hK.ne' (pow_ne_zero n hL.ne'), Real.logb_pow,
      one_div, Real.logb_inv, one_div, Real.logb_inv]
    field_simp
    ring
  rw [heq]
  exact h

theorem integer_transfer {K L C : ℝ} (hK : 0 < K) (hL : 0 < L)
    (data : ∀ n : ℕ, 0 < n → ∃ c : ℕ, 0 < c ∧
      ∃ D : RowData n c, ENNReal.ofReal (K * L ^ n) ≤ volume D.T)
    (hC : 2 * Real.sqrt (2 * Real.logb 2 (1 / L)) < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨n, hn, hdim⟩ := remove_constant hK hL hC
  obtain ⟨c, hc, D, hvol⟩ := data n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨f, hf⟩ := compact_row_block D.w c D.subset D.meas D.measW D.bound D.E
    D.comp D.cont D.pos D.rows
  apply rothNumberNat_lower_bound_of_latticeBlock hc hf (by positivity : 0 < K * L ^ n) hvol
  simpa only [Fintype.card_fin] using hdim

end
#print axioms integer_transfer
end SignedHeight
