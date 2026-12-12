-- SPDX-License-Identifier: Apache-2.0
import BlockBound
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite support bookkeeping for block energies

The input consists of nonnegative masses indexed by sets of blocks.
Each block is charged once for every support containing it. The argument
requires a support bound, but does not assume that all masses are nonzero.
-/
set_option autoImplicit false

namespace Budget
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def err (e : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ S : Finset ι, if i ∈ S then e S else 0

theorem incident_sum (e : Finset ι → ℝ) :
    (∑ i, err e i) = ∑ S : Finset ι, (S.card : ℝ) * e S := by
  unfold err
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro S _
  have h : univ.filter (fun i => i ∈ S) = S := by ext i; simp
  rw [← sum_filter, h, sum_const, nsmul_eq_mul]

theorem err_le (e : Finset ι → ℝ) (he : ∀ S, 0 ≤ e S)
    (Q : ℝ) (hQ : Q = ∑ S, e S) (i : ι) : err e i ≤ Q := by
  rw [hQ]
  unfold err
  exact sum_le_sum fun S _ => by split <;> first | exact le_rfl | exact he S

theorem sum_err_le (e : Finset ι → ℝ) (he : ∀ S, 0 ≤ e S)
    (d : ℕ) (hd : ∀ S : Finset ι, d < S.card → e S = 0)
    (Q : ℝ) (hQ : Q = ∑ S, e S) :
    (∑ i, err e i) ≤ (d : ℝ) * Q := by
  rw [incident_sum, hQ, mul_sum]
  apply sum_le_sum
  intro S _
  by_cases hh : S.card ≤ d
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (he S)
  · simp [hd S (Nat.lt_of_not_ge hh)]

/-- Combining the exact charge count with the individual block estimates.
The support threshold here is twice the order r. -/
theorem block_energy (e : Finset ι → ℝ) (he : ∀ S, 0 ≤ e S)
    (r : ℕ) (hd : ∀ S : Finset ι, 2*r < S.card → e S = 0)
    (δ N m Q : ℝ) (hQ : Q = ∑ S, e S)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 1 ≤ N)
    (hB : 100*(r : ℝ) ≤ (Fintype.card ι : ℝ)*δ) (hm : 0 ≤ m)
    (hmB : m ≤ δ*(Fintype.card ι : ℝ)*N/4)
    (A C X : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hX : ∀ i, X i ^ 2 ≤ A i * C i)
    (hA : ∀ i, A i = δ*N*(Q - err e i))
    (hc : ∀ i, C i ≤ N * err e i) :
    (m + 2*(r : ℝ))*Q ≤ ∑ i, (A i + 2*X i + C i) := by
  have hpos : 0 ≤ Q := by
    rw [hQ]
    exact sum_nonneg fun i _ => he i
  refine BlockBound.energy_of_errors univ δ N (r : ℝ) m Q hδ hδ1 hN
    (Nat.cast_nonneg r) ?_ hm ?_ hpos A C X (err e) (fun i _ => hC i)
    (fun i _ => hX i) (fun i _ => hA i) (fun i _ => err_le e he Q hQ i)
    (fun i _ => hc i) ?_
  · simpa only [card_univ] using hB
  · simpa only [card_univ] using hmB
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using sum_err_le e he (2*r) hd Q hQ

#print axioms incident_sum
#print axioms err_le
#print axioms sum_err_le
#print axioms block_energy
end Budget
