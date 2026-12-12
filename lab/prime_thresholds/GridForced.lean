-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Mathlib.Data.Finset.Card

namespace Grid142
open Finset

/-- In the interval from one through (q+1)h−1, a hitting set of size q for
all length-h intervals consists entirely of multiples of h.

For a purported nonmultiple x we place q disjoint intervals avoiding x.
Those on the left start at jh+1, while the others end at (j+2)h−1.
Their representatives would give q distinct elements of H without x. -/
theorem forced {q h : ℕ} (hh : 2 ≤ h) (H : Finset ℕ) (hc : H.card = q)
    (hit : ∀ a : ℕ, 1 ≤ a → a+(h-1) ≤ (q+1)*h-1 → ∃ i : ℕ, i < h ∧ a+i ∈ H) :
    ∀ x ∈ H, h ∣ x := by
  intro x hx
  by_contra hbad
  let a := fun j : ℕ => if x < j*h+h then j*h+h else j*h+1
  have step : ∀ j k : ℕ, j < k → a j + h ≤ a k := by
    intro j k hjk
    have hk := Nat.mul_le_mul_right h hjk
    rw [Nat.succ_mul] at hk
    unfold a
    split <;> split <;> omega
  have points : ∀ j : ℕ, ∃ y : ℕ, j < q →
      y ∈ H.erase x ∧ a j ≤ y ∧ y < a j + h := by
    intro j
    by_cases hj : j < q
    · have hq := Nat.mul_le_mul_right h hj
      rw [Nat.succ_mul] at hq
      have ha : 1 ≤ a j ∧ a j+(h-1) ≤ (q+1)*h-1 := by
        rw [Nat.add_mul, Nat.one_mul]
        unfold a
        split <;> omega
      obtain ⟨i, hi, hy⟩ := hit (a j) ha.1 ha.2
      have neq : x ≠ j*h+h := by
        intro heq
        apply hbad
        exact ⟨j+1, by rw [heq, Nat.mul_comm h, Nat.add_mul, Nat.one_mul]⟩
      have hav : a j+i ≠ x := by unfold a; split <;> omega
      exact ⟨a j+i, fun _ => ⟨mem_erase.mpr ⟨hav,hy⟩, by omega, by omega⟩⟩
    · exact ⟨0, fun hlt => (hj hlt).elim⟩
  let f := fun j => Classical.choose (points j)
  have hf : ∀ j : ℕ, j < q → f j ∈ H.erase x ∧ a j ≤ f j ∧ f j < a j + h :=
    fun j => Classical.choose_spec (points j)
  have hle : (range q).card ≤ (H.erase x).card := by
    refine card_le_card_of_injOn f (fun j hj => (hf j (mem_range.mp hj)).1) ?_
    intro j hj k hk he
    have hj' := (hf j (mem_range.mp hj)).2
    have hk' := (hf k (mem_range.mp hk)).2
    rcases lt_trichotomy j k with hjk|hjk|hkj
    · have := step j k hjk
      omega
    · exact hjk
    · have := step k j hkj
      omega
  rw [card_range, card_erase_of_mem hx, hc] at hle
  have hpos := card_pos.mpr ⟨x,hx⟩
  omega

#print axioms forced
end Grid142
