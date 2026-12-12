-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026

/-!
Arithmetic for the mixed-endpoint case on the prime diagonal. Index the
offsets from 1 through p - 1. The hypotheses about parities and divisibility
are the consequences of complete residue windows used in the paper.
-/

namespace StrideOne

/-- Consecutive positive integers divide a number jointly when they
divide it separately. This proof needs only natural number arithmetic. -/
theorem consecutive_product {a n : Nat} (ha : a ∣ n) (hb : a+1 ∣ n) :
    a*(a+1) ∣ n := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have h : a*x = a*y + y := by
    rw [← hx, hy, Nat.add_mul, Nat.one_mul]
  have he : a*(x-y) = y := by
    rw [Nat.mul_sub, h, Nat.add_sub_cancel_left]
  exact ⟨x-y, by rw [Nat.mul_comm a (a+1), Nat.mul_assoc, he, hy]⟩

/-- Two interior offsets are impossible after reflecting to make a ≥ b.
Only the last two preceding window lengths are needed. -/
theorem two_interior_impossible {p a b z : Nat}
    (hp : 7 ≤ p) (hlen : a+b+2 = p-1) (hab : b ≤ a)
    (hlo : 2 ≤ z) (hhi : z < p)
    (hw : ∀ d : Nat, 2 ≤ d → d ≤ a+1 → d ∣ p-z) : False := by
  have ha : 2 ≤ a := by omega
  have hdiv : a*(a+1) ∣ p-z :=
    consecutive_product (hw a ha (by omega)) (hw (a+1) (by omega) (Nat.le_refl _))
  have hprod := Nat.le_of_dvd (by omega : 0 < p-z) hdiv
  have hlow : 2*(a+1) ≤ a*(a+1) := Nat.mul_le_mul_right _ ha
  omega

/-- For positive endpoint runs, the parity windows leave at most two
interior offsets. The divisibility window then leaves exactly one.
The paper uses primality upstream when deriving these windows. -/
theorem mixed_rigidity {p a b c : Nat} (off : Nat → Nat)
    (hp : 7 ≤ p) (hlen : a+b+c = p-1)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hab : b ≤ a)
    (hleft : ∀ i, 1 ≤ i → i ≤ p-2-b → off i % 2 = 1)
    (hright : ∀ i, a+2 ≤ i → i ≤ p-1 → off i % 2 = 0)
    (hint : ∀ i, a < i → i ≤ a+c → 0 < off i ∧ off i < p)
    (hmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ p-1 → off j ≤ off i)
    (hw : c = 2 → ∀ d : Nat, 2 ≤ d → d ≤ a+1 → d ∣ p - off (a+1)) :
    c = 1 := by
  have hbound : c ≤ 2 := by
    by_cases h : c ≤ 2
    · exact h
    have ho := hleft (a+2) (by omega) (by omega)
    have he := hright (a+2) (Nat.le_refl _) (by omega)
    omega
  by_cases hn : c = 1
  · exact hn
  exfalso
  have ht : c = 2 := by omega
  have hfirst := (hint (a+1) (by omega) (by omega)).2
  have hpos := (hint (a+2) (by omega) (by omega)).1
  have he := hright (a+2) (Nat.le_refl _) (by omega)
  have hm := hmono (a+1) (a+2) (by omega) (by omega) (by omega)
  exact two_interior_impossible hp (b := b) (by omega) hab (by omega) hfirst (hw ht)

#print axioms consecutive_product
#print axioms two_interior_impossible
#print axioms mixed_rigidity
end StrideOne
