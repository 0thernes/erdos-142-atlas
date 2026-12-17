-- SPDX-License-Identifier: Apache-2.0
import Counter

/-!
For a fixed ordered pair of sections, the residual formula has three free planes.
The last plane in this abstraction is the distinguished large plane, even in
the placement where its physical coordinate is 3. A true bit denotes a blocker.
-/

namespace AG35Sections
open AG35Counter

abbrev Plane := Nat → Bool
def size (p : Plane) := ones p 25
def holes (p : Plane) : Plane := fun i => !(p i)

theorem partition (p : Plane) (n : Nat) : ones p n + ones (holes p) n = n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [ones, ones]
    cases hp : p i <;> simp [holes, hp] at * <;> omega

/-- Each omission leaves at least one true literal in the clause. -/
def omissionClauses (p : Plane) (line : Nat → Prop) :=
  ∀ i, line i → ∃ j, line j ∧ j ≠ i ∧ p j = true

def twice (p : Plane) (line : Nat → Prop) :=
  ∃ i j, line i ∧ line j ∧ i ≠ j ∧ p i = true ∧ p j = true

theorem omit_iff {line : Nat → Prop} (hne : ∃ i, line i) (p : Plane) :
    omissionClauses p line ↔ twice p line := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := hne
    obtain ⟨i, hi, _, hpi⟩ := h v hv
    obtain ⟨j, hj, hji, hpj⟩ := h i hi
    exact ⟨i, j, hi, hj, Ne.symm hji, hpi, hpj⟩
  · rintro ⟨i, j, hi, hj, hij, hpi, hpj⟩ v _
    by_cases h : i = v
    · subst v
      exact ⟨j, hj, Ne.symm hij, hpj⟩
    · exact ⟨i, hi, h, hpi⟩

def cap (p : Plane) (k : Nat) := ∃ s, Clauses p s 25 k

theorem cap_iff {k : Nat} (hk : 1 ≤ k) (p : Plane) : cap p k ↔ size p ≤ k := by
  unfold cap size
  rw [counter_iff (by decide : 2 ≤ 25) hk, ones_eq_countP]

/-- The four counters express upper bounds and a lower bound. No implicit
    equality with an upper bound is required in the SAT search. -/
theorem four_iff (p q h : Plane) {a b c : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    cap p a ∧ cap q b ∧ cap h c ∧ cap (holes h) 9 ↔
    size p ≤ a ∧ size q ≤ b ∧ size h ≤ c ∧ 16 ≤ size h := by
  rw [cap_iff ha, cap_iff hb, cap_iff hc, cap_iff (by decide : 1 ≤ 9)]
  have eq := partition h 25
  unfold size
  omega

/-- Exact profiles follow if the residual total is 36. -/
theorem saturated_iff (p q h : Plane) {a b c : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 16 ≤ c) (budget : a + b + c = 36) (total : size p + size q + size h = 36) :
    cap p a ∧ cap q b ∧ cap h c ∧ cap (holes h) 9 ↔
    size p = a ∧ size q = b ∧ size h = c := by
  rw [four_iff p q h ha hb (by omega : 1 ≤ c)]
  omega

#print axioms partition
#print axioms omit_iff
#print axioms four_iff
#print axioms saturated_iff
end AG35Sections
