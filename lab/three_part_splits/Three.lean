import Gluing

/-!
# Three-part excess at a dyadic endpoint

The least common nonnegative integer allowance for partitions of m and 2m
relative to r(m) and 2 r(m) is at most r(m). It grows by at most twice the
next doubling loss. Zero parts are permitted throughout.
-/

namespace Triple
open Extremal
open scoped Classical
noncomputable section

def Covers (k n u : ℕ) : Prop :=
  ∀ x y z : ℕ, x+y+z = n → r k x + r k y + r k z ≤ u

variable {k m n u : ℕ}

theorem cap_one (hk : 3 ≤ k) (m : ℕ) : Covers k m (2 * r k m) := by
  intro x y z h
  have first (a b c : ℕ) (e : a+b+c=m) (hb : b ≤ a) (hc : c ≤ a) :
      r k a + r k b + r k c ≤ 2 * r k m := by
    have g := glue hk a b c hb hc
    rw [e] at g
    have := Extremal.mono k a m (by omega)
    omega
  by_cases hy : y ≤ x
  · by_cases hz : z ≤ x
    · exact first x y z h hy hz
    · have := first z x y (by omega) (by omega) (by omega)
      omega
  · by_cases hz : z ≤ y
    · have := first y x z (by omega) (by omega) hz
      omega
    · have := first z x y (by omega) (by omega) (by omega)
      omega

theorem peel (h : Covers k n u) (x y z : ℕ) (e : x+y+z = n+m)
    (big : m ≤ x ∨ m ≤ y ∨ m ≤ z) : r k x + r k y + r k z ≤ u + r k m := by
  have first (a b c : ℕ) (t : a+b+c=n+m) (ha : m ≤ a) :
      r k a + r k b + r k c ≤ u + r k m := by
    have p := h (a-m) b c (by omega)
    have q := Extremal.sub k (a-m) m
    rw [Nat.sub_add_cancel ha] at q
    omega
  rcases big with hx | hy | hz
  · exact first x y z e hx
  · have := first y x z (by omega) hy
    omega
  · have := first z x y (by omega) hz
    omega

theorem cap_two (hk : 3 ≤ k) (m : ℕ) : Covers k (2*m) (2*r k m + r k m) := by
  intro x y z e
  by_cases h : m ≤ x ∨ m ≤ y ∨ m ≤ z
  · exact peel (cap_one hk m) x y z (by omega) h
  · have hx := Extremal.mono k x m (by omega)
    have hy := Extremal.mono k y m (by omega)
    have hz := Extremal.mono k z m (by omega)
    omega

theorem extend (h : Covers k n u) (large : 2*m ≤ n) :
    Covers k (n+m) (u+r k m) :=
  fun x y z e => peel h x y z e (by omega)

def Good (k m b : ℕ) : Prop :=
  Covers k m (r k m+b) ∧ Covers k (2*m) (2*r k m+b)

theorem good_cap (hk : 3 ≤ k) (m : ℕ) : Good k m (r k m) :=
  ⟨by rw [← two_mul]; exact cap_one hk m, cap_two hk m⟩

theorem exists_budget (hk : 3 ≤ k) (m : ℕ) : ∃ b, Good k m b :=
  ⟨r k m, good_cap hk m⟩

def budget (hk : 3 ≤ k) (m : ℕ) : ℕ := Nat.find (exists_budget hk m)

theorem spec (hk : 3 ≤ k) (m : ℕ) : Good k m (budget hk m) :=
  Nat.find_spec (exists_budget hk m)

theorem cap (hk : 3 ≤ k) (m : ℕ) : budget hk m ≤ r k m :=
  Nat.find_min' (exists_budget hk m) (good_cap hk m)

theorem doubled (k m : ℕ) : r k (2*m) ≤ 2*r k m := by
  simpa only [two_mul] using Extremal.sub k m m

theorem recurrence (hk : 3 ≤ k) (m : ℕ) :
    budget hk (2*m) ≤ budget hk m + 2*(2*r k m-r k (2*m)) := by
  apply Nat.find_min' (exists_budget hk (2*m))
  have := doubled k m
  constructor
  · intro x y z e
    have := (spec hk m).2 x y z e
    omega
  · intro x y z e
    have h := extend (extend (spec hk m).2 (m := m) le_rfl) (m := m) (by omega)
    have p := h x y z (by omega)
    omega

theorem split (hk : 3 ≤ k) (m x y : ℕ) (hi : x+y ≤ 2*m) :
    r k x + r k y + r k (2*m) ≤ r k (x+y) + 2*r k m + budget hk m := by
  have h := (spec hk m).2 x y (2*m-(x+y)) (by omega)
  have p := Extremal.sub k (x+y) (2*m-(x+y))
  rw [Nat.add_sub_of_le hi] at p
  omega

#print axioms cap_one
#print axioms cap
#print axioms recurrence
#print axioms split

end
end Triple
