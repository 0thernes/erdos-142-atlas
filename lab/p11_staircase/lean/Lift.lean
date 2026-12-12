import Std

/-!
# A two-interval lift for five-term progressions

A point in the first interval doubles without wrapping. A point in the
second wraps exactly once. Five-term modular arithmetic progressions
supported in the union double to arithmetic progressions in the integers.
This file proves the lift only. All interval endpoints are exact.
-/

namespace P11

/-- Integer representatives for [0,Q/3) ∪ [Q/2,3Q/4). -/
def InBand (Q x : Int) : Prop :=
  (0 ≤ x ∧ 3*x < Q) ∨ (Q ≤ 2*x ∧ 4*x < 3*Q)

/-- The least nonnegative residue after doubling. -/
def doubled (Q x : Int) : Int := (2*x) % Q

private theorem carry {Q x y z : Int}
    (hq : 0 < Q) (hx : InBand Q x) (hy : InBand Q y) (hz : InBand Q z)
    (h : Q ∣ x - 2*y + z) :
    x - 2*y + z = -Q ∨ x - 2*y + z = 0 ∨ x - 2*y + z = Q := by
  unfold InBand at hx hy hz
  obtain ⟨a, ha⟩ := h
  have ha₁ : -2 < a := by
    apply Classical.byContradiction
    intro h'
    have hb := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt h') (Int.le_of_lt hq)
    rw [Int.mul_neg] at hb
    omega
  have ha₂ : a < 2 := by
    apply Classical.byContradiction
    intro h'
    have hb := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt h') (Int.le_of_lt hq)
    omega
  have ht : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rw [ha]
  rcases ht with rfl | rfl | rfl <;> simp

private theorem splitBand {Q x : Int} (hq : 0 < Q) (hx : InBand Q x) :
    (0 ≤ x ∧ 3*x < Q ∧ doubled Q x = 2*x) ∨
    (Q ≤ 2*x ∧ 4*x < 3*Q ∧ doubled Q x = 2*x-Q) := by
  rcases hx with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨a,b,Int.emod_eq_of_lt (by omega) (by omega)⟩
  · refine Or.inr ⟨a,b,?_⟩
    unfold doubled
    rw [← Int.sub_emod_right (2*x) Q, Int.emod_eq_of_lt (by omega) (by omega)]

set_option maxHeartbeats 6000000 in
/-- Any five consecutive terms in the bands, with all second differences
divisible by Q, double modulo Q to an ordinary integer AP. -/
theorem liftFive {Q a b c d e : Int} (hq : 0 < Q)
    (ha : InBand Q a) (hb : InBand Q b) (hc : InBand Q c)
    (hd : InBand Q d) (he : InBand Q e)
    (habc : Q ∣ a - 2*b + c) (hbcd : Q ∣ b - 2*c + d) (hcde : Q ∣ c - 2*d + e) :
    doubled Q a + doubled Q c = 2*doubled Q b ∧
    doubled Q b + doubled Q d = 2*doubled Q c ∧
    doubled Q c + doubled Q e = 2*doubled Q d := by
  have u := carry hq ha hb hc habc
  have v := carry hq hb hc hd hbcd
  have w := carry hq hc hd he hcde
  have a' := splitBand hq ha
  have b' := splitBand hq hb
  have c' := splitBand hq hc
  have d' := splitBand hq hd
  have e' := splitBand hq he
  clear ha hb hc hd he habc hbcd hcde
  omega

#print axioms liftFive

end P11
