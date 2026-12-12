import Std

/- SPDX-License-Identifier: MIT OR Apache-2.0
   Alexander Stephen Donahue.
   Adjacent comparisons and separated minors for a positive sequence.
   The error band is an input. No analytic estimate is postulated globally. -/

set_option autoImplicit false

namespace Stride

/-- Two integer bounds for (i+1) t(i+1) / t(i), avoiding division.
The lower bound truncates to zero when i+E exceeds r. -/
def Band (t : Nat → Nat) (s r E : Nat) : Prop :=
  ∀ i : Nat, s ≤ i → i < r →
    (r - (i + E)) * t i ≤ (i + 1) * t (i + 1) ∧
    (i + 1) * t (i + 1) ≤ (r + E - i) * t i

variable {t : Nat → Nat} {s r E : Nat}

/-- Ratios at widely separated indices decrease strictly. -/
theorem separated (h : Band t s r E) (pos : ∀ i, i ≤ r → 0 < t i)
    {i j : Nat} (lo : s ≤ i) (gap : i + 2 * E < j) (hi : j < r) :
    t (j + 1) * t i < t (i + 1) * t j := by
  have hlo := (h i lo (by omega)).1
  have hhi := (h j (by omega) hi).2
  have p : 0 < t i * t j := Nat.mul_pos (pos i (by omega)) (pos j (by omega))
  have q : r + E - j < r - (i + E) := by omega
  apply (Nat.mul_lt_mul_left (show 0 < i + 1 by omega)).mp
  calc
    _ ≤ (j + 1) * (t (j + 1) * t i) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = ((j + 1) * t (j + 1)) * t i := by ac_rfl
    _ ≤ ((r + E - j) * t j) * t i := Nat.mul_le_mul_right _ hhi
    _ = (r + E - j) * (t i * t j) := by ac_rfl
    _ < (r - (i + E)) * (t i * t j) := Nat.mul_lt_mul_of_pos_right q p
    _ = ((r - (i + E)) * t i) * t j := by ac_rfl
    _ ≤ ((i + 1) * t (i + 1)) * t j := Nat.mul_le_mul_right _ hlo
    _ = _ := by ac_rfl

/-- A product of successive strict comparisons, expressed without ratios.
The two blocks may overlap. -/
theorem telescope (pos : ∀ i, i ≤ r → 0 < t i)
    (a b m : Nat) (ab : a ≤ b) (hm : 0 < m) (hi : b + m ≤ r)
    (step : ∀ i, i < m → t (b+i+1) * t (a+i) < t (a+i+1) * t (b+i)) :
    t (b+m) * t a < t (a+m) * t b := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      exact step 0 (by omega)
    have h₁ := ih (by omega) (by omega) (fun i hi' => step i (by omega))
    have h₂ := step m (by omega)
    apply (Nat.mul_lt_mul_left (pos (a+m) (by omega))).mp
    calc
      _ = (t (b+m+1) * t (a+m)) * t a := by ac_rfl
      _ < (t (a+m+1) * t (b+m)) * t a :=
        Nat.mul_lt_mul_of_pos_right h₂ (pos a (by omega))
      _ = t (a+m+1) * (t (b+m) * t a) := by ac_rfl
      _ < t (a+m+1) * (t (a+m) * t b) :=
        Nat.mul_lt_mul_of_pos_left h₁ (pos (a+m+1) (by omega))
      _ = _ := by ac_rfl

/-- Strict log-concavity at every stride d > 2E in the comparison range. -/
theorem strict_stride (h : Band t s r E) (pos : ∀ i, i ≤ r → 0 < t i)
    (a d : Nat) (lo : s ≤ a) (gap : 2 * E < d) (hi : a + d + d ≤ r) :
    t (a+d+d) * t a < t (a+d) * t (a+d) := by
  apply telescope pos a (a+d) d (by omega) (by omega) hi
  intro i hi'
  exact separated h pos (by omega) (by omega) (by omega)

#print axioms separated
#print axioms telescope
#print axioms strict_stride

end Stride
