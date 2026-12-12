/- Stride comparisons for a positive row of integers.

The common denominator P clears the rational numbers
j + (j+1) t(j+1) / t(j). All comparisons use integer arithmetic.
Only indices in the support are needed. -/
import Init

namespace Stride

variable {t b : Nat → Nat} {P r k d i : Nat}

/-- If the comparison is strict at each step, then it is strict between
the endpoints. The induction cancels the positive intermediate factor. -/
private theorem telescope (pos : ∀ j, j ≤ r → 0 < t j) {a n : Nat}
    (lt : a < n) (endpt : n+d ≤ r)
    (edge : ∀ j, a ≤ j → j < n → t (j+d+1) * t j < t (j+1) * t (j+d)) :
    t (n+d) * t a < t n * t (a+d) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have finalStep := edge n (by omega) (by omega)
    rw [show n.succ + d = n+d+1 by omega]
    by_cases h : a = n
    · subst a
      exact finalStep
    have prev := ih (by omega) (by omega) (fun j h₁ h₂ => edge j h₁ (by omega))
    apply Nat.lt_of_mul_lt_mul_left (a := t (n+d))
    calc
      _ = (t (n+d) * t a) * t (n+d+1) := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ < (t n * t (a+d)) * t (n+d+1) :=
        Nat.mul_lt_mul_of_pos_right prev (pos _ (by omega))
      _ = (t (n+d+1) * t n) * t (a+d) := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ < (t (n+1) * t (n+d)) * t (a+d) :=
        Nat.mul_lt_mul_of_pos_right finalStep (pos _ (by omega))
      _ = _ := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- Every nonpositive stride minor forces a reversed comparison between
two adjacent ratios whose indices are exactly d apart. -/
theorem witness (pos : ∀ j, j ≤ r → 0 < t j)
    (hd : 0 < d) (left : d ≤ k) (right : k+d ≤ r)
    (bad : t k ^ 2 ≤ t (k-d) * t (k+d)) :
    ∃ i, k-d ≤ i ∧ i < k ∧ t (i+1) * t (i+d) ≤ t (i+d+1) * t i := by
  apply Classical.byContradiction
  intro no
  have edge : ∀ j, k-d ≤ j → j < k →
      t (j+d+1) * t j < t (j+1) * t (j+d) := by
    intro j lo hi
    apply Nat.lt_of_not_le
    intro rev
    exact no ⟨j, lo, hi, rev⟩
  have h := telescope pos (a := k-d) (n := k) (by omega) right edge
  rw [Nat.sub_add_cancel left, Nat.mul_comm (t (k+d))] at h
  rw [Nat.pow_two] at bad
  exact Nat.not_lt_of_le bad h

/-- The jump even includes the deterministic additive term P*d. -/
theorem jumpMargin (pos : ∀ j, j ≤ r → 0 < t j)
    (defn : ∀ j, j < r → b j * t j = P * (j * t j + (j+1) * t (j+1)))
    (hi : i+d < r) (cross : t (i+1) * t (i+d) ≤ t (i+d+1) * t i) :
    (i+1+d) * b i + P*d ≤ (i+1) * b (i+d) := by
  have hpos := Nat.mul_pos (pos i (by omega)) (pos (i+d) (by omega))
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  let C := P * (i+1) * (i+d+1)
  let base := P * (i+1) * (i+d) * t i * t (i+d)
  calc
    _ = (i+1+d) * (b i * t i) * t (i+d) + P*d * t i * t (i+d) := by grind
    _ = base + C * (t (i+1) * t (i+d)) := by
      rw [defn i (by omega)]
      unfold base C
      grind
    _ ≤ base + C * (t (i+d+1) * t i) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left C cross) base
    _ = (i+1) * (b (i+d) * t (i+d)) * t i := by
      rw [defn (i+d) hi]
      unfold base C
      grind
    _ = _ := by grind

theorem jump (pos : ∀ j, j ≤ r → 0 < t j) (_hp : 0 < P)
    (defn : ∀ j, j < r → b j * t j = P * (j * t j + (j+1) * t (j+1)))
    (hi : i+d < r) (cross : t (i+1) * t (i+d) ≤ t (i+d+1) * t i) :
    (i+1+d) * b i ≤ (i+1) * b (i+d) :=
  Nat.le_trans (Nat.le_add_right _ _) (jumpMargin pos defn hi cross)

theorem witnessJump (pos : ∀ j, j ≤ r → 0 < t j) (hp : 0 < P)
    (defn : ∀ j, j < r → b j * t j = P * (j * t j + (j+1) * t (j+1)))
    (hd : 0 < d) (left : d ≤ k) (right : k+d ≤ r)
    (bad : t k ^ 2 ≤ t (k-d) * t (k+d)) :
    ∃ i, k-d ≤ i ∧ i < k ∧ (i+1+d) * b i ≤ (i+1) * b (i+d) := by
  obtain ⟨i, lo, hi, cross⟩ := witness pos hd left right bad
  exact ⟨i, lo, hi, jump pos hp defn (by omega) cross⟩

#print axioms witness
#print axioms jumpMargin
#print axioms jump
#print axioms witnessJump

end Stride
