import Init

/-! Binomial comparisons at the left edge of the coefficient row.
The reference sequences c and C are specified only by the recurrences
and initial values needed in each theorem. No factorial division is used. -/

namespace Exposed

set_option maxHeartbeats 800000
variable {t c C : Nat → Nat} {B r R M : Nat}

private theorem march (step : ∀ i, i < 2*B → (r-i)*c i = (i+1)*c (i+1))
    {i j : Nat} (ij : i ≤ j) (jb : j ≤ 2*B) :
    c i * (r-2*B)^(j-i) ≤ (2*B)^(j-i) * c j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      simp
    have last : c j * (r-2*B) ≤ 2*B * c (j+1) := by
      rw [Nat.mul_comm (c j)]
      calc
        _ ≤ (r-j)*c j := Nat.mul_le_mul_right _ (by omega)
        _ = (j+1)*c (j+1) := step j (by omega)
        _ ≤ _ := Nat.mul_le_mul_right _ jb
    have prev := ih (by omega) (by omega)
    rw [show j.succ-i = (j-i)+1 by omega, Nat.pow_succ, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_assoc ((2*B)^(j-i))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ prev)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ last

/-- A comparison with the reference binomial coefficients through level 2B
gives the prefix test, even if some earlier coefficients are zero. -/
theorem prefixBound (_small : 4*B ≤ r)
    (upper : ∀ i, i < B → t i ≤ 2^B * c i)
    (lower : c (2*B) ≤ t (2*B))
    (step : ∀ i, i < 2*B → (r-i)*c i = (i+1)*c (i+1)) :
    ∀ i, i < B → t i * (r-2*B)^(2*B-i) ≤ 2^B * (2*B)^(2*B-i) * t (2*B) := by
  intro i ib
  have cmp := march step (i:=i) (j:=2*B) (by omega) (by omega)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (upper i ib)) ?_
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans cmp (Nat.mul_le_mul_left _ lower))

private theorem compareRows (one : c 0 = 1) (oneC : C 0 = 1)
    (step : ∀ i, i < 2*B → (r-i)*c i = (i+1)*c (i+1))
    (stepC : ∀ i, i < B → (R-i)*C i = (i+1)*C (i+1))
    {i : Nat} (ib : i ≤ B) :
    C i * (r-B)^i ≤ R^i * c i := by
  induction i with
  | zero => simp [one, oneC]
  | succ i ih =>
    have prev := ih (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < i+1 by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = ((i+1)*C (i+1)) * ((r-B)^i * (r-B)) := by rw [Nat.mul_assoc]
      _ = (R-i) * (C i * (r-B)^i) * (r-B) := by
        rw [← stepC i (by omega)]
        simp only [Nat.mul_assoc]
      _ ≤ R * (R^i * c i) * (r-i) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) prev) (by omega)
      _ = (R^i * R) * ((r-i)*c i) := by grind
      _ = _ := by
        rw [step i (by omega)]
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- A single budget for the number and size of covering sets controls
each coefficient below B. Both recurrences are the binomial recurrence. -/
theorem smallUpper (small : 4*B ≤ r) (rR : r ≤ R) (budget : M*R^B ≤ 2^B*(r-B)^B)
    (upper : ∀ i, i < B → t i ≤ M*C i)
    (one : c 0 = 1) (oneC : C 0 = 1)
    (step : ∀ i, i < 2*B → (r-i)*c i = (i+1)*c (i+1))
    (stepC : ∀ i, i < B → (R-i)*C i = (i+1)*C (i+1)) :
    ∀ i, i < B → t i ≤ 2^B * c i := by
  intro i ib
  have cmp := compareRows one oneC step stepC (i:=i) (by omega)
  have tail : (r-B)^(B-i) ≤ R^(B-i) := Nat.pow_le_pow_left (by omega) _
  have pay : C i * (r-B)^B ≤ R^B * c i := by
    calc
      _ = C i * (r-B)^i * (r-B)^(B-i) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt ib)]
      _ ≤ R^i * c i * R^(B-i) := Nat.mul_le_mul cmp tail
      _ = _ := by
        rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt ib)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=B) (show 0 < r-B by omega))
  calc
    _ ≤ M*C i * (r-B)^B := Nat.mul_le_mul_right _ (upper i ib)
    _ = M * (C i * (r-B)^B) := Nat.mul_assoc _ _ _
    _ ≤ M * (R^B * c i) := Nat.mul_le_mul_left _ pay
    _ = M*R^B * c i := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2^B*(r-B)^B * c i := Nat.mul_le_mul_right _ budget
    _ = _ := Nat.mul_right_comm _ _ _

theorem prefixCover (small : 4*B ≤ r) (rR : r ≤ R) (budget : M*R^B ≤ 2^B*(r-B)^B)
    (upper : ∀ i, i < B → t i ≤ M*C i) (lower : c (2*B) ≤ t (2*B))
    (one : c 0 = 1) (oneC : C 0 = 1)
    (step : ∀ i, i < 2*B → (r-i)*c i = (i+1)*c (i+1))
    (stepC : ∀ i, i < B → (R-i)*C i = (i+1)*C (i+1)) :
    ∀ i, i < B → t i * (r-2*B)^(2*B-i) ≤ 2^B * (2*B)^(2*B-i) * t (2*B) :=
  prefixBound small (smallUpper small rR budget upper one oneC step stepC) lower step

#print axioms prefixBound
#print axioms smallUpper
#print axioms prefixCover
end Exposed
