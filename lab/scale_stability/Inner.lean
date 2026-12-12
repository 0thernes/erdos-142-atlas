import FiveTransfer

/-! Integer indexing and energy bounds for the inner digit family. -/
namespace Five

theorem energyBound {f : Nat → Int} {t m : Nat}
    (h : ∀ i, i < t → 0 ≤ f i ∧ f i < (m : Int)) :
    energy t f ≤ (t : Int)*m*m := by
  induction t with
  | zero => simp [energy]
  | succ t ih =>
    have past := ih (fun i hi => h i (by omega))
    obtain ⟨lo, hi⟩ := h t (by omega)
    have first := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hi) lo
    have second := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hi)
      (show 0 ≤ (m : Int) by omega)
    rw [energy, Int.natCast_succ]
    grind

private def extendInner (r : Nat) (g : Nat → Nat → Int) (i : Nat) : Nat → Int
  | 0 => (i % r : Nat)
  | j+1 => g (i/r) j

private theorem extendSum (m : Int) (r t : Nat) (g : Nat → Nat → Int) (i : Nat) :
    digitSum m (t+1) (extendInner r g i) =
      ((i % r : Nat) : Int) + m * digitSum m t (g (i/r)) := by
  rfl

/-- The indices encode a base-ceil(m/4) word. Writing the same digits
in base m keeps every inner code in the desired range and is injective. -/
theorem inner (m t : Nat) (hm : 1 < m) :
    ∃ g : Nat → Nat → Int,
      (∀ i, i < ((m+3)/4)^t → Small m t (g i) ∧
        0 ≤ digitSum m t (g i) ∧ digitSum m t (g i) < (m : Int)^t) ∧
      (∀ i j, i < ((m+3)/4)^t → j < ((m+3)/4)^t →
        digitSum m t (g i) = digitSum m t (g j) → i = j) := by
  let r := (m+3)/4
  have hp : 0 < r := by unfold r; omega
  have low (i : Nat) : 0 ≤ ((i % r : Nat) : Int) ∧ 4*((i % r : Nat) : Int) < m := by
    have hi := Nat.mod_lt i hp
    unfold r at *
    omega
  induction t with
  | zero =>
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro i _
      simp [Small, digitSum]
    · intro i j hi hj _
      simp only [Nat.pow_zero] at hi hj
      omega
  | succ t ih =>
    obtain ⟨g, good, inj⟩ := ih
    have tail (i : Nat) (hi : i < r^(t+1)) : i/r < r^t := by
      rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_succ]
      exact hi
    refine ⟨extendInner r g, ?_, ?_⟩
    · intro i hi
      obtain ⟨hs, hl, hu⟩ := good _ (tail i hi)
      have ho := low i
      rw [extendSum, Int.pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact ho
        | succ j => exact hs j (by omega)
      · have := Int.mul_nonneg (show 0 ≤ (m : Int) by omega) hl
        omega
      · have := Int.mul_le_mul_of_nonneg_left
          (show digitSum m t (g (i/r)) + 1 ≤ (m : Int)^t by omega)
          (show 0 ≤ (m : Int) by omega)
        rw [Int.mul_add, Int.mul_one, Int.mul_comm (m : Int) ((m : Int)^t)] at this
        omega
    · intro i j hi hj eq
      rw [extendSum, extendSum] at eq
      have li := low i
      have lj := low j
      have rem := congrArg (fun x : Int => x % m) eq
      simp only [Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt li.1 (show ((i%r : Nat) : Int) < m by omega),
        Int.emod_eq_of_lt lj.1 (show ((j%r : Nat) : Int) < m by omega)] at rem
      have same := inj _ _ (tail i hi) (tail j hj)
        (Int.eq_of_mul_eq_mul_left (show (m : Int) ≠ 0 by omega) (by omega))
      have ei := Nat.mod_add_div i r
      have ej := Nat.mod_add_div j r
      rw [same] at ei
      omega

#print axioms energyBound
#print axioms inner
end Five
