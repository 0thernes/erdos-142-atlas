import Std
set_option autoImplicit false
set_option exponentiation.threshold 400

namespace Strict

/-- Eight times the potential from the record-minimum argument. -/
private def weight (g f : Nat → Nat) (i : Nat) : Nat :=
  32*g (i+1) + 25*g i + 32*f (i+1)

private theorem iterate (W : Nat → Nat)
    (step : ∀ i < 298, 121 * W i ≤ 40 * W (i+1)) :
    ∀ i ≤ 298, 121^i * W 0 ≤ 40^i * W i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h := Nat.mul_le_mul_left 121 (ih (by omega))
    have u := Nat.mul_le_mul_left (40^i) (step i (by omega))
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (121^i) 121, Nat.mul_assoc,
      Nat.mul_assoc (40^i) 40]
    rw [Nat.mul_left_comm 121 (40^i)] at h
    exact Nat.le_trans h u

/-- A record-scale endpoint cannot be preceded by 298 consecutive failures
of the window-selection inequality in a run of 300 single steps. -/
theorem record (g d f : Nat → Nat) (pos : 0 < g 300)
    (recG : ∀ i < 300, g (i+1) = g i + 2*d i)
    (defect : ∀ i < 300, f i ≤ d i)
    (low : ∀ i ≤ 300, g 300 ≤ 3^(300-i)*g i)
    (fail : ∀ i < 298, 17*(98*g i+200*d i+100*f (i+1)) <
      400*(6*d i+2*d (i+1)+f (i+2)) + 200*g i) : False := by
  have step : ∀ i < 298, 121 * weight g f i ≤ 40 * weight g f (i+1) := by
    intro i hi
    have h := fail i hi
    have a := recG i (by omega)
    have b := recG (i+1) (by omega)
    change g (i+2) = g (i+1) + 2*d (i+1) at b
    change 121 * (32*g (i+1) + 25*g i + 32*f (i+1)) ≤
      40 * (32*g (i+2) + 25*g (i+1) + 32*f (i+2))
    omega
  have first : 57*g 0 ≤ weight g f 0 := by
    have a : g 1 = g 0 + 2*d 0 := recG 0 (by decide)
    change 57*g 0 ≤ 32*g 1 + 25*g 0 + 32*f 1
    omega
  have last : weight g f 298 ≤ 57*g 300 := by
    have a : g 299 = g 298 + 2*d 298 := recG 298 (by decide)
    have b : g 300 = g 299 + 2*d 299 := recG 299 (by decide)
    have c := defect 299 (by decide)
    change 32*g 299 + 25*g 298 + 32*f 299 ≤ 57*g 300
    omega
  have h0 : g 300 ≤ 3^300 * g 0 := low 0 (by decide)
  have g0 : 0 < g 0 := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.mul_zero] at h0
    exact Nat.not_lt_of_le h0 pos
  have pre : weight g f 298 ≤ 3^300 * weight g f 0 := by
    have a := Nat.mul_le_mul_left 57 h0
    rw [Nat.mul_left_comm 57 (3^300)] at a
    exact Nat.le_trans last (Nat.le_trans a (Nat.mul_le_mul_left _ first))
  have lb := iterate (weight g f) step 298 (by decide)
  have ub := Nat.mul_le_mul_left (40^298) pre
  rw [← Nat.mul_assoc] at ub
  have strict : 40^298 * 3^300 < 121^298 := by decide
  have posW : 0 < weight g f 0 := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) g0) first
  exact Nat.not_lt_of_le (Nat.le_trans lb ub) (Nat.mul_lt_mul_of_pos_right strict posW)

#print axioms record

end Strict
