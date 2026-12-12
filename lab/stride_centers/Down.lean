import Init

/-! A bound on downward changes of the scaled extension statistic.
All divisions are cleared. The argument allows Z = 0 at the last level. -/

namespace AllStrides

set_option maxHeartbeats 800000

private theorem fingerprint {Y Z W k L B R : Nat}
    (hk : B < k) (Lsmall : 2*L ≤ B) (prod : L*R ≤ B^2)
    (blocks : W+(k+1)*Z ≤ (R-k)*Y+L*Z) :
    L*Z ≤ 2*B*Y := by
  have cap := Nat.mul_le_mul_right Y (Nat.sub_le R k)
  have half := Nat.mul_le_mul_right Z (show 2*L ≤ k by omega)
  rw [Nat.mul_assoc] at half
  rw [Nat.add_mul, Nat.one_mul] at blocks
  have kz : k*Z ≤ 2*(R*Y) := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  calc
    _ = L*(k*Z) := by grind
    _ ≤ L*(2*(R*Y)) := Nat.mul_le_mul_left L kz
    _ = 2*Y*(L*R) := by grind
    _ ≤ 2*Y*(k*B) := Nat.mul_le_mul_left _ (Nat.le_trans prod (by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt hk)))
    _ = _ := by grind

private theorem blockedMass {Y Z W k L B R r P curr : Nat}
    (hp : 0 < P) (kr : k ≤ r) (rR : r ≤ R) (Rhi : R ≤ r+B)
    (currEq : curr*Y = P*(k*Y+(k+1)*Z)) (low : P*r ≤ curr+P*B)
    (blocks : W+(k+1)*Z ≤ (R-k)*Y+L*Z) (small : L*Z ≤ 2*B*Y) :
    W ≤ 4*B*Y := by
  have lower : r*Y ≤ k*Y+(k+1)*Z+B*Y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    have step := Nat.mul_le_mul_right Y low
    rw [Nat.mul_assoc P r, Nat.add_mul curr, currEq, Nat.mul_assoc P B,
      ← Nat.mul_add] at step
    exact step
  have upper := Nat.mul_le_mul_right Y (show R-k+k ≤ r+B by omega)
  rw [Nat.add_mul, Nat.add_mul] at upper
  rw [Nat.mul_assoc] at small ⊢
  omega

private theorem errorBound {Y Z W L B h : Nat}
    (hh : 1 ≤ h) (Lsmall : 2*L ≤ B)
    (small : L*Z ≤ 2*B*Y) (bound : W ≤ 4*B*Y) :
    2*L*(Y+Z)+4*(h-1)*W ≤ 16*h*B*Y := by
  have aux : 2*L*(Y+Z) ≤ 16*B*Y := by
    have := Nat.mul_le_mul_right Y Lsmall
    rw [Nat.mul_add, Nat.mul_assoc 2 L Z]
    rw [Nat.mul_assoc 2 B] at small
    rw [Nat.mul_assoc 16 B]
    omega
  calc
    _ ≤ 16*B*Y + 4*(h-1)*(4*B*Y) :=
      Nat.add_le_add aux (Nat.mul_le_mul_left _ bound)
    _ = 16*((h-1)+1)*B*Y := by grind
    _ = _ := by rw [Nat.sub_add_cancel hh]

/-- X, Y, Z are three consecutive coefficients at k-1, k, k+1.
The scale P clears both adjacent ratios. W counts blocked sites across
the Y objects at level k. Only the lower band on curr is needed. -/
theorem downStep {X Y Z W k L B R r h P prev curr : Nat}
    (hx : 0 < X) (hy : 0 < Y) (hp : 0 < P) (hh : 1 ≤ h)
    (hk : B < k) (kr : k ≤ r) (rR : r ≤ R) (Rhi : R ≤ r+B)
    (Lsmall : 2*L ≤ B) (prod : L*R ≤ B^2)
    (prevEq : prev*X = P*((k-1)*X+k*Y))
    (currEq : curr*Y = P*(k*Y+(k+1)*Z)) (low : P*r ≤ curr+P*B)
    (mix : k^2*Y^2 ≤ X*(k*Y+k*(k+1)*Z+2*L*(Y+Z)+4*(h-1)*W))
    (blocks : W+(k+1)*Z ≤ (R-k)*Y+L*Z) :
    k*prev ≤ k*curr+16*h*(P*B) := by
  have small := fingerprint hk Lsmall prod blocks
  have bound := blockedMass hp kr rR Rhi currEq low blocks small
  have err := errorBound hh Lsmall small bound
  have main : k^2*Y^2 ≤ X*(k*Y+k*(k+1)*Z+16*h*B*Y) := by
    apply Nat.le_trans mix
    rw [Nat.add_assoc (k*Y+k*(k+1)*Z)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left err _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hx hy)
  calc
    _ = k*(prev*X)*Y := by grind
    _ = P*k*(k-1)*X*Y+P*(k^2*Y^2) := by rw [prevEq]; grind
    _ ≤ P*k*(k-1)*X*Y+P*(X*(k*Y+k*(k+1)*Z+16*h*B*Y)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ main) _
    _ = P*k*((k-1)+1)*X*Y+P*X*(k*(k+1)*Z+16*h*B*Y) := by grind
    _ = k*(curr*Y)*X+16*h*(P*B)*(X*Y) := by
      rw [Nat.sub_add_cancel (show 1 ≤ k by omega), currEq]
      grind
    _ = _ := by grind

#print axioms downStep
end AllStrides
