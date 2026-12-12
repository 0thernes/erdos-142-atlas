-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import GeneralCover
import Iteration
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace SlotBound.Lift

structure Stage where
  L : Nat
  e : Nat
  f : Nat
  C : Nat

def Stage.step (s : Stage) : Stage :=
  ⟨2*s.L+2, 2*s.f, 4*s.f-s.e, 8^s.f*s.L^s.f*s.C⟩

def stage : Nat → Stage
  | 0 => ⟨6,4,7,2^9⟩
  | n+1 => (stage n).step

theorem bounds (n : Nat) :
    2 ≤ (stage n).L ∧ 0 < (stage n).e ∧ (stage n).e ≤ (stage n).f ∧
    Bound (stage n).L (stage n).e (stage n).f (stage n).C := by
  induction n with
  | zero => exact ⟨by decide,by decide,by decide,baseSix⟩
  | succ n ih =>
    obtain ⟨lp,ep,ef,u⟩ := ih
    simp only [stage,Stage.step]
    exact ⟨by omega,by omega,by omega,
      stripToBound (by omega) (Nat.le_refl _) (stripLift lp ef (by omega) u)⟩

/-- The determinant between consecutive exponent pairs doubles at every
    step. In particular e/f strictly increases. -/
theorem gain (n : Nat) :
    (stage (n+1)).e * (stage n).f =
    (stage n).e * (stage (n+1)).f + 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let s := stage n
    let u := stage (n+1)
    have h1 : u.e = 2*s.f := rfl
    have h2 : u.f + s.e = 4*s.f := Nat.sub_add_cancel (by
      have := (bounds n).2.2.1
      omega)
    have h3 : u.step.f + u.e = 4*u.f := Nat.sub_add_cancel (by
      have := (bounds (n+1)).2.2.1
      unfold u
      omega)
    change u.e*s.f = s.e*u.f + 2^(n+1) at ih
    change 2*u.f*u.f = u.e*u.step.f + 2^(n+1+1)
    apply Nat.add_right_cancel (m := 2*s.e*u.f)
    calc
      2*u.f*u.f + 2*s.e*u.f = 2*(u.f+s.e)*u.f := by rw [Nat.mul_add,Nat.add_mul]
      _ = u.e*(u.step.f+u.e) := by rw [h2,h3,h1]; ac_rfl
      _ = u.e*u.step.f + 2*(s.e*u.f + 2^(n+1)) := by
        rw [Nat.mul_add,← ih]
        congr 1
        rw [h1]
        ac_rfl
      _ = u.e*u.step.f + 2^(n+1+1) + 2*s.e*u.f := by
        rw [Nat.mul_add,Nat.pow_succ 2 (n+1)]
        ac_rfl

/-- All lengths at least the next threshold use the current strip width,
    including the boundary length itself. -/
theorem saturationTower (n : Nat) {k N : Nat} {A : List Nat}
    (hk : (stage (n+1)).L ≤ k) (sat : Maximal k N A) :
    N^(stage (n+1)).e ≤ (stage n).L^(stage (n+1)).e * (stage (n+1)).C *
      A.length^(stage (n+1)).f := by
  obtain ⟨lp,ep,ef,u⟩ := bounds n
  exact stripToMaximal (by omega) (by change 0 < 2*(stage n).f; omega)
    hk (stripLift lp ef (by omega) u) sat

theorem fourteen {k N : Nat} {A : List Nat} (hk : 14 ≤ k) (sat : Maximal k N A) :
    N^14 ≤ 6^14 * (8^7*6^7*2^9) * A.length^24 :=
  saturationTower 0 hk sat

theorem thirty {k N : Nat} {A : List Nat} (hk : 30 ≤ k) (sat : Maximal k N A) :
    N^48 ≤ 14^48 * (stage 2).C * A.length^82 :=
  saturationTower 1 hk sat

set_option exponentiation.threshold 512 in
theorem sixtyTwo {k N : Nat} {A : List Nat} (hk : 62 ≤ k) (sat : Maximal k N A) :
    N^164 ≤ 30^164 * (stage 3).C * A.length^280 :=
  saturationTower 2 hk sat

end SlotBound.Lift

#print axioms SlotBound.Lift.bounds
#print axioms SlotBound.Lift.gain
#print axioms SlotBound.Lift.saturationTower
#print axioms SlotBound.Lift.fourteen
#print axioms SlotBound.Lift.thirty
#print axioms SlotBound.Lift.sixtyTwo
