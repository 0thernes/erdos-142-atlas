-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Offset
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace SlotBound.Lift

private theorem fixedPivot {K L : Nat} {j p : Int}
    (pl : L < p) (ph : p+L ≤ K) (left : p-L ≤ j) (right : j ≤ p+L)
    (avoid : (j-p)%3 ≠ 0) :
    ∃ h : Int, 1 ≤ h ∧ h ≤ (L:Int) ∧ h % 3 ≠ 0 ∧
      ∀ (A : List Nat) (x : Nat), Row A K j x → Strip A L h x := by
  have ne : p ≠ j := by omega
  by_cases lt : p < j
  · refine ⟨j-p, by omega, by omega, avoid, ?_⟩
    rintro A x ⟨a,b,e,entry⟩
    refine ⟨a+p*b,b,?_,entry p (by omega) (by omega) ne,?_⟩
    · rw [Int.sub_mul]; omega
    intro i lo hi
    constructor
    · have u := entry (p-i) (by omega) (by omega) (by omega)
      rw [Int.sub_mul] at u
      rwa [show a+p*b-i*b = a+(p*b-i*b) by omega]
    · intro other
      have u := entry (p+i) (by omega) (by omega) (by omega)
      rw [Int.add_mul,← Int.add_assoc] at u
      exact u
  · refine ⟨p-j, by omega, by omega, by omega, ?_⟩
    rintro A x ⟨a,b,e,entry⟩
    refine ⟨a+p*b,-b,?_,entry p (by omega) (by omega) ne,?_⟩
    · rw [Int.mul_neg,Int.sub_mul]; omega
    intro i lo hi
    rw [Int.mul_neg]
    constructor
    · have u := entry (p+i) (by omega) (by omega) (by omega)
      rw [Int.add_mul] at u
      rwa [show a+p*b - -(i*b) = a+(p*b+i*b) by omega]
    · intro other
      have u := entry (p-i) (by omega) (by omega) (by omega)
      rw [Int.sub_mul] at u
      rwa [show a+p*b + -(i*b) = a+(p*b-i*b) by omega]

/-- At a missing position not divisible by three, the central pivot
    provides a nonzero offset that is again not divisible by three. -/
theorem narrow {r : Nat} (rp : 0 < r) (j : Int) (jl : 1 ≤ j)
    (jh : j ≤ ((2*(3*r-1)+1 : Nat):Int)) (j3 : j % 3 ≠ 0) :
    ∃ h : Int, 1 ≤ h ∧ h ≤ ((3*r-1:Nat):Int) ∧ h % 3 ≠ 0 ∧
      ∀ (A : List Nat) (x : Nat), Row A (2*(3*r-1)+1) j x → Strip A (3*r-1) h x := by
  exact fixedPivot (p := 3*(r:Int)) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- One extra site allows any position. The second pivot deals with
    multiples of three, and a sliding pivot handles positions after 6r. -/
theorem wide {r K : Nat} (rp : 0 < r) (long : 6*r ≤ K) (j : Int)
    (jl : 1 ≤ j) (jh : j ≤ K) :
    ∃ h : Int, 1 ≤ h ∧ h ≤ ((3*r-1:Nat):Int) ∧ h % 3 ≠ 0 ∧
      ∀ (A : List Nat) (x : Nat), Row A K j x → Strip A (3*r-1) h x := by
  by_cases extra : 6*(r:Int) < j
  · exact fixedPivot (p := j-(3*(r:Int)-1)) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  by_cases multiple : j % 3 = 0
  · exact fixedPivot (p := 3*(r:Int)+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact fixedPivot (p := 3*(r:Int)) (by omega) (by omega) (by omega) (by omega) (by omega)

end SlotBound.Lift

#print axioms SlotBound.Lift.narrow
#print axioms SlotBound.Lift.wide
