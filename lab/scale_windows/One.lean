-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Thin
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace SlotBound.Lift

private theorem centralShift {K L : Nat} {j p h : Int}
    (pl : L < p) (ph : p+L ≤ K) (hp : 1 ≤ h) (hh : h ≤ (L:Int))
    (dist : p-j = h ∨ j-p = h) :
    ∀ (A : List Nat) (x : Nat), Row A K j x → Strip A L h x := by
  have ne : p ≠ j := by omega
  by_cases lt : p < j
  · rw [show h = j-p by omega]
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
  · rw [show h = p-j by omega]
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

/-- A common signed extreme offset works even at both middle slots
    because the two translates of the pivot interval meet or touch. -/
theorem singleCover {L K : Nat} (lp : 0 < L) (long : 4*L ≤ K)
    (j : Int) (jl : 1 ≤ j) (jh : j ≤ K) :
    ∀ (A : List Nat) (x : Nat), Row A K j x → Strip A L (L:Int) x := by
  by_cases early : j ≤ 2*(L:Int)
  · exact centralShift (p := j+L) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact centralShift (p := j-L) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- A constant-one bound applies to the entire ambient interval, with no
    partition loss, once its row length is at least four times the radius. -/
theorem oneTower (n : Nat) {k N : Nat} {A : List Nat}
    (hk : 4*thinRadius n ≤ k) (sat : Maximal k N A) :
    N^(stage (n+1)).e ≤ A.length^(stage (n+1)).f := by
  have rp : 0 < (2:Nat)^(n+1) := Nat.pow_pos (by decide)
  have tp : 2 ≤ thinRadius n := by unfold thinRadius; omega
  obtain ⟨_,ep,ef,_⟩ := bounds n
  have hl : 1 ≤ (thinRadius n:Int) := by omega
  have hh : (thinRadius n:Int) ≤ (thinRadius n:Int) := Int.le_refl _
  have hm : (thinRadius n:Int) % 3 ≠ 0 := by unfold thinRadius; omega
  obtain ⟨C,row⟩ := thinRows n _ hl hh hm
  have strip := Fixed.tensor (Fixed.stripLift tp ef (by omega) hl hh row)
  have out : (N+(1-1)*A.length)^(stage (n+1)).e ≤
      1^(stage (n+1)).e*A.length^(stage (n+1)).f := by
    apply byClasses (L := 1) (R := thinRadius n) (by decide)
      (by change 0 < 2*(stage n).f; omega) (by omega) (fun _ => thinRadius n) _ _ sat
    · exact fun j jl jh => ⟨1,by decide,by decide,singleCover (by omega) hk j jl jh⟩
    · exact fun _ _ _ => strip
  simpa using out

theorem twenty {k N : Nat} {A : List Nat} (hk : 20 ≤ k) (sat : Maximal k N A) :
    N^14 ≤ A.length^24 :=
  oneTower 0 hk sat

theorem fortyFour {k N : Nat} {A : List Nat} (hk : 44 ≤ k) (sat : Maximal k N A) :
    N^48 ≤ A.length^82 :=
  oneTower 1 hk sat

set_option exponentiation.threshold 512 in
theorem ninetyTwo {k N : Nat} {A : List Nat} (hk : 92 ≤ k) (sat : Maximal k N A) :
    N^164 ≤ A.length^280 :=
  oneTower 2 hk sat

end SlotBound.Lift
#print axioms SlotBound.Lift.singleCover
#print axioms SlotBound.Lift.oneTower
#print axioms SlotBound.Lift.twenty
#print axioms SlotBound.Lift.fortyFour
#print axioms SlotBound.Lift.ninetyTwo
