-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Twelve
import Flexible
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace SlotBound.Lift

/-- Enumerate positive offsets that are not multiples of three. -/
def skipThird (i : Int) := i + (i-1)/2

def thinRadius (n : Nat) := 3*2^(n+1)-1

/-- At each new odd length it suffices to control the indicated two
    residue classes. The common slot is chosen before the target set. -/
theorem thinRows (n : Nat) (j : Int) (jl : 1 ≤ j) (jh : j ≤ (thinRadius n : Int))
    (j3 : j % 3 ≠ 0) :
    ∃ C, Fixed.OneRow (thinRadius n) (stage n).e (stage n).f C j := by
  induction n generalizing j with
  | zero =>
    have hi : j ≤ 5 := jh
    have choose : ∃ i : Int, 1 ≤ i ∧ i ≤ 4 ∧ offset i = j := by
      by_cases h : j ≤ 2
      · exact ⟨j,jl,by omega,by simp [offset,h]⟩
      exact ⟨j-1,by omega,by omega,by simp [offset,show ¬ j-1 ≤ 2 by omega]⟩
    obtain ⟨i,lo,up,eq⟩ := choose
    rw [← eq]
    exact ⟨2^9,fun xs nd A hm => selected xs nd A hm i lo up⟩
  | succ n ih =>
    have rp : 0 < (2:Nat)^(n+1) := Nat.pow_pos (by decide)
    have tp : 2 ≤ thinRadius n := by unfold thinRadius; omega
    have step : thinRadius (n+1) = 2*thinRadius n + 1 := by
      unfold thinRadius
      rw [Nat.pow_succ 2 (n+1)]
      omega
    rw [step] at jh
    obtain ⟨h,hl,hh,h3,lift⟩ := narrow rp j jl jh j3
    obtain ⟨C,row⟩ := ih h hl hh h3
    obtain ⟨_,ep,ef,_⟩ := bounds n
    have strip := Fixed.tensor (Fixed.stripLift tp ef (by omega) hl hh row)
    rw [step]
    exact ⟨1,fun xs nd A hm cov => strip xs nd A hm (fun x hx => lift A x (cov _ hx))⟩

/-- A second possible pivot removes the residue restriction on the
    original missing slot. Only two offsets per triple are necessary. -/
theorem thinTower (n : Nat) {k N : Nat} {A : List Nat}
    (hk : 6*2^(n+1) ≤ k) (sat : Maximal k N A) :
    (N+(2*2^(n+1)-1)*A.length)^(stage (n+1)).e ≤
    (2*2^(n+1))^(stage (n+1)).e * A.length^(stage (n+1)).f := by
  have rp : 0 < (2:Nat)^(n+1) := Nat.pow_pos (by decide)
  have tp : 2 ≤ thinRadius n := by unfold thinRadius; omega
  obtain ⟨_,ep,ef,_⟩ := bounds n
  apply byClasses (L := 2*2^(n+1)) (R := thinRadius n) (by omega)
    (by change 0 < 2*(stage n).f; omega) (by omega) skipThird _ _ sat
  · intro j jl jh
    obtain ⟨h,hl,hh,h3,lift⟩ := wide rp hk j jl jh
    refine ⟨h-h/3,by omega,by omega,?_⟩
    rw [show skipThird (h-h/3) = h by unfold skipThird; omega]
    exact lift
  · intro i lo hi
    have small : 1 ≤ skipThird i ∧ skipThird i ≤ (thinRadius n:Int) ∧
        skipThird i % 3 ≠ 0 := by
      unfold skipThird thinRadius
      omega
    obtain ⟨C,row⟩ := thinRows n _ small.1 small.2.1 small.2.2
    exact Fixed.tensor (Fixed.stripLift tp ef (by omega) small.1 small.2.1 row)

theorem twentyFour {k N : Nat} {A : List Nat} (hk : 24 ≤ k) (sat : Maximal k N A) :
    (N+7*A.length)^48 ≤ 8^48*A.length^82 :=
  thinTower 1 hk sat

set_option exponentiation.threshold 512 in
theorem fortyEight {k N : Nat} {A : List Nat} (hk : 48 ≤ k) (sat : Maximal k N A) :
    (N+15*A.length)^164 ≤ 16^164*A.length^280 :=
  thinTower 2 hk sat

end SlotBound.Lift

#print axioms SlotBound.Lift.thinRows
#print axioms SlotBound.Lift.thinTower
#print axioms SlotBound.Lift.twentyFour
#print axioms SlotBound.Lift.fortyEight
