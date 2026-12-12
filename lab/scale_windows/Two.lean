-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Thin
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace SlotBound.Lift

private theorem centred {K L : Nat} {j p h : Int}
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

private theorem notThird (n : Nat) : (((2^n:Nat):Int) % 3) ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Int.natCast_mul]; omega

def twoOffsets (r : Nat) (i : Int) : Int := if i = 1 then r else 3*(r:Int)-1

/-- Signed offsets -(3r-1), -r, r, 3r-1 have successive gaps at most 2r.
    Thus the four translates of the pivot interval cover every slot. -/
theorem doubleCover {r K : Nat} (rp : 0 < r) (long : 8*r-2 ≤ K)
    (j : Int) (jl : 1 ≤ j) (jh : j ≤ K) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ 2 ∧ ∀ (A : List Nat) (x : Nat),
      Row A K j x → Strip A (3*r-1) (twoOffsets r i) x := by
  by_cases edge : j ≤ 2*(r:Int)
  · refine ⟨2,by decide,by decide,?_⟩
    simp only [twoOffsets, show (2:Int) ≠ 1 by decide, ite_false]
    exact centred (p := j+(3*(r:Int)-1)) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  by_cases near : j < 4*(r:Int)
  · refine ⟨1,by decide,by decide,?_⟩
    simp only [twoOffsets,ite_true]
    exact centred (p := j+r) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases far : j ≤ (K:Int)-2*r
  · refine ⟨1,by decide,by decide,?_⟩
    simp only [twoOffsets,ite_true]
    exact centred (p := j-r) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨2,by decide,by decide,?_⟩
  simp only [twoOffsets, show (2:Int) ≠ 1 by decide, ite_false]
  exact centred (p := j-(3*(r:Int)-1)) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-- For slightly longer rows, the leading class count is two at every
    stage of the recurrence. -/
theorem twoTower (n : Nat) {k N : Nat} {A : List Nat}
    (hk : 8*2^(n+1)-2 ≤ k) (sat : Maximal k N A) :
    (N+A.length)^(stage (n+1)).e ≤ 2^(stage (n+1)).e * A.length^(stage (n+1)).f := by
  have rp : 0 < (2:Nat)^(n+1) := Nat.pow_pos (by decide)
  have tp : 2 ≤ thinRadius n := by unfold thinRadius; omega
  obtain ⟨_,ep,ef,_⟩ := bounds n
  have small (i : Int) (lo : 1 ≤ i) (hi : i ≤ (2:Nat)) :
      1 ≤ twoOffsets (2^(n+1)) i ∧ twoOffsets (2^(n+1)) i ≤ (thinRadius n:Int) ∧
        twoOffsets (2^(n+1)) i % 3 ≠ 0 := by
    have := notThird (n+1)
    unfold twoOffsets thinRadius
    split <;> omega
  have classes (i : Int) (lo : 1 ≤ i) (hi : i ≤ (2:Nat)) :
      Fixed.OneStrip (thinRadius n) (stage (n+1)).e (stage (n+1)).f 1
        (twoOffsets (2^(n+1)) i) := by
    obtain ⟨hl,hh,ne⟩ := small i lo hi
    obtain ⟨C,row⟩ := thinRows n _ hl hh ne
    exact Fixed.tensor (Fixed.stripLift tp ef (by omega) hl hh row)
  have out := byClasses (L := 2) (R := thinRadius n) (by decide)
    (by change 0 < 2*(stage n).f; omega) (by omega)
    (twoOffsets (2^(n+1))) (doubleCover rp hk) classes sat
  rw [show (2:Nat)-1 = 1 by decide,Nat.one_mul] at out
  exact out

end SlotBound.Lift
#print axioms SlotBound.Lift.doubleCover
#print axioms SlotBound.Lift.twoTower
