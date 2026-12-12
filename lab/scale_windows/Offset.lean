-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import GeneralCover
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace SlotBound.Lift

def offset (i : Int) := if i ≤ 2 then i else i+1

private theorem reflectFive {A : List Nat} {x : Nat} {h : Int} (r : Row A 5 h x) :
    Row A 5 (6-h) x := by
  obtain ⟨a,b,e,obs⟩ := r
  refine ⟨a+6*b,-b,?_,?_⟩
  · rw [Int.mul_neg,Int.sub_mul]; omega
  intro i lo hi ne
  have u := obs (6-i) (by omega) (by omega) (by omega)
  rw [Int.sub_mul] at u
  rw [Int.mul_neg,Int.add_assoc]
  exact u

private theorem firstTwo (xs : List Nat) (nd : xs.Nodup) (A : List Nat)
    (hm : 0 < A.length) (h : Int) (lo : 1 ≤ h) (hi : h ≤ 2)
    (cov : ∀ x ∈ xs, Row A 5 h x) : xs.length^4 ≤ 2^9 * A.length^7 := by
  rcases show h = 1 ∨ h = 2 by omega with rfl|rfl
  · apply windowBound xs nd A hm .edge
    intro x hx
    obtain ⟨a,b,e,obs⟩ := cov x hx
    refine ⟨a+2*b,b,by omega,obs 2 (by decide) (by decide) (by decide),?_,?_,?_,?_⟩
    · rw [show a+2*b+1*b = a+3*b by omega]; exact obs 3 (by decide) (by decide) (by decide)
    · rw [show a+2*b+3*b = a+5*b by omega]; exact obs 5 (by decide) (by decide) (by decide)
    · rw [show a+2*b+2*b = a+4*b by omega]; exact obs 4 (by decide) (by decide) (by decide)
    · rw [show a+2*b+1*b = a+3*b by omega]; exact obs 3 (by decide) (by decide) (by decide)
  · apply windowBound xs nd A hm .near
    intro x hx
    obtain ⟨a,b,e,obs⟩ := cov x hx
    refine ⟨a+1*b,b,by omega,obs 1 (by decide) (by decide) (by decide),?_,?_,?_,?_⟩
    · rw [show a+1*b+2*b = a+3*b by omega]; exact obs 3 (by decide) (by decide) (by decide)
    · rw [show a+1*b+3*b = a+4*b by omega]; exact obs 4 (by decide) (by decide) (by decide)
    · rw [show a+1*b+4*b = a+5*b by omega]; exact obs 5 (by decide) (by decide) (by decide)
    · rw [show a+1*b+2*b = a+3*b by omega]; exact obs 3 (by decide) (by decide) (by decide)

/-- Exactly the four noncentral positions on five sites. -/
theorem selected (xs : List Nat) (nd : xs.Nodup) (A : List Nat) (hm : 0 < A.length)
    (i : Int) (lo : 1 ≤ i) (hi : i ≤ 4)
    (cov : ∀ x ∈ xs, Row A 5 (offset i) x) : xs.length^4 ≤ 2^9 * A.length^7 := by
  by_cases h : i ≤ 2
  · simp [offset, h] at cov
    exact firstTwo xs nd A hm i lo h cov
  simp [offset, h] at cov
  exact firstTwo xs nd A hm (6-(i+1)) (by omega) (by omega)
    (fun x hx => reflectFive (cov x hx))

private theorem reindex {v : Int} (lo : 1 ≤ v) (hi : v ≤ 5) (ne : v ≠ 3) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ 4 ∧ offset i = v := by
  by_cases h : v ≤ 2
  · exact ⟨v,lo,by omega,by simp [offset,h]⟩
  exact ⟨v-1,by omega,by omega,by simp [offset, show ¬ v-1 ≤ 2 by omega]⟩

/-- Two adjacent pivots in a twelve-site row avoid both radius zero
    and the unavailable radius three. -/
theorem chosen {K : Nat} (long : 12 ≤ K) (j : Int) (jl : 1 ≤ j) (jh : j ≤ K) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ 4 ∧ ∀ (A : List Nat) (x : Nat),
      Row A K j x → Strip A 5 (offset i) x := by
  have center : ∃ p : Int, 5 < p ∧ p+5 ≤ K ∧ p ≠ j ∧ p-5 ≤ j ∧ j ≤ p+5 ∧
      j-p ≠ 3 ∧ p-j ≠ 3 := by
    by_cases extra : 12 < j
    · exact ⟨j-5,by omega⟩
    by_cases special : j = 3 ∨ j = 6 ∨ j = 9 ∨ j = 12
    · exact ⟨7,by omega⟩
    exact ⟨6,by omega⟩
  obtain ⟨p,pl,ph,ne,left,right,u1,u2⟩ := center
  by_cases lt : p < j
  · obtain ⟨v,vl,vh,eq⟩ := reindex (by omega) (by omega) u1
    refine ⟨v,vl,vh,?_⟩
    rw [eq]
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
  · obtain ⟨v,vl,vh,eq⟩ := reindex (by omega) (by omega) u2
    refine ⟨v,vl,vh,?_⟩
    rw [eq]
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

end SlotBound.Lift

#print axioms SlotBound.Lift.chosen
#print axioms SlotBound.Lift.selected
