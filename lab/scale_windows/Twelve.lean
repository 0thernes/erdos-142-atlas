-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Recurrence
import Fixed
import Offset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace SlotBound.Lift

/-- Each member can be represented in the largest external class.
    The count includes the exact contribution of those members. -/
theorem byClasses {k N L R e f : Nat} {A : List Nat}
    (pos : 0 < L) (ep : 0 < e) (kp : 0 < k) (off : Int → Int)
    (turn : ∀ j : Int, 1 ≤ j → j ≤ k → ∃ i : Int, 1 ≤ i ∧ i ≤ (L:Int) ∧
      ∀ (B : List Nat) (x : Nat), Row B k j x → Strip B R (off i) x)
    (u : ∀ i : Int, 1 ≤ i → i ≤ (L:Int) → Fixed.OneStrip R e f 1 (off i))
    (sat : Maximal k N A) :
    (N+(L-1)*A.length)^e ≤ L^e*A.length^f := by
  by_cases hN : N = 0
  · have az : A.length = 0 := by
      apply Classical.byContradiction
      intro hz
      obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < A.length)
      have := sat.2.1 x hx
      omega
    rw [hN,az,Nat.mul_zero,Nat.add_zero,Nat.zero_pow ep]
    exact Nat.zero_le _
  have cover (x : Nat) (hx : x < N) :
      ∃ h : Int, 1 ≤ h ∧ h ≤ ((L-1:Nat):Int)+1 ∧ Strip A R (off h) x := by
    obtain ⟨j,lo,hi,r⟩ := maximalRow (by omega) sat x hx
    obtain ⟨h,hl,hh,lift⟩ := turn j lo hi
    exact ⟨h,hl,by omega,lift A x r⟩
  have hm : 0 < A.length := by
    obtain ⟨h,_,_,a,b,_,ha,_⟩ := cover 0 (by omega)
    simpa [sitesOf] using List.length_pos_of_mem ha
  let F (x : Nat) := decide (x ∈ A)
  let ys := (List.range N).filter (fun x => !(F x))
  let P (h : Int) (x : Nat) := x ∉ A ∧ Strip A R (off h) x
  have cov (x : Nat) (hx : x ∈ ys) :
      ∃ h : Int, 1 ≤ h ∧ h ≤ ((L-1:Nat):Int)+1 ∧ P h x := by
    obtain ⟨r,b⟩ := List.mem_filter.mp hx
    obtain ⟨h,lo,hi,ok⟩ := cover x (List.mem_range.mp r)
    exact ⟨h,lo,hi,by simpa [F] using b,ok⟩
  have nd : ys.Nodup := List.nodup_range.sublist List.filter_sublist
  obtain ⟨h,lo,hi,xs,nx,s,ok⟩ := majorClass P (L-1) ys nd cov
  rw [Nat.sub_add_cancel pos] at s
  have both : (xs ++ A).Nodup := by
    refine List.nodup_append.mpr ⟨nx,sat.1,?_⟩
    rintro x hx y hy rfl
    exact (ok x hx).1 hy
  have all (x : Nat) (hx : x ∈ xs ++ A) : Strip A R (off h) x := by
    rcases List.mem_append.mp hx with g|g
    · exact (ok x g).2
    have mem : (x:Int) ∈ sitesOf A 1 := by simpa using inSites 1 g
    exact ⟨x,0,by simp,mem,by simp [mem]⟩
  have n : N ≤ A.length + ys.length := by
    have count := splitCount (List.range N) F
    rw [List.length_range] at count
    rw [count]
    apply Nat.add_le_add_right
    apply coding (List.nodup_range.sublist List.filter_sublist) _ id
    · intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    exact fun _ _ _ _ eq => eq
  have size : N+(L-1)*A.length ≤ L*(xs++A).length := by
    rw [List.length_append,Nat.mul_add]
    have lm : L*A.length=(L-1)*A.length+A.length := by
      rw [← Nat.succ_mul, show (L-1).succ=L by omega]
    omega
  have bound := u h lo (by omega) (xs++A) both A hm all
  rw [Nat.one_mul] at bound
  apply Nat.le_trans (Nat.pow_le_pow_left size _)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ bound


/-- The slot count at twelve sites uses only four offsets. -/
theorem twelve {k N : Nat} {A : List Nat} (hk : 12 ≤ k) (sat : Maximal k N A) :
    (N+3*A.length)^14 ≤ 4^14*A.length^24 := by
  apply byClasses (L := 4) (R := 5) (by decide) (by decide) (by omega)
    offset (chosen hk) _ sat
  intro i lo hi
  have row : Fixed.OneRow 5 4 7 (2^9) (offset i) :=
    fun xs nd B hm => selected xs nd B hm i lo hi
  have small : 1 ≤ offset i ∧ offset i ≤ (5:Nat) := by
    unfold offset
    split <;> omega
  exact Fixed.tensor (Fixed.stripLift (by decide) (by decide) (by decide)
    small.1 small.2 row)

end SlotBound.Lift
#print axioms SlotBound.Lift.byClasses
#print axioms SlotBound.Lift.twelve
