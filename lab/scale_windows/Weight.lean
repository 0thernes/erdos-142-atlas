-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Recurrence
import Tensor
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace SlotBound.Lift

/-- Each member can be represented in the largest external class.
    The count includes the exact contribution of those members. -/
theorem weightedMaximal {k N L e f C : Nat} {A : List Nat}
    (pos : 0 < L) (ep : 0 < e) (long : 2*L+2 ≤ k)
    (u : StripBound L e f C) (sat : Maximal k N A) :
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
      ∃ h : Int, 1 ≤ h ∧ h ≤ ((L-1:Nat):Int)+1 ∧ Strip A L h x := by
    obtain ⟨j,lo,hi,r⟩ := maximalRow (by omega) sat x hx
    obtain ⟨h,hl,hh,lift⟩ := rowToStrip pos long j lo hi
    exact ⟨h,hl,by omega,lift A x r⟩
  have hm : 0 < A.length := by
    obtain ⟨h,_,_,a,b,_,ha,_⟩ := cover 0 (by omega)
    simpa [sitesOf] using List.length_pos_of_mem ha
  let F (x : Nat) := decide (x ∈ A)
  let ys := (List.range N).filter (fun x => !(F x))
  let P (h : Int) (x : Nat) := x ∉ A ∧ Strip A L h x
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
  have all (x : Nat) (hx : x ∈ xs ++ A) : Strip A L h x := by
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
  have bound := tensor u (xs++A) both A hm h lo (by omega) all
  rw [Nat.one_mul] at bound
  apply Nat.le_trans (Nat.pow_le_pow_left size _)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ bound

/-- Exact integer form of the main inequality for the full recurrence. -/
theorem weightedTower (n : Nat) {k N : Nat} {A : List Nat}
    (hk : (stage (n+1)).L ≤ k) (sat : Maximal k N A) :
    (N+((stage n).L-1)*A.length)^(stage (n+1)).e ≤
    (stage n).L^(stage (n+1)).e * A.length^(stage (n+1)).f := by
  obtain ⟨lp,ep,ef,u⟩ := bounds n
  exact weightedMaximal (by omega) (by change 0 < 2*(stage n).f; omega)
    hk (stripLift lp ef (by omega) u) sat

theorem weightedFourteen {k N : Nat} {A : List Nat} (hk : 14 ≤ k)
    (sat : Maximal k N A) : (N+5*A.length)^14 ≤ 6^14*A.length^24 :=
  weightedTower 0 hk sat

theorem weightedThirty {k N : Nat} {A : List Nat} (hk : 30 ≤ k)
    (sat : Maximal k N A) : (N+13*A.length)^48 ≤ 14^48*A.length^82 :=
  weightedTower 1 hk sat

set_option exponentiation.threshold 512 in
theorem weightedSixtyTwo {k N : Nat} {A : List Nat} (hk : 62 ≤ k)
    (sat : Maximal k N A) : (N+29*A.length)^164 ≤ 30^164*A.length^280 :=
  weightedTower 2 hk sat

end SlotBound.Lift
#print axioms SlotBound.Lift.weightedMaximal
#print axioms SlotBound.Lift.weightedTower
#print axioms SlotBound.Lift.weightedFourteen
#print axioms SlotBound.Lift.weightedThirty
#print axioms SlotBound.Lift.weightedSixtyTwo
