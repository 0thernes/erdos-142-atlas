-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Center
import Six
set_option autoImplicit false
namespace SlotBound

private theorem moveSite {y z : Int} {A : List Int} (hy : y ∈ A) (e : y=z) : z ∈ A :=
  e ▸ hy

theorem fiveWindows {N : Nat} {A : List Nat} (sat : Maximal 5 N A)
    (x : Nat) (hx : x < N) :
    Window A (-1) 1 3 2 1 x ∨ Window A 1 2 3 4 2 x ∨ Center A x := by
  classical
  by_cases mem : x ∈ A
  · have e : (x:Int) ∈ sitesOf A 1 := by simpa using inSites 1 mem
    exact .inl ⟨x,0,by simp,e,by simpa using e,by simpa using e,by simpa using e,by simpa using e⟩
  obtain ⟨a,d,hd,h⟩ := sat.2.2.2 x hx mem
  have ex : ∃ j, j < 5 ∧ a+j*d=x := by
    apply Classical.byContradiction
    intro hn
    apply sat.2.2.1 a d hd
    intro j hj
    exact (List.mem_cons.mp (h j hj)).resolve_left (fun e => hn ⟨j,hj,e⟩)
  obtain ⟨j,hj,rfl⟩ := ex
  have other (i : Nat) (hi : i < 5) (ne : i ≠ j) : a+i*d ∈ A := by
    apply (List.mem_cons.mp (h i hi)).resolve_left
    intro e
    exact ne (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e))
  have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl
  · left
    refine ⟨((a+1*d : Nat):Int), (d:Int),by omega,?_,?_,?_,?_,?_⟩
    · have hy := inSites 1 (other 1 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 2 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 4 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 3 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 2 (by decide) (by decide))
      exact moveSite hy (by omega)
  · right; left
    refine ⟨((a+0*d : Nat):Int), (d:Int),by omega,?_,?_,?_,?_,?_⟩
    · have hy := inSites 1 (other 0 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 2 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 3 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 4 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 2 (by decide) (by decide))
      exact moveSite hy (by omega)
  · right; right
    refine ⟨((a+0*d : Nat):Int), (d:Int),by omega,?_,?_,?_,?_⟩
    · have hy := inSites 1 (other 0 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 1 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 3 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 4 (by decide) (by decide))
      exact moveSite hy (by omega)
  · right; left
    refine ⟨((a+4*d : Nat):Int), -(d:Int),by omega,?_,?_,?_,?_,?_⟩
    · have hy := inSites 1 (other 4 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 2 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 1 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 0 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 2 (by decide) (by decide))
      exact moveSite hy (by omega)
  · left
    refine ⟨((a+3*d : Nat):Int), -(d:Int),by omega,?_,?_,?_,?_,?_⟩
    · have hy := inSites 1 (other 3 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 2 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 0 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 1 (by decide) (by decide))
      exact moveSite hy (by omega)
    · have hy := inSites 1 (other 2 (by decide) (by decide))
      exact moveSite hy (by omega)

private theorem weaken {n m : Nat} (hm : 0 < m) (h : n^4 ≤ 8^2 * 2 * 4 * m^7) :
    n^10 ≤ 2^24 * m^19 := by
  apply Nat.mul_self_le_mul_self_iff.mp
  have hh := Nat.pow_le_pow_left h 5
  rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_two, Nat.mul_pow, ← Nat.pow_mul m 19 2]
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at hh
  exact Nat.le_trans hh (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (show 7*5 ≤ 19*2 by decide)))

theorem five {N : Nat} {A : List Nat} (sat : Maximal 5 N A) :
    N^10 ≤ 3^10 * 2^24 * A.length^19 := by
  by_cases hn : N = 0
  · simp [hn]
  have hm : 0 < A.length := by
    rcases covering (k:=5) (by decide) sat 0 (by omega) with ⟨a,b,ha,_⟩|⟨a,b,ha,_⟩ <;>
      simpa [sitesOf] using List.length_pos_of_mem ha
  exact threeCases (Window A (-1) 1 3 2 1) (Window A 1 2 3 4 2) (Center A)
    N A.length (2^24) 10 19 (fiveWindows sat)
    (fun xs nd h => weaken hm (windowBound xs nd A hm .edge h))
    (fun xs nd h => weaken hm (windowBound xs nd A hm .near h))
    (fun xs nd h => centerBound xs nd A hm h)

#print axioms five
end SlotBound
