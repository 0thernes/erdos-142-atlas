-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
import Final11
namespace MRST.Eleven

private theorem backward {n k : Nat}
    (h : ∀ H, IsAPTransversal 11 (n+1) H → k+1 ≤ countIcc (n+1) H) :
    ∀ H, IsAPTransversal 11 n H → k ≤ countIcc n H := by
  intro H ht
  let F : Nat → Bool := fun x => if x = n+1 then true else H x
  have hf : IsAPTransversal 11 (n+1) F := by
    intro a d hd ha hend
    by_cases hle : a + 10*d ≤ n
    · obtain ⟨i,hi,hit⟩ := ht a d hd ha hle
      exact ⟨i,hi,by simp [F,hit]⟩
    · have heq : a + 10*d = n+1 := by omega
      exact ⟨10,by decide,by simp [F,heq]⟩
  have hc : countIcc (n+1) F = countIcc n H + 1 := by
    unfold countIcc
    rw [listSum_range_succ]
    have hsame : listSum (List.range n) (fun i => if F (i+1) then 1 else 0) =
        listSum (List.range n) (fun i => if H (i+1) then 1 else 0) := by
      apply listSum_congr
      intro i hi
      have hlt := List.mem_range.mp hi
      simp [F, Nat.ne_of_lt hlt]
    simp only [hsame]
    simp [F]
  have := h F hf
  omega

/-- Exact minimum hitting sizes and maximum progression-free sizes on four intervals. -/
theorem exactSizes (s : Nat) (hs : s ≤ 3) :
    (∃ H, IsAPTransversal 11 (110+s) H ∧ countIcc (110+s) H = 10+s) ∧
    (∀ H, IsAPTransversal 11 (110+s) H → 10+s ≤ countIcc (110+s) H) ∧
    (∃ A, IsAPFree 11 (110+s) A ∧ countIcc (110+s) A = 100) ∧
    (∀ A, IsAPFree 11 (110+s) A → countIcc (110+s) A ≤ 100) := by
  have h113 : ∀ H, IsAPTransversal 11 113 H → 13 ≤ countIcc 113 H := upper
  have h112 := backward (n:=112) (k:=12) h113
  have h111 := backward (n:=111) (k:=11) h112
  have h110 := backward (n:=110) (k:=10) h111
  have hl : ∀ H, IsAPTransversal 11 (110+s) H → 10+s ≤ countIcc (110+s) H := by
    rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl
    · exact h110
    · exact h111
    · exact h112
    · exact h113
  have hp : IsPrimeNat 11 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have hle : d ≤ 11 := Nat.le_of_dvd (by decide) hd
    have hmod : 11 % d = 0 := Nat.mod_eq_zero_of_dvd hd
    rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  let H := canonWitness 11 s
  have htr : IsAPTransversal 11 (110+s) H :=
    canonWitness_isTransversal (s:=s) hp (by omega)
  have hsize : countIcc (110+s) H = 10+s :=
    canonWitness_count (p:=11) (s:=s) (by decide) (by omega)
  refine ⟨⟨H,htr,hsize⟩,hl,⟨fun x => !H x,?_,?_⟩,?_⟩
  · intro a d hd ha he
    obtain ⟨i,hi,hit⟩ := htr a d hd ha he
    exact ⟨i,hi,by simp [hit]⟩
  · have := countIcc_compl_add (110+s) H
    omega
  · intro A hA
    have := hl _ ((isAPFree_iff_compl_transversal 11 (110+s) A).mp hA)
    have := countIcc_compl_add (110+s) A
    omega

#print axioms exactSizes
end MRST.Eleven
