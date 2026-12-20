-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. The p=11 dependency is Atlas lab/prime_thresholds/kernel11.
import MRST.MainTheorem
import MRST.SmallPrimes
import Final11
import Bridge
namespace MRST.Middle

def remaining := allTests 13 && allTests 17 && allTests 19 && allTests 23

theorem universalUpper (checked : remaining = true) {p : Nat}
    (hp : IsPrimeNat p) (h5 : 5 ≤ p) :
    ∀ H, IsAPTransversal p (p*(p-1)+3) H → p+2 ≤ countIcc (p*(p-1)+3) H := by
  by_cases hl : 29 ≤ p
  · exact (mrst_conjecture_4_2_all_prime_ge_29 hp hl).2.1
  by_cases h : p = 5
  · subst p
    exact mrst_p5_exact.2
  have n2 : ¬ 2 ∣ p := fun h2 => by have := hp.2 2 h2; omega
  have n3 : ¬ 3 ∣ p := fun h3 => by have := hp.2 3 h3; omega
  have n5 : ¬ 5 ∣ p := fun h5' => by have := hp.2 5 h5'; omega
  simp only [remaining,Bool.and_eq_true] at checked
  have cases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    have hh : (List.range 29).all (fun n =>
        decide (5 ≤ n → n ≠ 5 → ¬ 2 ∣ n → ¬ 3 ∣ n → ¬ 5 ∣ n →
          n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23)) = true := by decide
    exact (of_decide_eq_true (List.all_eq_true.mp hh p (List.mem_range.mpr (by omega)))) h5 h n2 n3 n5
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mrst_p7_exact.2
  · exact Eleven.upper
  · exact upper h5 (by decide) checked.1.1.1
  · exact upper h5 (by decide) checked.1.1.2
  · exact upper h5 (by decide) checked.1.2
  · exact upper h5 (by decide) checked.2

theorem universalThreshold (checked : remaining = true) {p : Nat}
    (hp : IsPrimeNat p) (h5 : 5 ≤ p) :
    (∃ H, IsAPTransversal p (p*(p-1)+2) H ∧ countIcc (p*(p-1)+2) H = p+1) ∧
    (∀ H, IsAPTransversal p (p*(p-1)+3) H → p+2 ≤ countIcc (p*(p-1)+3) H) := by
  have hc : countIcc (p*(p-1)+2) (canonWitness p 2) = p-1+2 :=
    canonWitness_count (p:=p) (s:=2) (by omega) (by omega)
  exact ⟨⟨canonWitness p 2,canonWitness_isTransversal (s:=2) hp (by omega),by omega⟩,
    universalUpper checked hp h5⟩

private theorem backward {p n k : Nat} (hp : 5 ≤ p)
    (h : ∀ H, IsAPTransversal p (n+1) H → k+1 ≤ countIcc (n+1) H) :
    ∀ H, IsAPTransversal p n H → k ≤ countIcc n H := by
  intro H ht
  let F : Nat → Bool := fun x => if x = n+1 then true else H x
  have hf : IsAPTransversal p (n+1) F := by
    intro a d hd ha hend
    by_cases hle : a + (p-1)*d ≤ n
    · obtain ⟨i,hi,hit⟩ := ht a d hd ha hle
      exact ⟨i,hi,by simp [F,hit]⟩
    · have heq : a + (p-1)*d = n+1 := by omega
      exact ⟨p-1,by omega,by simp [F,heq]⟩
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

theorem universalSizes (checked : remaining = true) {p s : Nat}
    (hp : IsPrimeNat p) (h5 : 5 ≤ p) (hs : s ≤ 3) :
    let n := p*(p-1)+s
    (∃ H, IsAPTransversal p n H ∧ countIcc n H = p-1+s) ∧
    (∀ H, IsAPTransversal p n H → p-1+s ≤ countIcc n H) ∧
    (∃ A, IsAPFree p n A ∧ countIcc n A = (p-1)*(p-1)) ∧
    (∀ A, IsAPFree p n A → countIcc n A ≤ (p-1)*(p-1)) := by
  intro n
  let m := p*(p-1)
  have h3 : ∀ H, IsAPTransversal p (m+3) H → p-1+3 ≤ countIcc (m+3) H := by
    rw [show p-1+3=p+2 by omega]
    exact universalUpper checked hp h5
  have h2 := backward (n:=m+2) (k:=p-1+2) h5 h3
  have h1 := backward (n:=m+1) (k:=p-1+1) h5 h2
  have h0 := backward (n:=m) (k:=p-1) h5 h1
  have hl : ∀ H, IsAPTransversal p n H → p-1+s ≤ countIcc n H := by
    dsimp [n]
    rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have size : n = (p-1)*(p-1)+(p-1+s) := by
    simp only [n,Nat.sub_mul,Nat.one_mul]
    have hmul := Nat.mul_le_mul_right (p-1) (show 1 ≤ p by omega)
    rw [Nat.one_mul] at hmul
    omega
  let H := canonWitness p s
  have htr : IsAPTransversal p n H := canonWitness_isTransversal (s:=s) hp (by omega)
  have hcount : countIcc n H = p-1+s := canonWitness_count (p:=p) (s:=s) (by omega) (by omega)
  refine ⟨⟨H,htr,hcount⟩,hl,⟨fun x => !H x,?_,?_⟩,?_⟩
  · intro a d hd ha he
    obtain ⟨i,hi,hit⟩ := htr a d hd ha he
    exact ⟨i,hi,by simp [hit]⟩
  · have := countIcc_compl_add n H
    omega
  · intro A hA
    have := hl _ ((isAPFree_iff_compl_transversal p n A).mp hA)
    have := countIcc_compl_add n A
    omega

#print axioms universalUpper
#print axioms universalThreshold
#print axioms universalSizes
end MRST.Middle
