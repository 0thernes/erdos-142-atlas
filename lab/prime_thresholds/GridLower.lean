-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Lattice

namespace Grid142
open Finset

/-- Class 1 in the interval ending at p*(p-1)+s, plus one point
of each of the other long classes. Assumes 1 ≤ s < p in the theorems. -/
def classHits (p s : ℕ) := lattice 1 p p ∪ Icc 2 s

variable {p s : ℕ}

theorem classHits_card (hs : 1 ≤ s) (hlt : s < p) :
    (classHits p s).card = p-1+s := by
  have separate : Disjoint (lattice 1 p p) (Icc 2 s) := by
    apply disjoint_left.mpr
    intro x hx hxx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hxx
    by_cases he : i = 0
    · rw [he,Nat.mul_zero] at lo
      omega
    · have h := Nat.mul_le_mul_left p (show 1 ≤ i by omega)
      rw [Nat.mul_one] at h
      omega
  rw [classHits,card_union_of_disjoint separate,lattice_card (by omega),Nat.card_Icc]
  omega

theorem classHits_hit (hp : Nat.Prime p) (hs : 1 ≤ s) (hlt : s < p) :
    Hit p (p*(p-1)+s) (classHits p s) := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with hm|hm
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      have hu := Nat.mul_le_mul_left p (show i ≤ p-1 by
        have := mem_range.mp hi
        omega)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · have := mem_Icc.mp hm
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  intro a d ha hd he
  by_cases high : p ≤ d
  · have ho := Nat.mul_le_mul_left (p-1) high
    rw [Nat.mul_comm (p-1) p] at ho
    have has : a ≤ s := by omega
    refine ⟨0,hp.pos,?_⟩
    rw [Nat.zero_mul,Nat.add_zero]
    by_cases one : a = 1
    · exact mem_union.mpr (.inl (mem_image.mpr
        ⟨0,mem_range.mpr hp.pos,by rw [Nat.mul_zero,Nat.add_zero,one]⟩))
    · exact mem_union.mpr (.inr (mem_Icc.mpr ⟨by omega,has⟩))
  have cop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr (fun h => high (Nat.le_of_dvd hd h))
  obtain ⟨i,hi⟩ := (step_permutation hp.pos cop a).2 ⟨1%p, Nat.mod_lt _ hp.pos⟩
  have eq : 1 ≡ a+i.val*d [MOD p] := Eq.symm (congrArg Fin.val hi)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ a+i.val*d by omega)).mp eq
  have hu := Nat.mul_le_mul_right d (show i.val ≤ p-1 by omega)
  have hjp : j < p := by
    have hpp := Nat.mul_le_mul_left p (show 1 ≤ p from hp.pos)
    rw [Nat.mul_one] at hpp
    rw [Nat.mul_sub p p 1,Nat.mul_one] at he
    exact Nat.lt_of_mul_lt_mul_left (show p*j < p*p by omega)
  exact ⟨i.val,i.isLt,mem_union.mpr (.inl (mem_image.mpr ⟨j,mem_range.mpr hjp,by omega⟩))⟩

/-- The threshold with p+1 available sites is strictly above p*(p-1)+2. -/
theorem prime_lower (hp : Nat.Prime p) (h : 5 ≤ p) :
    Hit p (p*(p-1)+2) (classHits p 2) ∧
    (classHits p 2).card = p+1 := by
  exact ⟨classHits_hit hp (by omega) (by omega),by
    rw [classHits_card (by omega) (by omega)]
    omega⟩

/-- The same construction gives p+2 sites at the conjectured threshold. -/
theorem prime_at (hp : Nat.Prime p) (h : 5 ≤ p) :
    Hit p (p*(p-1)+3) (classHits p 3) ∧
    (classHits p 3).card = p+2 := by
  exact ⟨classHits_hit hp (by omega) (by omega),by
    rw [classHits_card (by omega) (by omega)]
    omega⟩

#print axioms classHits_card
#print axioms classHits_hit
#print axioms prime_lower
#print axioms prime_at
end Grid142
