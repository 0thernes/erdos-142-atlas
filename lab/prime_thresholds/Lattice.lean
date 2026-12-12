-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import GridMain

namespace Grid142
open Finset

/-- q hits in an arithmetic progression, buffered at either end by h-1 sites. -/
def lattice (h m q : ℕ) := (range q).image fun i => h + m*i

def Hit (h n : ℕ) (H : Finset ℕ) : Prop :=
  H ⊆ sites n ∧ ∀ a d : ℕ, 1 ≤ a → 0 < d → a+(h-1)*d ≤ n →
    ∃ i : ℕ, i < h ∧ a+i*d ∈ H

theorem hit_complement {h n : ℕ} {H : Finset ℕ} (ht : Hit h n H) :
    Free h n (sites n \ H) := by
  refine ⟨sdiff_subset, ?_⟩
  intro a d ha hd he
  obtain ⟨i,hi,hm⟩ := ht.2 a d ha hd he
  exact ⟨i,hi,fun hh => (mem_sdiff.mp hh).2 hm⟩

variable {h m q n a d : ℕ}

theorem lattice_card (hm : 0 < m) : (lattice h m q).card = q := by
  rw [lattice, card_image_of_injective, card_range]
  intro i j e
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e)

/-- From a visit to the correct residue, advance by multiples of m indices
until reaching the finite part of the lattice. -/
theorem advance (hm : 0 < m) (ha : 1 ≤ a) (hd : 0 < d) (hq : d ≤ q)
    (t : ℕ) (ht : t < h) (he : h ≡ a+t*d [MOD m]) (hu : a+t*d < h+m*q) :
    ∃ i, i < h ∧ a+i*d ∈ lattice h m q := by
  by_cases hr : h ≤ a+t*d
  · obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hr).mp he
    have hjq : j < q := Nat.lt_of_mul_lt_mul_left (show m*j < m*q by omega)
    exact ⟨t, ht, mem_image.mpr ⟨j, mem_range.mpr hjq, by omega⟩⟩
  · have hlo := Nat.le_of_dvd (by omega : 0 < h - (a+t*d))
      ((Nat.modEq_iff_dvd' (le_of_not_ge hr)).mp he.symm)
    have hl := Nat.mul_le_mul_left t hd
    rw [Nat.mul_one] at hl
    have hlt : t+m < h := by omega
    have eq : a+(t+m)*d = a+t*d + m*d := by rw [Nat.add_mul, Nat.add_assoc]
    have he' : h ≡ a+(t+m)*d [MOD m] := by
      rw [eq]
      exact he.trans ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
        (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _))
    exact advance hm ha hd hq (t+m) hlt he' (by
      rw [eq]
      have := Nat.mul_le_mul_left m hq
      omega)
termination_by h-t
decreasing_by omega

theorem lattice_hits (hm : 0 < m) (hmh : m ≤ h) (ha : 1 ≤ a) (hd : 0 < d)
    (hq : d ≤ q) (hc : Nat.Coprime m d)
    (hend : a+(h-1)*d ≤ 2*h + (q-1)*m - 1) :
    ∃ i, i < h ∧ a+i*d ∈ lattice h m q := by
  obtain ⟨t,ht⟩ := (step_permutation hm hc a).2 ⟨h%m, Nat.mod_lt h hm⟩
  have e : h ≡ a+t.val*d [MOD m] := Eq.symm (congrArg Fin.val ht)
  have hl := Nat.mul_le_mul_right d (show t.val + (h-m) ≤ h-1 by omega)
  rw [Nat.add_mul] at hl
  have hh := Nat.mul_le_mul_left (h-m) hd
  rw [Nat.mul_one] at hh
  rw [Nat.sub_mul q 1 m, Nat.one_mul,Nat.mul_comm q m] at hend
  have := Nat.mul_le_mul_left m (show 1 ≤ q by omega)
  rw [Nat.mul_one] at this
  exact advance hm ha hd hq t.val (lt_of_lt_of_le t.isLt hmh) e (by omega)

/-- Exact lower construction, including the two boundary buffers. -/
theorem lattice_bound (hm : 0 < m) (hj : m+2 ≤ h) (hq : 2 ≤ q)
    (hc : ∀ d : ℕ, 0 < d → d ≤ q → Nat.Coprime m d)
    (hn : n+1 = 2*h + (q-1)*m) :
    Hit h n (lattice h m q) ∧
    ∃ S, Free h n S ∧ S.card = n-q := by
  have hit : Hit h n (lattice h m q) := by
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hl := Nat.mul_le_mul_left m (show i ≤ q-1 by
        have := mem_range.mp hi
        omega)
      rw [Nat.mul_comm (q-1) m] at hn
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a d ha hd hend
      have hdq : d ≤ q := by
        by_contra! hnq
        have h₁ := Nat.mul_le_mul_left (h-1) (show q+1 ≤ d by omega)
        have h₂ := Nat.mul_le_mul_left (q-1) hj
        rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul,Nat.mul_comm h q] at h₁
        rw [Nat.mul_add,Nat.mul_two] at h₂
        rw [Nat.sub_mul q 1 h, Nat.one_mul] at h₂
        omega
      exact lattice_hits hm (by omega) ha hd hdq (hc d hd hdq) (by omega)
  exact ⟨hit,_,hit_complement hit,by rw [card_sdiff_of_subset hit.1,sites_size,lattice_card hm]⟩

#print axioms hit_complement
#print axioms lattice_card
#print axioms advance
#print axioms lattice_hits
#print axioms lattice_bound
end Grid142
