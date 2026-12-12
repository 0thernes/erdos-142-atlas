-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import GridStep
import GridForced
import Mathlib.Order.Interval.Finset.Nat

namespace Grid142
open Finset

def sites (n : ℕ) := Icc 1 n

def Free (h n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ sites n ∧ ∀ a d : ℕ, 1 ≤ a → 0 < d → a+(h-1)*d ≤ n →
    ∃ i : ℕ, i < h ∧ a+i*d ∉ S

def Exact (h n r : ℕ) : Prop :=
  (∃ S : Finset ℕ, Free h n S ∧ S.card = r) ∧
    ∀ S : Finset ℕ, Free h n S → S.card ≤ r

def grid (h n : ℕ) := (sites (n / h)).image (fun x => x*h)
def witness (h n : ℕ) := sites n \ grid h n

theorem sites_size (n : ℕ) : (sites n).card = n := by
  rw [sites, Nat.card_Icc]; omega

variable {h n : ℕ}

theorem mem_grid (hh : 2 ≤ h) {x : ℕ} :
    x ∈ grid h n ↔ x ∈ sites n ∧ h ∣ x := by
  have pos : 0 < h := by omega
  simp only [grid, sites, mem_image, mem_Icc]
  constructor
  · rintro ⟨i,⟨hi,hj⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hi pos,(Nat.le_div_iff_mul_le pos).mp hj⟩, dvd_mul_left h i⟩
  · rintro ⟨⟨hx,hu⟩,⟨i,rfl⟩⟩
    rw [Nat.mul_comm h i] at hx hu ⊢
    have hi : 1 ≤ i := by
      by_contra hn
      rw [show i = 0 by omega, Nat.zero_mul] at hx
      omega
    exact ⟨i, ⟨hi,(Nat.le_div_iff_mul_le pos).mpr hu⟩, rfl⟩

theorem grid_size (hh : 2 ≤ h) : (grid h n).card = n / h := by
  rw [grid, card_image_of_injective, sites_size]
  intro i j eq
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < h) eq

theorem witness_size (hh : 2 ≤ h) : (witness h n).card = n - n / h := by
  have sub : grid h n ⊆ sites n := fun _ hx => ((mem_grid hh).mp hx).1
  rw [witness, card_sdiff_of_subset sub, sites_size, grid_size hh]

theorem inside (ha : 1 ≤ a) (hend : a+(h-1)*d ≤ n) (hi : i < h) :
    a+i*d ∈ sites n := by
  have := Nat.mul_le_mul_right d (show i ≤ h-1 by omega)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

theorem witness_iff (hh : 2 ≤ h) :
    Free h n (witness h n) ↔ n ≤ (h-1)*h.minFac := by
  rw [← step_threshold hh, step_iff hh]
  constructor
  · intro hfree a d ha hd hend
    obtain ⟨i,hi,hm⟩ := hfree.2 a d ha hd hend
    refine ⟨i,hi,?_⟩
    by_contra hn
    exact hm (mem_sdiff.mpr ⟨inside ha hend hi,fun hx => hn ((mem_grid hh).mp hx).2⟩)
  · intro hok
    refine ⟨sdiff_subset, ?_⟩
    intro a d ha hd hend
    obtain ⟨i,hi,hdiv⟩ := hok a d ha hd hend
    exact ⟨i,hi,fun hm => (mem_sdiff.mp hm).2 ((mem_grid hh).mpr ⟨inside ha hend hi,hdiv⟩)⟩

theorem intervals (hh : 2 ≤ h) {S : Finset ℕ} (hs : Free h n S) :
    ∀ a : ℕ, 1 ≤ a → a+(h-1) ≤ n → ∃ i : ℕ, i < h ∧ a+i ∈ sites n \ S := by
  intro a ha hend
  obtain ⟨i,hi,hm⟩ := hs.2 a 1 ha (by decide) (by simpa using hend)
  rw [Nat.mul_one] at hm
  exact ⟨i,hi,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hm⟩⟩

theorem upper (hh : 2 ≤ h) (S : Finset ℕ) (hs : Free h n S) : S.card ≤ n - n/h := by
  have points : ∀ j : ℕ, ∃ x : ℕ, j < n/h →
      x ∈ sites n \ S ∧ j*h < x ∧ x ≤ (j+1)*h := by
    intro j
    by_cases hj : j < n/h
    · have hu := (Nat.le_div_iff_mul_le (show 0 < h by omega)).mp hj
      rw [Nat.succ_mul] at hu
      obtain ⟨i,hi,hm⟩ := intervals hh hs (j*h+1) (by omega) (by omega)
      exact ⟨_, fun _ => ⟨hm, by omega, by rw [Nat.succ_mul]; omega⟩⟩
    · exact ⟨0, fun hlt => (hj hlt).elim⟩
  let f := fun j => Classical.choose (points j)
  have hf : ∀ j, j < n/h → f j ∈ sites n \ S ∧ j*h < f j ∧ f j ≤ (j+1)*h :=
    fun j => Classical.choose_spec (points j)
  have bound : (range (n/h)).card ≤ (sites n \ S).card := by
    refine card_le_card_of_injOn f (fun j hj => (hf j (mem_range.mp hj)).1) ?_
    intro i hi j hj he
    have hu := (hf i (mem_range.mp hi)).2
    have hv := (hf j (mem_range.mp hj)).2
    rcases lt_trichotomy i j with hij|hij|hji
    · have := Nat.mul_le_mul_right h (show i+1 ≤ j from hij)
      omega
    · exact hij
    · have := Nat.mul_le_mul_right h (show j+1 ≤ i from hji)
      omega
  rw [card_range, card_sdiff_of_subset hs.1, sites_size] at bound
  have hu := card_le_card hs.1
  rw [sites_size] at hu
  omega

theorem exact_initial (hh : 2 ≤ h) (hn : n ≤ (h-1)*h.minFac) :
    Exact h n (n - n/h) :=
  ⟨⟨witness h n,(witness_iff hh).mpr hn,witness_size hh⟩,upper hh⟩

theorem exact_prime (hp : Nat.Prime h) (hn : n ≤ (h-1)*h) : Exact h n (n - n/h) :=
  exact_initial hp.two_le ((step_threshold hp.two_le).mp (prime_step hp hn))

theorem unique_at_end (hh : 2 ≤ h) (q : ℕ) (hn : n = (q+1)*h-1)
    {S : Finset ℕ} (hs : Free h n S) (hc : S.card = n - n/h) :
    S = witness h n := by
  have pos : 0 < h := by omega
  have hd : n/h = q := by
    have hlo : q ≤ n/h := (Nat.le_div_iff_mul_le pos).mpr (by rw [hn,Nat.succ_mul]; omega)
    have hhi : n/h < q+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [hn,Nat.succ_mul]; omega)
    omega
  have hcard : (sites n \ S).card = q := by
    rw [card_sdiff_of_subset hs.1, sites_size,hc,hd]
    have := Nat.mul_le_mul_left q (show 1 ≤ h by omega)
    rw [Nat.mul_one] at this
    rw [hn,Nat.succ_mul]; omega
  have hdvd := forced hh _ hcard (fun a ha he => intervals hh hs a ha (by omega))
  have sub : sites n \ S ⊆ grid h n := fun x hx =>
    (mem_grid hh).mpr ⟨(mem_sdiff.mp hx).1,hdvd x hx⟩
  have eq := eq_of_subset_of_card_le sub (by rw [grid_size hh,hd,hcard])
  rw [witness,← eq,Finset.sdiff_sdiff_eq_self hs.1]

theorem endpoint_iff (hh : 2 ≤ h) (q : ℕ) (hn : n = (q+1)*h-1) :
    Exact h n (n - n/h) ↔ n ≤ (h-1)*h.minFac := by
  refine ⟨?_,exact_initial hh⟩
  rintro ⟨⟨S,hs,hc⟩,_⟩
  rw [unique_at_end hh q hn hs hc] at hs
  exact (witness_iff hh).mp hs

#print axioms witness_iff
#print axioms upper
#print axioms exact_initial
#print axioms exact_prime
#print axioms unique_at_end
#print axioms endpoint_iff
end Grid142
