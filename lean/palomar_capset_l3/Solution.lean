-- SPDX-License-Identifier: Apache-2.0
import Challenge
import Lasserre3CapSetBarrier

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetL3

private theorem sumList_eq {α : Type} (L : List α) (f : α → Int) :
    PalomarCapSetL3.sumList L f = HigherOrderLasserreBarrier.sumList L f := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [PalomarCapSetL3.sumList, HigherOrderLasserreBarrier.sumList, ih]

private theorem unionSorted_eq (S T : List Nat) :
    PalomarCapSetL3.unionSorted S T = HigherOrderLasserreBarrier.unionSorted S T := by
  induction S generalizing T with
  | nil => simp [PalomarCapSetL3.unionSorted, HigherOrderLasserreBarrier.unionSorted]
  | cons x xs ihS =>
    induction T with
    | nil => simp [PalomarCapSetL3.unionSorted, HigherOrderLasserreBarrier.unionSorted]
    | cons y ys ihT =>
      unfold PalomarCapSetL3.unionSorted HigherOrderLasserreBarrier.unionSorted
      by_cases h1 : x < y
      · simp only [h1, ↓reduceIte, ihS]
      · by_cases h2 : y < x
        · simp only [h1, h2, ↓reduceIte, ihT]
        · simp only [h1, h2, ↓reduceIte, ihS]

private theorem powerList_eq (L : List Nat) :
    PalomarCapSetL3.powerList L = HigherOrderLasserreBarrier.powerList L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [PalomarCapSetL3.powerList, HigherOrderLasserreBarrier.powerList, ih]

private theorem allSubsetsUpTo_eq (N r : Nat) :
    PalomarCapSetL3.allSubsetsUpTo N r = HigherOrderLasserreBarrier.allSubsetsUpTo N r := by
  unfold PalomarCapSetL3.allSubsetsUpTo HigherOrderLasserreBarrier.allSubsetsUpTo
    PalomarCapSetL3.rangeList HigherOrderLasserreBarrier.rangeList
  rw [powerList_eq]

private theorem quadLasserre_eq (N r : Nat) (μ v : List Nat → Int) :
    PalomarCapSetL3.quadLasserre N r μ v = HigherOrderLasserreBarrier.quadLasserre N r μ v := by
  unfold PalomarCapSetL3.quadLasserre HigherOrderLasserreBarrier.quadLasserre
  rw [allSubsetsUpTo_eq, sumList_eq]
  apply HigherOrderLasserreBarrier.sumList_congr; intro I _
  rw [sumList_eq]
  apply HigherOrderLasserreBarrier.sumList_congr; intro J _
  rw [unionSorted_eq]

private theorem sumObjLasserre_eq (N : Nat) (μ : List Nat → Int) :
    PalomarCapSetL3.sumObjLasserre N μ = HigherOrderLasserreBarrier.sumObjLasserre N μ := by
  unfold PalomarCapSetL3.sumObjLasserre HigherOrderLasserreBarrier.sumObjLasserre
    PalomarCapSetL3.rangeList HigherOrderLasserreBarrier.rangeList
  exact sumList_eq _ _

private theorem f3Add_eq : ∀ n a b, PalomarCapSetL3.f3Add n a b = Lasserre2CapSetBarrier.f3Add n a b
  | 0, _, _ => rfl
  | n + 1, a, b => by simp only [PalomarCapSetL3.f3Add, Lasserre2CapSetBarrier.f3Add, f3Add_eq n]

private theorem f3Neg_eq : ∀ n a, PalomarCapSetL3.f3Neg n a = Lasserre2CapSetBarrier.f3Neg n a
  | 0, _ => rfl
  | n + 1, a => by simp only [PalomarCapSetL3.f3Neg, Lasserre2CapSetBarrier.f3Neg, f3Neg_eq n]

private theorem f3Third_eq (n a b : Nat) :
    PalomarCapSetL3.f3Third n a b = Lasserre2CapSetBarrier.f3Third n a b := by
  unfold PalomarCapSetL3.f3Third Lasserre2CapSetBarrier.f3Third
  rw [f3Add_eq, f3Neg_eq]

private theorem hasLineF3_iff (n : Nat) (S : List Nat) :
    PalomarCapSetL3.HasLineF3 n S ↔ Lasserre3CapSet.HasLineF3 n S := by
  unfold PalomarCapSetL3.HasLineF3 Lasserre3CapSet.HasLineF3
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hab, hbc, ht⟩
    exact ⟨a, b, c, ha, hb, hc, hab, hbc, (f3Third_eq n a b).symm.trans ht⟩
  · rintro ⟨a, b, c, ha, hb, hc, hab, hbc, ht⟩
    exact ⟨a, b, c, ha, hb, hc, hab, hbc, (f3Third_eq n a b).trans ht⟩

private theorem mCap3_eq (n : Nat) : PalomarCapSetL3.mCap3 n = Lasserre3CapSet.mCap3 n := by
  unfold PalomarCapSetL3.mCap3 Lasserre3CapSet.mCap3
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> rfl

private theorem feasible_bridge {n : Nat} {D : Int} {μ : List Nat → Int}
    (h : HigherOrderLasserreBarrier.FeasibleLasserre (Lasserre3CapSet.HasLineF3 n) (3 ^ n) 3 D μ) :
    PalomarCapSetL3.FeasibleLasserre (PalomarCapSetL3.HasLineF3 n) (3 ^ n) 3 D μ :=
  ⟨h.D_pos, h.norm,
   fun S hSc hSlen hbad => h.bad_zero S hSc hSlen ((hasLineF3_iff n S).mp hbad),
   fun v => by rw [quadLasserre_eq]; exact h.psd v⟩

theorem solve_integral_soundness : Challenge_IntegralSoundness := by
  intro n A hnd hlt hfree
  have h := Lasserre3CapSet.lasserre3_capset_integral_soundness n (A := A) (fun a b c ha hb hc hab hbc ht =>
    hfree a b c ha hb hc hab hbc ((f3Third_eq n a b).trans ht))
  exact ⟨HigherOrderLasserreBarrier.indicatorMoment A, feasible_bridge h.1, h.2.1,
         by rw [sumObjLasserre_eq]; exact h.2.2 hnd hlt⟩

theorem solve_three_fourths_all_n : Challenge_ThreeFourthsAllN := by
  intro n
  obtain ⟨D, μ, hf, hnn, hobj, hall, h28⟩ := Lasserre3CapSet.lasserre3_capset_three_fourths_all_n n
  refine ⟨D, μ, feasible_bridge hf, hnn, ?_, ?_, ?_⟩
  · rw [mCap3_eq, sumObjLasserre_eq]; exact hobj
  · rw [sumObjLasserre_eq]; exact hall
  · intro hn; rw [sumObjLasserre_eq]; exact h28 hn

theorem solve_strictly_beats_two_thirds : Challenge_StrictlyBeatsTwoThirds := by
  intro n hn
  obtain ⟨D, μ, hf, hnn, hgt⟩ := Lasserre3CapSet.lasserre3_capset_strictly_beats_two_thirds n hn
  exact ⟨D, μ, feasible_bridge hf, hnn, by rw [sumObjLasserre_eq]; exact hgt⟩

end PalomarCapSetL3
