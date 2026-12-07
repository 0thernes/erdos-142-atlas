-- SPDX-License-Identifier: Apache-2.0

import Z4WalshHoffmanCollapse
import LasserreLocalizingCriticalAllR
import LasserreSuperCriticalAllK
import SubKrawtchoukUniversalLoc
import Lasserre2LocalizingH3

/-!
# Complete 2D Full-Localizing Lasserre Phase Diagram & Unified Four-Link Master Theorem
  (`AG27` / Paper 19 — Link 4: Exact Full-Localizing Barriers for ALL `2 ≤ r ≤ k`, `k ≥ 3`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 formalization uniting all four links of the `AG27` frontier chain into two
machine-checked master theorems:

1. **Bridge Theorem (`lasserre2_H3_full_loc_unified`)**:
   Lifts the sharp Order-2 critical-diagonal barrier `Lasserre2LocalizingH3.mu10`
   (`L_2^{loc+}(H_3(N)) ≥ N / 10`, `D = 60,000`) from the specialized `Supp4`/`Row1`/`Row2`
   representation into the **exact unified `LasserreLocalizingExact.FeasibleLocLasserre 3 2 N`**
   predicate — closing the `(r = 2, k = 3)` corner inside the same universal interface as all
   higher orders!
2. **Complete 2D Full-Localizing Lasserre Phase Diagram (`lasserre_complete_2d_full_loc_phase_diagram`)**:
   For **EVERY** integer pair `(r, k)` with `2 ≤ r ≤ k` and `3 ≤ k`, and **EVERY** `N : Nat`,
   gives a unified positive denominator `phaseDiagramDenom r k N ≥ 2` and an explicit nonnegative
   integer pseudo-distribution `μ` satisfying FULL `LasserreLocalizingExact.FeasibleLocLasserre k r N D μ`
   with `phaseDiagramDenom r k N * sumObj N μ = N * D`, classifying the entire 2D plane into
   three exact regimes with ZERO unproved cells:
   - **Regime I (Sub-diagonal `k ≥ r + 2`, `r ≥ 2`)**: `N`-independent `universalLocDenom r k (k(k-1)/2)`
     → linear blindness `L_r^{loc+}(H_k(N)) = Ω_{r,k}(N)`.
   - **Regime II (Critical diagonal `k = r + 1`, `r ≥ 2`)**: `N`-independent `10` (`r = 2`) or
     `critDenom r ((r+1)r/2) 1` (`r ≥ 3`) → linear blindness `L_r^{loc+}(H_{r+1}(N)) = Ω_r(N)`.
   - **Regime III (Super-critical diagonal `k = r ≥ 3`)**: `supConst k * ⌈N^{1/k}⌉`
     → polynomial blindness `L_k^{loc+}(H_k(N)) = Ω_k(N^{1 - 1/k})`.
3. **Unified Four-Link Master Theorem (`ag27_unified_four_link_master`)**:
   Bundles Link 1 (`Z4WalshHoffmanCollapse`), Link 2 (`LasserreLocalizingCriticalAllR`),
   Link 3 (`LasserreSuperCriticalAllK`), and Link 4 (`lasserre_complete_2d_full_loc_phase_diagram`)
   into one audited entry point.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2DPhaseDiagramMaster

open HigherOrderLasserreBarrier
open Lasserre2Cert
open Lasserre2Sharp10
open Lasserre2LocalizingCapSet
open Lasserre2LocalizingH3

/-! ## Section 1. Exact Bridge from `Supp4` (`Lasserre2LocalizingH3`) to `FeasibleLocLasserre 3 2` -/

/-- Canonical map from sorted lists of length `≤ 4` to `Supp4`. -/
def listToSupp4 : List Nat → Supp4
  | [] => .s0
  | [a] => .s1 a
  | [a, b] => .s2 a b
  | [a, b, c] => .s3 a b c
  | [a, b, c, d] => .s4 a b c d
  | _ => .s0

/-- Lifted Order-2 critical-diagonal moment vector `mu10` on `List Nat → Int`. -/
def mu10List (S : List Nat) : Int :=
  if S.length ≤ 4 then mu10 (listToSupp4 S) else 0

/-- Canonical embedding `Row1 → List Nat`. -/
def row1ToList : Row1 → List Nat
  | .empty => []
  | .one i => [i]

/-- Canonical embedding `Row2 → List Nat`. -/
def row2ToList : Row2 → List Nat
  | .empty => []
  | .one i => [i]
  | .two i j => [i, j]

private theorem listToSupp4_toList (S : Supp4) : listToSupp4 S.toList = S := by
  cases S <;> rfl

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hxs⟩
    intro hm; rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hx (hinj y x hfy ▸ hy)

private theorem sumList_perm_eq {α : Type} {L1 L2 : List α} (h : L1.Perm L2) (f : α → Int) :
    sumList L1 f = sumList L2 f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumList, ih]
  | swap _ _ _ => simp only [sumList]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

private theorem sumList_nodup_perm' {α : Type} {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (heq : ∀ x, x ∈ L1 ↔ x ∈ L2) (f : α → Int) :
    sumList L1 f = sumList L2 f :=
  sumList_perm_eq ((List.perm_ext_iff_of_nodup h1 h2).mpr heq) f

private theorem eq_of_pairwise_equiv' : ∀ {A B : List Nat},
    A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by exfalso; exact absurd ((h b).mpr (List.mem_cons_self ..)) (by simp)
  | a :: _, [], _, _, h => by exfalso; exact absurd ((h a).mp (List.mem_cons_self ..)) (by simp)
  | a :: as, b :: bs, hA, hB, h => by
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hA
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hB
    have hab : a = b := by
      have haB := (h a).mp (List.mem_cons_self ..)
      have hbA := (h b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp haB with rfl | h1
      · rfl
      · rcases List.mem_cons.mp hbA with rfl | h2
        · rfl
        · have := hb a h1; have := ha b h2; omega
    subst hab
    congr 1
    apply eq_of_pairwise_equiv' has hbs
    intro x
    have hx := h x
    simp only [List.mem_cons] at hx
    constructor
    · intro hxa
      have hne : x ≠ a := fun he => by have := ha x hxa; omega
      exact (hx.mp (Or.inr hxa)).elim (fun h' => absurd h' hne) id
    · intro hxb
      have hne : x ≠ a := fun he => by have := hb x hxb; omega
      exact (hx.mpr (Or.inr hxb)).elim (fun h' => absurd h' hne) id

private theorem strictInc_iff_pairwise_bridge :
    ∀ L : List Nat, LasserreLocalizingExact.StrictInc L ↔ L.Pairwise (· < ·)
  | [] => by simp [LasserreLocalizingExact.StrictInc]
  | [_] => by simp [LasserreLocalizingExact.StrictInc]
  | a :: b :: t => by
    constructor
    · rintro ⟨hab, hrest⟩
      have hp := (strictInc_iff_pairwise_bridge (b :: t)).mp hrest
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hab
      · exact Nat.lt_trans hab (hp.1 x hxt)
    · intro hp
      rw [List.pairwise_cons] at hp
      exact ⟨hp.1 b (List.mem_cons_self ..), (strictInc_iff_pairwise_bridge (b :: t)).mpr hp.2⟩

private theorem sumList_LLE_eq_HLB {α : Type} (L : List α) (f : α → Int) :
    LasserreLocalizingExact.sumList L f = sumList L f := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [LasserreLocalizingExact.sumList, sumList, ih]

private theorem sumList_range_eq_sumRange (N : Nat) (f : Nat → Int) :
    sumList (List.range N) f = Lasserre2Cert.sumRange N f := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, sumList_append, ih, Lasserre2Cert.sumRange_succ]
    simp [sumList]

private theorem sumList_map_bridge {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

private theorem sumList_flatMap_bridge {α β : Type} (L : List α) (g : α → List β) (f : β → Int) :
    sumList (L.flatMap g) f = sumList L (fun x => sumList (g x) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumList_append, sumList, ih]

/-- Explicit enumeration of canonical Order-1 rows (`[] :: [0], ..., [N-1]`). -/
private def canonRows1 (N : Nat) : List (List Nat) :=
  [] :: (List.range N).map (fun i => [i])

/-- Explicit enumeration of canonical Order-2 rows (`[]`, `[i]`, `[a, b]` with `a < b < N`). -/
private def canonRows2 (N : Nat) : List (List Nat) :=
  [] :: (List.range N).map (fun i => [i]) ++
    (List.range N).flatMap (fun b => (List.range b).map (fun a => [a, b]))

private theorem canonRows1_nodup (N : Nat) : (canonRows1 N).Nodup := by
  unfold canonRows1
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro h; rcases List.mem_map.mp h with ⟨_, _, hc⟩; cases hc
  · exact nodup_map_inj (fun _ _ h => (List.cons.inj h).1) List.nodup_range

private theorem mem_canonRows1_iff (N : Nat) (S : List Nat) :
    S ∈ canonRows1 N ↔ S ∈ LasserreLocalizingExact.rowsUpTo N 1 := by
  rw [LasserreLocalizingExact.mem_rowsUpTo_iff]
  unfold canonRows1
  simp only [List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨trivial, (fun _ h => by cases h), by simp⟩
    · exact ⟨trivial, (fun x hx => by simp at hx; omega), by simp⟩
  · rintro ⟨_, hlt, hlen⟩
    cases S with
    | nil => exact Or.inl rfl
    | cons a tl =>
      cases tl with
      | nil => exact Or.inr ⟨a, hlt a (List.mem_cons_self ..), rfl⟩
      | cons _ _ => simp at hlen

private theorem sumList_rowsUpTo_1 (N : Nat) (f : List Nat → Int) :
    LasserreLocalizingExact.sumList (LasserreLocalizingExact.rowsUpTo N 1) f =
      sumRows1 N (fun I => f (row1ToList I)) := by
  rw [sumList_LLE_eq_HLB]
  rw [sumList_nodup_perm' (LasserreLocalizingExact.rowsUpTo_nodup N 1) (canonRows1_nodup N)
      (fun S => (mem_canonRows1_iff N S).symm)]
  unfold canonRows1 sumRows1
  simp only [sumList, sumList_map_bridge, sumList_range_eq_sumRange, row1ToList]

private theorem canonRows2_nodup (N : Nat) : (canonRows2 N).Nodup := by
  unfold canonRows2
  have hpairs_nd : ((List.range N).flatMap (fun b => (List.range b).map (fun a => [a, b]))).Nodup := by
    have hgen : ∀ L : List Nat, L.Nodup →
        (L.flatMap (fun b => (List.range b).map (fun a => [a, b]))).Nodup := by
      intro L hL; induction L with
      | nil => exact List.nodup_nil
      | cons b bs ih =>
        obtain ⟨hbnot, hbs⟩ := List.nodup_cons.mp hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj (fun _ _ h => (List.cons.inj h).1) List.nodup_range, ih hbs, ?_⟩
        intro x hx y hy hxy
        subst hxy
        rcases List.mem_map.mp hx with ⟨a1, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨b2, hb2, h2⟩
        rcases List.mem_map.mp h2 with ⟨a2, _, heq⟩
        have hbeq : b2 = b := by injection heq with _ htl; exact (List.cons.inj htl).1
        exact hbnot (hbeq ▸ hb2)
    exact hgen (List.range N) List.nodup_range
  rw [List.cons_append, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro h; rw [List.mem_append] at h
    rcases h with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨_, _, hc⟩; cases hc
    · rcases List.mem_flatMap.mp h2 with ⟨_, _, h3⟩
      rcases List.mem_map.mp h3 with ⟨_, _, hc⟩; cases hc
  · rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (List.cons.inj h).1) List.nodup_range, hpairs_nd, ?_⟩
    intro x hx y hy hxy; subst hxy
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hy with ⟨_, _, h3⟩
    rcases List.mem_map.mp h3 with ⟨_, _, hc⟩; cases hc

private theorem mem_canonRows2_iff (N : Nat) (S : List Nat) :
    S ∈ canonRows2 N ↔ S ∈ LasserreLocalizingExact.rowsUpTo N 2 := by
  rw [LasserreLocalizingExact.mem_rowsUpTo_iff]
  unfold canonRows2
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨b, hb, a, hab, rfl⟩)
    · exact ⟨trivial, (fun _ h => by cases h), by simp⟩
    · exact ⟨trivial, (fun x hx => by simp at hx; omega), by simp⟩
    · exact ⟨⟨hab, trivial⟩, (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega), by simp⟩
  · rintro ⟨hsi, hlt, hlen⟩
    cases S with
    | nil => exact Or.inl rfl
    | cons a tl =>
      cases tl with
      | nil => exact Or.inr (Or.inl ⟨a, hlt a (List.mem_cons_self ..), rfl⟩)
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          exact Or.inr (Or.inr ⟨b, hlt b (List.mem_cons_of_mem a (List.mem_cons_self ..)), a, hsi.1, rfl⟩)
        | cons _ _ => simp at hlen

private theorem sumList_rowsUpTo_2 (N : Nat) (f : List Nat → Int) :
    LasserreLocalizingExact.sumList (LasserreLocalizingExact.rowsUpTo N 2) f =
      sumRows N (fun I => f (row2ToList I)) := by
  rw [sumList_LLE_eq_HLB]
  rw [sumList_nodup_perm' (LasserreLocalizingExact.rowsUpTo_nodup N 2) (canonRows2_nodup N)
      (fun S => (mem_canonRows2_iff N S).symm)]
  unfold canonRows2 sumRows sumPairs
  rw [List.cons_append]
  simp only [sumList, sumList_append, sumList_map_bridge, sumList_flatMap_bridge,
      sumList_range_eq_sumRange, row2ToList]
  omega

/-- Exact pairwise monotonicity of `Supp4.insert` when inserting into size `≤ 3`. -/
private theorem supp4_insert_pairwise_mem (x : Nat) (S : Supp4)
    (hSp : S.toList.Pairwise (· < ·)) (hnot4 : ∀ a b c d, S ≠ .s4 a b c d) :
    (Supp4.insert x S).toList.Pairwise (· < ·) ∧
    ∀ y, y ∈ (Supp4.insert x S).toList ↔ y = x ∨ y ∈ S.toList := by
  cases S with
  | s0 => simp [Supp4.insert, Supp4.toList]
  | s1 a =>
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; simp [Supp4.toList, h1]
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · subst h2; rw [ite_eq_left rfl]; simp [Supp4.toList]
      · rw [ite_eq_right h2]
        have hgt : a < x := by omega
        refine ⟨by simp [Supp4.toList, hgt], fun y => by simp [Supp4.toList, or_comm]⟩
  | s2 a b =>
    have hab : a < b := by simp [Supp4.toList] at hSp; exact hSp
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]
      refine ⟨by simp [Supp4.toList]; omega, fun y => by simp [Supp4.toList]⟩
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · subst h2; rw [ite_eq_left rfl]
        refine ⟨hSp, fun y => by simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
      · rw [ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3]
          refine ⟨by simp [Supp4.toList]; omega, fun y => by
            simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
        · rw [ite_eq_right h3]
          by_cases h4 : x = b
          · subst h4; rw [ite_eq_left rfl]
            refine ⟨hSp, fun y => by simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
          · rw [ite_eq_right h4]
            refine ⟨by simp [Supp4.toList]; omega, fun y => by
              simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
  | s3 a b c =>
    have hab : a < b ∧ a < c ∧ b < c := by simp [Supp4.toList] at hSp; omega
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]
      refine ⟨by simp [Supp4.toList]; omega, fun y => by simp [Supp4.toList]⟩
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · subst h2; rw [ite_eq_left rfl]
        refine ⟨hSp, fun y => by simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
      · rw [ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3]
          refine ⟨by simp [Supp4.toList]; omega, fun y => by
            simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
        · rw [ite_eq_right h3]
          by_cases h4 : x = b
          · subst h4; rw [ite_eq_left rfl]
            refine ⟨hSp, fun y => by simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
          · rw [ite_eq_right h4]
            by_cases h5 : x < c
            · rw [ite_eq_left h5]
              refine ⟨by simp [Supp4.toList]; omega, fun y => by
                simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
            · rw [ite_eq_right h5]
              by_cases h6 : x = c
              · subst h6; rw [ite_eq_left rfl]
                refine ⟨hSp, fun y => by simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
              · rw [ite_eq_right h6]
                refine ⟨by simp [Supp4.toList]; omega, fun y => by
                  simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
  | s4 a b c d => exact False.elim (hnot4 a b c d rfl)

private theorem supp4_toList_len_le_4 (S : Supp4) : S.toList.length ≤ 4 := by
  cases S <;> simp [Supp4.toList]

private theorem setUnion_row2_eq_toList {N : Nat} {I J : Row2} (hI : I.valid N) (hJ : J.valid N) :
    LasserreLocalizingExact.setUnion (row2ToList I) (row2ToList J) = (unionRow2 I J).toList := by
  have hIp : (row2ToList I).Pairwise (· < ·) := by
    cases I with
    | empty => simp [row2ToList]
    | one _ => simp [row2ToList]
    | two _ _ => simp [row2ToList]; exact hI.1
  have hJp : (row2ToList J).Pairwise (· < ·) := by
    cases J with
    | empty => simp [row2ToList]
    | one _ => simp [row2ToList]
    | two _ _ => simp [row2ToList]; exact hJ.1
  have hUp : (LasserreLocalizingExact.setUnion (row2ToList I) (row2ToList J)).Pairwise (· < ·) := by
    rw [← strictInc_iff_pairwise_bridge]
    exact LasserreLocalizingExact.strictInc_setUnion
      ((strictInc_iff_pairwise_bridge _).mpr hIp) ((strictInc_iff_pairwise_bridge _).mpr hJp)
  have hIto : (Supp4.ofRow2 I).toList = row2ToList I := by cases I <;> rfl
  have hInot4 : ∀ a b c d, Supp4.ofRow2 I ≠ .s4 a b c d := by cases I <;> simp [Supp4.ofRow2]
  have hRight : (unionRow2 I J).toList.Pairwise (· < ·) ∧
      ∀ x, x ∈ (unionRow2 I J).toList ↔ x ∈ row2ToList I ∨ x ∈ row2ToList J := by
    cases J with
    | empty =>
      refine ⟨by rw [unionRow2, hIto]; exact hIp, fun x => by rw [unionRow2, hIto]; simp [row2ToList]⟩
    | one j =>
      have h1 := supp4_insert_pairwise_mem j (Supp4.ofRow2 I) (by rw [hIto]; exact hIp) hInot4
      refine ⟨h1.1, fun x => by rw [unionRow2, h1.2 x, hIto]; simp [row2ToList, or_comm]⟩
    | two j1 j2 =>
      have h1 := supp4_insert_pairwise_mem j1 (Supp4.ofRow2 I) (by rw [hIto]; exact hIp) hInot4
      have hnot4_1 : ∀ a b c d, Supp4.insert j1 (Supp4.ofRow2 I) ≠ .s4 a b c d := by
        cases I with
        | empty => simp [Supp4.ofRow2, Supp4.insert]
        | one a =>
          simp only [Supp4.ofRow2, Supp4.insert]
          by_cases c1 : j1 < a
          · simp [c1]
          · by_cases c2 : j1 = a <;> simp [c1, c2]
        | two a b =>
          simp only [Supp4.ofRow2, Supp4.insert]
          by_cases c1 : j1 < a
          · simp [c1]
          · rw [ite_eq_right c1]
            by_cases c2 : j1 = a
            · rw [ite_eq_left c2]; simp
            · rw [ite_eq_right c2]
              by_cases c3 : j1 < b
              · rw [ite_eq_left c3]; simp
              · rw [ite_eq_right c3]
                by_cases c4 : j1 = b
                · rw [ite_eq_left c4]; simp
                · rw [ite_eq_right c4]; simp
      have h2 := supp4_insert_pairwise_mem j2 (Supp4.insert j1 (Supp4.ofRow2 I)) h1.1 hnot4_1
      refine ⟨h2.1, fun x => by
        rw [unionRow2, h2.2 x, h1.2 x, hIto]
        simp only [row2ToList, List.mem_cons, List.not_mem_nil, or_false]; grind⟩
  apply eq_of_pairwise_equiv' hUp hRight.1
  intro x
  rw [LasserreLocalizingExact.mem_setUnion ((strictInc_iff_pairwise_bridge _).mpr hIp)
      ((strictInc_iff_pairwise_bridge _).mpr hJp), hRight.2 x]

private theorem setUnion_row1_eq_row2 {I J : Row1} :
    LasserreLocalizingExact.setUnion (row1ToList I) (row1ToList J) = row2ToList (unionRow1ToRow2 I J) := by
  have hIp : (row1ToList I).Pairwise (· < ·) := by cases I <;> simp [row1ToList]
  have hJp : (row1ToList J).Pairwise (· < ·) := by cases J <;> simp [row1ToList]
  have hUp : (LasserreLocalizingExact.setUnion (row1ToList I) (row1ToList J)).Pairwise (· < ·) := by
    rw [← strictInc_iff_pairwise_bridge]
    exact LasserreLocalizingExact.strictInc_setUnion
      ((strictInc_iff_pairwise_bridge _).mpr hIp) ((strictInc_iff_pairwise_bridge _).mpr hJp)
  have hRp : (row2ToList (unionRow1ToRow2 I J)).Pairwise (· < ·) := by
    cases I <;> cases J <;> simp [unionRow1ToRow2, row2ToList]
    rename_i i j
    by_cases h1 : i = j
    · simp [h1]
    · by_cases h2 : i < j
      · simp [h1, h2]
      · simp [h1, h2]; omega
  apply eq_of_pairwise_equiv' hUp hRp
  intro x
  rw [LasserreLocalizingExact.mem_setUnion ((strictInc_iff_pairwise_bridge _).mpr hIp)
      ((strictInc_iff_pairwise_bridge _).mpr hJp)]
  cases I <;> cases J <;> simp [unionRow1ToRow2, row1ToList, row2ToList]
  rename_i i j
  by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i < j
    · simp [h1, h2]
    · simp [h1, h2, or_comm]

private theorem unionRow1ToRow2_valid {N : Nat} {I J : Row1} (hI : I.valid N) (hJ : J.valid N) :
    (unionRow1ToRow2 I J).valid N := by
  cases I with
  | empty =>
    cases J with
    | empty => trivial
    | one j => exact hJ
  | one i =>
    cases J with
    | empty => exact hI
    | one j =>
      simp only [unionRow1ToRow2]
      by_cases h1 : i = j
      · simp [h1, Row2.valid]; exact hJ
      · by_cases h2 : i < j
        · simp [h1, h2, Row2.valid]; exact hJ
        · simp [h1, h2, Row2.valid]; exact ⟨by omega, hI⟩

/-- **BRIDGE THEOREM (`lasserre2_H3_full_loc_unified`)**:
    Lifts `Lasserre2LocalizingH3.mu10` into the unified `LasserreLocalizingExact.FeasibleLocLasserre 3 2 N`
    predicate with exact `D = 60,000` and exact objective `10 * sumObj N mu10List = N * 60000`! -/
theorem lasserre2_H3_full_loc_unified (N : Nat) :
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 3 2 N 60000 μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      10 * LasserreLocalizingExact.sumObj N μ = (N : Int) * 60000 := by
  have hfeas := mu10_feasible N
  refine ⟨mu10List, ⟨by decide, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `ap_zero`: any strictly increasing `S` (`|S| ≤ 4`, `< N`) containing a 3-AP has `mu10List S = 0`!
    intro S hSi hlt hlen hkap
    unfold mu10List; rw [ite_eq_left hlen]
    have hSp := (strictInc_iff_pairwise_bridge S).mp hSi
    rcases hkap with ⟨a, d, hd, hall⟩
    have ha := hall 0 (by decide)
    have hb := hall 1 (by decide)
    have hc := hall 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at ha hb hc
    cases S with
    | nil => cases ha
    | cons x0 tl1 =>
      cases tl1 with
      | nil => simp at ha hb; omega
      | cons x1 tl2 =>
        cases tl2 with
        | nil => simp at ha hb hc; omega
        | cons x2 tl3 =>
          cases tl3 with
          | nil =>
            have hlt12 : x0 < x1 ∧ x1 < x2 := by simp at hSp; omega
            have h3ap : x0 + x2 = 2 * x1 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc; omega
            exact hfeas.ap_zero (.s3 x0 x1 x2)
              ⟨hlt12.1, hlt12.2, hlt x2 (by simp)⟩ (by simp [Supp4.has3AP, h3ap])
          | cons x3 tl4 =>
            cases tl4 with
            | nil =>
              have hlt123 : x0 < x1 ∧ x1 < x2 ∧ x2 < x3 := by simp at hSp; omega
              have h4ap : x0 + x2 = 2 * x1 ∨ x0 + x3 = 2 * x1 ∨ x0 + x3 = 2 * x2 ∨ x1 + x3 = 2 * x2 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc; omega
              have hbool : (Supp4.s4 x0 x1 x2 x3).has3AP = true := by
                simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq]
                rcases h4ap with h | h | h | h
                · exact Or.inl (Or.inl (Or.inl h))
                · exact Or.inl (Or.inl (Or.inr h))
                · exact Or.inl (Or.inr h)
                · exact Or.inr h
              exact hfeas.ap_zero (.s4 x0 x1 x2 x3)
                ⟨hlt123.1, hlt123.2.1, hlt123.2.2, hlt x3 (by simp)⟩ hbool
            | cons _ _ => simp at hlen
  · -- `moment_psd`: equals `quadL2 N mu10 (fun I => v (row2ToList I)) ≥ 0`!
    intro v
    unfold LasserreLocalizingExact.quadMoment
    rw [sumList_rowsUpTo_2]
    have hinner : ∀ I, I.valid N →
        LasserreLocalizingExact.sumList (LasserreLocalizingExact.rowsUpTo N 2)
          (fun J => v (row2ToList I) * v J * mu10List (LasserreLocalizingExact.setUnion (row2ToList I) J)) =
        sumRows N (fun J => v (row2ToList I) * v (row2ToList J) * mu10 (unionRow2 I J)) := by
      intro I hI
      rw [sumList_rowsUpTo_2]
      apply sumRows_congr; intro J hJ
      rw [setUnion_row2_eq_toList hI hJ]
      unfold mu10List
      rw [ite_eq_left (supp4_toList_len_le_4 _), listToSupp4_toList]
    rw [sumRows_congr hinner]
    exact hfeas.psd (fun I => v (row2ToList I))
  · -- `loc_psd`: equals `quadLoc1 N mu10 a (a + d) (a + 2 * d) (fun I => v (row1ToList I)) ≥ 0`!
    intro a d hd hbound v
    unfold LasserreLocalizingExact.quadLocalizing
    have hap_eq : LasserreLocalizingExact.apList 3 a d = [a, a + d, a + 2 * d] := by
      simp [LasserreLocalizingExact.apList, List.range_succ]
    rw [hap_eq]
    have h2m1 : (2 - 1 : Nat) = 1 := rfl
    rw [h2m1, sumList_rowsUpTo_1]
    have hinner : ∀ I, I.valid N →
        LasserreLocalizingExact.sumList (LasserreLocalizingExact.rowsUpTo N 1) (fun J =>
          v (row1ToList I) * v J * ((((3 : Nat) : Int) - 1) * mu10List (LasserreLocalizingExact.setUnion (row1ToList I) J) -
            LasserreLocalizingExact.sumList [a, a + d, a + 2 * d] (fun u =>
              mu10List (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion (row1ToList I) J) [u])))) =
        sumRows1 N (fun J => v (row1ToList I) * v (row1ToList J) * loc1Mat mu10 a (a + d) (a + 2 * d) I J) := by
      intro I hI
      rw [sumList_rowsUpTo_1]
      apply sumRows1_congr; intro J hJ
      congr 1
      have hU := setUnion_row1_eq_row2 (I := I) (J := J)
      have hUv := unionRow1ToRow2_valid hI hJ
      have hmuU : mu10List (LasserreLocalizingExact.setUnion (row1ToList I) (row1ToList J)) =
          mu10 (unionRow2 (unionRow1ToRow2 I J) .empty) := by
        rw [hU]
        have h1 := setUnion_row2_eq_toList (N := N) hUv (show Row2.empty.valid N from trivial)
        have h2 : LasserreLocalizingExact.setUnion (row2ToList (unionRow1ToRow2 I J)) [] =
            row2ToList (unionRow1ToRow2 I J) := LasserreLocalizingExact.setUnion_nil_right _
        change LasserreLocalizingExact.setUnion (row2ToList (unionRow1ToRow2 I J)) [] = _ at h1
        rw [h2] at h1
        unfold mu10List
        rw [h1, ite_eq_left (supp4_toList_len_le_4 _), listToSupp4_toList]
      have hmu_u : ∀ u, u < N →
          mu10List (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion (row1ToList I) (row1ToList J)) [u]) =
          mu10 (unionRow2 (unionRow1ToRow2 I J) (.one u)) := by
        intro u hu
        rw [hU]
        have h1 := setUnion_row2_eq_toList (N := N) hUv (show (Row2.one u).valid N from hu)
        change LasserreLocalizingExact.setUnion (row2ToList (unionRow1ToRow2 I J)) [u] = _ at h1
        unfold mu10List
        rw [h1, ite_eq_left (supp4_toList_len_le_4 _), listToSupp4_toList]
      simp only [LasserreLocalizingExact.sumList, Int.add_zero]
      rw [hmuU, hmu_u a (by omega), hmu_u (a + d) (by omega), hmu_u (a + 2 * d) (by omega)]
      unfold loc1Mat; dsimp only; omega
    rw [sumRows1_congr hinner]
    exact mu10_loc1_psd_all_N N a (a + d) (a + 2 * d) (by omega) (by omega) (by omega) (by omega)
      (fun I => v (row1ToList I))
  · -- nonneg
    intro S; unfold mu10List
    by_cases h : S.length ≤ 4
    · rw [ite_eq_left h]; exact mu10_nonneg (listToSupp4 S)
    · rw [ite_eq_right h]; exact Int.le_refl 0
  · -- objective
    have hsum : ∀ M : Nat, LasserreLocalizingExact.sumObj M mu10List = Lasserre2Cert.sumObj M mu10 := by
      intro M; unfold LasserreLocalizingExact.sumObj Lasserre2Cert.sumObj
      induction M with
      | zero => rfl
      | succ n ih =>
        simp only [LasserreLocalizingExact.sumRange, Lasserre2Cert.sumRange]
        rw [ih]; rfl
    rw [hsum N]; exact mu10_sumObj N

/-! ## Section 2. Complete 2D Full-Localizing Lasserre Phase Diagram (`∀ 2 ≤ r ≤ k, k ≥ 3`) -/

/-- Unified positive denominator across the ENTIRE 2D `(r, k)` full-localizing Lasserre plane
    (`2 ≤ r ≤ k`, `3 ≤ k`, all `N : Nat`):
    - **Regime I (`k ≥ r + 2`):** `universalLocDenom r k (k*(k-1)/2)` (independent of `N`)
    - **Regime II (`k = r + 1`):** `10` at `(r=2, k=3)` and `critDenom r ((r+1)*r/2) 1` for `r ≥ 3` (independent of `N`)
    - **Regime III (`k = r ≥ 3`):** `supDenom k N = supConst k * ⌈N^{1/k}⌉ = Θ_k(N^{1/k})`. -/
def phaseDiagramDenom (r k N : Nat) : Int :=
  if r + 2 ≤ k then SubKrawtchoukUniversalLoc.universalLocDenom r k (k * (k - 1) / 2)
  else if k = r + 1 then
    if r = 2 then 10
    else UniversalCriticalLasserre.critDenom r ((r + 1) * r / 2) 1
  else LasserreSuperCriticalAllK.supDenom k N

private theorem pow8_nonneg : ∀ m : Nat, 0 ≤ (8 : Int) ^ m
  | 0 => by decide
  | m + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (pow8_nonneg m) (by decide)

/-- **HEADLINE MASTER THEOREM (`lasserre_complete_2d_full_loc_phase_diagram`)**:
    Closes **100% OF THE ENTIRE 2D `(r, k)` FULL-LOCALIZING LASSERRE PHASE DIAGRAM** for
    EVERY `r ≥ 2`, EVERY `k ≥ 3` with `r ≤ k`, and EVERY `N : Nat`:
    1. `2 ≤ phaseDiagramDenom r k N`;
    2. There exist `D > 0` and a nonnegative integer pseudo-distribution `μ` satisfying FULL
       `LasserreLocalizingExact.FeasibleLocLasserre k r N D μ` (`M_r(μ) ⪰ 0`, exact `k`-AP
       vanishing, AND ALL Order-`(r - 1)` `k`-AP localizing matrices `M_{r-1}((k - 1 - ∑ x_u) μ) ⪰ 0`)
       with exact objective `phaseDiagramDenom r k N * sumObj N μ = N * D`;
    3. Exact 3-regime asymptotic classification (Linear `Ω_{r,k}(N)` on all `k ≥ r + 2`,
       Linear `Ω_r(N)` on the entire critical diagonal `k = r + 1`, and Polynomial
       `Ω_k(N^{1 - 1/k})` on the entire super-critical diagonal `k = r ≥ 3`)! -/
theorem lasserre_complete_2d_full_loc_phase_diagram (r k N : Nat)
    (hr : 2 ≤ r) (hk : 3 ≤ k) (hrk : r ≤ k) :
    2 ≤ phaseDiagramDenom r k N ∧
    (∃ (D : Int) (μ : List Nat → Int),
      LasserreLocalizingExact.FeasibleLocLasserre k r N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      phaseDiagramDenom r k N * LasserreLocalizingExact.sumObj N μ = (N : Int) * D) ∧
    (r + 2 ≤ k → phaseDiagramDenom r k N = SubKrawtchoukUniversalLoc.universalLocDenom r k (k * (k - 1) / 2)) ∧
    (k = r + 1 → phaseDiagramDenom r k N = if r = 2 then 10 else UniversalCriticalLasserre.critDenom r ((r + 1) * r / 2) 1) ∧
    (k = r → phaseDiagramDenom r k N = LasserreSuperCriticalAllK.supConst k * (LasserreSuperCriticalAllK.ceilKthRoot k N : Int) ∧
             N ≤ (LasserreSuperCriticalAllK.ceilKthRoot k N) ^ k) := by
  by_cases hsub : r + 2 ≤ k
  · -- Regime I: Sub-diagonal (`k ≥ r + 2`, `r ≥ 2`) — Linear `Ω_{r,k}(N)`
    have hq_eq : phaseDiagramDenom r k N = SubKrawtchoukUniversalLoc.universalLocDenom r k (k * (k - 1) / 2) := by
      unfold phaseDiagramDenom; rw [ite_eq_left hsub]
    obtain ⟨μ, hfeas, hnn, hobj⟩ := SubKrawtchoukUniversalLoc.lasserre_loc_linear_blindness_all_k_ge_t_plus_2 r k N hr hsub
    have hq2 : 2 ≤ SubKrawtchoukUniversalLoc.universalLocDenom r k (k * (k - 1) / 2) := by
      unfold SubKrawtchoukUniversalLoc.universalLocDenom
      have h1 : 0 ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * (8 : Int) ^ r *
          (maxDeltaDegree r k (k * (k - 1) / 2) : Int) :=
        Int.mul_nonneg
          (Int.mul_nonneg
            (Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
            (pow8_nonneg r))
          (Int.natCast_nonneg _)
      omega
    refine ⟨by rw [hq_eq]; exact hq2,
      ⟨(SubKrawtchoukUniversalLoc.universalLocDenom r k (k * (k - 1) / 2)) ^ (2 * r), μ, hfeas, hnn,
        by rw [hq_eq]; exact hobj⟩,
      fun _ => hq_eq, fun h => by omega, fun h => by omega⟩
  · by_cases hcrit : k = r + 1
    · -- Regime II: Critical diagonal (`k = r + 1`, `r ≥ 2`) — Linear `Ω_r(N)`
      have hq_eq : phaseDiagramDenom r k N =
          if r = 2 then 10 else UniversalCriticalLasserre.critDenom r ((r + 1) * r / 2) 1 := by
        unfold phaseDiagramDenom; rw [ite_eq_right hsub, ite_eq_left hcrit]
      by_cases hr2 : r = 2
      · subst hr2; subst hcrit
        obtain ⟨μ, hfeas, hnn, hobj⟩ := lasserre2_H3_full_loc_unified N
        have hq10 : phaseDiagramDenom 2 3 N = 10 := by rw [hq_eq]; rfl
        refine ⟨by rw [hq10]; decide, ⟨60000, μ, hfeas, hnn, by rw [hq10]; exact hobj⟩,
          fun h => by omega, fun _ => hq_eq, fun h => by omega⟩
      · have hr3 : 3 ≤ r := by omega
        subst hcrit
        obtain ⟨μ, hfeas, hnn, hobj⟩ :=
          LasserreLocalizingCriticalAllR.lasserre_critical_diagonal_full_loc_all_r r N hr3
        let qc := UniversalCriticalLasserre.critDenom r ((r + 1) * r / 2) 1
        have hqC : phaseDiagramDenom r (r + 1) N = qc := by
          rw [hq_eq, ite_eq_right hr2]
        have hq2 : 2 ≤ qc := UniversalCriticalLasserre.critDenom_ge_two r ((r + 1) * r / 2) 1
        refine ⟨by rw [hqC]; exact hq2,
          ⟨2 * (qc - 1) * qc ^ (2 * r), μ, hfeas, hnn, by rw [hqC]; exact hobj⟩,
          fun h => by omega, fun _ => hq_eq, fun h => by omega⟩
    · -- Regime III: Super-critical diagonal (`k = r ≥ 3`) — Polynomial `Ω_k(N^{1 - 1/k})`
      have hkr : k = r := by omega
      subst hkr
      have hq_eq : phaseDiagramDenom k k N = LasserreSuperCriticalAllK.supDenom k N := by
        unfold phaseDiagramDenom; rw [ite_eq_right hsub, ite_eq_right hcrit]
      obtain ⟨hroot, μ, hfeas, hnn, hobj⟩ :=
        LasserreSuperCriticalAllK.lasserre_supercritical_full_loc_all_k k N hk
      have hq2 : 2 ≤ LasserreSuperCriticalAllK.supDenom k N :=
        Int.le_trans (LasserreSuperCriticalAllK.supConst_ge_base k).2.2
          (LasserreSuperCriticalAllK.supDenom_ge_supConst k N (by omega))
      refine ⟨by rw [hq_eq]; exact hq2,
        ⟨(LasserreSuperCriticalAllK.supDenom k N) ^ (2 * k), μ, hfeas, hnn, by rw [hq_eq]; exact hobj⟩,
        fun h => by omega, fun h => by omega,
        fun _ => ⟨by rw [hq_eq]; rfl, hroot.2.1⟩⟩

/-! ## Section 3. Unified Four-Link `AG27` Master Theorem -/

section MasterLink
open Order64Abelian Exponent4GroupBound Z4RankObstruction
  Z4Pow4ExactAndHadamard Z4PowZeroGapPhaseTransition Z4WalshHoffmanCollapse

/-- **UNIFIED FOUR-LINK `AG27` MASTER THEOREM (`ag27_unified_four_link_master`)**:
    Cross-links ALL FOUR links of the `AG27` / Paper 19 mathematical chain in a single
    machine-checked theorem:
    1. **Link 1 (`Z4WalshHoffmanCollapse`)**: Macroscopic Walsh–Hoffman `Ω(4^n/n)` collapse
       for every `n ≥ 6` (`|S| < 2^{2n-1}`), exact `428 ≤ α_4((ℤ/4ℤ)^5) ≤ 488`, folded 7-cube
       `22 ≤ α(□_7) ≤ 26`, and improved concrete records `n = 6 (≤ 1958)`, `n = 7 (≤ 7488)`,
       `n = 10 (≤ 477,332)`.
    2. **Link 2 (`LasserreLocalizingCriticalAllR`)**: All-order critical-diagonal full-localizing
       Lasserre linear barrier (`∀ r ≥ 3, ∀ N`: `L_r^{loc+}(H_{r+1}(N)) ≥ N / critDenom`) with
       ZERO density loss relative to non-localizing `L_r^+`.
    3. **Link 3 (`LasserreSuperCriticalAllK`)**: Universal super-critical full-localizing Lasserre
       polynomial barrier (`∀ k ≥ 3, ∀ N`: `L_k^{loc+}(H_k(N)) ≥ N / (supConst k * ⌈N^{1/k}⌉) = Ω_k(N^{1-1/k})`).
    4. **Link 4 (`lasserre_complete_2d_full_loc_phase_diagram`)**: Complete 2D full-localizing
       Lasserre phase diagram across ALL `2 ≤ r ≤ k, k ≥ 3` and ALL `N : Nat`! -/
theorem ag27_unified_four_link_master :
    -- Link 1A: Macroscopic Ω(4^n / n) collapse for ALL n ≥ 6 + concrete n = 5, 6, 7, 10 records
    (∀ n : Nat, 6 ≤ n → ∀ S : Fin (2 ^ n * 2 ^ n) → Bool,
      (Z4Pow n).AP4Free S →
        subsetCard S < 2 ^ (2 * n - 1) ∧
        2 ^ n * (2 ^ n - (n + 1) * (n + 1)) ≤ 4 * (n / 2) * (2 ^ (2 * n - 1) - subsetCard S)) ∧
    (Z4Pow 5).LowerBound 428 ∧
    (Z4Pow 5).UpperBound 488 ∧
    (Z4Pow 6).UpperBound 1958 ∧
    (Z4Pow 7).UpperBound 7488 ∧
    (Z4Pow 10).UpperBound 477332 ∧
    -- Link 1B: Folded 7-cube exact lower 22 & Hoffman upper 26
    (((∀ d ∈ foldedCube7Gens, avoidsDir 6 foldedCube7Witness22 d = true) ∧
      subsetCard foldedCube7Witness22 = 22) ∧
     (∀ A : Fin 64 → Bool,
       (∀ d ∈ foldedCube7Gens, avoidsDir 6 A d = true) → subsetCard A ≤ 26)) ∧
    -- Links 2 + 3 + 4: Complete 2D Full-Localizing Lasserre Phase Diagram (∀ 2 ≤ r ≤ k, 3 ≤ k, ∀ N)
    (∀ r k N : Nat, 2 ≤ r → 3 ≤ k → r ≤ k →
      2 ≤ phaseDiagramDenom r k N ∧
      ∃ (D : Int) (μ : List Nat → Int),
        LasserreLocalizingExact.FeasibleLocLasserre k r N D μ ∧
        (∀ S : List Nat, 0 ≤ μ S) ∧
        phaseDiagramDenom r k N * LasserreLocalizingExact.sumObj N μ = (N : Int) * D) := by
  refine ⟨fun _ hn S hfree =>
            ⟨(z4Pow_macroscopic_collapse_all_ge_6 hn S hfree).2.2,
             (z4Pow_macroscopic_collapse_all_ge_6 hn S hfree).2.1⟩,
          lower_Z4Pow5_428,
          upper_Z4Pow5_488,
          upper_Z4Pow6_1958,
          upper_Z4Pow7_7488,
          upper_Z4Pow10_477332,
          foldedCube7_bounds,
          fun r k N hr hk hrk =>
            let h := lasserre_complete_2d_full_loc_phase_diagram r k N hr hk hrk
            ⟨h.1, h.2.1⟩⟩

end MasterLink

end Lasserre2DPhaseDiagramMaster
