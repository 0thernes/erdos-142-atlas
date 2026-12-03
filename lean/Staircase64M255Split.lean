/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) 2-way bit-split extension of
`Staircase64SplitEngine.n8_m255_extra_unit_sound` — allows splitting `m = 255` with
stabilizer-forced `v0 ∈ S` into two compact sub-shards `(v1 ∈ S)` and `(v1 ∉ S)`
without modifying `Staircase64SplitEngine.lean`.
-/

import Staircase64SplitEngine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Staircase64M255Split

open Order64Abelian
open LeanLRAT
open Staircase64SplitEngine

private theorem perm_finRange64_of_nodup_len {l : List (Fin 64)} (hnd : l.Nodup) (hlen : l.length = 64) :
    l.Perm (List.finRange 64) := by
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 64)]
  intro x
  constructor
  · intro _; exact List.mem_finRange x
  · intro _
    by_cases hmem : x ∈ l
    · exact hmem
    · exfalso
      have hndC : (x :: l).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
      have hsub : x :: l ⊆ List.finRange 64 := fun z _ => List.mem_finRange z
      have hle := hndC.length_le_of_subset hsub
      simp only [List.length_cons, List.length_finRange, hlen] at hle
      omega

private theorem aut_ap4_transfer (G : FinGroup 64) (f : Fin 64 → Fin 64)
    (hchk : checkAut G f = true) {S : Fin 64 → Bool} (hfree : G.AP4Free S) :
    G.AP4Free (fun x => S (f x)) := by
  unfold checkAut at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨hhom, hnd⟩
  have hmul : ∀ a b : Fin 64, f (G.mul a b) = G.mul (f a) (f b) := fun a b =>
    beq_iff_eq.mp (hhom a (List.mem_finRange a) b (List.mem_finRange b))
  have hinj : ∀ x y : Fin 64, f x = f y → x = y := by
    intro x y hxy
    have hndM : ((List.finRange 64).map f).Nodup := nodup_of_checkNodupFin64 _ hnd
    by_cases heq : x = y
    · exact heq
    · exfalso
      have haux : ∀ l : List (Fin 64), (l.map f).Nodup → x ∈ l → y ∈ l → x ≠ y → False := by
        intro l
        induction l with
        | nil => intro _ hx; cases hx
        | cons a as ih =>
          intro hnd' hx hy hne
          rw [List.map_cons, List.nodup_cons] at hnd'
          cases List.mem_cons.mp hx with
          | inl hax =>
            subst hax
            cases List.mem_cons.mp hy with
            | inl hay => exact hne hay.symm
            | inr hyas => exact hnd'.1 (List.mem_map.mpr ⟨y, hyas, hxy.symm⟩)
          | inr hxas =>
            cases List.mem_cons.mp hy with
            | inl hay =>
              subst hay
              exact hnd'.1 (List.mem_map.mpr ⟨x, hxas, hxy⟩)
            | inr hyas => exact ih hnd'.2 hxas hyas hne
      exact haux (List.finRange 64) hndM (List.mem_finRange x) (List.mem_finRange y) heq
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  have ht1 : G.mul (f a) (f g) = f (G.mul a g) := (hmul a g).symm
  have ht2 : G.mul (G.mul (f a) (f g)) (f g) = f (G.mul (G.mul a g) g) := by
    rw [ht1]; exact (hmul _ g).symm
  have ht3 : G.mul (G.mul (G.mul (f a) (f g)) (f g)) (f g) = f (G.mul (G.mul (G.mul a g) g) g) := by
    rw [ht2]; exact (hmul _ g).symm
  apply hfree
  refine ⟨f a, f g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht1]; exact m1
  · rw [ht2]; exact m2
  · rw [ht3]; exact m3
  · rw [ht1]; intro h; exact d01 (hinj _ _ h)
  · rw [ht2]; intro h; exact d02 (hinj _ _ h)
  · rw [ht3]; intro h; exact d03 (hinj _ _ h)
  · intro h; exact d12 (hinj _ _ (ht1.symm.trans (h.trans ht2)))
  · intro h; exact d13 (hinj _ _ (ht1.symm.trans (h.trans ht3)))
  · intro h; exact d23 (hinj _ _ (ht2.symm.trans (h.trans ht3)))

private theorem subsetCard_comp_aut (G : FinGroup 64) (f : Fin 64 → Fin 64)
    (hchk : checkAut G f = true) (S : Fin 64 → Bool) :
    subsetCard (fun x => S (f x)) = subsetCard S := by
  unfold checkAut at hchk
  simp only [Bool.and_eq_true] at hchk
  have hnd : ((List.finRange 64).map f).Nodup := nodup_of_checkNodupFin64 _ hchk.2
  have hperm := perm_finRange64_of_nodup_len hnd (by simp)
  unfold subsetCard
  have hfl := (hperm.filter S).length_eq
  rw [List.filter_map, List.length_map] at hfl
  exact hfl

private theorem leftMul_ap4 (G : FinGroup 64) (e : Fin 64)
    {S : Fin 64 → Bool} (hfree : G.AP4Free S) :
    G.AP4Free (fun x => S (G.mul e x)) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  have ht1 : G.mul (G.mul e a) g = G.mul e (G.mul a g) := G.mul_assoc e a g
  have ht2 : G.mul (G.mul (G.mul e a) g) g = G.mul e (G.mul (G.mul a g) g) := by
    rw [ht1, G.mul_assoc]
  have ht3 : G.mul (G.mul (G.mul (G.mul e a) g) g) g =
      G.mul e (G.mul (G.mul (G.mul a g) g) g) := by
    rw [ht2, G.mul_assoc]
  apply hfree
  refine ⟨G.mul e a, g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht1]; exact m1
  · rw [ht2]; exact m2
  · rw [ht3]; exact m3
  · intro h; rw [ht1] at h; exact d01 (G.mul_left_cancel h)
  · intro h; rw [ht2] at h; exact d02 (G.mul_left_cancel h)
  · intro h; rw [ht3] at h; exact d03 (G.mul_left_cancel h)
  · intro h; rw [ht2, ht1] at h; exact d12 (G.mul_left_cancel h)
  · intro h; rw [ht3, ht1] at h; exact d13 (G.mul_left_cancel h)
  · intro h; rw [ht3, ht2] at h; exact d23 (G.mul_left_cancel h)

private theorem subsetCard_leftMul64 (G : FinGroup 64) (e : Fin 64) (S : Fin 64 → Bool) :
    subsetCard (fun x => S (G.mul e x)) = subsetCard S := by
  unfold subsetCard
  have hnd : ((List.finRange 64).map (G.mul e)).Nodup := by
    have rec_nd : ∀ l : List (Fin 64), l.Nodup → (l.map (G.mul e)).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hnd'
        rw [List.nodup_cons] at hnd'
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd'.2⟩
        obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hmem
        exact hnd'.1 ((G.mul_left_cancel hbe).symm ▸ hb)
    exact rec_nd (List.finRange 64) (List.nodup_finRange 64)
  have hperm := perm_finRange64_of_nodup_len hnd (by simp)
  have hfl := (hperm.filter S).length_eq
  rw [List.filter_map, List.length_map] at hfl
  exact hfl

/-- Free stabilizer symmetry reduction on `m = 255` (`N_8 ⊆ S`), accepting any continuation
    proof once `S'' v0 = true` is established (enabling clean 2-way bit splitting into fast shards). -/
theorem n8_m255_reduce_v0 (G : FinGroup 64)
    (target : Nat) (ht : 33 ≤ target) (v0 : Fin 64) (stabAuts : List (Fin 64 → Fin 64))
    (hcov : checkM255XOddCover G v0 stabAuts = true)
    (hcont : ∀ S'' : Fin 64 → Bool, G.AP4Free S'' →
      (∀ i < 8, S'' (n8Elems.getD i ⟨0, by decide⟩) = (255 : Nat).testBit i) →
      S'' v0 = true → subsetCard S'' < target)
    (S : Fin 64 → Bool) (hfree : G.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (255 : Nat).testBit i) :
    subsetCard S < target := by
  by_cases hlt : subsetCard S < target
  · exact hlt
  · exfalso
    have hge : 33 ≤ subsetCard S := by omega
    have hexOdd : ∃ u : Fin 64, (u.val / 16) % 2 = 1 ∧ S u = true := by
      by_cases h : ∃ u : Fin 64, (u.val / 16) % 2 = 1 ∧ S u = true
      · exact h
      · exfalso
        have hsub : ((List.finRange 64).filter S) ⊆
            ((List.finRange 64).filter fun x => (x.val / 16) % 2 == 0) := by
          intro x hx
          have hSx : S x = true := (List.mem_filter.mp hx).2
          have hne1 : (x.val / 16) % 2 ≠ 1 := fun h1 => h ⟨x, h1, hSx⟩
          have h0 : (x.val / 16) % 2 = 0 := by omega
          exact List.mem_filter.mpr ⟨List.mem_finRange x, beq_iff_eq.mpr h0⟩
        have hnd : ((List.finRange 64).filter S).Nodup :=
          (List.nodup_finRange 64).filter S
        have hle32 := hnd.length_le_of_subset hsub
        have hlen32 : ((List.finRange 64).filter fun x => (x.val / 16) % 2 == 0).length = 32 := by decide
        unfold subsetCard at hge
        omega
    obtain ⟨u, huOdd, hSu⟩ := hexOdd
    unfold checkM255XOddCover at hcov
    simp only [Bool.and_eq_true, List.all_eq_true] at hcov
    rcases hcov with ⟨⟨hauts, hstab⟩, hreach⟩
    have hru := hreach u (List.mem_finRange u)
    have hb1 : ((u.val / 16) % 2 == 1) = true := beq_iff_eq.mpr huOdd
    rw [hb1] at hru
    simp only [↓reduceIte, List.any_eq_true] at hru
    obtain ⟨f, hfMem, t, htMem, htf⟩ := hru
    have htfEq : G.mul t (f v0) = u := beq_iff_eq.mp htf
    have hfAut : checkAut G f = true := hauts f hfMem
    let S_t : Fin 64 → Bool := fun y => S (G.mul t y)
    let S'' : Fin 64 → Bool := fun x => S_t (f x)
    have hfree'' : G.AP4Free S'' := aut_ap4_transfer G f hfAut (leftMul_ap4 G t hfree)
    have hcard'' : subsetCard S'' = subsetCard S := by
      rw [subsetCard_comp_aut G f hfAut S_t, subsetCard_leftMul64 G t S]
    have hmatch'' : ∀ i < 8, S'' (n8Elems.getD i ⟨0, by decide⟩) = (255 : Nat).testBit i := by
      intro i hi
      have hxMem : n8Elems.getD i ⟨0, by decide⟩ ∈ n8Elems := by
        have hlen : n8Elems.length = 8 := rfl
        have hg : n8Elems.getD i ⟨0, by decide⟩ = n8Elems[i]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, hlen, hi]
        rw [hg]; exact List.getElem_mem (by omega)
      have hsome := hstab f hfMem t htMem (n8Elems.getD i ⟨0, by decide⟩) hxMem
      cases hfind : findN8Idx (G.mul t (f (n8Elems.getD i ⟨0, by decide⟩))) with
      | none => rw [hfind] at hsome; cases hsome
      | some j =>
        unfold findN8Idx at hfind
        have hj8 : j < 8 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hpred := List.find?_some hfind
        have heqImg : G.mul t (f (n8Elems.getD i ⟨0, by decide⟩)) = n8Elems.getD j ⟨0, by decide⟩ :=
          (beq_iff_eq.mp hpred).symm
        change S (G.mul t (f (n8Elems.getD i ⟨0, by decide⟩))) = (255 : Nat).testBit i
        rw [heqImg, hmatch j hj8]
        have h255 : ∀ k < 8, (255 : Nat).testBit k = true := by
          have hall : ((List.range 8).all fun k => (255 : Nat).testBit k) = true := by decide
          intro k hk; exact List.all_eq_true.mp hall k (List.mem_range.mpr hk)
        rw [h255 j hj8, h255 i hi]
    have hv0 : S'' v0 = true := by
      change S (G.mul t (f v0)) = true
      rw [htfEq, hSu]
    have hlt'' := hcont S'' hfree'' hmatch'' hv0
    omega

end Staircase64M255Split
