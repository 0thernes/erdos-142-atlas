/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0
general `N_8`-coset orbit-reduction + **Verified Binary Totalizer Cardinality Network**
(Bailleux-Boufkhad 2003) + deduplicated 4-AP `LeanLRAT` soundness engine for order-64 groups
(`Z_4^3`, `H_4^(2)`, `Twist2`, `H_4`).

Replacing the `O(n*k)` Sinz sequential counter (`nv = 1,549`) with a verified balanced
Binary Totalizer (`nv = 328..336`) and deduplicating unordered 4-AP clauses (`1,792 → 448`)
yields a >20x kernel reduction speedup inside `LeanLRAT.checkLRAT`.
-/

import LeanLRAT
import Order64Abelian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Staircase64SplitEngine

open Order64Abelian
open LeanLRAT

/-! ## 1. Verified Binary Totalizer Cardinality Network (Bailleux-Boufkhad 2003) -/

/-- Binary merge tree over input literals. -/
inductive TTree where
  | leaf (l : Lit) : TTree
  | node (l r : TTree) : TTree

/-- Flattened list of leaf literals of a `TTree`. -/
def ttreeLeaves : TTree → List Lit
  | .leaf l => [l]
  | .node l r => ttreeLeaves l ++ ttreeLeaves r

/-- Build a balanced binary tree from a nonempty list of literals (structural on `fuel`). -/
def buildTTree : Nat → List Lit → TTree
  | 0, lits => .leaf (lits.getD 0 0)
  | fuel + 1, lits =>
    if lits.length ≤ 1 then .leaf (lits.getD 0 0)
    else
      let mid := lits.length / 2
      .node (buildTTree fuel (lits.take mid)) (buildTTree fuel (lits.drop mid))

/-- Emit totalizer merge clauses for left outputs `outsL`, right outputs `outsR`,
    optional parent outputs `outs` (`isRoot = false`), and cap `k`. -/
def totMergeClauses (outsL outsR outs : List Lit) (k : Nat) (isRoot : Bool) : List Clause :=
  (List.range (outsL.length + 1)).flatMap fun a =>
    (List.range (outsR.length + 1)).flatMap fun b =>
      let s := a + b
      if s == 0 then []
      else if s == k + 1 then
        let preL := if a == 0 then [] else [flipLit (outsL.getD (a - 1) 0)]
        let preR := if b == 0 then [] else [flipLit (outsR.getD (b - 1) 0)]
        [preL ++ preR]
      else if s ≤ outs.length && !isRoot then
        let preL := if a == 0 then [] else [flipLit (outsL.getD (a - 1) 0)]
        let preR := if b == 0 then [] else [flipLit (outsR.getD (b - 1) 0)]
        [preL ++ preR ++ [outs.getD (s - 1) 0]]
      else []

/-- Result of encoding a totalizer subtree. -/
structure TotRes where
  outs : List Lit
  clauses : List Clause
  nextVar : Nat

/-- Encode a `TTree` as a unary totalizer enforcing `countTrueLits ≤ k`. -/
def totEncode (t : TTree) (k : Nat) (isRoot : Bool) (nextVar : Nat) : TotRes :=
  match t with
  | .leaf l => ⟨[l], [], nextVar⟩
  | .node l r =>
    let rL := totEncode l k false nextVar
    let rR := totEncode r k false rL.nextVar
    let m := min (rL.outs.length + rR.outs.length) k
    let outs := if isRoot then [] else (List.range m).map fun i => posLit (rR.nextVar + i)
    let nv3 := if isRoot then rR.nextVar else rR.nextVar + m
    let mergeCl := totMergeClauses rL.outs rR.outs outs k isRoot
    ⟨outs, rL.clauses ++ rR.clauses ++ mergeCl, nv3⟩

theorem totEncode_nextVar_le (t : TTree) (k : Nat) :
    ∀ isRoot nextVar, nextVar ≤ (totEncode t k isRoot nextVar).nextVar := by
  induction t with
  | leaf l => intro _ nv; exact Nat.le_refl nv
  | node l r ihl ihr =>
    intro isRoot nv
    unfold totEncode
    have h1 := ihl false nv
    have h2 := ihr false (totEncode l k false nv).nextVar
    dsimp only
    cases isRoot <;> simp <;> omega

private theorem totEncode_outs_vars (t : TTree) (k : Nat) :
    ∀ isRoot nextVar,
      (∀ l ∈ ttreeLeaves t, litVar l < nextVar) →
      ∀ o ∈ (totEncode t k isRoot nextVar).outs, litVar o < (totEncode t k isRoot nextVar).nextVar := by
  induction t with
  | leaf l =>
    intro _ nv hl o ho
    unfold totEncode at ho ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact hl o List.mem_cons_self
  | node l r _ _ =>
    intro isRoot nv _ o ho
    unfold totEncode at ho ⊢
    dsimp only at ho ⊢
    cases isRoot with
    | true => simp at ho
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ho ⊢
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
      have hilt := List.mem_range.mp hi
      unfold litVar posLit
      omega

private theorem evalLit_congr_var {α β : Nat → Bool} {l : Lit} (h : α (litVar l) = β (litVar l)) :
    evalLit α l = evalLit β l := by
  unfold evalLit litVar at *
  rw [h]

private theorem evalCNF_congr_lt {α β : Nat → Bool} {cnf : List Clause} {bound : Nat}
    (hlt : ∀ c ∈ cnf, ∀ l ∈ c, litVar l < bound)
    (hagree : ∀ v, v < bound → α v = β v) :
    evalCNF α cnf = evalCNF β cnf := by
  have hc : ∀ c ∈ cnf, evalClause α c = evalClause β c := by
    intro c hc
    unfold evalClause
    have hall : ∀ l ∈ c, evalLit α l = evalLit β l := fun l hl =>
      evalLit_congr_var (hagree (litVar l) (hlt c hc l hl))
    have hrec : ∀ cs : List Lit, (∀ l ∈ cs, evalLit α l = evalLit β l) → cs.any (evalLit α) = cs.any (evalLit β) := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro h
        simp only [List.any_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    exact hrec c hall
  unfold evalCNF
  have hrec : ∀ cs : List Clause, (∀ c ∈ cs, evalClause α c = evalClause β c) →
      cs.all (evalClause α) = cs.all (evalClause β) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro h
      simp only [List.all_cons, h c List.mem_cons_self, ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))]
  exact hrec cnf hc

private theorem litVar_flipLit (l : Lit) : litVar (flipLit l) = litVar l := by
  unfold litVar flipLit
  have haux : ∀ n : Nat, (if n % 2 == 0 then n + 1 else n - 1) / 2 = n / 2 := fun n => by
    by_cases hm : n % 2 = 0
    · simp [hm]; omega
    · have h1 : (n % 2 == 0) = false := beq_false_of_ne hm
      rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  exact haux l

private theorem totMergeClauses_vars_lt (outsL outsR outs : List Lit) (k : Nat) (isRoot : Bool) (B : Nat)
    (hL : ∀ l ∈ outsL, litVar l < B) (hR : ∀ l ∈ outsR, litVar l < B) (hO : ∀ l ∈ outs, litVar l < B) :
    ∀ c ∈ totMergeClauses outsL outsR outs k isRoot, ∀ l ∈ c, litVar l < B := by
  intro c hc l hl
  unfold totMergeClauses at hc
  obtain ⟨a, ha, hinner⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, hb, hcl⟩ := List.mem_flatMap.mp hinner
  have halt : a ≤ outsL.length := by have := List.mem_range.mp ha; omega
  have hblt : b ≤ outsR.length := by have := List.mem_range.mp hb; omega
  have hmemL : ∀ (idx : Nat), idx < outsL.length → litVar (flipLit (outsL.getD idx 0)) < B := fun idx hidx => by
    rw [litVar_flipLit]
    have hg : outsL.getD idx 0 = outsL[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
    rw [hg]; exact hL _ (List.getElem_mem hidx)
  have hmemR : ∀ (idx : Nat), idx < outsR.length → litVar (flipLit (outsR.getD idx 0)) < B := fun idx hidx => by
    rw [litVar_flipLit]
    have hg : outsR.getD idx 0 = outsR[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
    rw [hg]; exact hR _ (List.getElem_mem hidx)
  have hmemO : ∀ (idx : Nat), idx < outs.length → litVar (outs.getD idx 0) < B := fun idx hidx => by
    have hg : outs.getD idx 0 = outs[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
    rw [hg]; exact hO _ (List.getElem_mem hidx)
  dsimp only at hcl
  split at hcl
  · simp at hcl
  · split at hcl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl
      rw [List.mem_append] at hl
      rcases hl with hl1 | hl2
      · split at hl1
        · simp at hl1
        · rename_i hane
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl1; subst hl1
          have hpos : 0 < a := by cases a <;> simp_all
          exact hmemL (a - 1) (by omega)
      · split at hl2
        · simp at hl2
        · rename_i hbne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2; subst hl2
          have hpos : 0 < b := by cases b <;> simp_all
          exact hmemR (b - 1) (by omega)
    · split at hcl
      · rename_i hs0 _ hle
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        subst hcl
        rw [List.mem_append, List.mem_append] at hl
        rcases hl with (hl1 | hl2) | hl3
        · split at hl1
          · simp at hl1
          · rename_i hane
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl1; subst hl1
            have hpos : 0 < a := by cases a <;> simp_all
            exact hmemL (a - 1) (by omega)
        · split at hl2
          · simp at hl2
          · rename_i hbne
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2; subst hl2
            have hpos : 0 < b := by cases b <;> simp_all
            exact hmemR (b - 1) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl3; subst hl3
          have hspos : 0 < a + b := by
            have hne : a + b ≠ 0 := by intro h0; apply hs0; exact beq_iff_eq.mpr h0
            omega
          exact hmemO (a + b - 1) (by omega)
      · simp at hcl

private theorem totEncode_clauses_vars_lt (t : TTree) (k : Nat) :
    ∀ isRoot nextVar,
      (∀ l ∈ ttreeLeaves t, litVar l < nextVar) →
      ∀ c ∈ (totEncode t k isRoot nextVar).clauses, ∀ l ∈ c, litVar l < (totEncode t k isRoot nextVar).nextVar := by
  induction t with
  | leaf l =>
    intro _ nv _ c hc
    unfold totEncode at hc; simp at hc
  | node l r ihl ihr =>
    intro isRoot nv hleaves c hc
    unfold totEncode at hc ⊢
    dsimp only at hc ⊢
    have hL_leaves : ∀ x ∈ ttreeLeaves l, litVar x < nv := fun x hx =>
      hleaves x (List.mem_append_left _ hx)
    have hnv1 := totEncode_nextVar_le l k false nv
    have hR_leaves : ∀ x ∈ ttreeLeaves r, litVar x < (totEncode l k false nv).nextVar := fun x hx =>
      Nat.lt_of_lt_of_le (hleaves x (List.mem_append_right _ hx)) hnv1
    have hnv2 := totEncode_nextVar_le r k false (totEncode l k false nv).nextVar
    have hnv3 : (totEncode r k false (totEncode l k false nv).nextVar).nextVar ≤
        (if isRoot = true then (totEncode r k false (totEncode l k false nv).nextVar).nextVar
         else (totEncode r k false (totEncode l k false nv).nextVar).nextVar +
              min ((totEncode l k false nv).outs.length + (totEncode r k false (totEncode l k false nv).nextVar).outs.length) k) := by
      cases isRoot <;> simp
    rw [List.mem_append, List.mem_append] at hc
    rcases hc with (hcL | hcR) | hcM
    · intro lit hlit
      have := ihl false nv hL_leaves c hcL lit hlit
      omega
    · intro lit hlit
      have := ihr false _ hR_leaves c hcR lit hlit
      omega
    · apply totMergeClauses_vars_lt _ _ _ k isRoot _ _ _ _ c hcM
      · intro o ho; have := totEncode_outs_vars l k false nv hL_leaves o ho; omega
      · intro o ho; have := totEncode_outs_vars r k false _ hR_leaves o ho; omega
      · intro o ho
        cases isRoot with
        | true => simp at ho
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ho ⊢
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
          have := List.mem_range.mp hi
          unfold litVar posLit; omega

private theorem countTrueLits_append (α : Nat → Bool) (l1 l2 : List Lit) :
    countTrueLits α (l1 ++ l2) = countTrueLits α l1 + countTrueLits α l2 := by
  unfold countTrueLits
  rw [List.filter_append, List.length_append]

/-- **Framed Soundness of Binary Totalizer (`totEncode_extend`)**. -/
theorem totEncode_extend (t : TTree) (k : Nat) :
    ∀ (α : Nat → Bool) (isRoot : Bool) (nextVar : Nat),
      countTrueLits α (ttreeLeaves t) ≤ k →
      (∀ l ∈ ttreeLeaves t, litVar l < nextVar) →
      let res := totEncode t k isRoot nextVar
      ∃ α' : Nat → Bool,
        (∀ v, v < nextVar ∨ res.nextVar ≤ v → α' v = α v) ∧
        evalCNF α' res.clauses = true ∧
        (isRoot = false →
          (res.outs.length = min (ttreeLeaves t).length k ∨ (ttreeLeaves t).length = 1 ∧ res.outs.length = 1) ∧
          (∀ j, j < res.outs.length → evalLit α' (res.outs.getD j 0) = decide (j < countTrueLits α (ttreeLeaves t)))) := by
  induction t with
  | leaf l =>
    intro α isRoot nv hcap _
    refine ⟨α, fun _ _ => rfl, by simp [totEncode, evalCNF], fun _ => ?_⟩
    refine ⟨Or.inr ⟨rfl, rfl⟩, fun j hj => ?_⟩
    have hj0 : j = 0 := by simp [totEncode] at hj; omega
    subst hj0
    simp only [totEncode, List.getD_cons_zero, ttreeLeaves, countTrueLits, List.filter_cons, List.filter_nil]
    cases evalLit α l <;> rfl
  | node l r ihl ihr =>
    intro α isRoot nv hcap hleaves
    have hcEq : countTrueLits α (ttreeLeaves (.node l r)) =
        countTrueLits α (ttreeLeaves l) + countTrueLits α (ttreeLeaves r) :=
      countTrueLits_append α (ttreeLeaves l) (ttreeLeaves r)
    have hcapL : countTrueLits α (ttreeLeaves l) ≤ k := by omega
    have hcapR : countTrueLits α (ttreeLeaves r) ≤ k := by omega
    have hL_leaves : ∀ x ∈ ttreeLeaves l, litVar x < nv := fun x hx =>
      hleaves x (List.mem_append_left _ hx)
    have hnv1 := totEncode_nextVar_le l k false nv
    have hR_leaves : ∀ x ∈ ttreeLeaves r, litVar x < (totEncode l k false nv).nextVar := fun x hx =>
      Nat.lt_of_lt_of_le (hleaves x (List.mem_append_right _ hx)) hnv1
    obtain ⟨α1, hagree1, hcl1, houts1⟩ := ihl α false nv hcapL hL_leaves
    have hR_count : countTrueLits α1 (ttreeLeaves r) = countTrueLits α (ttreeLeaves r) := by
      unfold countTrueLits
      congr 1
      apply List.filter_congr
      intro x hx
      exact evalLit_congr_var (hagree1 (litVar x) (Or.inl (hleaves x (List.mem_append_right _ hx))))
    obtain ⟨α2, hagree2, hcl2, houts2⟩ := ihr α1 false _ (by rw [hR_count]; exact hcapR) hR_leaves
    have hnv2 := totEncode_nextVar_le r k false (totEncode l k false nv).nextVar
    let outsL := (totEncode l k false nv).outs
    let outsR := (totEncode r k false (totEncode l k false nv).nextVar).outs
    let nv2 := (totEncode r k false (totEncode l k false nv).nextVar).nextVar
    let m := min (outsL.length + outsR.length) k
    let cL := countTrueLits α (ttreeLeaves l)
    let cR := countTrueLits α (ttreeLeaves r)
    let α' : Nat → Bool := fun v =>
      if !isRoot && decide (nv2 ≤ v) && decide (v < nv2 + m) then decide (v - nv2 < cL + cR) else α2 v
    have hagree_α' : ∀ v, v < nv2 → α' v = α2 v := fun v hv => by
      dsimp [α']
      have hnot : ¬ (nv2 ≤ v) := by omega
      simp [hnot]
    have hagree_outsL : ∀ j, j < outsL.length → evalLit α' (outsL.getD j 0) = decide (j < cL) := by
      intro j hj
      have hmem : outsL.getD j 0 ∈ outsL := by
        have hg : outsL.getD j 0 = outsL[j] := by simp [List.getD_eq_getElem?_getD, hj]
        rw [hg]; exact List.getElem_mem hj
      have hlt1 : litVar (outsL.getD j 0) < (totEncode l k false nv).nextVar :=
        totEncode_outs_vars l k false nv hL_leaves _ hmem
      have he1 := hagree_α' (litVar (outsL.getD j 0)) (by omega)
      have he2 := hagree2 (litVar (outsL.getD j 0)) (Or.inl hlt1)
      rw [evalLit_congr_var (he1.trans he2)]
      exact (houts1 rfl).2 j hj
    have hagree_outsR : ∀ j, j < outsR.length → evalLit α' (outsR.getD j 0) = decide (j < cR) := by
      intro j hj
      have hmem : outsR.getD j 0 ∈ outsR := by
        have hg : outsR.getD j 0 = outsR[j] := by simp [List.getD_eq_getElem?_getD, hj]
        rw [hg]; exact List.getElem_mem hj
      have hlt2 : litVar (outsR.getD j 0) < nv2 :=
        totEncode_outs_vars r k false _ hR_leaves _ hmem
      dsimp only [cR]
      rw [evalLit_congr_var (hagree_α' _ hlt2)]
      simp only [← hR_count]
      exact (houts2 rfl).2 j hj
    have hclL' : evalCNF α' (totEncode l k false nv).clauses = true := by
      rw [evalCNF_congr_lt (totEncode_clauses_vars_lt l k false nv hL_leaves)
            (fun v hv => (hagree_α' v (by omega)).trans (hagree2 v (Or.inl hv)))]
      exact hcl1
    have hclR' : evalCNF α' (totEncode r k false (totEncode l k false nv).nextVar).clauses = true := by
      rw [evalCNF_congr_lt (totEncode_clauses_vars_lt r k false _ hR_leaves) hagree_α']
      exact hcl2
    let outs := if isRoot then [] else (List.range m).map fun i => posLit (nv2 + i)
    have hclM' : evalCNF α' (totMergeClauses outsL outsR outs k isRoot) = true := by
      rw [evalCNF_iff]
      intro c hc
      unfold totMergeClauses at hc
      obtain ⟨a, ha, hinner⟩ := List.mem_flatMap.mp hc
      obtain ⟨b, hb, hcl⟩ := List.mem_flatMap.mp hinner
      have halt : a ≤ outsL.length := by have := List.mem_range.mp ha; omega
      have hblt : b ≤ outsR.length := by have := List.mem_range.mp hb; omega
      dsimp only at hcl
      split at hcl
      · simp at hcl
      · split at hcl
        · rename_i _ hkp1
          have hsum : a + b = k + 1 := beq_iff_eq.mp hkp1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
          subst hcl
          rw [evalClause_iff]
          by_cases hca : cL < a
          · have hapos : 0 < a := by omega
            have hane : (a == 0) = false := by cases a <;> simp_all
            refine ⟨flipLit (outsL.getD (a - 1) 0), ?_, ?_⟩
            · apply List.mem_append_left; simp [hane]
            · rw [evalLit_flipLit, hagree_outsL (a - 1) (by omega)]
              have : ¬ (a - 1 < cL) := by omega
              simp [this]
          · have hcb : cR < b := by omega
            have hbpos : 0 < b := by omega
            have hbne : (b == 0) = false := by cases b <;> simp_all
            refine ⟨flipLit (outsR.getD (b - 1) 0), ?_, ?_⟩
            · apply List.mem_append_right; simp [hbne]
            · rw [evalLit_flipLit, hagree_outsR (b - 1) (by omega)]
              have : ¬ (b - 1 < cR) := by omega
              simp [this]
        · split at hcl
          · rename_i hs0 _ hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
            have hnr : isRoot = false := hcond.2
            have hspos : 0 < a + b := by
              have hne : a + b ≠ 0 := fun h0 => hs0 (beq_iff_eq.mpr h0)
              omega
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
            subst hcl
            rw [evalClause_iff]
            by_cases hca : cL < a
            · have hapos : 0 < a := by omega
              have hane : (a == 0) = false := by cases a <;> simp_all
              refine ⟨flipLit (outsL.getD (a - 1) 0), ?_, ?_⟩
              · apply List.mem_append_left; apply List.mem_append_left; simp [hane]
              · rw [evalLit_flipLit, hagree_outsL (a - 1) (by omega)]
                have : ¬ (a - 1 < cL) := by omega
                simp [this]
            · by_cases hcb : cR < b
              · have hbpos : 0 < b := by omega
                have hbne : (b == 0) = false := by cases b <;> simp_all
                refine ⟨flipLit (outsR.getD (b - 1) 0), ?_, ?_⟩
                · apply List.mem_append_left; apply List.mem_append_right; simp [hbne]
                · rw [evalLit_flipLit, hagree_outsR (b - 1) (by omega)]
                  have : ¬ (b - 1 < cR) := by omega
                  simp [this]
              · refine ⟨outs.getD (a + b - 1) 0, ?_, ?_⟩
                · apply List.mem_append_right; exact List.mem_cons_self
                · have hlenO : outs.length = m := by dsimp [outs]; simp [hnr]
                  have hidx : a + b - 1 < m := by omega
                  have hget : outs.getD (a + b - 1) 0 = posLit (nv2 + (a + b - 1)) := by
                    dsimp [outs]
                    simp only [hnr, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
                      List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
                  rw [hget, evalLit_posLit]
                  dsimp [α']
                  have h1 : nv2 ≤ nv2 + (a + b - 1) := by omega
                  have h2 : nv2 + (a + b - 1) < nv2 + m := by omega
                  have h3 : a + b - 1 < cL + cR := by omega
                  simp [hnr, h1, h2, h3]
          · simp at hcl
    refine ⟨α', ?_, ?_, ?_⟩
    · intro v hv
      unfold totEncode at hv
      dsimp only at hv
      have hα2 : α2 v = α v := by
        rcases hv with hlt | hge
        · exact (hagree2 v (Or.inl (by omega))).trans (hagree1 v (Or.inl hlt))
        · have hge2 : nv2 ≤ v := by cases isRoot <;> simp at hge <;> omega
          have hge1 : (totEncode l k false nv).nextVar ≤ v := by omega
          exact (hagree2 v (Or.inr hge2)).trans (hagree1 v (Or.inr hge1))
      dsimp [α']
      rcases hv with hlt | hge
      · have : ¬ (nv2 ≤ v) := by omega
        simp [this, hα2]
      · cases isRoot with
        | true => simp [hα2]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hge
          change nv2 + m ≤ v at hge
          have : ¬ (v < nv2 + m) := by omega
          simp [this, hα2]
    · unfold totEncode
      dsimp only
      rw [evalCNF_append, evalCNF_append, hclL', hclR', hclM']
      rfl
    · intro hnr
      refine ⟨Or.inl ?_, ?_⟩
      · unfold totEncode
        simp only [hnr, Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range]
        have hlLen := (houts1 rfl).1
        have hrLen := (houts2 rfl).1
        simp only [ttreeLeaves, List.length_append]
        have ha : outsL.length = min (ttreeLeaves l).length k ∨ (ttreeLeaves l).length = 1 ∧ outsL.length = 1 := hlLen
        have hb : outsR.length = min (ttreeLeaves r).length k ∨ (ttreeLeaves r).length = 1 ∧ outsR.length = 1 := hrLen
        rcases ha with ha | ⟨ha1, ha2⟩ <;> rcases hb with hb | ⟨hb1, hb2⟩ <;> omega
      · intro j hj
        unfold totEncode at hj ⊢
        simp only [hnr, Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range] at hj ⊢
        change j < m at hj
        have hget : ((List.range m).map fun i => posLit (nv2 + i)).getD j 0 = posLit (nv2 + j) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
            Option.map_some, Option.getD_some]
        rw [hget, evalLit_posLit]
        dsimp [α']
        have h1 : nv2 ≤ nv2 + j := by omega
        have h2 : nv2 + j < nv2 + m := by omega
        have hsub : nv2 + j - nv2 = j := by omega
        rw [hcEq]
        simp only [hnr, Bool.not_false, Bool.true_and, h1, h2, decide_true, ↓reduceIte, hsub]
        rfl

/-! ## 2. Witness-Driven O(N) 4-AP Clauses & `N_8` Totalizer CNF Builder -/

/-- Fast O(1)-per-clause 4-AP clause builder from a list of `(start, step)` witness pairs.
    Zero O(N²) deduplication in the kernel (`448` pairs instead of `4,096` scans + `400K` comparisons!). -/
def ap4ClausesOfWits (G : FinGroup 64) (wits : List (Nat × Nat)) : List Clause :=
  wits.flatMap fun p =>
    let t0 : Fin 64 := ⟨p.1 % 64, Nat.mod_lt _ (by decide)⟩
    let g  : Fin 64 := ⟨p.2 % 64, Nat.mod_lt _ (by decide)⟩
    let t1 := G.mul t0 g
    let t2 := G.mul t1 g
    let t3 := G.mul t2 g
    if (t0 != t1) && (t0 != t2) && (t0 != t3) &&
       (t1 != t2) && (t1 != t3) && (t2 != t3) then
      [[negLit t0.val, negLit t1.val, negLit t2.val, negLit t3.val]]
    else []

theorem evalCNF_ap4ClausesOfWits (G : FinGroup 64) (wits : List (Nat × Nat))
    {S : Fin 64 → Bool} (hfree : G.AP4Free S)
    {α' : Nat → Bool} (hagree : ∀ i : Fin 64, α' i.val = S i) :
    evalCNF α' (ap4ClausesOfWits G wits) = true := by
  rw [evalCNF_iff]
  intro c hc
  obtain ⟨p, _, hcl⟩ := List.mem_flatMap.mp hc
  dsimp only at hcl
  split at hcl
  · rename_i hcond
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    subst hcl
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d12⟩, d13⟩, d23⟩
    let t0 : Fin 64 := ⟨p.1 % 64, Nat.mod_lt _ (by decide)⟩
    let g  : Fin 64 := ⟨p.2 % 64, Nat.mod_lt _ (by decide)⟩
    let t1 := G.mul t0 g; let t2 := G.mul t1 g; let t3 := G.mul t2 g
    rw [evalClause_iff]
    cases hs0 : S t0 with
    | false =>
      refine ⟨negLit t0.val, by simp [t0], ?_⟩
      rw [evalLit_negLit, hagree t0, hs0]; rfl
    | true =>
      cases hs1 : S t1 with
      | false =>
        refine ⟨negLit t1.val, by simp [t0, g, t1], ?_⟩
        rw [evalLit_negLit, hagree t1, hs1]; rfl
      | true =>
        cases hs2 : S t2 with
        | false =>
          refine ⟨negLit t2.val, by simp [t0, g, t1, t2], ?_⟩
          rw [evalLit_negLit, hagree t2, hs2]; rfl
        | true =>
          cases hs3 : S t3 with
          | false =>
            refine ⟨negLit t3.val, by simp [t0, g, t1, t2, t3], ?_⟩
            rw [evalLit_negLit, hagree t3, hs3]; rfl
          | true =>
            exact (hfree ⟨t0, g, hs0, hs1, hs2, hs3, d01, d02, d03, d12, d13, d23⟩).elim
  · simp at hcl

/-- The 8 elements of `{0, 2}^3` in `16*x + 4*y + z` encoding. -/
def n8Elems : List (Fin 64) :=
  [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩,
   ⟨32, by decide⟩, ⟨34, by decide⟩, ⟨40, by decide⟩, ⟨42, by decide⟩]

/-- The 8 coset representatives `{0, 1}^3` in `16*x + 4*y + z` encoding. -/
def n8Reps : List (Fin 64) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
   ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩]

/-- The 56 free variable indices `[0..63] \ N_8`. -/
def free56Vars : List Nat :=
  (List.range 64).filter fun i => !(n8Elems.any fun x => x.val == i)

/-- Pre-built balanced binary tree over the 56 negated free literals. -/
def free56Tree : TTree := buildTTree 10 (free56Vars.map negLit)

/-- Popcount of the low 8 bits of `m`. -/
def popcount8 (m : Nat) : Nat :=
  ((List.range 8).filter fun i => m.testBit i).length

/-- Unit clauses fixing the 8 elements of `N_8` according to bitmask `mask`. -/
def n8UnitClauses (mask : Nat) : List Clause :=
  (List.range 8).map fun i =>
    let v := (n8Elems.getD i ⟨0, by decide⟩).val
    [if mask.testBit i then posLit v else negLit v]

/-- Compact Totalizer + Witness-Driven 4-AP CNF for a 4-AP-free subset of `G` matching `mask` on `N_8`
    with total size `≥ target` (only `nv ≈ 328..336` variables and `~1,500` initial clauses!). -/
def groupN8CNF (G : FinGroup 64) (ap4Wits : List (Nat × Nat)) (target mask : Nat) : List Clause :=
  let cap := 56 - (target - popcount8 mask)
  ap4ClausesOfWits G ap4Wits ++ n8UnitClauses mask ++ (totEncode free56Tree cap true 64).clauses

/-! ## 3. Computable Checks & Master Orbit-Reduction Soundness Theorem -/

def checkNodupFin64 : List (Fin 64) → Bool
  | [] => true
  | a :: as => !(as.any fun x => x == a) && checkNodupFin64 as

theorem nodup_of_checkNodupFin64 : ∀ l : List (Fin 64), checkNodupFin64 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    unfold checkNodupFin64 at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_of_checkNodupFin64 as h.2⟩
    have hany : (as.any fun x => x == a) = true :=
      List.any_eq_true.mpr ⟨a, hm, beq_self_eq_true a⟩
    rw [h.1] at hany; cases hany

def checkN8Partition (G : FinGroup 64) : Bool :=
  let all := n8Reps.flatMap fun r => n8Elems.map (G.mul r)
  (all.length == 64) && checkNodupFin64 all

def checkAut (G : FinGroup 64) (f : Fin 64 → Fin 64) : Bool :=
  (List.finRange 64).all (fun a =>
    (List.finRange 64).all (fun b => f (G.mul a b) == G.mul (f a) (f b))) &&
  checkNodupFin64 ((List.finRange 64).map f)

def findN8Idx (x : Fin 64) : Option Nat :=
  (List.range 8).find? fun j => (n8Elems.getD j ⟨0, by decide⟩) == x

def checkOrbitCover (G : FinGroup 64) (auts : List (Fin 64 → Fin 64)) (orbs : List Nat)
    (omap : Nat → Nat × Nat × Nat) : Bool :=
  (List.range 256).all fun m =>
    if popcount8 m < 5 then true
    else
      let (ai, ti, orb) := omap m
      if h : ai < auts.length then
        let f := auts[ai]
        (ti < 8) && (orbs.elem orb) &&
        (List.range 8).all fun i =>
          let x := n8Elems.getD i ⟨0, by decide⟩
          let t := n8Elems.getD ti ⟨0, by decide⟩
          let img := G.mul t (f x)
          match findN8Idx img with
          | some j => (m.testBit j) == (orb.testBit i)
          | none => false
      else false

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

private theorem sum_filter_flatMap {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ l : List α, ((l.flatMap f).filter p).length = (l.map fun a => ((f a).filter p).length).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem exists_ge_of_sum_gt {α : Type} (f : α → Nat) (k : Nat) :
    ∀ l : List α, l.length * k < (l.map f).sum → ∃ a ∈ l, k < f a := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a as ih =>
    intro h
    simp only [List.length_cons, List.map_cons, List.sum_cons] at h
    by_cases ha : k < f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have hrest : as.length * k < (as.map f).sum := by
        have hm : (as.length + 1) * k = as.length * k + k := Nat.succ_mul as.length k
        omega
      obtain ⟨b, hb, hfb⟩ := ih hrest
      exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩

def n8Mask (S : Fin 64 → Bool) : Nat :=
  (List.range 8).foldl (fun acc i => if S (n8Elems.getD i ⟨0, by decide⟩) then acc ||| (1 <<< i) else acc) 0

private theorem testBit_one_shift_eq (k i : Nat) :
    ((1 : Nat) <<< k).testBit i = decide (k = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : k ≤ i
  · by_cases heq : k = i
    · subst heq; simp
    · cases h : i - k with
      | zero => omega
      | succ m =>
        have h1 : (1 : Nat).testBit (m + 1) = false := by simp [Nat.testBit_succ]
        simp [hle, heq, h1]
  · have hne : k ≠ i := by omega
    simp [hle, hne]

private theorem n8Mask_lt_256 (S : Fin 64 → Bool) : n8Mask S < 256 := by
  have haux : ∀ (l : List Nat) (acc : Nat), acc < 256 → (∀ i ∈ l, i < 8) →
      (l.foldl (fun a i => if S (n8Elems.getD i ⟨0, by decide⟩) then a ||| (1 <<< i) else a) acc) < 256 := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons j js ih =>
      intro acc hacc hlt
      simp only [List.foldl_cons]
      apply ih
      · cases S (n8Elems.getD j ⟨0, by decide⟩)
        · exact hacc
        · have hj : j < 8 := hlt j List.mem_cons_self
          have h1 : (1 <<< j) < 2 ^ 8 := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            exact Nat.pow_lt_pow_right (by decide) hj
          exact Nat.or_lt_two_pow (n := 8) hacc h1
      · intro i hi; exact hlt i (List.mem_cons_of_mem j hi)
  exact haux (List.range 8) 0 (by decide) (fun i hi => List.mem_range.mp hi)

private theorem n8Mask_testBit (S : Fin 64 → Bool) (i : Nat) (hi : i < 8) :
    (n8Mask S).testBit i = S (n8Elems.getD i ⟨0, by decide⟩) := by
  have haux2 : ∀ (l : List Nat) (acc : Nat), l.Nodup → (i ∈ l → acc.testBit i = false) →
      (l.foldl (fun a j => if S (n8Elems.getD j ⟨0, by decide⟩) then a ||| (1 <<< j) else a) acc).testBit i =
      if i ∈ l then S (n8Elems.getD i ⟨0, by decide⟩) else acc.testBit i := by
    intro l
    induction l with
    | nil => intro acc _ _; simp
    | cons j js ih =>
      intro acc hnd h0
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      by_cases hij : i ∈ js
      · have hne : j ≠ i := fun h => hnd.1 (h ▸ hij)
        have h0' : (if S (n8Elems.getD j ⟨0, by decide⟩) = true then acc ||| 1 <<< j else acc).testBit i = false := by
          have ha0 := h0 (List.mem_cons_of_mem j hij)
          cases S (n8Elems.getD j ⟨0, by decide⟩)
          · exact ha0
          · simp only [↓reduceIte]; rw [Nat.testBit_or, testBit_one_shift_eq, ha0]; simp [hne]
        rw [ih _ hnd.2 (fun _ => h0')]
        have hmem : i ∈ j :: js := List.mem_cons_of_mem j hij
        simp [hij, hmem]
      · rw [ih _ hnd.2 (fun hm => (hij hm).elim)]
        by_cases heq : i = j
        · subst heq
          have ha0 := h0 List.mem_cons_self
          have hmem : i ∈ i :: js := List.mem_cons_self
          simp only [hij, hmem, ↓reduceIte]
          cases hs : S (n8Elems.getD i ⟨0, by decide⟩)
          · simp [ha0]
          · simp only [↓reduceIte]; rw [Nat.testBit_or, testBit_one_shift_eq]; simp
        · have hmem : ¬ (i ∈ j :: js) := by simp [List.mem_cons, heq, hij]
          have hne : j ≠ i := Ne.symm heq
          simp only [hij, hmem, ↓reduceIte]
          cases S (n8Elems.getD j ⟨0, by decide⟩)
          · rfl
          · simp only [↓reduceIte]; rw [Nat.testBit_or, testBit_one_shift_eq]; simp [hne]
  have h := haux2 (List.range 8) 0 List.nodup_range (fun _ => Nat.zero_testBit i)
  have hm : i ∈ List.range 8 := List.mem_range.mpr hi
  simpa [n8Mask, hm] using h

private theorem popcount8_n8Mask (S : Fin 64 → Bool) :
    popcount8 (n8Mask S) = (n8Elems.filter S).length := by
  unfold popcount8
  have hcongr : (List.range 8).filter (fun i => (n8Mask S).testBit i) =
      (List.range 8).filter (fun i => S (n8Elems.getD i ⟨0, by decide⟩)) := by
    apply List.filter_congr
    intro i hi
    exact n8Mask_testBit S i (List.mem_range.mp hi)
  rw [hcongr]
  have hmap : n8Elems = (List.range 8).map (fun i => n8Elems.getD i ⟨0, by decide⟩) := by decide
  conv => rhs; rw [hmap]
  rw [List.filter_map, List.length_map]
  rfl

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
        refine ⟨fun hm => ?_, ih hnd'.2⟩
        obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
        exact hnd'.1 (G.mul_left_cancel hab ▸ hb)
    exact rec_nd _ (List.nodup_finRange 64)
  have hperm := perm_finRange64_of_nodup_len hnd (by simp)
  have hfl := (hperm.filter S).length_eq
  rw [List.filter_map, List.length_map] at hfl
  exact hfl

private theorem subsetCard_split_n8_free56 (S : Fin 64 → Bool) :
    (n8Elems.filter S).length + countTrueVars (fun v => if h : v < 64 then S ⟨v, h⟩ else false) free56Vars =
      subsetCard S := by
  let α : Nat → Bool := fun v => if h : v < 64 then S ⟨v, h⟩ else false
  have h1 : (n8Elems.filter S).length = countTrueVars α (n8Elems.map Fin.val) := by
    unfold countTrueVars
    rw [List.filter_map, List.length_map]
    congr 1
  rw [h1]
  have hperm : (n8Elems.map Fin.val ++ free56Vars).Perm (List.range 64) := by
    have hnd : (n8Elems.map Fin.val ++ free56Vars).Nodup := by decide
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro x
    have hmem : ∀ y : Nat, y ∈ (n8Elems.map Fin.val ++ free56Vars) ↔ y < 64 := by
      intro y
      by_cases hy : y < 64
      · have hAll : ((List.range 64).all fun z => (n8Elems.map Fin.val ++ free56Vars).elem z) = true := by decide
        have he := List.all_eq_true.mp hAll y (List.mem_range.mpr hy)
        exact ⟨fun _ => hy, fun _ => List.mem_of_elem_eq_true he⟩
      · constructor
        · intro hm
          have hlt : ((n8Elems.map Fin.val ++ free56Vars).all fun z => decide (z < 64)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp hlt y hm)
        · intro hlt; exact (hy hlt).elim
    rw [hmem, List.mem_range]
  unfold countTrueVars
  rw [← List.length_append, ← List.filter_append, (hperm.filter α).length_eq]
  have hr : List.range 64 = (List.finRange 64).map Fin.val := by decide
  rw [hr, List.filter_map, List.length_map]
  unfold subsetCard
  congr 1

private theorem countTrueLits_neg_add_pos (α : Nat → Bool) (vs : List Nat) :
    countTrueLits α (vs.map negLit) + countTrueVars α vs = vs.length := by
  unfold countTrueLits countTrueVars
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.filter_cons, evalLit_negLit, List.length_cons]
    cases α v <;> simp <;> omega

/-- Single-orbit Totalizer+Witness-4AP LRAT soundness. -/
theorem n8_orbit_lrat_sound (G : FinGroup 64) (ap4Wits : List (Nat × Nat))
    (target orb numVars : Nat) (steps : List LRATStep)
    (hchk : checkLRAT numVars (groupN8CNF G ap4Wits target orb) steps = true)
    (S : Fin 64 → Bool) (hfree : G.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = orb.testBit i) :
    subsetCard S < target := by
  by_cases hlt : subsetCard S < target
  · exact hlt
  · exfalso
    let α : Nat → Bool := fun v => if h : v < 64 then S ⟨v, h⟩ else false
    have hn8card : (n8Elems.filter S).length = popcount8 orb := by
      have hm : n8Mask S = orb % (2 ^ 8) := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < 8
        · rw [n8Mask_testBit S i hi, hmatch i hi, Nat.testBit_mod_two_pow]; simp [hi]
        · have hlt1 := n8Mask_lt_256 S
          have hge : 256 ≤ 2 ^ i := by
            calc 256 = 2 ^ 8 := rfl
                 _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_mod_two_pow]; simp [hi]
      rw [← popcount8_n8Mask, hm]
      unfold popcount8
      congr 1
      apply List.filter_congr
      intro i hi
      rw [Nat.testBit_mod_two_pow]; simp [List.mem_range.mp hi]
    have hsplit : (n8Elems.filter S).length + countTrueVars α free56Vars = subsetCard S :=
      subsetCard_split_n8_free56 S
    have hleavesEq : ttreeLeaves free56Tree = free56Vars.map negLit := by decide
    have hlen56 : free56Vars.length = 56 := by decide
    have hnegSum := countTrueLits_neg_add_pos α free56Vars
    have hcap : countTrueLits α (ttreeLeaves free56Tree) ≤ 56 - (target - popcount8 orb) := by
      rw [hleavesEq]; omega
    have hleavesLt : ∀ l ∈ ttreeLeaves free56Tree, litVar l < 64 := by
      have hall : ((ttreeLeaves free56Tree).all fun l => decide (litVar l < 64)) = true := by decide
      intro l hl; exact of_decide_eq_true (List.all_eq_true.mp hall l hl)
    obtain ⟨α', hagree, htot, _⟩ :=
      totEncode_extend free56Tree (56 - (target - popcount8 orb)) α true 64 hcap hleavesLt
    have hagree64 : ∀ i : Fin 64, α' i.val = S i := fun i => by
      rw [hagree i.val (Or.inl i.isLt)]; dsimp [α]; simp [i.isLt]
    have hap : evalCNF α' (ap4ClausesOfWits G ap4Wits) = true :=
      evalCNF_ap4ClausesOfWits G ap4Wits hfree hagree64
    have hunit : evalCNF α' (n8UnitClauses orb) = true := by
      rw [evalCNF_iff]
      intro c hc
      unfold n8UnitClauses at hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hi8 : i < 8 := List.mem_range.mp hi
      rw [evalClause_iff]
      refine ⟨if orb.testBit i then posLit (n8Elems.getD i ⟨0, by decide⟩).val
              else negLit (n8Elems.getD i ⟨0, by decide⟩).val, List.mem_cons_self, ?_⟩
      have hv := hagree64 (n8Elems.getD i ⟨0, by decide⟩)
      have hm := hmatch i hi8
      cases hb : orb.testBit i
      · simp only [Bool.false_eq_true, ↓reduceIte, evalLit_negLit, hv, hm, hb]; rfl
      · simp only [↓reduceIte, evalLit_posLit, hv, hm, hb]
    have hsat : evalCNF α' (groupN8CNF G ap4Wits target orb) = true := by
      unfold groupN8CNF
      rw [evalCNF_append, evalCNF_append, hap, hunit, htot]
      rfl
    exact lrat_unsat_sound numVars (groupN8CNF G ap4Wits target orb) steps hchk α' hsat

/-- **Master `N_8`-Orbit Totalizer+LRAT Upper-Bound Soundness Theorem**. -/
theorem upperBound_of_n8_orbits (G : FinGroup 64) (ap4Wits : List (Nat × Nat))
    (target : Nat) (ht : 33 ≤ target)
    (auts : List (Fin 64 → Fin 64)) (orbs : List Nat) (omap : Nat → Nat × Nat × Nat)
    (hpart : checkN8Partition G = true)
    (hauts : auts.all (checkAut G) = true)
    (hcov : checkOrbitCover G auts orbs omap = true)
    (hrefute : ∀ orb ∈ orbs, ∃ numVars steps, checkLRAT numVars (groupN8CNF G ap4Wits target orb) steps = true) :
    G.UpperBound (target - 1) := by
  intro S hfree
  by_cases hle : subsetCard S ≤ target - 1
  · exact hle
  · exfalso
    have hge : target ≤ subsetCard S := by omega
    unfold checkN8Partition at hpart
    simp only [Bool.and_eq_true, beq_iff_eq] at hpart
    have hperm := perm_finRange64_of_nodup_len (nodup_of_checkNodupFin64 _ hpart.2) hpart.1
    have hsum : (n8Reps.map fun r => ((n8Elems.map (G.mul r)).filter S).length).sum = subsetCard S := by
      rw [← sum_filter_flatMap S (fun r => n8Elems.map (G.mul r)) n8Reps]
      unfold subsetCard
      exact (hperm.filter S).length_eq
    have hlen8 : n8Reps.length = 8 := rfl
    have hgt32 : n8Reps.length * 4 < (n8Reps.map fun r => ((n8Elems.map (G.mul r)).filter S).length).sum := by
      rw [hlen8, hsum]; omega
    obtain ⟨r, _, hrgt⟩ := exists_ge_of_sum_gt (fun r => ((n8Elems.map (G.mul r)).filter S).length) 4 n8Reps hgt32
    let S' : Fin 64 → Bool := fun x => S (G.mul r x)
    have hfree' : G.AP4Free S' := leftMul_ap4 G r hfree
    have hcard' : subsetCard S' = subsetCard S := subsetCard_leftMul64 G r S
    have hpop5 : 5 ≤ popcount8 (n8Mask S') := by
      rw [popcount8_n8Mask]
      have heq : (n8Elems.filter S').length = ((n8Elems.map (G.mul r)).filter S).length := by
        rw [List.filter_map, List.length_map]; rfl
      omega
    let m := n8Mask S'
    have hm256 : m < 256 := n8Mask_lt_256 S'
    unfold checkOrbitCover at hcov
    have hmc := List.all_eq_true.mp hcov m (List.mem_range.mpr hm256)
    have hnlt5 : ¬ popcount8 m < 5 := by dsimp [m]; omega
    simp only [hnlt5, ↓reduceIte] at hmc
    rcases homap : omap m with ⟨ai, ti, orb⟩
    rw [homap] at hmc
    dsimp only at hmc
    split at hmc
    · rename_i hai
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmc
      rcases hmc with ⟨⟨_, horbMem⟩, hbits⟩
      let f := auts[ai]
      let t := n8Elems.getD ti ⟨0, by decide⟩
      have hfAut : checkAut G f = true :=
        List.all_eq_true.mp hauts f (List.getElem_mem hai)
      let S_t : Fin 64 → Bool := fun y => S' (G.mul t y)
      let S'' : Fin 64 → Bool := fun x => S_t (f x)
      have hfree_t : G.AP4Free S_t := leftMul_ap4 G t hfree'
      have hfree'' : G.AP4Free S'' := aut_ap4_transfer G f hfAut hfree_t
      have hcard'' : subsetCard S'' = subsetCard S := by
        rw [subsetCard_comp_aut G f hfAut S_t, subsetCard_leftMul64 G t S', hcard']
      have hmatch : ∀ i < 8, S'' (n8Elems.getD i ⟨0, by decide⟩) = orb.testBit i := by
        intro i hi
        have hbi := hbits i (List.mem_range.mpr hi)
        cases hfind : findN8Idx (G.mul t (f (n8Elems.getD i ⟨0, by decide⟩))) with
        | none => rw [hfind] at hbi; cases hbi
        | some j =>
          rw [hfind] at hbi
          have hjeq := beq_iff_eq.mp hbi
          unfold findN8Idx at hfind
          have hj8 : j < 8 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hpred := List.find?_some hfind
          have heqImg : G.mul t (f (n8Elems.getD i ⟨0, by decide⟩)) = n8Elems.getD j ⟨0, by decide⟩ :=
            (beq_iff_eq.mp hpred).symm
          change S' (G.mul t (f (n8Elems.getD i ⟨0, by decide⟩))) = orb.testBit i
          rw [heqImg, ← n8Mask_testBit S' j hj8]
          exact hjeq
      obtain ⟨numVars, steps, hchk⟩ := hrefute orb (List.mem_of_elem_eq_true horbMem)
      have hlt := n8_orbit_lrat_sound G ap4Wits target orb numVars steps hchk S'' hfree'' hmatch
      omega
    · cases hmc

/-! ## 4. Order-Spectrum & O(1)-Trie Unordered 4-AP Hyperedge Invariants -/

def elemOrder64 (G : FinGroup 64) (g : Fin 64) : Nat :=
  let rec go : Nat → Fin 64 → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, cur, acc =>
      if cur == G.one then acc else go fuel (G.mul cur g) (acc + 1)
  go 64 g 1

/-- Order spectrum `(#ord1, #ord2, #ord4, #ord8)` for order-64 groups of exponent ≤ 8. -/
def orderSpectrum64 (G : FinGroup 64) : Nat × Nat × Nat × Nat :=
  let c := fun d => ((List.finRange 64).filter fun g => elemOrder64 G g == d).length
  (c 1, c 2, c 4, c 8)

/-- Pack 4 elements in `[0, 64)` sorted into a unique 24-bit key `< 8^8 = 16,777,216`. -/
private def packSorted4 (a b c d : Nat) : Nat :=
  let (a1, b1) := if a ≤ b then (a, b) else (b, a)
  let (c1, d1) := if c ≤ d then (c, d) else (d, c)
  let (a2, c2) := if a1 ≤ c1 then (a1, c1) else (c1, a1)
  let (b2, d2) := if b1 ≤ d1 then (b1, d1) else (d1, b1)
  let (b3, c3) := if b2 ≤ c2 then (b2, c2) else (c2, b2)
  a2 * 262144 + b3 * 4096 + c3 * 64 + d2

/-- Exact count of unique unordered 4-AP hyperedges of `G` using O(1) `CTree8` trie dedup. -/
def countUnorderedAP4 (G : FinGroup 64) : Nat :=
  let step := fun (st : CTree8 × Nat) (a : Fin 64) =>
    (List.finRange 64).foldl (fun (acc : CTree8 × Nat) (g : Fin 64) =>
      let t0 := a
      let t1 := G.mul t0 g
      let t2 := G.mul t1 g
      let t3 := G.mul t2 g
      if (t0 != t1) && (t0 != t2) && (t0 != t3) &&
         (t1 != t2) && (t1 != t3) && (t2 != t3) then
        let key := packSorted4 t0.val t1.val t2.val t3.val
        match acc.1.get key with
        | some _ => acc
        | none => (acc.1.set key (some 1), acc.2 + 1)
      else acc) st
  ((List.finRange 64).foldl step (.empty, 0)).2


/-! ## 5. Arbitrary-Bit Splitting Extension for Bounded-Size Parallel LRAT Shards -/

/-- Extra unit clauses fixing arbitrary free elements (v, b) for bit-split LRAT shards. -/
def extraUnitClauses (extras : List (Nat × Bool)) : List Clause :=
  extras.map fun p => [if p.2 then posLit (p.1 % 64) else negLit (p.1 % 64)]

/-- Extended N_8 CNF with arbitrary extra unit assumptions xtras. -/
def groupN8CNFExt (G : FinGroup 64) (ap4Wits : List (Nat × Nat))
    (target mask : Nat) (extras : List (Nat × Bool)) : List Clause :=
  let cap := 56 - (target - popcount8 mask)
  ap4ClausesOfWits G ap4Wits ++ n8UnitClauses mask ++ extraUnitClauses extras ++ (totEncode free56Tree cap true 64).clauses

/-- Single-leaf soundness for bit-split N_8 LRAT refutations. -/
theorem n8_orbit_lrat_sound_ext (G : FinGroup 64) (ap4Wits : List (Nat × Nat))
    (target orb : Nat) (extras : List (Nat × Bool)) (numVars : Nat) (steps : List LRATStep)
    (hchk : checkLRAT numVars (groupN8CNFExt G ap4Wits target orb extras) steps = true)
    (S : Fin 64 → Bool) (hfree : G.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = orb.testBit i)
    (hextras : ∀ p ∈ extras, S ⟨p.1 % 64, Nat.mod_lt _ (by decide)⟩ = p.2) :
    subsetCard S < target := by
  by_cases hlt : subsetCard S < target
  · exact hlt
  · exfalso
    let α : Nat → Bool := fun v => if h : v < 64 then S ⟨v, h⟩ else false
    have hn8card : (n8Elems.filter S).length = popcount8 orb := by
      have hm : n8Mask S = orb % (2 ^ 8) := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < 8
        · rw [n8Mask_testBit S i hi, hmatch i hi, Nat.testBit_mod_two_pow]; simp [hi]
        · have hlt1 := n8Mask_lt_256 S
          have hge : 256 ≤ 2 ^ i := by
            calc 256 = 2 ^ 8 := rfl
                 _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_mod_two_pow]; simp [hi]
      rw [← popcount8_n8Mask, hm]
      unfold popcount8
      congr 1
      apply List.filter_congr
      intro i hi
      rw [Nat.testBit_mod_two_pow]; simp [List.mem_range.mp hi]
    have hsplit : (n8Elems.filter S).length + countTrueVars α free56Vars = subsetCard S :=
      subsetCard_split_n8_free56 S
    have hleavesEq : ttreeLeaves free56Tree = free56Vars.map negLit := by decide
    have hlen56 : free56Vars.length = 56 := by decide
    have hnegSum := countTrueLits_neg_add_pos α free56Vars
    have hcap : countTrueLits α (ttreeLeaves free56Tree) ≤ 56 - (target - popcount8 orb) := by
      rw [hleavesEq]; omega
    have hleavesLt : ∀ l ∈ ttreeLeaves free56Tree, litVar l < 64 := by
      have hall : ((ttreeLeaves free56Tree).all fun l => decide (litVar l < 64)) = true := by decide
      intro l hl; exact of_decide_eq_true (List.all_eq_true.mp hall l hl)
    obtain ⟨α', hagree, htot, _⟩ :=
      totEncode_extend free56Tree (56 - (target - popcount8 orb)) α true 64 hcap hleavesLt
    have hagree64 : ∀ i : Fin 64, α' i.val = S i := fun i => by
      rw [hagree i.val (Or.inl i.isLt)]; dsimp [α]; simp [i.isLt]
    have hap : evalCNF α' (ap4ClausesOfWits G ap4Wits) = true :=
      evalCNF_ap4ClausesOfWits G ap4Wits hfree hagree64
    have hunit : evalCNF α' (n8UnitClauses orb) = true := by
      rw [evalCNF_iff]
      intro c hc
      unfold n8UnitClauses at hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hi8 : i < 8 := List.mem_range.mp hi
      rw [evalClause_iff]
      refine ⟨if orb.testBit i then posLit (n8Elems.getD i ⟨0, by decide⟩).val
              else negLit (n8Elems.getD i ⟨0, by decide⟩).val, List.mem_cons_self, ?_⟩
      have hv := hagree64 (n8Elems.getD i ⟨0, by decide⟩)
      have hm := hmatch i hi8
      cases hb : orb.testBit i
      · simp only [Bool.false_eq_true, ↓reduceIte, evalLit_negLit, hv, hm, hb]; rfl
      · simp only [↓reduceIte, evalLit_posLit, hv, hm, hb]
    have hex : evalCNF α' (extraUnitClauses extras) = true := by
      rw [evalCNF_iff]
      intro c hc
      unfold extraUnitClauses at hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      rw [evalClause_iff]
      refine ⟨if p.2 then posLit (p.1 % 64) else negLit (p.1 % 64), List.mem_cons_self, ?_⟩
      have hv : α' (p.1 % 64) = S ⟨p.1 % 64, Nat.mod_lt _ (by decide)⟩ := hagree64 ⟨p.1 % 64, Nat.mod_lt _ (by decide)⟩
      have hm := hextras p hp
      cases hb : p.2
      · simp only [Bool.false_eq_true, ↓reduceIte, evalLit_negLit, hv, hm, hb]; rfl
      · simp only [↓reduceIte, evalLit_posLit, hv, hm, hb]
    have hsat : evalCNF α' (groupN8CNFExt G ap4Wits target orb extras) = true := by
      unfold groupN8CNFExt
      rw [evalCNF_append, evalCNF_append, evalCNF_append, hap, hunit, hex, htot]
      rfl
    exact lrat_unsat_sound numVars (groupN8CNFExt G ap4Wits target orb extras) steps hchk α' hsat

/-- General N_8-orbit master upper-bound theorem accepting any per-orbit refutation proof
    (including bit-split LRAT trees). -/
theorem upperBound_of_n8_orbits_gen (G : FinGroup 64)
    (target : Nat) (ht : 33 ≤ target)
    (auts : List (Fin 64 → Fin 64)) (orbs : List Nat) (omap : Nat → Nat × Nat × Nat)
    (hpart : checkN8Partition G = true)
    (hauts : auts.all (checkAut G) = true)
    (hcov : checkOrbitCover G auts orbs omap = true)
    (hrefute : ∀ orb ∈ orbs, ∀ S : Fin 64 → Bool, G.AP4Free S →
      (∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = orb.testBit i) → subsetCard S < target) :
    G.UpperBound (target - 1) := by
  intro S hfree
  by_cases hle : subsetCard S ≤ target - 1
  · exact hle
  · exfalso
    have hge : target ≤ subsetCard S := by omega
    unfold checkN8Partition at hpart
    simp only [Bool.and_eq_true, beq_iff_eq] at hpart
    have hperm := perm_finRange64_of_nodup_len (nodup_of_checkNodupFin64 _ hpart.2) hpart.1
    have hsum : (n8Reps.map fun r => ((n8Elems.map (G.mul r)).filter S).length).sum = subsetCard S := by
      rw [← sum_filter_flatMap S (fun r => n8Elems.map (G.mul r)) n8Reps]
      unfold subsetCard
      exact (hperm.filter S).length_eq
    have hlen8 : n8Reps.length = 8 := rfl
    have hgt32 : n8Reps.length * 4 < (n8Reps.map fun r => ((n8Elems.map (G.mul r)).filter S).length).sum := by
      rw [hlen8, hsum]; omega
    obtain ⟨r, _, hrgt⟩ := exists_ge_of_sum_gt (fun r => ((n8Elems.map (G.mul r)).filter S).length) 4 n8Reps hgt32
    let S' : Fin 64 → Bool := fun x => S (G.mul r x)
    have hfree' : G.AP4Free S' := leftMul_ap4 G r hfree
    have hcard' : subsetCard S' = subsetCard S := subsetCard_leftMul64 G r S
    have hpop5 : 5 ≤ popcount8 (n8Mask S') := by
      rw [popcount8_n8Mask]
      have heq : (n8Elems.filter S').length = ((n8Elems.map (G.mul r)).filter S).length := by
        rw [List.filter_map, List.length_map]; rfl
      omega
    let m := n8Mask S'
    have hm256 : m < 256 := n8Mask_lt_256 S'
    unfold checkOrbitCover at hcov
    have hmc := List.all_eq_true.mp hcov m (List.mem_range.mpr hm256)
    have hnlt5 : ¬ popcount8 m < 5 := by dsimp [m]; omega
    simp only [hnlt5, ↓reduceIte] at hmc
    rcases homap : omap m with ⟨ai, ti, orb⟩
    rw [homap] at hmc
    dsimp only at hmc
    split at hmc
    · rename_i hai
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmc
      rcases hmc with ⟨⟨_, horbMem⟩, hbits⟩
      let f := auts[ai]
      let t := n8Elems.getD ti ⟨0, by decide⟩
      have hfAut : checkAut G f = true :=
        List.all_eq_true.mp hauts f (List.getElem_mem hai)
      let S_t : Fin 64 → Bool := fun y => S' (G.mul t y)
      let S'' : Fin 64 → Bool := fun x => S_t (f x)
      have hfree_t : G.AP4Free S_t := leftMul_ap4 G t hfree'
      have hfree'' : G.AP4Free S'' := aut_ap4_transfer G f hfAut hfree_t
      have hcard'' : subsetCard S'' = subsetCard S := by
        rw [subsetCard_comp_aut G f hfAut S_t, subsetCard_leftMul64 G t S', hcard']
      have hmatch : ∀ i < 8, S'' (n8Elems.getD i ⟨0, by decide⟩) = orb.testBit i := by
        intro i hi
        have hbi := hbits i (List.mem_range.mpr hi)
        cases hfind : findN8Idx (G.mul t (f (n8Elems.getD i ⟨0, by decide⟩))) with
        | none => rw [hfind] at hbi; cases hbi
        | some j =>
          rw [hfind] at hbi
          have hjeq := beq_iff_eq.mp hbi
          unfold findN8Idx at hfind
          have hj8 : j < 8 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hpred := List.find?_some hfind
          have heqImg : G.mul t (f (n8Elems.getD i ⟨0, by decide⟩)) = n8Elems.getD j ⟨0, by decide⟩ :=
            (beq_iff_eq.mp hpred).symm
          change S' (G.mul t (f (n8Elems.getD i ⟨0, by decide⟩))) = orb.testBit i
          rw [heqImg, ← n8Mask_testBit S' j hj8]
          exact hjeq
      have hlt := hrefute orb (List.mem_of_elem_eq_true horbMem) S'' hfree'' hmatch
      omega
    · cases hmc

/-- Check that `stabAuts` are automorphisms of `G` preserving `N_8` setwise (with `N_8`
    closed under `G.mul`) and that `{ t * f(v0) : t ∈ N_8, f ∈ stabAuts }` covers all
    32 elements of `Fin 64` with odd `x`-coordinate (`(u.val / 16) % 2 = 1`). -/
def checkM255XOddCover (G : FinGroup 64) (v0 : Fin 64) (stabAuts : List (Fin 64 → Fin 64)) : Bool :=
  stabAuts.all (checkAut G) &&
  stabAuts.all (fun f =>
    n8Elems.all fun t =>
      n8Elems.all fun x => (findN8Idx (G.mul t (f x))).isSome) &&
  (List.finRange 64).all fun u =>
    if (u.val / 16) % 2 == 1 then
      stabAuts.any fun f => n8Elems.any fun t => G.mul t (f v0) == u
    else true

/-- Free stabilizer symmetry reduction on `m = 255` (`N_8 ⊆ S`): since `|S| ≥ target ≥ 33 > 32`,
    some `x`-odd element lies in `S` and can be mapped to `v0` while preserving `N_8 ⊆ S`! -/
theorem n8_m255_extra_unit_sound (G : FinGroup 64) (ap4Wits : List (Nat × Nat))
    (target : Nat) (ht : 33 ≤ target) (v0 : Fin 64) (stabAuts : List (Fin 64 → Fin 64))
    (hcov : checkM255XOddCover G v0 stabAuts = true)
    (numVars : Nat) (steps : List LRATStep)
    (hchk : checkLRAT numVars (groupN8CNFExt G ap4Wits target 255 [(v0.val, true)]) steps = true)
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
    have hextras : ∀ p ∈ [(v0.val, true)], S'' ⟨p.1 % 64, Nat.mod_lt _ (by decide)⟩ = p.2 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      have hv0eq : (⟨v0.val % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = v0 := by
        apply Fin.ext; exact Nat.mod_eq_of_lt v0.isLt
      rw [hv0eq]
      change S (G.mul t (f v0)) = true
      rw [htfEq, hSu]
    have hlt'' := n8_orbit_lrat_sound_ext G ap4Wits target 255 [(v0.val, true)] numVars steps hchk S'' hfree'' hmatch'' hextras
    omega

end Staircase64SplitEngine
