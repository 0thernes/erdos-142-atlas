/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.
Zero-Mathlib, zero-Classical.choice Lean 4.35.0 soundness proof for the
Totalizer Tree Cardinality + Progression-Free SAT Encoding (SAT backlog INF1,
second independent encoder alongside G2SequentialCounter).

Proves:
  1. For ANY binary totalizer tree over input positions and ANY truth assignment `bits`,
     the canonical unary-sum assignment (`out[node, m] = true ↔ count(node) ≥ m`)
     satisfies EVERY totalizer implication clause (`¬a_i ∨ ¬b_j ∨ o_{i+j}`,
     `¬a_i ∨ o_i`, `¬b_j ∨ o_j`).
  2. For ANY `k`-AP-free subset `S ⊆ [0, N)` of cardinality `|S| ≥ T`, the canonical
     assignment satisfies EVERY progression-exclusion clause AND EVERY totalizer clause
     AND the at-least-`T` root unit clause.
  3. Contrapositively (`totalizer_unsat_implies_no_subset`): if the combined CNF is
     unsatisfiable, then NO valid `k`-AP-free subset of `[0, N)` has size `≥ T` (`r_k(N) < T`).
-/
import Neon4Erdos142.Core

namespace Neon4Erdos142

/-- A binary totalizer tree whose leaves are input site indices `x : Nat`. -/
inductive TotTree where
  | leaf (site : Nat)
  | node (id : Nat) (left right : TotTree)
  deriving Repr

/-- Number of input leaves in a totalizer tree. -/
def TotTree.size : TotTree → Nat
  | .leaf _ => 1
  | .node _ l r => l.size + r.size

/-- Count of true leaves under truth assignment `bits : Nat → Bool`. -/
def TotTree.count (bits : Nat → Bool) : TotTree → Nat
  | .leaf x => if bits x then 1 else 0
  | .node _ l r => l.count bits + r.count bits

/-- Literals in the totalizer + progression-free SAT encoding:
`posSite x` / `negSite x` are input site variables; `posOut id m` / `negOut id m`
are unary cardinality output variables ("node `id` has at least `m` true leaves"). -/
inductive SatLit where
  | posSite (x : Nat)
  | negSite (x : Nat)
  | posOut (nodeId : Nat) (m : Nat)
  | negOut (nodeId : Nat) (m : Nat)
  deriving Repr, DecidableEq

/-- Literal representing "tree `t` has at least `m` true leaves" (`1 ≤ m ≤ t.size`). -/
def TotTree.outPos (t : TotTree) (m : Nat) : SatLit :=
  match t with
  | .leaf x => .posSite x
  | .node id _ _ => .posOut id m

def TotTree.outNeg (t : TotTree) (m : Nat) : SatLit :=
  match t with
  | .leaf x => .negSite x
  | .node id _ _ => .negOut id m

/-- At-least-`T` totalizer clauses (the only direction needed for UNSAT upper bounds):
for every node `id` merging `l` and `r`:
  - `¬l_i ∨ o_i`           for `1 ≤ i ≤ l.size`
  - `¬r_j ∨ o_j`           for `1 ≤ j ≤ r.size`
  - `¬l_i ∨ ¬r_j ∨ o_{i+j}` for `1 ≤ i ≤ l.size`, `1 ≤ j ≤ r.size`. -/
def TotTree.atLeastClauses : TotTree → List (List SatLit)
  | .leaf _ => []
  | .node id l r =>
      let leftPass := (List.range l.size).map fun i0 =>
        let i := i0 + 1
        [l.outNeg i, .posOut id i]
      let rightPass := (List.range r.size).map fun j0 =>
        let j := j0 + 1
        [r.outNeg j, .posOut id j]
      let merge := (List.range l.size).flatMap fun i0 =>
        let i := i0 + 1
        (List.range r.size).map fun j0 =>
          let j := j0 + 1
          [l.outNeg i, r.outNeg j, .posOut id (i + j)]
      l.atLeastClauses ++ r.atLeastClauses ++ leftPass ++ rightPass ++ merge

/-- Progression-exclusion clauses for `[0, N)`: for every non-constant `k`-AP in `[0, N)`,
emit `[negSite a, negSite (a+d), …, negSite (a+(k-1)d)]`. -/
def apFreeClauses (k N : Nat) : List (List SatLit) :=
  (List.range N).flatMap fun a =>
    (List.range N).flatMap fun d0 =>
      let d := d0 + 1
      if a + (k - 1) * d < N then
        [(List.range k).map fun i => .negSite (a + i * d)]
      else []

/-- Complete at-least-`T` + `k`-AP-free CNF over a totalizer tree `t`. -/
def erdosTotalizerCNF (k N T : Nat) (t : TotTree) : List (List SatLit) :=
  apFreeClauses k N ++ t.atLeastClauses ++ [[t.outPos T]]

/-- Semantics of a literal under `(bits, aux)`. -/
def evalSatLit (bits : Nat → Bool) (aux : Nat → Nat → Bool) : SatLit → Prop
  | .posSite x => bits x = true
  | .negSite x => bits x = false
  | .posOut id m => aux id m = true
  | .negOut id m => aux id m = false

def satClause (bits : Nat → Bool) (aux : Nat → Nat → Bool) (c : List SatLit) : Prop :=
  ∃ l ∈ c, evalSatLit bits aux l

def satCNF (bits : Nat → Bool) (aux : Nat → Nat → Bool) (cnf : List (List SatLit)) : Prop :=
  ∀ c ∈ cnf, satClause bits aux c

/-- Two nodes in a totalizer tree have distinct IDs (well-formed unique ID assignment). -/
def TotTree.nodeIds : TotTree → List Nat
  | .leaf _ => []
  | .node id l r => id :: (l.nodeIds ++ r.nodeIds)

def TotTree.UniqueIds (t : TotTree) : Prop := t.nodeIds.Nodup

/-- Lookup the subtree with a given `nodeId`, if present. -/
def TotTree.findNode (target : Nat) : TotTree → Option TotTree
  | .leaf _ => none
  | .node id l r =>
      if id = target then some (.node id l r)
      else match l.findNode target with
           | some sub => some sub
           | none => r.findNode target

private theorem findNode_mem_nodeIds {target : Nat} {t sub : TotTree}
    (h : t.findNode target = some sub) : target ∈ t.nodeIds := by
  induction t generalizing sub with
  | leaf _ => simp [TotTree.findNode] at h
  | node id l r ihl ihr =>
    unfold TotTree.findNode at h
    unfold TotTree.nodeIds
    by_cases hid : id = target
    · subst hid; exact List.mem_cons_self ..
    · simp only [hid, ↓reduceIte] at h
      cases hl : l.findNode target with
      | some s =>
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl hl))
      | none =>
        rw [hl] at h
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihr h))

private theorem findNode_none_of_not_mem {target : Nat} {t : TotTree}
    (hnot : target ∉ t.nodeIds) : t.findNode target = none := by
  cases h : t.findNode target with
  | none => rfl
  | some sub => exact False.elim (hnot (findNode_mem_nodeIds h))

/-- Canonical auxiliary assignment for a totalizer tree: `aux id m = true` iff
the subtree with ID `id` has at least `m` true leaves. -/
def canonicalTotAux (root : TotTree) (bits : Nat → Bool) (id m : Nat) : Bool :=
  match root.findNode id with
  | some sub => decide (m ≤ sub.count bits)
  | none => false

/-- An auxiliary assignment `aux` agrees with the canonical unary counts on every subtree of `t`. -/
def TotTree.AuxMatches (bits : Nat → Bool) (aux : Nat → Nat → Bool) : TotTree → Prop
  | .leaf _ => True
  | .node id l r =>
      (∀ m : Nat, aux id m = decide (m ≤ (TotTree.node id l r).count bits)) ∧
      l.AuxMatches bits aux ∧ r.AuxMatches bits aux

private theorem canonicalTotAux_matches_sub (root sub : TotTree) (bits : Nat → Bool)
    (hsub : ∀ id s, sub.findNode id = some s → root.findNode id = some s)
    (huniq : sub.UniqueIds) :
    sub.AuxMatches bits (canonicalTotAux root bits) := by
  induction sub with
  | leaf _ => trivial
  | node id l r ihl ihr =>
    unfold TotTree.UniqueIds TotTree.nodeIds at huniq
    rw [List.nodup_cons] at huniq
    have hdisj := huniq.1
    have hlr_nd := huniq.2
    have hl_nd : l.UniqueIds := by
      unfold TotTree.UniqueIds
      exact (List.nodup_append.mp hlr_nd).1
    have hr_nd : r.UniqueIds := by
      unfold TotTree.UniqueIds
      exact (List.nodup_append.mp hlr_nd).2.1
    have hlr_disj := (List.nodup_append.mp hlr_nd).2.2
    refine ⟨?_, ihl ?_ hl_nd, ihr ?_ hr_nd⟩
    · intro m
      unfold canonicalTotAux
      have hself : (TotTree.node id l r).findNode id = some (.node id l r) := by
        simp [TotTree.findNode]
      rw [hsub id _ hself]
    · intro tid s hs
      apply hsub tid s
      unfold TotTree.findNode
      have hne : id ≠ tid := fun heq => hdisj (heq ▸ List.mem_append_left _ (findNode_mem_nodeIds hs))
      simp [hne, hs]
    · intro tid s hs
      apply hsub tid s
      unfold TotTree.findNode
      have hmemr : tid ∈ r.nodeIds := findNode_mem_nodeIds hs
      have hne : id ≠ tid := fun heq => hdisj (heq ▸ List.mem_append_right _ hmemr)
      have hnotl : tid ∉ l.nodeIds := fun hl => hlr_disj tid hl tid hmemr rfl
      simp [hne, findNode_none_of_not_mem hnotl, hs]

theorem canonicalTotAux_matches (t : TotTree) (bits : Nat → Bool) (huniq : t.UniqueIds) :
    t.AuxMatches bits (canonicalTotAux t bits) :=
  canonicalTotAux_matches_sub t t bits (fun _ _ h => h) huniq

private theorem eval_outPos_iff {t : TotTree} {bits : Nat → Bool} {aux : Nat → Nat → Bool}
    (hm : t.AuxMatches bits aux) {m : Nat} (hm1 : 1 ≤ m) (hsz : m ≤ t.size) :
    evalSatLit bits aux (t.outPos m) ↔ m ≤ t.count bits := by
  cases t with
  | leaf x =>
    simp only [TotTree.size] at hsz
    have hm_eq : m = 1 := by omega
    subst hm_eq
    cases hb : bits x <;> simp [TotTree.outPos, evalSatLit, TotTree.count, hb]
  | node id l r =>
    simp only [TotTree.outPos, evalSatLit, hm.1 m, decide_eq_true_eq]

private theorem eval_outNeg_iff {t : TotTree} {bits : Nat → Bool} {aux : Nat → Nat → Bool}
    (hm : t.AuxMatches bits aux) {m : Nat} (hm1 : 1 ≤ m) (hsz : m ≤ t.size) :
    evalSatLit bits aux (t.outNeg m) ↔ ¬ (m ≤ t.count bits) := by
  cases t with
  | leaf x =>
    simp only [TotTree.size] at hsz
    have hm_eq : m = 1 := by omega
    subst hm_eq
    cases hb : bits x <;> simp [TotTree.outNeg, evalSatLit, TotTree.count, hb]
  | node id l r =>
    simp only [TotTree.outNeg, evalSatLit, hm.1 m, decide_eq_false_iff_not]

/-- **Soundness of Totalizer Clauses:** Under any matching unary-count assignment,
EVERY totalizer clause is satisfied. -/
theorem totalizer_clauses_satisfied (t : TotTree) (bits : Nat → Bool) (aux : Nat → Nat → Bool)
    (hm : t.AuxMatches bits aux) :
    satCNF bits aux t.atLeastClauses := by
  induction t with
  | leaf _ =>
    intro c hc; simp [TotTree.atLeastClauses] at hc
  | node id l r ihl ihr =>
    have hnode := hm.1
    have hml := hm.2.1
    have hmr := hm.2.2
    intro c hc
    unfold TotTree.atLeastClauses at hc
    simp only [List.mem_append] at hc
    rcases hc with (((hlc | hrc) | hlp) | hrp) | hmg
    · exact ihl hml c hlc
    · exact ihr hmr c hrc
    · obtain ⟨i0, hi0, rfl⟩ := List.mem_map.mp hlp
      have hi1 : 1 ≤ i0 + 1 := by omega
      have hisz : i0 + 1 ≤ l.size := by have := List.mem_range.mp hi0; omega
      by_cases hle : i0 + 1 ≤ l.count bits
      · refine ⟨.posOut id (i0 + 1), by simp, ?_⟩
        simp only [evalSatLit, hnode, TotTree.count]
        exact decide_eq_true (by omega)
      · refine ⟨l.outNeg (i0 + 1), by simp, ?_⟩
        exact (eval_outNeg_iff hml hi1 hisz).mpr hle
    · obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hrp
      have hj1 : 1 ≤ j0 + 1 := by omega
      have hjsz : j0 + 1 ≤ r.size := by have := List.mem_range.mp hj0; omega
      by_cases hle : j0 + 1 ≤ r.count bits
      · refine ⟨.posOut id (j0 + 1), by simp, ?_⟩
        simp only [evalSatLit, hnode, TotTree.count]
        exact decide_eq_true (by omega)
      · refine ⟨r.outNeg (j0 + 1), by simp, ?_⟩
        exact (eval_outNeg_iff hmr hj1 hjsz).mpr hle
    · obtain ⟨i0, hi0, hmg'⟩ := List.mem_flatMap.mp hmg
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hmg'
      have hi1 : 1 ≤ i0 + 1 := by omega
      have hisz : i0 + 1 ≤ l.size := by have := List.mem_range.mp hi0; omega
      have hj1 : 1 ≤ j0 + 1 := by omega
      have hjsz : j0 + 1 ≤ r.size := by have := List.mem_range.mp hj0; omega
      by_cases hl_le : i0 + 1 ≤ l.count bits
      · by_cases hr_le : j0 + 1 ≤ r.count bits
        · refine ⟨.posOut id ((i0 + 1) + (j0 + 1)), by simp, ?_⟩
          simp only [evalSatLit, hnode, TotTree.count]
          exact decide_eq_true (by omega)
        · refine ⟨r.outNeg (j0 + 1), by simp, ?_⟩
          exact (eval_outNeg_iff hmr hj1 hjsz).mpr hr_le
      · refine ⟨l.outNeg (i0 + 1), by simp, ?_⟩
        exact (eval_outNeg_iff hml hi1 hisz).mpr hl_le

/-- Leaves of a totalizer tree in left-to-right order. -/
def TotTree.leaves : TotTree → List Nat
  | .leaf x => [x]
  | .node _ l r => l.leaves ++ r.leaves

theorem TotTree.count_eq_filter_leaves (bits : Nat → Bool) (t : TotTree) :
    t.count bits = (t.leaves.filter bits).length := by
  induction t with
  | leaf x => cases h : bits x <;> simp [TotTree.count, TotTree.leaves, h]
  | node _ l r ihl ihr =>
    simp [TotTree.count, TotTree.leaves, List.filter_append, ihl, ihr]

/-- Indicator assignment of a finite list `S`: `true` iff `x ∈ S`. -/
def indicatorBits (S : List Nat) (x : Nat) : Bool := S.contains x

/-- **Soundness of Progression-Free Clauses:** For any `k`-AP-free list `S`,
`indicatorBits S` satisfies every clause of `apFreeClauses k N`. -/
theorem apFreeClauses_satisfied {k N : Nat} {S : List Nat}
    (hap : APFree (listMem S) k) (aux : Nat → Nat → Bool) :
    satCNF (indicatorBits S) aux (apFreeClauses k N) := by
  intro c hc
  unfold apFreeClauses at hc
  obtain ⟨a, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨d0, _, hc⟩ := List.mem_flatMap.mp hc
  dsimp only at hc
  split at hc
  · simp only [List.mem_singleton] at hc
    subst hc
    -- Since `S` is `k`-AP-free, some term `a + i * (d0 + 1)` with `i < k` is not in `S`.
    have hex : ∃ i < k, indicatorBits S (a + i * (d0 + 1)) = false := by
      -- Decidable search over `i < k` (zero Classical.choice!).
      by_cases hall : (List.range k).all (fun i => indicatorBits S (a + i * (d0 + 1))) = true
      · exfalso
        apply hap
        refine ⟨a, d0 + 1, by omega, fun i hi => ?_⟩
        have htrue := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
        exact List.contains_iff_mem.mp htrue
      · have hfalse : (List.range k).all (fun i => indicatorBits S (a + i * (d0 + 1))) = false := by
          cases h : (List.range k).all (fun i => indicatorBits S (a + i * (d0 + 1)))
          · rfl
          · exact False.elim (hall h)
        obtain ⟨i, hi_mem, hi_false⟩ := List.all_eq_false.mp hfalse
        exact ⟨i, List.mem_range.mp hi_mem, Bool.eq_false_iff.mpr hi_false⟩
    obtain ⟨i, hi, hfalse⟩ := hex
    refine ⟨.negSite (a + i * (d0 + 1)), ?_, hfalse⟩
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · simp at hc

/-- **Master Totalizer + Progression-Free SAT Soundness Theorem (`INF1`):**
Suppose `t` is a totalizer tree with unique node IDs whose leaves cover `[0, N)` without
duplicates (`t.leaves = List.range N`). If `erdosTotalizerCNF k N T t` is UNSAT
(no `(bits, aux)` satisfies all clauses), then NO `ValidSubset k N S` has `T ≤ S.length`
(provided `1 ≤ T ≤ N`). Contrapositively, every `k`-AP-free subset of `[0, N)` has size `< T`! -/
theorem totalizer_unsat_implies_no_subset
    {k N T : Nat} {t : TotTree}
    (huniq : t.UniqueIds) (hleaves : t.leaves = List.range N)
    (hT1 : 1 ≤ T) (hTN : T ≤ t.size)
    (hunsat : ∀ bits aux, ¬ satCNF bits aux (erdosTotalizerCNF k N T t)) :
    ∀ S : List Nat, ValidSubset k N S → S.length < T := by
  intro S hS
  by_cases hlt : S.length < T
  · exact hlt
  · exfalso
    have hge : T ≤ S.length := by omega
    let bits := indicatorBits S
    let aux := canonicalTotAux t bits
    apply hunsat bits aux
    intro c hc
    unfold erdosTotalizerCNF at hc
    simp only [List.mem_append] at hc
    rcases hc with (hap_c | htot_c) | hunit_c
    · exact apFreeClauses_satisfied hS.2.2 aux c hap_c
    · exact totalizer_clauses_satisfied t bits aux (canonicalTotAux_matches t bits huniq) c htot_c
    · simp only [List.mem_singleton] at hunit_c
      subst hunit_c
      refine ⟨t.outPos T, by simp, ?_⟩
      rw [eval_outPos_iff (canonicalTotAux_matches t bits huniq) hT1 hTN]
      rw [TotTree.count_eq_filter_leaves, hleaves]
      -- Since `S` is `Nodup` and every `x ∈ S` has `x < N`, `S ⊆ (List.range N).filter bits`.
      have hsub : ∀ x ∈ S, x ∈ (List.range N).filter bits := by
        intro x hx
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (hS.2.1 x hx),
          List.contains_iff_mem.mpr hx⟩
      have hlen := hS.1.length_le_of_subset hsub
      omega

end Neon4Erdos142
