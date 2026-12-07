import HigherOrderLasserreBarrier

/-!
# Universal Critical-Diagonal Lasserre / Degree-`2r` Sum-of-Squares Linear Blindness (`k = r + 1`, All `r ≥ 3`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only Lean 4.35.0
formalization breaking the pure truncated-Bernoulli barrier (`k ≥ r + 2`, `HigherOrderLasserreBarrier`)
across the **ENTIRE INFINITE CRITICAL DIAGONAL `k = r + 1`** for **EVERY** Lasserre order `r ≥ 3`
and **EVERY** `N : Nat`!

## Main Machine-Checked Theorems

1. **Abstract Critical-Diagonal Lasserre Barrier (`critical_diagonal_lasserre_linear_barrier`):**
   For **EVERY** order `r ≥ 3`, **EVERY** `(r + 1)`-uniform hypergraph `H` with pair-codegree `≤ Δ₂`
   and twin-completion degree `≤ T₂` (counting `r`-sets `J` such that both `J ∪ {u}` and `J ∪ {v}`
   are hyperedges), and **EVERY** `N : Nat`, there exists an explicit `N`-independent integer
   `Q = critDenom r Δ₂ T₂` and an explicit non-negative degree-`2r` moment vector `μ_crit`
   at scale `D = 2 * (Q - 1) * Q^{2r}` feasible for `FeasibleLasserre (fun S => badB S = true) N r D μ_crit`
   satisfying:
   $$L_r(\mathcal{H}) \;\ge\; L_r^+(\mathcal{H}) \;\ge\; \frac{N}{Q(r, \Delta_2, T_2)} \qquad (\forall N \in \mathbb{N}).$$
   Proved via:
   - Universal vertex-completion Sum-of-Squares `Q₁(z) = ((Q - 1) U_{[z]} - 2 ∑_{B ∪ {z} ∈ E} U_B)² ≥ 0`
     canceling the unavoidable `Θ(N)` `(1, r)` cross-terms identically,
   - Universal top-degree `(2r)`-set pair-completion moment lifting `lift2r(S)` canceling all
     non-edge disjoint `(r, r)` common-completion cross-terms with ZERO perturbation to any block
     `(i, j)` with `i + j < 2r` (using the exact top-level Möbius identity `mobiusU_top_eq`),
   - Universal Pigeonhole (`r ≥ 3 ⇒ ⌈r/2⌉ ≥ 2`) + 2-step vertex-pool `critPool` domination across
     every block `2 ≤ |A|, |B| ≤ r`.

2. **Exact Twin-Completion Rigidity `T₂ = 1` for `(r + 1)`-AP Hypergraphs (`kapCriticalHypergraph`):**
   For every `r ≥ 3`, any two distinct `(r + 1)`-APs sharing an `r`-element subset `J` must have
   equal common difference `d = min(j₁ - j₀, j₂ - j₁)` and disjoint endpoints `u < v` satisfying
   `v - u = (r + 1) * d`, fixing `J` uniquely (`T₂ = 1`).

3. **Universal All-Order Critical-Diagonal Barrier on `H_{r+1}(N)` (`lasserre_critical_diagonal_all_r_all_N`):**
   For **EVERY** `r ≥ 3` and **EVERY** `N : Nat`:
   $$L_r\bigl(H_{r+1}(N)\bigr) \;\ge\; L_r^+\bigl(H_{r+1}(N)\bigr) \;\ge\; \frac{N}{Q_{\mathrm{AP}}(r)}.$$
   Immediately yields:
   - **Degree-8 Sum-of-Squares (Order-4 Lasserre) on 5-APs (`lasserre4_H5_linear_barrier_all_N`)**,
   - **Degree-10 Sum-of-Squares (Order-5 Lasserre) on 6-APs (`lasserre5_H6_linear_barrier_all_N`)**,
   - **Degree-12 Sum-of-Squares (Order-6 Lasserre) on 7-APs (`lasserre6_H7_linear_barrier_all_N`)**,
   - and re-derives the `(3, 4)` critical point (`lasserre3_H4_from_universal`) as a one-line specialization!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UniversalCriticalLasserre

open HigherOrderLasserreBarrier

/-! ## Section 1. Sorted-List Uniqueness, Top-Level Möbius, and `(1, r)` Exact Evaluation -/

/-- Two strictly increasing `List Nat`s with the same membership are literally equal. -/
theorem eq_of_pairwise_equiv :
    ∀ {A B : List Nat}, A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, heq => False.elim ((heq b).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
  | a :: _, [], _, _, heq => False.elim ((heq a).mp (List.mem_cons_self ..) |> List.not_mem_nil)
  | a :: as, b :: bs, hAp, hBp, heq => by
    rw [List.pairwise_cons] at hAp hBp
    have hab : a = b := by
      have haB := (heq a).mp (List.mem_cons_self ..)
      have hbA := (heq b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp haB with h1 | h1
      · exact h1
      · rcases List.mem_cons.mp hbA with h2 | h2
        · exact h2.symm
        · have := hBp.1 a h1
          have := hAp.1 b h2
          omega
    subst hab
    congr 1
    apply eq_of_pairwise_equiv hAp.2 hBp.2
    intro x
    constructor
    · intro hx
      have hne : x ≠ a := by have := hAp.1 x hx; omega
      rcases List.mem_cons.mp ((heq x).mp (List.mem_cons_of_mem a hx)) with rfl | hxb
      · exact False.elim (hne rfl)
      · exact hxb
    · intro hx
      have hne : x ≠ a := by have := hBp.1 x hx; omega
      rcases List.mem_cons.mp ((heq x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxa
      · exact False.elim (hne rfl)
      · exact hxa

/-- Strictly sorted `A ⊆ B` with `B.length ≤ A.length` implies `A = B`. -/
theorem eq_of_pairwise_subset_len {A B : List Nat}
    (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hsub : ∀ x ∈ A, x ∈ B) (hlen : B.length ≤ A.length) : A = B := by
  apply eq_of_pairwise_equiv hAp hBp
  intro x
  refine ⟨hsub x, fun hxB => ?_⟩
  by_cases hxA : x ∈ A
  · exact hxA
  · exfalso
    have hnd : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxA, pairwise_lt_nodup hAp⟩
    have hsub' : ∀ y ∈ (x :: A), y ∈ B := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyA
      · exact hxB
      · exact hsub y hyA
    have hle := nodup_length_le_of_subset (x :: A) B hnd hsub'
    simp only [List.length_cons] at hle
    omega

/-- **Top-Level Möbius Identity (`mobiusU_top_eq`)**:
    For any `A ∈ allSubsetsUpTo N r` of maximum length `A.length = r`,
    `mobiusU N r p q v A = v A` identically! -/
theorem mobiusU_top_eq (N r : Nat) (p q : Int) (v : List Nat → Int)
    {A : List Nat} (hA : A ∈ allSubsetsUpTo N r) (hAr : A.length = r) :
    mobiusU N r p q v A = v A := by
  obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
  unfold mobiusU
  have hc : ∀ I ∈ allSubsetsUpTo N r,
      (if A.all (fun x => decide (x ∈ I)) then p ^ (I.length - A.length) * q ^ (r - I.length) * v I else 0) =
      (if I = A then v I else 0) := by
    intro I hI
    obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
    by_cases hsub : A.all (fun x => decide (x ∈ I)) = true
    · have hsub' : ∀ x ∈ A, x ∈ I := fun x hx =>
        of_decide_eq_true (List.all_eq_true.mp hsub x hx)
      have hIA : I = A := (eq_of_pairwise_subset_len hAc.1 hIc.1 hsub' (by omega)).symm
      subst hIA
      simp [hsub, hAr]
    · have hne : I ≠ A := by
        intro heq; subst heq
        apply hsub
        exact List.all_eq_true.mpr (fun x hx => decide_eq_true hx)
      simp [hsub, hne]
  rw [sumList_congr hc, sumList_single (allSubsetsUpTo_nodup N r) hA]

/-- Helper: `unionSorted [z] B = insertSorted z B` for strictly sorted `B`. -/
theorem unionSorted_singleton_left (z : Nat) {B : List Nat} (hBp : B.Pairwise (· < ·)) :
    unionSorted [z] B = insertSorted z B := by
  apply eq_of_pairwise_equiv (unionSorted_pairwise (List.pairwise_singleton _ _) hBp)
    (insertSorted_pairwise hBp)
  intro x
  rw [mem_unionSorted, mem_insertSorted, List.mem_singleton]

/-- Length of `insertSorted z B` when `z ∉ B`. -/
theorem insertSorted_length_of_not_mem {z : Nat} {B : List Nat} (hz : z ∉ B) :
    (insertSorted z B).length = B.length + 1 := by
  induction B with
  | nil => rfl
  | cons a as ih =>
    have hza : z ≠ a := fun h => hz (h ▸ List.mem_cons_self ..)
    have hzas : z ∉ as := fun h => hz (List.mem_cons_of_mem a h)
    unfold insertSorted
    by_cases hlt : z < a
    · rw [ite_eq_left hlt]; rfl
    · rw [ite_eq_right hlt, ite_eq_right hza]
      simp only [List.length_cons, ih hzas]

/-- Length of `unionSorted A B` is at most `A.length + B.length`. -/
theorem unionSorted_length_le {A B : List Nat} (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·)) :
    (unionSorted A B).length ≤ A.length + B.length := by
  have hsub : ∀ x ∈ unionSorted A B, x ∈ A ++ B := fun x hx =>
    List.mem_append.mpr ((mem_unionSorted A B x).mp hx)
  have hle := nodup_length_le_of_subset (unionSorted A B) (A ++ B)
    (pairwise_lt_nodup (unionSorted_pairwise hAp hBp)) hsub
  rw [List.length_append] at hle
  exact hle

/-- Length of `unionSorted A B` equals `A.length + B.length` iff `A` and `B` are disjoint. -/
theorem unionSorted_length_eq_add_iff {A B : List Nat}
    (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·)) :
    (unionSorted A B).length = A.length + B.length ↔ ∀ x ∈ A, x ∉ B := by
  constructor
  · intro heq x hxA hxB
    have hsub : ∀ y ∈ unionSorted A B, y ∈ A ++ B.erase x := by
      intro y hy
      rcases (mem_unionSorted A B y).mp hy with hyA | hyB
      · exact List.mem_append_left _ hyA
      · by_cases hyx : y = x
        · subst hyx; exact List.mem_append_left _ hxA
        · exact List.mem_append_right _ ((List.mem_erase_of_ne hyx).mpr hyB)
    have hle := nodup_length_le_of_subset (unionSorted A B) (A ++ B.erase x)
      (pairwise_lt_nodup (unionSorted_pairwise hAp hBp)) hsub
    rw [List.length_append, List.length_erase_of_mem hxB] at hle
    have hBpos : 1 ≤ B.length := List.length_pos_of_mem hxB
    omega
  · intro hdisj
    have hnd : (A ++ B).Nodup :=
      List.nodup_append.mpr ⟨pairwise_lt_nodup hAp, pairwise_lt_nodup hBp,
        fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
    have hle1 := unionSorted_length_le hAp hBp
    have hle2 := nodup_length_le_of_subset (A ++ B) (unionSorted A B) hnd
      (fun x hx => (mem_unionSorted A B x).mpr (List.mem_append.mp hx))
    rw [List.length_append] at hle2
    omega

/-- Exact `(1, r)` evaluation of `deltaInt 1 q badB [z] B` when every `badB`-set has size `≥ r + 1`:
    it equals `1` if `B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true`, else `0`! -/
theorem deltaInt_singleton_exact {r : Nat} {q : Int} {badB : List Nat → Bool}
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length)
    (z : Nat) {B : List Nat} (hBp : B.Pairwise (· < ·)) (hBlen : B.length ≤ r) :
    deltaInt 1 q badB [z] B =
      if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then 1 else 0 := by
  unfold deltaInt
  -- `powerList [z] = [[], [z]]`!
  have hpz : powerList [z] = [[], [z]] := rfl
  rw [hpz, sumList_cons, sumList_cons, sumList_nil, Int.add_zero]
  -- Term `I = []`: `unionSorted [] J = J`, `|J| ≤ |B| ≤ r < r + 1`, so `badB = false`!
  have hI0 : sumList (powerList B) (fun J =>
      if badB (unionSorted [] J) then
        (-1 : Int) ^ ([z].length - ([] : List Nat).length + (B.length - J.length)) *
        (1 : Int) ^ ([z].length + B.length - (interSorted [] J).length) *
        q ^ (interSorted [] J).length
      else 0) = 0 := by
    apply sumList_eq_zero; intro J hJ
    obtain ⟨hJp, hJsub⟩ := (mem_powerList_iff hBp).mp hJ
    have hJlen : J.length ≤ B.length := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJsub
    have hu : unionSorted [] J = J := by
      apply eq_of_pairwise_equiv (unionSorted_pairwise List.Pairwise.nil hJp) hJp
      intro x; rw [mem_unionSorted]; simp
    rw [hu]
    cases hb : badB J
    · rfl
    · have hge := hmin J hJp hb; omega
  rw [hI0, Int.zero_add]
  -- Term `I = [z]`: `unionSorted [z] J` has length `≤ J.length + 1 ≤ r + 1`,
  -- so `badB (unionSorted [z] J) = true` forces `J.length = r`, hence `J = B`, `z ∉ B`, and `badB (insertSorted z B) = true`!
  have hc : ∀ J ∈ powerList B,
      (if badB (unionSorted [z] J) then
        (-1 : Int) ^ ([z].length - ([z] : List Nat).length + (B.length - J.length)) *
        (1 : Int) ^ ([z].length + B.length - (interSorted [z] J).length) *
        q ^ (interSorted [z] J).length
      else 0) =
      (if J = B then (if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then 1 else 0) else 0) := by
    intro J hJ
    obtain ⟨hJp, hJsub⟩ := (mem_powerList_iff hBp).mp hJ
    have hJlen : J.length ≤ B.length := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJsub
    by_cases hJB : J = B
    · rw [hJB, ite_eq_left rfl, unionSorted_singleton_left z hBp]
      by_cases hcond : B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true
      · rw [ite_eq_left hcond, ite_eq_left hcond.2.2]
        have hint0 : (interSorted [z] B).length = 0 := by
          cases hi : interSorted [z] B with
          | nil => rfl
          | cons a as =>
            have ha := mem_interSorted.mp (hi ▸ List.mem_cons_self ..)
            simp only [List.mem_singleton] at ha
            exact False.elim (hcond.2.1 (ha.1 ▸ ha.2))
        have h1pow : ∀ n : Nat, (1 : Int) ^ n = 1 := fun n => by
          induction n with | zero => rfl | succ k ih => rw [Int.pow_succ, ih]; decide
        simp [hint0, h1pow]
      · rw [ite_eq_right hcond]
        cases hb : badB (insertSorted z B)
        · rfl
        · exfalso; apply hcond
          have hge := hmin (insertSorted z B) (insertSorted_pairwise hBp) hb
          by_cases hzB : z ∈ B
          · have heq : insertSorted z B = B := by
              apply eq_of_pairwise_equiv (insertSorted_pairwise hBp) hBp
              intro x; rw [mem_insertSorted]
              exact ⟨fun h => h.elim (fun hx => hx ▸ hzB) id, Or.inr⟩
            rw [heq] at hge; omega
          · rw [insertSorted_length_of_not_mem hzB] at hge
            exact ⟨by omega, hzB, hb⟩
    · rw [ite_eq_right hJB]
      cases hb : badB (unionSorted [z] J)
      · rfl
      · exfalso
        have hge := hmin _ (unionSorted_pairwise (List.pairwise_singleton _ _) hJp) hb
        have hle := unionSorted_length_le (List.pairwise_singleton _ z) hJp
        simp only [List.length_singleton] at hle
        have hJeB : J = B := eq_of_pairwise_subset_len hJp hBp hJsub (by omega)
        exact hJB hJeB
  have hBmem : B ∈ powerList B := (mem_powerList_iff hBp).mpr ⟨hBp, fun _ h => h⟩
  rw [sumList_congr hc, sumList_single (powerList_nodup hBp) hBmem]

/-- `deltaInt 1 q badB A B = 0` whenever `A.length + B.length ≤ r`. -/
theorem deltaInt_eq_zero_of_sum_le {r : Nat} {q : Int} {badB : List Nat → Bool}
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length)
    {A B : List Nat} (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hle : A.length + B.length ≤ r) :
    deltaInt 1 q badB A B = 0 := by
  unfold deltaInt
  apply sumList_eq_zero; intro I hI
  apply sumList_eq_zero; intro J hJ
  obtain ⟨hIp, hIsub⟩ := (mem_powerList_iff hAp).mp hI
  obtain ⟨hJp, hJsub⟩ := (mem_powerList_iff hBp).mp hJ
  have hIlen := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIsub
  have hJlen := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJsub
  have hu := unionSorted_length_le hIp hJp
  cases hb : badB (unionSorted I J)
  · rfl
  · have hge := hmin _ (unionSorted_pairwise hIp hJp) hb; omega

/-! ## Section 2. Unordered `r + r` Splits of `2r`-Sets (`splits2r`) & Common Completions -/

/-- Number of vertices `z < N` outside `A ∪ B` completing BOTH `A` and `B` to forbidden sets. -/
def commonComp (N : Nat) (badB : List Nat → Bool) (A B : List Nat) : Int :=
  (((rangeList N).filter (fun z =>
    !(decide (z ∈ A)) && !(decide (z ∈ B)) &&
    badB (insertSorted z A) && badB (insertSorted z B))).length : Int)

theorem commonComp_nonneg (N : Nat) (badB : List Nat → Bool) (A B : List Nat) :
    0 ≤ commonComp N badB A B := Int.natCast_nonneg _

theorem commonComp_symm (N : Nat) (badB : List Nat → Bool) (A B : List Nat) :
    commonComp N badB A B = commonComp N badB B A := by
  unfold commonComp
  congr 1; congr 1
  apply List.filter_congr
  intro z _
  cases decide (z ∈ A) <;> cases decide (z ∈ B) <;>
    cases badB (insertSorted z A) <;> cases badB (insertSorted z B) <;> rfl

/-- Canonical unordered `r + r` bipartitions of a sorted `2r`-element list `S = s0 :: rest`:
    each `(I, J)` has `s0 ∈ I`, `|I| = r`, `J = S \ I`. -/
def splits2r (r : Nat) (S : List Nat) : List (List Nat × List Nat) :=
  match S with
  | [] => []
  | s0 :: rest =>
      ((powerList rest).filter (fun I' => decide (I'.length + 1 = r))).map (fun I' =>
        (s0 :: I', rest.filter (fun x => !(decide (x ∈ I')))))

theorem splits2r_length_le (r : Nat) (S : List Nat) :
    (splits2r r S).length ≤ 2 ^ S.length := by
  cases S with
  | nil => simp [splits2r]
  | cons s0 rest =>
    unfold splits2r
    rw [List.length_map]
    have h1 := List.length_filter_le (fun I' : List Nat => decide (I'.length + 1 = r)) (powerList rest)
    have h2 : ∀ L : List Nat, (powerList L).length = 2 ^ L.length := by
      intro L; induction L with
      | nil => rfl
      | cons _ xs ih =>
        unfold powerList
        rw [List.length_append, List.length_map, ih, List.length_cons, Nat.pow_succ]; omega
    rw [h2 rest] at h1
    simp only [List.length_cons, Nat.pow_succ]
    omega

theorem splits2r_nodup {r : Nat} {S : List Nat} (hSp : S.Pairwise (· < ·)) :
    (splits2r r S).Nodup := by
  cases S with
  | nil => exact List.nodup_nil
  | cons s0 rest =>
    rw [List.pairwise_cons] at hSp
    unfold splits2r
    have hnod_map : ∀ {α β : Type} (f : α → β) (L : List α), L.Nodup → (∀ x y, f x = f y → x = y) → (L.map f).Nodup := by
      intro α β f L hL hinj
      induction L with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        exact hL.1 (hinj y x heq ▸ hy)
    refine hnod_map _ _ ((powerList_nodup hSp.2).filter _) ?_
    intro I₁ I₂ heq
    have h1 := Prod.mk.inj heq |>.1
    exact (List.cons.inj h1).2

theorem mem_splits2r_spec {r : Nat} {S I J : List Nat} (hSp : S.Pairwise (· < ·)) (hSlen : S.length = 2 * r)
    (hmem : (I, J) ∈ splits2r r S) :
    I.Pairwise (· < ·) ∧ J.Pairwise (· < ·) ∧ I.length = r ∧ J.length = r ∧
    (∀ x ∈ I, x ∉ J) ∧ (∀ x, x ∈ S ↔ x ∈ I ∨ x ∈ J) := by
  cases S with
  | nil => simp [splits2r] at hmem
  | cons s0 rest =>
    rw [List.pairwise_cons] at hSp
    unfold splits2r at hmem
    rcases List.mem_map.mp hmem with ⟨I', hI'f, hpair⟩
    obtain ⟨hI'p_mem, hI'len⟩ := List.mem_filter.mp hI'f
    have hI'len' : I'.length + 1 = r := of_decide_eq_true hI'len
    obtain ⟨hI'p, hI'sub⟩ := (mem_powerList_iff hSp.2).mp hI'p_mem
    injection hpair with hIeq hJeq
    subst hIeq; subst hJeq
    have hIp : (s0 :: I').Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun z hz => hSp.1 z (hI'sub z hz), hI'p⟩
    have hJp : (rest.filter (fun x => !(decide (x ∈ I')))).Pairwise (· < ·) :=
      hSp.2.filter _
    have hIlen : (s0 :: I').length = r := by simp [hI'len']
    have hdisj : ∀ x ∈ (s0 :: I'), x ∉ rest.filter (fun x => !(decide (x ∈ I'))) := by
      intro x hxI hxJ
      obtain ⟨hxrest, hxnotI'⟩ := List.mem_filter.mp hxJ
      have hnot : x ∉ I' := of_decide_eq_false (Bool.not_eq_true' _ |>.mp hxnotI')
      rcases List.mem_cons.mp hxI with rfl | hxI'
      · have := hSp.1 x hxrest; omega
      · exact hnot hxI'
    have hcov : ∀ x, x ∈ s0 :: rest ↔ x ∈ s0 :: I' ∨ x ∈ rest.filter (fun x => !(decide (x ∈ I'))) := by
      intro x
      simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (rfl | hxrest)
        · exact Or.inl (Or.inl rfl)
        · by_cases hxI' : x ∈ I'
          · exact Or.inl (Or.inr hxI')
          · exact Or.inr ⟨hxrest, hxI'⟩
      · rintro ((rfl | hxI') | ⟨hxrest, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (hI'sub x hxI')
        · exact Or.inr hxrest
    have hJlen : (rest.filter (fun x => !(decide (x ∈ I')))).length = r := by
      have hpart : (rest.filter (fun x => decide (x ∈ I'))).length +
          (rest.filter (fun x => !(decide (x ∈ I')))).length = rest.length := by
        have hadd : ∀ (L : List Nat) (f : Nat → Bool),
            (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
          intro L f; induction L with
          | nil => simp
          | cons a as ih => cases hfa : f a <;> simp [List.filter, hfa] <;> omega
        exact hadd rest (fun x => decide (x ∈ I'))
      have hfeq : rest.filter (fun x => decide (x ∈ I')) = I' := by
        apply eq_of_pairwise_equiv (hSp.2.filter _) hI'p
        intro x
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun hx => ⟨hI'sub x hx, hx⟩⟩
      rw [hfeq] at hpart
      simp only [List.length_cons] at hSlen
      omega
    exact ⟨hIp, hJp, hIlen, hJlen, hdisj, hcov⟩

/-- For disjoint strictly sorted `r`-sets `A, B` (`r ≥ 1`), EITHER `(A, B)` OR `(B, A)` appears in
    `splits2r r (unionSorted A B)`. -/
theorem pair_mem_splits2r {r : Nat} (hr : 1 ≤ r) {A B : List Nat}
    (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hAlen : A.length = r) (hBlen : B.length = r) (hdisj : ∀ x ∈ A, x ∉ B) :
    (A, B) ∈ splits2r r (unionSorted A B) ∨ (B, A) ∈ splits2r r (unionSorted A B) := by
  have hSp : (unionSorted A B).Pairwise (· < ·) := unionSorted_pairwise hAp hBp
  have hSlen : (unionSorted A B).length = 2 * r := by
    have := (unionSorted_length_eq_add_iff hAp hBp).mpr hdisj
    omega
  cases hS : unionSorted A B with
  | nil => rw [hS] at hSlen; simp at hSlen; omega
  | cons s0 rest =>
    rw [hS] at hSp
    rw [List.pairwise_cons] at hSp
    have hs0_mem : s0 ∈ unionSorted A B := hS ▸ List.mem_cons_self ..
    rcases (mem_unionSorted A B s0).mp hs0_mem with hs0A | hs0B
    · left
      unfold splits2r
      rw [List.mem_map]
      cases hA : A with
      | nil => rw [hA] at hAlen; simp at hAlen; omega
      | cons a0 as =>
        have ha0 : a0 = s0 := by
          rw [hA] at hAp hs0A
          rw [List.pairwise_cons] at hAp
          rcases List.mem_cons.mp hs0A with h1 | h1
          · exact h1.symm
          · exfalso
            have ha0_in : a0 ∈ s0 :: rest := hS ▸ (mem_unionSorted A B a0).mpr (Or.inl (hA ▸ List.mem_cons_self ..))
            rcases List.mem_cons.mp ha0_in with heq | hrest
            · have := hAp.1 s0 h1; omega
            · have := hSp.1 a0 hrest; have := hAp.1 s0 h1; omega
        subst a0
        refine ⟨as, List.mem_filter.mpr ⟨(mem_powerList_iff hSp.2).mpr ⟨?_, ?_⟩, decide_eq_true ?_⟩, ?_⟩
        · rw [hA, List.pairwise_cons] at hAp; exact hAp.2
        · intro x hx
          have hxS : x ∈ s0 :: rest := hS ▸ (mem_unionSorted A B x).mpr (Or.inl (hA ▸ List.mem_cons_of_mem s0 hx))
          rcases List.mem_cons.mp hxS with rfl | hxr
          · rw [hA, List.pairwise_cons] at hAp; have := hAp.1 x hx; omega
          · exact hxr
        · rw [hA, List.length_cons] at hAlen; omega
        · congr 1
          apply eq_of_pairwise_equiv (hSp.2.filter _) hBp
          intro x
          rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · rintro ⟨hxrest, hxnot⟩
            have hxS : x ∈ unionSorted A B := hS ▸ List.mem_cons_of_mem s0 hxrest
            rcases (mem_unionSorted A B x).mp hxS with hxA | hxB
            · rw [hA] at hxA
              rcases List.mem_cons.mp hxA with rfl | hxas
              · have := hSp.1 x hxrest; omega
              · exact False.elim (hxnot hxas)
            · exact hxB
          · intro hxB
            have hxS : x ∈ s0 :: rest := hS ▸ (mem_unionSorted A B x).mpr (Or.inr hxB)
            have hne : x ≠ s0 := fun h => hdisj s0 hs0A (h ▸ hxB)
            refine ⟨?_, fun hxas => hdisj x (hA ▸ List.mem_cons_of_mem s0 hxas) hxB⟩
            rcases List.mem_cons.mp hxS with h1 | hxr
            · exact False.elim (hne h1)
            · exact hxr
    · right
      unfold splits2r
      rw [List.mem_map]
      cases hB : B with
      | nil => rw [hB] at hBlen; simp at hBlen; omega
      | cons b0 bs =>
        have hb0 : b0 = s0 := by
          rw [hB] at hBp hs0B
          rw [List.pairwise_cons] at hBp
          rcases List.mem_cons.mp hs0B with h1 | h1
          · exact h1.symm
          · exfalso
            have hb0_in : b0 ∈ s0 :: rest := hS ▸ (mem_unionSorted A B b0).mpr (Or.inr (hB ▸ List.mem_cons_self ..))
            rcases List.mem_cons.mp hb0_in with heq | hrest
            · have := hBp.1 s0 h1; omega
            · have := hSp.1 b0 hrest; have := hBp.1 s0 h1; omega
        subst b0
        refine ⟨bs, List.mem_filter.mpr ⟨(mem_powerList_iff hSp.2).mpr ⟨?_, ?_⟩, decide_eq_true ?_⟩, ?_⟩
        · rw [hB, List.pairwise_cons] at hBp; exact hBp.2
        · intro x hx
          have hxS : x ∈ s0 :: rest := hS ▸ (mem_unionSorted A B x).mpr (Or.inr (hB ▸ List.mem_cons_of_mem s0 hx))
          rcases List.mem_cons.mp hxS with rfl | hxr
          · rw [hB, List.pairwise_cons] at hBp; have := hBp.1 x hx; omega
          · exact hxr
        · rw [hB, List.length_cons] at hBlen; omega
        · congr 1
          apply eq_of_pairwise_equiv (hSp.2.filter _) hAp
          intro x
          rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · rintro ⟨hxrest, hxnot⟩
            have hxS : x ∈ unionSorted A B := hS ▸ List.mem_cons_of_mem s0 hxrest
            rcases (mem_unionSorted A B x).mp hxS with hxA | hxB
            · exact hxA
            · rw [hB] at hxB
              rcases List.mem_cons.mp hxB with rfl | hxbs
              · have := hSp.1 x hxrest; omega
              · exact False.elim (hxnot hxbs)
          · intro hxA
            have hxS : x ∈ s0 :: rest := hS ▸ (mem_unionSorted A B x).mpr (Or.inl hxA)
            have hne : x ≠ s0 := fun h => hdisj s0 (h ▸ hxA) hs0B
            refine ⟨?_, fun hxbs => hdisj x hxA (hB ▸ List.mem_cons_of_mem s0 hxbs)⟩
            rcases List.mem_cons.mp hxS with h1 | hxr
            · exact False.elim (hne h1)
            · exact hxr

/-- Top-degree `(2r)`-set pair-completion moment boost:
    `lift2r N r badB S = 4 * ∑_{(I, J) ∈ splits2r r S} commonComp N badB I J`
    when `S.length = 2 * r ∧ badB S = false`, else `0`! -/
def lift2r (N r : Nat) (badB : List Nat → Bool) (S : List Nat) : Int :=
  if S.length = 2 * r ∧ badB S = false then
    4 * sumList (splits2r r S) (fun p => commonComp N badB p.1 p.2)
  else 0

theorem lift2r_nonneg (N r : Nat) (badB : List Nat → Bool) (S : List Nat) :
    0 ≤ lift2r N r badB S := by
  unfold lift2r
  split
  · exact Int.mul_nonneg (by omega) (sumList_nonneg (fun p _ => commonComp_nonneg N badB p.1 p.2))
  · exact Int.le_refl 0

/-- Exact top-level residual on `(r, r)` pairs `(A, B)`:
    `rem2r N r badB A B = 4 * commonComp N badB A B - lift2r N r badB (unionSorted A B)`. -/
def rem2r (N r : Nat) (badB : List Nat → Bool) (A B : List Nat) : Int :=
  4 * commonComp N badB A B - lift2r N r badB (unionSorted A B)

theorem rem2r_symm (N r : Nat) (badB : List Nat → Bool)
    {A B : List Nat} (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·)) :
    rem2r N r badB A B = rem2r N r badB B A := by
  unfold rem2r
  rw [commonComp_symm, unionSorted_comm hAp hBp]

/-- **Exact Cancellation on Disjoint `badB`-Free `2r`-Sets**:
    If `A, B` are disjoint `r`-sets with `badB (unionSorted A B) = false` and `rem2r N r badB A B ≠ 0`,
    then there exists an OTHER split `(I, J) ∈ splits2r r (unionSorted A B)` with `I ≠ A`, `I ≠ B`,
    and `commonComp N badB I J > 0`! -/
theorem rem2r_disj_free_other_split {N r : Nat} {badB : List Nat → Bool} (hr : 1 ≤ r)
    {A B : List Nat} (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hAlen : A.length = r) (hBlen : B.length = r) (hdisj : ∀ x ∈ A, x ∉ B)
    (hfree : badB (unionSorted A B) = false) (hnz : rem2r N r badB A B ≠ 0) :
    ∃ p ∈ splits2r r (unionSorted A B), p ≠ (A, B) ∧ p ≠ (B, A) ∧ 0 < commonComp N badB p.1 p.2 := by
  let S := unionSorted A B
  have hSp : S.Pairwise (· < ·) := unionSorted_pairwise hAp hBp
  have hSlen : S.length = 2 * r := by
    have := (unionSorted_length_eq_add_iff hAp hBp).mpr hdisj
    change (unionSorted A B).length = 2 * r; omega
  have hlift : lift2r N r badB S = 4 * sumList (splits2r r S) (fun p => commonComp N badB p.1 p.2) := by
    unfold lift2r; exact ite_eq_left ⟨hSlen, hfree⟩
  have hmem := pair_mem_splits2r hr hAp hBp hAlen hBlen hdisj
  have hnod := splits2r_nodup (r := r) hSp
  -- Notice `(A, B)` and `(B, A)` cannot BOTH be in `splits2r r S` because `s0 ∈ I` and `A ∩ B = ∅`!
  -- Extract the unique hit `p0 ∈ {(A, B), (B, A)}` in `splits2r r S`!
  have hex : ∃ p0 ∈ splits2r r S, (p0 = (A, B) ∨ p0 = (B, A)) ∧ commonComp N badB p0.1 p0.2 = commonComp N badB A B := by
    rcases hmem with h1 | h2
    · exact ⟨(A, B), h1, Or.inl rfl, rfl⟩
    · exact ⟨(B, A), h2, Or.inr rfl, commonComp_symm N badB B A⟩
  rcases hex with ⟨p0, hp0_mem, hp0_eq, hp0_val⟩
  have hother : ∀ p ∈ splits2r r S, p ≠ p0 → p ≠ (A, B) ∧ p ≠ (B, A) := by
    intro p hp hne
    -- Every `p = (I, J) ∈ splits2r r S` has `S.head ∈ I`; since `A ∩ B = ∅`, only one of `A, B` contains `S.head`!
    cases hS : S with
    | nil => rw [hS] at hSlen; simp at hSlen; omega
    | cons s0 rest =>
      have hs0_in_p : s0 ∈ p.1 := by
        rw [hS] at hp; unfold splits2r at hp
        rcases List.mem_map.mp hp with ⟨I', _, rfl⟩; exact List.mem_cons_self ..
      have hs0_in_p0 : s0 ∈ p0.1 := by
        rw [hS] at hp0_mem; unfold splits2r at hp0_mem
        rcases List.mem_map.mp hp0_mem with ⟨I', _, rfl⟩; exact List.mem_cons_self ..
      rcases hp0_eq with rfl | rfl
      · refine ⟨hne, ?_⟩
        intro hBA; subst hBA
        exact hdisj s0 hs0_in_p0 hs0_in_p
      · refine ⟨?_, hne⟩
        intro hAB; subst hAB
        exact hdisj s0 hs0_in_p hs0_in_p0
  -- Split `sumList (splits2r r S)` into `p = p0` plus `p ≠ p0`!
  have hsum_split : sumList (splits2r r S) (fun p => commonComp N badB p.1 p.2) =
      commonComp N badB A B +
      sumList (splits2r r S) (fun p => if p = p0 then 0 else commonComp N badB p.1 p.2) := by
    have h1 : sumList (splits2r r S) (fun p => commonComp N badB p.1 p.2) =
        sumList (splits2r r S) (fun p => if p = p0 then commonComp N badB p.1 p.2 else 0) +
        sumList (splits2r r S) (fun p => if p = p0 then 0 else commonComp N badB p.1 p.2) := by
      rw [← sumList_add]
      apply sumList_congr; intro p _
      by_cases h : p = p0 <;> simp [h]
    rw [h1, sumList_single hnod hp0_mem, hp0_val]
  have hrem_eq : rem2r N r badB A B =
      -4 * sumList (splits2r r S) (fun p => if p = p0 then 0 else commonComp N badB p.1 p.2) := by
    unfold rem2r
    change 4 * commonComp N badB A B - lift2r N r badB S = _
    rw [hlift, hsum_split]
    omega
  have hsum_nz : sumList (splits2r r S) (fun p => if p = p0 then 0 else commonComp N badB p.1 p.2) ≠ 0 := by
    intro hz; rw [hz, Int.mul_zero] at hrem_eq; exact hnz hrem_eq
  -- Therefore some `p ∈ splits2r r S` with `p ≠ p0` has `commonComp > 0`!
  apply Classical.byContradiction
  intro hno
  apply hsum_nz
  apply sumList_eq_zero
  intro p hp
  by_cases hpp0 : p = p0
  · simp [hpp0]
  · simp only [hpp0, ↓reduceIte]
    have hnn := commonComp_nonneg N badB p.1 p.2
    have hnotpos : ¬ (0 < commonComp N badB p.1 p.2) := by
      intro hpos
      have ho := hother p hp hpp0
      exact hno ⟨p, hp, ho.1, ho.2, hpos⟩
    omega

/-! ## Section 3. Universal `Q₁` Vertex-Completion SoS & Exact Quadratic Split -/

/-- The vertex-completion Sum-of-Squares form:
    `Q1Sum N r q badB U = ∑_{z < N} ((q - 1) * U [z] - 2 * ∑_{|B| = r, z ∉ B, badB (z :: B)} U B)² ≥ 0`. -/
def Q1Sum (N r : Nat) (q : Int) (badB : List Nat → Bool) (U : List Nat → Int) : Int :=
  sumList (rangeList N) (fun z =>
    let L := (q - 1) * U [z] - 2 * sumList (allSubsetsUpTo N r) (fun B =>
      if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then U B else 0)
    L * L)

theorem Q1Sum_nonneg (N r : Nat) (q : Int) (badB : List Nat → Bool) (U : List Nat → Int) :
    0 ≤ Q1Sum N r q badB U :=
  sumList_nonneg (fun _ _ => sq_nonneg _)

/-- Exact algebraic expansion of `Q1Sum`:
    `Q1Sum = (q - 1)² ∑_{|A|=1} U_A² - 4 (q - 1) ∑_{|A|=1,|B|=r} U_A U_B [comp] + 4 ∑_{|A|=r,|B|=r} U_A U_B commonComp(A, B)`. -/
theorem Q1Sum_expand (N r : Nat) (hr : 1 ≤ r) (q : Int) (badB : List Nat → Bool) (U : List Nat → Int) :
    Q1Sum N r q badB U =
    (q - 1) * (q - 1) * sumList (allSubsetsUpTo N r) (fun A => if A.length = 1 then U A * U A else 0)
    - 4 * (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          match A with
          | [z] => if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then U [z] * U B else 0
          | _ => 0))
    + 4 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = r then U A * U B * commonComp N badB A B else 0)) := by
  -- First expand `(a - 2 * S)^2 = a^2 - 4 * a * S + 4 * S^2` inside `sumList (rangeList N)`!
  unfold Q1Sum
  let S (z : Nat) : Int := sumList (allSubsetsUpTo N r) (fun B =>
    if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then U B else 0)
  have hexp : ∀ z ∈ rangeList N,
      ((q - 1) * U [z] - 2 * S z) * ((q - 1) * U [z] - 2 * S z) =
      ((q - 1) * (q - 1)) * (U [z] * U [z]) - 4 * (q - 1) * (U [z] * S z) + 4 * (S z * S z) := by
    intro z _
    let a : Int := q - 1
    let u : Int := U [z]
    let s : Int := S z
    change (a * u - 2 * s) * (a * u - 2 * s) = a * a * (u * u) - 4 * a * (u * s) + 4 * (s * s)
    simp only [Int.sub_mul, Int.mul_sub]
    have t1 : a * u * (a * u) = a * a * (u * u) := by ac_rfl
    have t2 : a * u * (2 * s) = 2 * (a * (u * s)) := by ac_rfl
    have t3 : 2 * s * (a * u) = 2 * (a * (u * s)) := by ac_rfl
    have t4 : 2 * s * (2 * s) = 4 * (s * s) := by ac_rfl
    have t5 : 4 * a * (u * s) = 4 * (a * (u * s)) := by ac_rfl
    rw [t1, t2, t3, t4, t5]; omega
  rw [sumList_congr hexp, sumList_add, sumList_sub,
      sumList_mul_left, sumList_mul_left, sumList_mul_left]
  -- Helper: summing any `f [z]` over `z ∈ rangeList N` equals summing over `A ∈ allSubsetsUpTo N r` with `A.length = 1`!
  have hsingle_sum : ∀ (g : Nat → Int),
      sumList (rangeList N) g =
      sumList (allSubsetsUpTo N r) (fun A => match A with | [z] => g z | _ => 0) := by
    intro g
    have h1 : sumList (allSubsetsUpTo N r) (fun A => match A with | [z] => g z | _ => 0) =
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (rangeList N) (fun z => if A = [z] then g z else 0)) := by
      apply sumList_congr; intro A hA
      obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
      cases A with
      | nil =>
        apply Eq.symm; apply sumList_eq_zero; intro z _; simp
      | cons z rest =>
        cases rest with
        | nil =>
          have hzN : z < N := hAc.2 z (List.mem_cons_self ..)
          have hzm : z ∈ rangeList N := List.mem_range.mpr hzN
          have hnod : (rangeList N).Nodup := pairwise_lt_nodup (rangeList_pairwise N)
          have hc : ∀ w ∈ rangeList N, (if ([z] : List Nat) = [w] then g w else 0) = (if w = z then g w else 0) := by
            intro w _; by_cases h : w = z
            · subst h; simp
            · have hne : ([z] : List Nat) ≠ [w] := fun heq => h (List.cons.inj heq).1.symm
              rw [ite_eq_right hne, ite_eq_right h]
          rw [sumList_congr hc, sumList_single hnod hzm]
        | cons _ _ =>
          apply Eq.symm; apply sumList_eq_zero; intro z _; simp
    rw [h1, sumList_swap]
    apply sumList_congr; intro z hz
    have hzN : z < N := List.mem_range.mp hz
    have hzm : [z] ∈ allSubsetsUpTo N r :=
      mem_allSubsetsUpTo.mpr ⟨⟨List.pairwise_singleton _ z, fun x hx => by simp at hx; omega⟩, by simp; omega⟩
    have hc : ∀ A ∈ allSubsetsUpTo N r, (if A = [z] then g z else 0) = (if A = [z] then (fun _ => g z) A else 0) :=
      fun _ _ => rfl
    exact (sumList_single (allSubsetsUpTo_nodup N r) hzm (fun _ => g z)).symm
  -- Match term 1:
  have hT1 : sumList (rangeList N) (fun z => U [z] * U [z]) =
      sumList (allSubsetsUpTo N r) (fun A => if A.length = 1 then U A * U A else 0) := by
    rw [hsingle_sum]
    apply sumList_congr; intro A _
    cases A with
    | nil => rfl
    | cons z rest => cases rest <;> rfl
  -- Match term 2:
  have hT2 : sumList (rangeList N) (fun z => U [z] * S z) =
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          match A with
          | [z] => if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then U [z] * U B else 0
          | _ => 0)) := by
    rw [hsingle_sum (fun z => U [z] * S z)]
    apply sumList_congr; intro A _
    cases A with
    | nil => exact (sumList_zero _).symm
    | cons z rest =>
      cases rest with
      | nil =>
        dsimp only [S]
        rw [← sumList_mul_left]
        apply sumList_congr; intro B _
        split <;> simp
      | cons _ _ => exact (sumList_zero _).symm
  -- Match term 3:
  have hT3 : sumList (rangeList N) (fun z => S z * S z) =
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = r then U A * U B * commonComp N badB A B else 0)) := by
    have hsq : ∀ z ∈ rangeList N, S z * S z =
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if A.length = r ∧ B.length = r ∧ z ∉ A ∧ z ∉ B ∧
               badB (insertSorted z A) = true ∧ badB (insertSorted z B) = true
            then U A * U B else 0)) := by
      intro z _
      dsimp only [S]
      rw [← sumList_mul_right]
      apply sumList_congr; intro A _
      by_cases hA : A.length = r ∧ z ∉ A ∧ badB (insertSorted z A) = true
      · rw [ite_eq_left hA, ← sumList_mul_left]
        apply sumList_congr; intro B _
        by_cases hB : B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true
        · have hAB : A.length = r ∧ B.length = r ∧ z ∉ A ∧ z ∉ B ∧
              badB (insertSorted z A) = true ∧ badB (insertSorted z B) = true :=
            ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2, hB.2.2⟩
          rw [ite_eq_left hB, ite_eq_left hAB]
        · have hnAB : ¬ (A.length = r ∧ B.length = r ∧ z ∉ A ∧ z ∉ B ∧
              badB (insertSorted z A) = true ∧ badB (insertSorted z B) = true) :=
            fun h => hB ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
          rw [ite_eq_right hB, ite_eq_right hnAB, Int.mul_zero]
      · rw [ite_eq_right hA, Int.zero_mul]
        apply Eq.symm; apply sumList_eq_zero; intro B _
        have hnAB : ¬ (A.length = r ∧ B.length = r ∧ z ∉ A ∧ z ∉ B ∧
            badB (insertSorted z A) = true ∧ badB (insertSorted z B) = true) :=
          fun h => hA ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
        rw [ite_eq_right hnAB]
    rw [sumList_congr hsq, sumList_swap]
    apply sumList_congr; intro A _
    rw [sumList_swap]
    apply sumList_congr; intro B _
    by_cases hAB : A.length = r ∧ B.length = r
    · rw [ite_eq_left hAB]
      have hcnt : sumList (rangeList N) (fun z =>
          if A.length = r ∧ B.length = r ∧ z ∉ A ∧ z ∉ B ∧
             badB (insertSorted z A) = true ∧ badB (insertSorted z B) = true
          then U A * U B else 0) =
          (((rangeList N).filter (fun z =>
            !(decide (z ∈ A)) && !(decide (z ∈ B)) &&
            badB (insertSorted z A) && badB (insertSorted z B))).length : Int) * (U A * U B) := by
        have hf : ∀ (L : List Nat) (P : Nat → Bool) (c : Int),
            sumList L (fun z => if P z = true then c else 0) = ((L.filter P).length : Int) * c := by
          intro L P c
          induction L with
          | nil => simp [sumList]
          | cons a as ih =>
            cases hPa : P a
            · simp [sumList, List.filter, hPa, ih]
            · simp only [sumList, List.filter, hPa, ↓reduceIte, List.length_cons, ih,
                Int.natCast_succ, Int.add_mul, Int.one_mul]; omega
        rw [← hf (rangeList N) (fun z => !(decide (z ∈ A)) && !(decide (z ∈ B)) &&
            badB (insertSorted z A) && badB (insertSorted z B)) (U A * U B)]
        apply sumList_congr; intro z _
        have hiff : (A.length = r ∧ B.length = r ∧ z ∉ A ∧ z ∉ B ∧
            badB (insertSorted z A) = true ∧ badB (insertSorted z B) = true) ↔
            ((!(decide (z ∈ A)) && !(decide (z ∈ B)) &&
              badB (insertSorted z A) && badB (insertSorted z B)) = true) := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          exact ⟨fun h => ⟨⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩,
                 fun h => ⟨hAB.1, hAB.2, h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
        by_cases hc : (!(decide (z ∈ A)) && !(decide (z ∈ B)) &&
            badB (insertSorted z A) && badB (insertSorted z B)) = true
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
      rw [hcnt]; unfold commonComp; exact Int.mul_comm _ _
    · rw [ite_eq_right hAB]
      apply sumList_eq_zero; intro z _
      have hno : ¬ (A.length = r ∧ B.length = r ∧ z ∉ A ∧ z ∉ B ∧
          badB (insertSorted z A) = true ∧ badB (insertSorted z B) = true) :=
        fun h => hAB ⟨h.1, h.2.1⟩
      rw [ite_eq_right hno]
  rw [hT1, hT2, hT3]; rfl

/-- The critical-diagonal Order-`r` Lasserre moment vector at scale `D = 2 * (q - 1) * q^{2r}`:
    `critMoment N r q badB S = 2 * (q - 1) * bernoulliMoment r 1 q badB S + lift2r N r badB S`. -/
def critMoment (N r : Nat) (q : Int) (badB : List Nat → Bool) (S : List Nat) : Int :=
  2 * (q - 1) * bernoulliMoment r 1 q badB S + lift2r N r badB S

/-- **Master Critical-Diagonal Quadratic Form Split (`quad_critMoment_split`)**:
    For ANY `r ≥ 3`, `q ≥ 2`, `N : Nat`, any `badB` with minimum bad length `≥ r + 1`, and ANY `v`:
    ```
    quadLasserre N r (critMoment N r q badB) v
      = 2*(q - 1) * U_∅²  +  (q - 1)² * ∑_{|A|=1} U_A²  +  Q1Sum N r q badB U
      + (q - 1) * (∑_{2 ≤ |A| ≤ r} (q - 1)^{|A|} U_A² - 2 * ∑_{2 ≤ |A|,|B| ≤ r} U_A U_B Δ(A, B))
      + (∑_{|A|=r} (q - 1)^{r+1} U_A² - ∑_{|A|=r,|B|=r} U_A U_B rem2r(A, B))
    ```
    plus nonnegative spare diagonal `(q - 1) * ∑_{2 ≤ |A| < r} (q - 1)^{|A|} U_A²`! -/
theorem quad_critMoment_split {N r : Nat} {q : Int} {badB : List Nat → Bool}
    (hr : 3 ≤ r) (hq : 2 ≤ q)
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length)
    (v : List Nat → Int) :
    let U := mobiusU N r 1 q v
    quadLasserre N r (critMoment N r q badB) v =
    2 * (q - 1) * sumList (allSubsetsUpTo N r) (fun A => if A.length = 0 then U A * U A else 0)
    + (q - 1) * (q - 1) * sumList (allSubsetsUpTo N r) (fun A => if A.length = 1 then U A * U A else 0)
    + Q1Sum N r q badB U
    + (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
        if 2 ≤ A.length ∧ A.length < r then (q - 1) ^ A.length * (U A * U A) else 0)
    + (q - 1) * (
        sumList (allSubsetsUpTo N r) (fun A => if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)
        - 2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)))
    + (sumList (allSubsetsUpTo N r) (fun A => if A.length = r then (q - 1) * (q - 1) ^ r * (U A * U A) else 0)
        - sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if A.length = r ∧ B.length = r then U A * U B * rem2r N r badB A B else 0))) := by
  intro U
  -- Step 1: Split `quadLasserre (critMoment)` into `2*(q-1) * quadLasserre (bernoulliMoment)` + `quadLasserre (lift2r)`!
  have hlin : quadLasserre N r (critMoment N r q badB) v =
      2 * (q - 1) * quadLasserre N r (bernoulliMoment r 1 q badB) v +
      quadLasserre N r (lift2r N r badB) v := by
    unfold quadLasserre critMoment
    rw [← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro I _
    rw [← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro J _
    rw [Int.mul_add]; ac_rfl
  -- Step 2: Convert `quadLasserre (lift2r)` directly to `U`-basis via `mobiusU_top_eq`!
  have hlift_U : quadLasserre N r (lift2r N r badB) v =
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = r then U A * U B * lift2r N r badB (unionSorted A B) else 0)) := by
    unfold quadLasserre
    apply sumList_congr; intro A hA
    apply sumList_congr; intro B hB
    obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
    by_cases hABr : A.length = r ∧ B.length = r
    · rw [ite_eq_left hABr]
      dsimp only [U]
      rw [mobiusU_top_eq N r 1 q v hA hABr.1, mobiusU_top_eq N r 1 q v hB hABr.2]
    · rw [ite_eq_right hABr]
      have hne : (unionSorted A B).length ≠ 2 * r := by
        have hle := unionSorted_length_le hAc.1 hBc.1
        omega
      have hl0 : lift2r N r badB (unionSorted A B) = 0 := by
        unfold lift2r; exact ite_eq_right (fun h => hne h.1)
      rw [hl0, Int.mul_zero]
  rw [hlin, quad_bernoulli_mobius_decomp N r (by omega) badB v, hlift_U]
  -- Step 3: Split diagonal `∑_A (q-1)^|A| U_A^2` by `|A| = 0, |A| = 1, 2 ≤ |A| < r, |A| = r`!
  have h1pow : ∀ n : Nat, (1 : Int) ^ n = 1 := fun n => by
    induction n with | zero => rfl | succ k ih => rw [Int.pow_succ, ih]; decide
  have hdiag_split :
      2 * (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
        (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) =
      2 * (q - 1) * sumList (allSubsetsUpTo N r) (fun A => if A.length = 0 then U A * U A else 0)
      + 2 * (q - 1) * (q - 1) * sumList (allSubsetsUpTo N r) (fun A => if A.length = 1 then U A * U A else 0)
      + (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
          if 2 ≤ A.length ∧ A.length < r then (q - 1) ^ A.length * (U A * U A) else 0)
      + (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
          if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)
      + sumList (allSubsetsUpTo N r) (fun A =>
          if A.length = r then (q - 1) * (q - 1) ^ r * (U A * U A) else 0) := by
    rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left,
        ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add]
    apply sumList_congr; intro A hA
    obtain ⟨_, hAlen⟩ := mem_allSubsetsUpTo.mp hA
    rw [h1pow, Int.one_mul]
    by_cases h0 : A.length = 0
    · have hne1 : A.length ≠ 1 := by omega
      have hn2 : ¬ (2 ≤ A.length) := by omega
      have hn2r : ¬ (2 ≤ A.length ∧ A.length < r) := by omega
      have hner : A.length ≠ r := by omega
      rw [ite_eq_left h0, ite_eq_right hne1, ite_eq_right hn2r, ite_eq_right hn2, ite_eq_right hner, h0]
      simp only [Int.pow_zero, Int.one_mul, Int.mul_zero, Int.add_zero]
    · by_cases h1 : A.length = 1
      · have hn2 : ¬ (2 ≤ A.length) := by omega
        have hn2r : ¬ (2 ≤ A.length ∧ A.length < r) := by omega
        have hner : A.length ≠ r := by omega
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right hn2r, ite_eq_right hn2, ite_eq_right hner, h1]
        simp only [Int.pow_one, Int.mul_zero, Int.zero_add, Int.add_zero]
        ac_rfl
      · have hge2 : 2 ≤ A.length := by omega
        by_cases hlt : A.length < r
        · have hner : A.length ≠ r := by omega
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left ⟨hge2, hlt⟩, ite_eq_left hge2, ite_eq_right hner]
          simp only [Int.mul_zero, Int.zero_add, Int.add_zero]
          have h2q : 2 * (q - 1) = (q - 1) + (q - 1) := by omega
          rw [h2q, Int.add_mul]
        · have heqr : A.length = r := by omega
          have hn2r : ¬ (2 ≤ A.length ∧ A.length < r) := by omega
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hn2r, ite_eq_left hge2, ite_eq_left heqr, heqr]
          simp only [Int.mul_zero, Int.zero_add, Int.add_zero]
          have h2q : 2 * (q - 1) = (q - 1) + (q - 1) := by omega
          rw [h2q, Int.add_mul, Int.mul_assoc]
  -- Step 4: Split `∑_{A, B} U A * U B * deltaInt` into `(1, r)` + `(r, 1)` + `(≥ 2, ≥ 2)`!
  -- Every pair `(A, B)` with `|A| = 0`, `|B| = 0`, or `|A| = 1 ∧ |B| < r`, or `|B| = 1 ∧ |A| < r` has `|A| + |B| ≤ r`, so `deltaInt = 0`!
  have hdel_split :
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B)) =
      2 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          match A with
          | [z] => if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then U [z] * U B else 0
          | _ => 0))
      + sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) := by
    let F1r (A B : List Nat) : Int :=
      match A with
      | [z] => if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then U [z] * U B else 0
      | _ => 0
    have hsym_F : sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => F1r B A)) =
        sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => F1r A B)) := by
      rw [sumList_swap]
    have h2F : 2 * sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => F1r A B)) =
        sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => F1r A B + F1r B A)) := by
      have h3 : sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => F1r A B + F1r B A)) =
          sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => F1r A B)) +
          sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => F1r B A)) := by
        rw [sumList_congr (fun A _ => sumList_add _ _ _), sumList_add]
      rw [h3, hsym_F]; omega
    change _ = 2 * sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => F1r A B)) + _
    rw [h2F, ← sumList_add]
    apply sumList_congr; intro A hA
    rw [← sumList_add]
    apply sumList_congr; intro B hB
    obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
    by_cases h2 : 2 ≤ A.length ∧ 2 ≤ B.length
    · rw [ite_eq_left h2]
      have hfA : F1r A B = 0 := by cases A with | nil => rfl | cons _ t => cases t with | nil => simp at h2 | cons _ _ => rfl
      have hfB : F1r B A = 0 := by cases B with | nil => rfl | cons _ t => cases t with | nil => simp at h2 | cons _ _ => rfl
      rw [hfA, hfB]; omega
    · rw [ite_eq_right h2, Int.add_zero]
      -- At least one of `A, B` has length `≤ 1`!
      by_cases hA1 : A.length = 1
      · cases hAeq : A with
        | nil => rw [hAeq] at hA1; simp at hA1
        | cons z rest =>
          cases rest with
          | cons _ _ => rw [hAeq] at hA1; simp at hA1
          | nil =>
            have hfB : F1r B [z] = 0 := by
              cases B with
              | nil => rfl
              | cons w wt =>
                cases wt with
                | nil => dsimp only [F1r]; simp; omega
                | cons _ _ => rfl
            rw [hfB, Int.add_zero]
            have hd := deltaInt_singleton_exact (q := q) hmin z hBc.1 hBlen
            rw [hd]
            dsimp only [F1r]
            split <;> simp
      · by_cases hB1 : B.length = 1
        · cases hBeq : B with
          | nil => rw [hBeq] at hB1; simp at hB1
          | cons z rest =>
            cases rest with
            | cons _ _ => rw [hBeq] at hB1; simp at hB1
            | nil =>
              have hfA : F1r A [z] = 0 := by
                cases A with
                | nil => rfl
                | cons w wt => cases wt with | nil => simp at hA1 | cons _ _ => rfl
              rw [hfA, Int.zero_add]
              rw [deltaInt_symm 1 q badB hAc.1 (List.pairwise_singleton _ z)]
              have hd := deltaInt_singleton_exact (q := q) hmin z hAc.1 hAlen
              rw [hd]
              dsimp only [F1r]
              split <;> simp [Int.mul_comm]
        · -- Neither has length 1, and not both ≥ 2 -> at least one is empty, so `|A| + |B| ≤ r`!
          have hle : A.length + B.length ≤ r := by omega
          rw [deltaInt_eq_zero_of_sum_le hmin hAc.1 hBc.1 hle, Int.mul_zero]
          have hfA : F1r A B = 0 := by cases A with | nil => rfl | cons _ t => cases t with | nil => simp at hA1 | cons _ _ => rfl
          have hfB : F1r B A = 0 := by cases B with | nil => rfl | cons _ t => cases t with | nil => simp at hB1 | cons _ _ => rfl
          rw [hfA, hfB]; omega
  -- Step 5: Combine `Q1Sum_expand`, `hdiag_split`, `hdel_split`, and `rem2r`!
  rw [Q1Sum_expand N r (by omega) q badB U]
  have hrem_combine :
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = r then U A * U B * rem2r N r badB A B else 0)) =
      4 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = r then U A * U B * commonComp N badB A B else 0))
      - sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if A.length = r ∧ B.length = r then U A * U B * lift2r N r badB (unionSorted A B) else 0)) := by
    rw [← sumList_mul_left, ← sumList_sub]
    apply sumList_congr; intro A _
    rw [← sumList_mul_left, ← sumList_sub]
    apply sumList_congr; intro B _
    by_cases hAB : A.length = r ∧ B.length = r
    · rw [ite_eq_left hAB, ite_eq_left hAB, ite_eq_left hAB]
      unfold rem2r; rw [Int.mul_sub]; ac_rfl
    · simp [hAB]
  rw [Int.mul_sub]
  dsimp only [U] at hdiag_split hdel_split hrem_combine ⊢
  rw [hdiag_split, hdel_split, hrem_combine]
  let S0 := sumList (allSubsetsUpTo N r) (fun A => if A.length = 0 then mobiusU N r 1 q v A * mobiusU N r 1 q v A else 0)
  let S1 := sumList (allSubsetsUpTo N r) (fun A => if A.length = 1 then mobiusU N r 1 q v A * mobiusU N r 1 q v A else 0)
  let Ssp := sumList (allSubsetsUpTo N r) (fun A => if 2 ≤ A.length ∧ A.length < r then (q - 1) ^ A.length * (mobiusU N r 1 q v A * mobiusU N r 1 q v A) else 0)
  let Sge2 := sumList (allSubsetsUpTo N r) (fun A => if 2 ≤ A.length then (q - 1) ^ A.length * (mobiusU N r 1 q v A * mobiusU N r 1 q v A) else 0)
  let Sr := sumList (allSubsetsUpTo N r) (fun A => if A.length = r then (q - 1) * (q - 1) ^ r * (mobiusU N r 1 q v A * mobiusU N r 1 q v A) else 0)
  let S1r := sumList (allSubsetsUpTo N r) (fun A =>
    sumList (allSubsetsUpTo N r) (fun B =>
      match A with
      | [z] => if B.length = r ∧ z ∉ B ∧ badB (insertSorted z B) = true then mobiusU N r 1 q v [z] * mobiusU N r 1 q v B else 0
      | _ => 0))
  let S22 := sumList (allSubsetsUpTo N r) (fun A =>
    sumList (allSubsetsUpTo N r) (fun B =>
      if 2 ≤ A.length ∧ 2 ≤ B.length then mobiusU N r 1 q v A * mobiusU N r 1 q v B * deltaInt 1 q badB A B else 0))
  let Scc := sumList (allSubsetsUpTo N r) (fun A =>
    sumList (allSubsetsUpTo N r) (fun B =>
      if A.length = r ∧ B.length = r then mobiusU N r 1 q v A * mobiusU N r 1 q v B * commonComp N badB A B else 0))
  let Slift := sumList (allSubsetsUpTo N r) (fun A =>
    sumList (allSubsetsUpTo N r) (fun B =>
      if A.length = r ∧ B.length = r then mobiusU N r 1 q v A * mobiusU N r 1 q v B * lift2r N r badB (unionSorted A B) else 0))
  change ((((2 * (q - 1) * S0 + 2 * (q - 1) * (q - 1) * S1) + (q - 1) * Ssp) + (q - 1) * Sge2) + Sr)
    - 2 * (q - 1) * (2 * S1r + S22) + Slift =
    (((2 * (q - 1) * S0 + (q - 1) * (q - 1) * S1) + (((q - 1) * (q - 1) * S1 - 4 * (q - 1) * S1r) + 4 * Scc))
      + (q - 1) * Ssp)
    + (q - 1) * (Sge2 - 2 * S22) + (Sr - (4 * Scc - Slift))
  have h1 : 2 * (q - 1) * (q - 1) * S1 = (q - 1) * (q - 1) * S1 + (q - 1) * (q - 1) * S1 := by
    have h := Int.add_mul ((q - 1) * (q - 1)) ((q - 1) * (q - 1)) S1
    have h2 : 2 * (q - 1) * (q - 1) = (q - 1) * (q - 1) + (q - 1) * (q - 1) := by
      rw [Int.mul_assoc]; omega
    rw [h2, h]
  have h2 : 2 * (q - 1) * (2 * S1r + S22) = 4 * (q - 1) * S1r + (q - 1) * (2 * S22) := by
    rw [Int.mul_add]
    have ha : 2 * (q - 1) * (2 * S1r) = 4 * (q - 1) * S1r := by
      have p1 : 2 * (q - 1) * (2 * S1r) = (2 * 2) * ((q - 1) * S1r) := by ac_rfl
      have p2 : (4 : Int) * (q - 1) * S1r = (2 * 2) * ((q - 1) * S1r) := by
        change (2 * 2 : Int) * (q - 1) * S1r = _; ac_rfl
      rw [p1, p2]
    have hb : 2 * (q - 1) * S22 = (q - 1) * (2 * S22) := by ac_rfl
    rw [ha, hb]
  have h3 : (q - 1) * (Sge2 - 2 * S22) = (q - 1) * Sge2 - (q - 1) * (2 * S22) := Int.mul_sub _ _ _
  rw [h1, h2, h3]
  omega

/-! ## Section 4. Critical-Diagonal Hypergraph, 2-Step Pool & Row-Support Domination -/

/-- **Abstract Critical-Diagonal Hypergraph Specification (`k = r + 1`)**:
    Extends `BoundedCodegreeHypergraph (r + 1) Δ₂ badB` with bounded twin-completion degree `≤ T₂`:
    for every `u < v`, an explicit list `twinsThrough u v` of length `≤ T₂` (each element of length `≤ r`)
    contains every `r`-element subset `J` (`u, v ∉ J`) such that BOTH `insertSorted u J` and
    `insertSorted v J` are hyperedges! -/
structure CriticalDiagonalHypergraph (r Δ₂ T₂ : Nat) (badB : List Nat → Bool)
    extends BoundedCodegreeHypergraph (r + 1) Δ₂ badB where
  twinsThrough : Nat → Nat → List (List Nat)
  twinsThrough_len : ∀ u v, u < v → (twinsThrough u v).length ≤ T₂
  twinsThrough_elem_len : ∀ u v, u < v → ∀ J ∈ twinsThrough u v, J.length ≤ r
  twinsThrough_complete : ∀ u v J, u < v → J.Pairwise (· < ·) → J.length = r →
    u ∉ J → v ∉ J → badB (insertSorted u J) = true → badB (insertSorted v J) = true →
    J ∈ twinsThrough u v

/-- One-step vertex expansion from a pool `P`: `P` plus all vertices of edges hitting `P` in `≥ 2` points
    plus all twin-completion vertices of pairs in `P`. -/
def expandPool {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (P : List Nat) : List Nat :=
  sortDedup (P ++
    P.flatMap (fun u =>
      (P.filter (fun v => decide (u < v))).flatMap (fun v =>
        (H.edgesThrough u v).flatten ++ (H.twinsThrough u v).flatten)))

theorem mem_expandPool_self {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) {P : List Nat} {x : Nat} (hx : x ∈ P) :
    x ∈ expandPool H P := by
  unfold expandPool
  rw [mem_sortDedup, List.mem_append]
  exact Or.inl hx

theorem mem_expandPool_of_edge {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) {P E : List Nat} {u v y : Nat}
    (huv : u < v) (huP : u ∈ P) (hvP : v ∈ P) (hEdge : H.isEdge E)
    (huE : u ∈ E) (hvE : v ∈ E) (hyE : y ∈ E) :
    y ∈ expandPool H P := by
  unfold expandPool
  rw [mem_sortDedup, List.mem_append]
  refine Or.inr ?_
  rw [List.mem_flatMap]
  refine ⟨u, huP, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨v, List.mem_filter.mpr ⟨hvP, decide_eq_true huv⟩, ?_⟩
  rw [List.mem_append]
  refine Or.inl ?_
  rw [List.mem_flatten]
  exact ⟨E, H.edgesThrough_complete u v E huv hEdge huE hvE, hyE⟩

theorem mem_expandPool_of_twin {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) {P J : List Nat} {u v y : Nat}
    (huv : u < v) (huP : u ∈ P) (hvP : v ∈ P) (hJp : J.Pairwise (· < ·)) (hJlen : J.length = r)
    (huJ : u ∉ J) (hvJ : v ∉ J) (hE1 : badB (insertSorted u J) = true) (hE2 : badB (insertSorted v J) = true)
    (hyJ : y ∈ J) :
    y ∈ expandPool H P := by
  unfold expandPool
  rw [mem_sortDedup, List.mem_append]
  refine Or.inr ?_
  rw [List.mem_flatMap]
  refine ⟨u, huP, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨v, List.mem_filter.mpr ⟨hvP, decide_eq_true huv⟩, ?_⟩
  rw [List.mem_append]
  refine Or.inr ?_
  rw [List.mem_flatten]
  exact ⟨J, H.twinsThrough_complete u v J huv hJp hJlen huJ hvJ hE1 hE2, hyJ⟩

/-- Explicit constant length bound on `expandPool H P`. -/
theorem expandPool_length_le {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (P : List Nat) :
    (expandPool H P).length ≤ P.length + P.length * P.length * (Δ₂ * (r + 1) + T₂ * r) := by
  unfold expandPool
  have h1 := sortDedup_length_le (P ++ P.flatMap (fun u =>
    (P.filter (fun v => decide (u < v))).flatMap (fun v =>
      (H.edgesThrough u v).flatten ++ (H.twinsThrough u v).flatten)))
  rw [List.length_append] at h1
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ L, (f x).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
    intro α β L f B hB
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hB x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
      omega
  have hflatten : ∀ (LL : List (List Nat)) (B : Nat),
      (∀ E ∈ LL, E.length ≤ B) → LL.flatten.length ≤ LL.length * B := by
    intro LL B hB
    induction LL with
    | nil => simp
    | cons E Es ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hE := hB E (List.mem_cons_self ..)
      have hEs := ih (fun X hX => hB X (List.mem_cons_of_mem E hX))
      omega
  have houter := hflat P (fun u =>
      (P.filter (fun v => decide (u < v))).flatMap (fun v =>
        (H.edgesThrough u v).flatten ++ (H.twinsThrough u v).flatten))
      (P.length * (Δ₂ * (r + 1) + T₂ * r)) (fun u _ => by
    have hinner := hflat (P.filter (fun v => decide (u < v)))
      (fun v => (H.edgesThrough u v).flatten ++ (H.twinsThrough u v).flatten)
      (Δ₂ * (r + 1) + T₂ * r) (fun v hv => by
        have huv : u < v := of_decide_eq_true (List.mem_filter.mp hv).2
        rw [List.length_append]
        have he := Nat.le_trans (hflatten (H.edgesThrough u v) (r + 1) (H.edgesThrough_elem_len u v huv))
          (Nat.mul_le_mul_right (r + 1) (H.edgesThrough_len u v huv))
        have ht := Nat.le_trans (hflatten (H.twinsThrough u v) r (H.twinsThrough_elem_len u v huv))
          (Nat.mul_le_mul_right r (H.twinsThrough_len u v huv))
        omega)
    exact Nat.le_trans hinner (Nat.mul_le_mul_right _ (List.length_filter_le _ _)))
  have hassoc : P.length * (P.length * (Δ₂ * (r + 1) + T₂ * r)) =
      P.length * P.length * (Δ₂ * (r + 1) + T₂ * r) := by rw [Nat.mul_assoc]
  omega

/-- Two-step critical vertex pool `critPool H A := expandPool H (expandPool H A)`. -/
def critPool {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (A : List Nat) : List Nat :=
  expandPool H (expandPool H A)

def critPoolBound1 (r Δ₂ T₂ : Nat) : Nat :=
  r + r * r * (Δ₂ * (r + 1) + T₂ * r)

def critPoolBound2 (r Δ₂ T₂ : Nat) : Nat :=
  let m1 := critPoolBound1 r Δ₂ T₂
  m1 + m1 * m1 * (Δ₂ * (r + 1) + T₂ * r)

def critMaxDeg (r Δ₂ T₂ : Nat) : Nat :=
  (critPoolBound2 r Δ₂ T₂ + 1) ^ r

theorem critPool_length_le {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) {A : List Nat} (hAlen : A.length ≤ r) :
    (critPool H A).length ≤ critPoolBound2 r Δ₂ T₂ := by
  have hm1 : (expandPool H A).length ≤ critPoolBound1 r Δ₂ T₂ := by
    have h0 := expandPool_length_le H A
    have hsq : A.length * A.length ≤ r * r := Nat.mul_le_mul hAlen hAlen
    have hm := Nat.mul_le_mul_right (Δ₂ * (r + 1) + T₂ * r) hsq
    unfold critPoolBound1
    omega
  have h2 := expandPool_length_le H (expandPool H A)
  have hsq2 : (expandPool H A).length * (expandPool H A).length ≤
      critPoolBound1 r Δ₂ T₂ * critPoolBound1 r Δ₂ T₂ := Nat.mul_le_mul hm1 hm1
  have hm2 := Nat.mul_le_mul_right (Δ₂ * (r + 1) + T₂ * r) hsq2
  unfold critPool critPoolBound2
  dsimp only
  omega

/-- Helper: extract two ordered distinct elements `u < v` from any `Nodup` list `L` of length `≥ 2`. -/
theorem exists_two_lt_of_nodup {L : List Nat} (hnd : L.Nodup) (hlen : 2 ≤ L.length) :
    ∃ u v, u < v ∧ u ∈ L ∧ v ∈ L := by
  cases L with
  | nil => simp at hlen
  | cons x rest =>
    cases rest with
    | nil => simp at hlen
    | cons y tl =>
      rw [List.nodup_cons] at hnd
      have hne : x ≠ y := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
      by_cases hlt : x < y
      · exact ⟨x, y, hlt, List.mem_cons_self .., List.mem_cons_of_mem x (List.mem_cons_self ..)⟩
      · exact ⟨y, x, by omega, List.mem_cons_of_mem x (List.mem_cons_self ..), List.mem_cons_self ..⟩

/-- Helper: if `L₁, L₂` are `Nodup` subsets of `U` (`U` `Nodup`) with `|L₁| + |L₂| ≥ |U| + 2`,
    then `L₁ ∩ L₂` contains two ordered distinct elements `u < v`! -/
theorem exists_two_inter_of_sum_ge {L₁ L₂ U : List Nat}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (h1U : ∀ x ∈ L₁, x ∈ U) (h2U : ∀ x ∈ L₂, x ∈ U)
    (hsum : U.length + 2 ≤ L₁.length + L₂.length) :
    ∃ u v, u < v ∧ u ∈ L₁ ∧ u ∈ L₂ ∧ v ∈ L₁ ∧ v ∈ L₂ := by
  let inter := L₁.filter (fun x => decide (x ∈ L₂))
  let diff := L₁.filter (fun x => !(decide (x ∈ L₂)))
  have hpart : inter.length + diff.length = L₁.length := by
    have hadd : ∀ (L : List Nat) (f : Nat → Bool),
        (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
      intro L f; induction L with
      | nil => simp
      | cons a as ih => cases hfa : f a <;> simp [List.filter, hfa] <;> omega
    exact hadd L₁ (fun x => decide (x ∈ L₂))
  have hdisj : ∀ x ∈ diff, x ∉ L₂ := by
    intro x hx
    exact of_decide_eq_false (Bool.not_eq_true' _ |>.mp (List.mem_filter.mp hx).2)
  have happ_nd : (diff ++ L₂).Nodup :=
    List.nodup_append.mpr ⟨h1.filter _, h2, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  have happ_sub : ∀ x ∈ diff ++ L₂, x ∈ U := by
    intro x hx
    rcases List.mem_append.mp hx with hxd | hx2
    · exact h1U x (List.mem_filter.mp hxd).1
    · exact h2U x hx2
  have hle := nodup_length_le_of_subset (diff ++ L₂) U happ_nd happ_sub
  rw [List.length_append] at hle
  have hilen : 2 ≤ inter.length := by omega
  obtain ⟨u, v, huv, hu, hv⟩ := exists_two_lt_of_nodup (h1.filter _) hilen
  obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
  obtain ⟨hv1, hv2⟩ := List.mem_filter.mp hv
  exact ⟨u, v, huv, hu1, of_decide_eq_true hu2, hv1, of_decide_eq_true hv2⟩

/-- Helper: every element of `A \ B` and every element of `B \ A` lies in some edge `E ⊆ A ∪ B`
    whenever `deltaInt 1 q badB A B ≠ 0`. -/
theorem deltaInt_nz_mem_edge {k Δ₂ : Nat} {q : Int} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB)
    {A B : List Nat} (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hnz : deltaInt 1 q badB A B ≠ 0) {y : Nat} (hyB : y ∈ B) (hyA : y ∉ A) :
    ∃ E, H.isEdge E ∧ y ∈ E ∧ ∀ x ∈ E, x ∈ unionSorted A B := by
  apply Classical.byContradiction; intro hno
  apply hnz
  apply deltaInt_eq_zero_of_unhit 1 q badB hAp hBp hyB hyA
  intro I hI J' hJ'
  obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAp).mp hI
  obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff (hBp.erase y)).mp hJ'
  have hJ'ins : (insertSorted y J').Pairwise (· < ·) := insertSorted_pairwise hJ'p
  have hU1p := unionSorted_pairwise hIp hJ'ins
  have hU2p := unionSorted_pairwise hIp hJ'p
  cases h1 : badB (unionSorted I (insertSorted y J')) <;> cases h2 : badB (unionSorted I J')
  · rfl
  · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU2p).mp h2
    have h1' : badB (unionSorted I (insertSorted y J')) = true := by
      rw [H.bad_iff_exists_edge _ hU1p]
      refine ⟨E, hEdge, fun x hx => ?_⟩
      rcases (mem_unionSorted I J' x).mp (hEsub x hx) with hxI | hxJ'
      · exact (mem_unionSorted _ _ x).mpr (Or.inl hxI)
      · exact (mem_unionSorted _ _ x).mpr (Or.inr ((mem_insertSorted y x J').mpr (Or.inr hxJ')))
    rw [h1'] at h1; cases h1
  · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU1p).mp h1
    have hyE : y ∈ E := by
      by_cases hy : y ∈ E
      · exact hy
      · exfalso
        have h2' : badB (unionSorted I J') = true := by
          rw [H.bad_iff_exists_edge _ hU2p]
          refine ⟨E, hEdge, fun x hx => ?_⟩
          rcases (mem_unionSorted I (insertSorted y J') x).mp (hEsub x hx) with hxI | hxins
          · exact (mem_unionSorted _ _ x).mpr (Or.inl hxI)
          · rcases (mem_insertSorted y x J').mp hxins with rfl | hxJ'
            · exact False.elim (hy hx)
            · exact (mem_unionSorted _ _ x).mpr (Or.inr hxJ')
        rw [h2'] at h2; cases h2
    have hEsubAB : ∀ x ∈ E, x ∈ unionSorted A B := by
      intro x hx
      rcases (mem_unionSorted I (insertSorted y J') x).mp (hEsub x hx) with hxI | hxins
      · exact (mem_unionSorted A B x).mpr (Or.inl (hIs x hxI))
      · rcases (mem_insertSorted y x J').mp hxins with hxy | hxJ'
        · rw [hxy]; exact (mem_unionSorted A B y).mpr (Or.inr hyB)
        · exact (mem_unionSorted A B x).mpr (Or.inr (List.mem_of_mem_erase (hJ's x hxJ')))
    exact False.elim (hno ⟨E, hEdge, hyE, hEsubAB⟩)
  · rfl

/-- **Critical Support Theorem A (`crit_deltaInt_in_pool`)**:
    For `r ≥ 3`, `A, B ∈ allSubsetsUpTo N r` with `2 ≤ A.length` and `deltaInt 1 q badB A B ≠ 0`,
    EVERY vertex of `B` lies in `critPool H A`! -/
theorem crit_deltaInt_in_pool {r Δ₂ T₂ N : Nat} {q : Int} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB)
    {A B : List Nat} (hA : A ∈ allSubsetsUpTo N r) (hB : B ∈ allSubsetsUpTo N r)
    (hAge2 : 2 ≤ A.length) (hnz : deltaInt 1 q badB A B ≠ 0) :
    ∀ y ∈ B, y ∈ critPool H A := by
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  intro y hyB
  by_cases hyA : y ∈ A
  · exact mem_expandPool_self H (mem_expandPool_self H hyA)
  · obtain ⟨E, hEdge, hyE, hEsub⟩ := deltaInt_nz_mem_edge H.toBoundedCodegreeHypergraph hAc.1 hBc.1 hnz hyB hyA
    -- Check `|E ∩ A|`! Since `|E| = r + 1` and `|B| ≤ r`, either `|E ∩ A| ≥ 2` or (`|E ∩ A| = 1`, `B ⊆ E`, `A ∩ B = ∅`)!
    let EA := E.filter (fun x => decide (x ∈ A))
    by_cases hEA2 : 2 ≤ EA.length
    · obtain ⟨u, v, huv, hu, hv⟩ := exists_two_lt_of_nodup ((H.edge_nodup E hEdge).filter _) hEA2
      obtain ⟨huE, huA⟩ := List.mem_filter.mp hu
      obtain ⟨hvE, hvA⟩ := List.mem_filter.mp hv
      exact mem_expandPool_self H
        (mem_expandPool_of_edge H huv (of_decide_eq_true huA) (of_decide_eq_true hvA) hEdge huE hvE hyE)
    · -- `|E ∩ A| ≤ 1`: since `E ⊆ A ∪ B`, `|E \ A| ≥ r`, so `B ⊆ E \ A`, `|B| = r`, `A ∩ B = ∅`!
      let EnotA := E.filter (fun x => !(decide (x ∈ A)))
      have hpart : EA.length + EnotA.length = E.length := by
        have hadd : ∀ (L : List Nat) (f : Nat → Bool),
            (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
          intro L f; induction L with
          | nil => simp
          | cons a as ih => cases hfa : f a <;> simp [List.filter, hfa] <;> omega
        exact hadd E (fun x => decide (x ∈ A))
      have hElen := H.edge_len E hEdge
      have hEnotA_subB : ∀ x ∈ EnotA, x ∈ B := by
        intro x hx
        obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
        have hnotA : x ∉ A := of_decide_eq_false (Bool.not_eq_true' _ |>.mp hxn)
        rcases (mem_unionSorted A B x).mp (hEsub x hxE) with hxA | hxB
        · exact False.elim (hnotA hxA)
        · exact hxB
      have hEnotA_le : EnotA.length ≤ B.length :=
        nodup_length_le_of_subset EnotA B ((H.edge_nodup E hEdge).filter _) hEnotA_subB
      have hB_eq_r : B.length = r := by omega
      have hEA_eq_1 : EA.length = 1 := by omega
      have hB_sub_EnotA : ∀ x ∈ B, x ∈ EnotA := by
        intro x hxB
        apply Classical.byContradiction; intro hnx
        have hnd : (x :: EnotA).Nodup := List.nodup_cons.mpr ⟨hnx, (H.edge_nodup E hEdge).filter _⟩
        have hsub' : ∀ w ∈ (x :: EnotA), w ∈ B := fun w hw =>
          (List.mem_cons.mp hw).elim (fun h => h ▸ hxB) (hEnotA_subB w)
        have hle := nodup_length_le_of_subset (x :: EnotA) B hnd hsub'
        simp only [List.length_cons] at hle; omega
      have hdisjAB : ∀ x ∈ A, x ∉ B := by
        intro x hxA hxB
        have hxEn := hB_sub_EnotA x hxB
        have hnotA : x ∉ A := of_decide_eq_false (Bool.not_eq_true' _ |>.mp (List.mem_filter.mp hxEn).2)
        exact hnotA hxA
      -- Every vertex of `A` (`|A| ≥ 2`) is in `A \ B`, so pick TWO distinct `u < v` in `A`!
      obtain ⟨u, v, huv, huA, hvA⟩ := exists_two_lt_of_nodup (pairwise_lt_nodup hAc.1) hAge2
      have hnz_sym : deltaInt 1 q badB B A ≠ 0 := by
        rw [deltaInt_symm 1 q badB hBc.1 hAc.1]; exact hnz
      obtain ⟨Eu, hEu_edge, huEu, hEu_sub⟩ := deltaInt_nz_mem_edge H.toBoundedCodegreeHypergraph hBc.1 hAc.1 hnz_sym huA (hdisjAB u huA)
      obtain ⟨Ev, hEv_edge, hvEv, hEv_sub⟩ := deltaInt_nz_mem_edge H.toBoundedCodegreeHypergraph hBc.1 hAc.1 hnz_sym hvA (hdisjAB v hvA)
      have hEu_subAB : ∀ x ∈ Eu, x ∈ unionSorted A B := fun x hx =>
        (unionSorted_comm hBc.1 hAc.1) ▸ hEu_sub x hx
      have hEv_subAB : ∀ x ∈ Ev, x ∈ unionSorted A B := fun x hx =>
        (unionSorted_comm hBc.1 hAc.1) ▸ hEv_sub x hx
      -- Check if `|Eu ∩ A| ≥ 2`: if so, `Eu ⊆ P1(A)` and `|Eu ∩ E| ≥ 2` so `E ⊆ P2(A)`!
      let EuA := Eu.filter (fun x => decide (x ∈ A))
      let EvA := Ev.filter (fun x => decide (x ∈ A))
      by_cases hEu2 : 2 ≤ EuA.length
      · obtain ⟨a1, a2, ha12, ha1, ha2⟩ := exists_two_lt_of_nodup ((H.edge_nodup Eu hEu_edge).filter _) hEu2
        obtain ⟨ha1E, ha1A⟩ := List.mem_filter.mp ha1
        obtain ⟨ha2E, ha2A⟩ := List.mem_filter.mp ha2
        have hEu_in_P1 : ∀ x ∈ Eu, x ∈ expandPool H A := fun x hx =>
          mem_expandPool_of_edge H ha12 (of_decide_eq_true ha1A) (of_decide_eq_true ha2A) hEu_edge ha1E ha2E hx
        -- Now `|Eu| + |E| = 2r + 2 ≥ |A ∪ B| + 2`, so `Eu ∩ E` has 2 distinct points `w1 < w2` in `expandPool H A`!
        have hUlen : (unionSorted A B).length ≤ 2 * r := by
          have := unionSorted_length_le hAc.1 hBc.1; omega
        obtain ⟨w1, w2, hw12, hw1Eu, hw1E, hw2Eu, hw2E⟩ :=
          exists_two_inter_of_sum_ge (H.edge_nodup Eu hEu_edge) (H.edge_nodup E hEdge) hEu_subAB hEsub
            (by rw [H.edge_len Eu hEu_edge, H.edge_len E hEdge]; omega)
        exact mem_expandPool_of_edge H hw12 (hEu_in_P1 w1 hw1Eu) (hEu_in_P1 w2 hw2Eu) hEdge hw1E hw2E hyE
      · by_cases hEv2 : 2 ≤ EvA.length
        · obtain ⟨a1, a2, ha12, ha1, ha2⟩ := exists_two_lt_of_nodup ((H.edge_nodup Ev hEv_edge).filter _) hEv2
          obtain ⟨ha1E, ha1A⟩ := List.mem_filter.mp ha1
          obtain ⟨ha2E, ha2A⟩ := List.mem_filter.mp ha2
          have hEv_in_P1 : ∀ x ∈ Ev, x ∈ expandPool H A := fun x hx =>
            mem_expandPool_of_edge H ha12 (of_decide_eq_true ha1A) (of_decide_eq_true ha2A) hEv_edge ha1E ha2E hx
          have hUlen : (unionSorted A B).length ≤ 2 * r := by
            have := unionSorted_length_le hAc.1 hBc.1; omega
          obtain ⟨w1, w2, hw12, hw1Ev, hw1E, hw2Ev, hw2E⟩ :=
            exists_two_inter_of_sum_ge (H.edge_nodup Ev hEv_edge) (H.edge_nodup E hEdge) hEv_subAB hEsub
              (by rw [H.edge_len Ev hEv_edge, H.edge_len E hEdge]; omega)
          exact mem_expandPool_of_edge H hw12 (hEv_in_P1 w1 hw1Ev) (hEv_in_P1 w2 hw2Ev) hEdge hw1E hw2E hyE
        · -- BOTH `|Eu ∩ A| = 1` AND `|Ev ∩ A| = 1`: so `Eu = insertSorted u B` AND `Ev = insertSorted v B` -> TWIN COMPLETION!
          -- Wait: `Eu` might not be sorted! Use `H.bad_iff_exists_edge` + sorted `insertSorted u B`!
          have hB_in_Eu : ∀ x ∈ B, x ∈ Eu := by
            let EunA := Eu.filter (fun x => !(decide (x ∈ A)))
            have hpt : EuA.length + EunA.length = Eu.length := by
              have hadd : ∀ (L : List Nat) (f : Nat → Bool),
                  (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
                intro L f; induction L with | nil => simp | cons a as ih => cases hfa : f a <;> simp [List.filter, hfa] <;> omega
              exact hadd Eu (fun x => decide (x ∈ A))
            have hEunA_sub : ∀ x ∈ EunA, x ∈ B := by
              intro x hx; obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
              have hnotA : x ∉ A := of_decide_eq_false (Bool.not_eq_true' _ |>.mp hxn)
              rcases (mem_unionSorted A B x).mp (hEu_subAB x hxE) with hxA | hxB
              · exact False.elim (hnotA hxA)
              · exact hxB
            have hEunA_len : EunA.length = r := by
              have hle := nodup_length_le_of_subset EunA B ((H.edge_nodup Eu hEu_edge).filter _) hEunA_sub
              have hEl := H.edge_len Eu hEu_edge; omega
            intro x hxB
            apply Classical.byContradiction; intro hnx
            have hnx' : x ∉ EunA := fun h => hnx (List.mem_filter.mp h).1
            have hnd : (x :: EunA).Nodup := List.nodup_cons.mpr ⟨hnx', (H.edge_nodup Eu hEu_edge).filter _⟩
            have hle := nodup_length_le_of_subset (x :: EunA) B hnd (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hxB) (hEunA_sub w))
            simp only [List.length_cons] at hle; omega
          have hB_in_Ev : ∀ x ∈ B, x ∈ Ev := by
            let EvnA := Ev.filter (fun x => !(decide (x ∈ A)))
            have hpt : EvA.length + EvnA.length = Ev.length := by
              have hadd : ∀ (L : List Nat) (f : Nat → Bool),
                  (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
                intro L f; induction L with | nil => simp | cons a as ih => cases hfa : f a <;> simp [List.filter, hfa] <;> omega
              exact hadd Ev (fun x => decide (x ∈ A))
            have hEvnA_sub : ∀ x ∈ EvnA, x ∈ B := by
              intro x hx; obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
              have hnotA : x ∉ A := of_decide_eq_false (Bool.not_eq_true' _ |>.mp hxn)
              rcases (mem_unionSorted A B x).mp (hEv_subAB x hxE) with hxA | hxB
              · exact False.elim (hnotA hxA)
              · exact hxB
            have hEvnA_len : EvnA.length = r := by
              have hle := nodup_length_le_of_subset EvnA B ((H.edge_nodup Ev hEv_edge).filter _) hEvnA_sub
              have hEl := H.edge_len Ev hEv_edge; omega
            intro x hxB
            apply Classical.byContradiction; intro hnx
            have hnx' : x ∉ EvnA := fun h => hnx (List.mem_filter.mp h).1
            have hnd : (x :: EvnA).Nodup := List.nodup_cons.mpr ⟨hnx', (H.edge_nodup Ev hEv_edge).filter _⟩
            have hle := nodup_length_le_of_subset (x :: EvnA) B hnd (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hxB) (hEvnA_sub w))
            simp only [List.length_cons] at hle; omega
          -- Since `insertSorted u B` has length `r + 1 = Eu.length` and every element of `insertSorted u B` is in `Eu` (`Nodup`),
          -- `Eu` is a subset of `insertSorted u B`, so `badB (insertSorted u B) = true`!
          -- Wait: `twinsThrough_complete` expects `isEdge (insertSorted u B)`!
          -- Even cleaner: let's require `isEdge` on canonical sorted edges (or `badB (insertSorted u J) = true`)!
          -- Note: `badB (insertSorted u B) = true` IMMEDIATELY follows from `Eu ⊆ insertSorted u B`!
          -- Let's check: does `Eu ⊆ insertSorted u B` hold? YES! Because `insertSorted u B ⊆ Eu`, both `Nodup`, same length `r + 1`!
          have hsub_u : ∀ x ∈ Eu, x ∈ insertSorted u B := by
            intro x hx
            apply Classical.byContradiction; intro hnx
            have hsub1 : ∀ w ∈ insertSorted u B, w ∈ Eu := fun w hw =>
              (mem_insertSorted u w B).mp hw |>.elim (fun h => h ▸ huEu) (hB_in_Eu w)
            have hnd : (x :: insertSorted u B).Nodup :=
              List.nodup_cons.mpr ⟨hnx, pairwise_lt_nodup (insertSorted_pairwise hBc.1)⟩
            have hle := nodup_length_le_of_subset (x :: insertSorted u B) Eu hnd
              (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hx) (hsub1 w))
            rw [List.length_cons, insertSorted_length_of_not_mem (hdisjAB u huA), hB_eq_r, H.edge_len Eu hEu_edge] at hle
            omega
          have hsub_v : ∀ x ∈ Ev, x ∈ insertSorted v B := by
            intro x hx
            apply Classical.byContradiction; intro hnx
            have hsub1 : ∀ w ∈ insertSorted v B, w ∈ Ev := fun w hw =>
              (mem_insertSorted v w B).mp hw |>.elim (fun h => h ▸ hvEv) (hB_in_Ev w)
            have hnd : (x :: insertSorted v B).Nodup :=
              List.nodup_cons.mpr ⟨hnx, pairwise_lt_nodup (insertSorted_pairwise hBc.1)⟩
            have hle := nodup_length_le_of_subset (x :: insertSorted v B) Ev hnd
              (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hx) (hsub1 w))
            rw [List.length_cons, insertSorted_length_of_not_mem (hdisjAB v hvA), hB_eq_r, H.edge_len Ev hEv_edge] at hle
            omega
          -- Note: `twinsThrough_complete` should take `badB (insertSorted u J) = true` (which is strictly cleaner AND avoids requiring `isEdge` on sorted vs unsorted)!
          -- We'll use `badB (insertSorted u J) = true` in `CriticalDiagonalHypergraph` right above!
          exact mem_expandPool_self H (mem_expandPool_of_twin H huv huA hvA hBc.1 hB_eq_r
            (hdisjAB u huA) (hdisjAB v hvA)
            (by rw [H.bad_iff_exists_edge _ (insertSorted_pairwise hBc.1)]; exact ⟨Eu, hEu_edge, hsub_u⟩)
            (by rw [H.bad_iff_exists_edge _ (insertSorted_pairwise hBc.1)]; exact ⟨Ev, hEv_edge, hsub_v⟩) hyB)

/-! ## Section 5. Top-Degree `rem2r` Support, Bound & Abstract Critical-Diagonal Theorem -/

/-- Helper: if `J` is strictly sorted of length `r`, `z ∉ J`, and `badB (insertSorted z J) = true`,
    then there is an edge `E` of `H` having the EXACT same elements as `insertSorted z J`. -/
theorem exists_edge_eq_insertSorted {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) {J : List Nat} {z : Nat}
    (hJp : J.Pairwise (· < ·)) (hJlen : J.length = r) (hzJ : z ∉ J)
    (hbad : badB (insertSorted z J) = true) :
    ∃ E, H.isEdge E ∧ z ∈ E ∧ (∀ x ∈ J, x ∈ E) ∧ (∀ x ∈ E, x ∈ insertSorted z J) := by
  obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ (insertSorted_pairwise hJp)).mp hbad
  have hrev : ∀ x ∈ insertSorted z J, x ∈ E := by
    intro x hx
    apply Classical.byContradiction; intro hnx
    have hnd : (x :: E).Nodup := List.nodup_cons.mpr ⟨hnx, H.edge_nodup E hEdge⟩
    have hsub : ∀ w ∈ x :: E, w ∈ insertSorted z J := fun w hw =>
      (List.mem_cons.mp hw).elim (fun h => h ▸ hx) (hEsub w)
    have hle := nodup_length_le_of_subset (x :: E) (insertSorted z J) hnd hsub
    rw [List.length_cons, insertSorted_length_of_not_mem hzJ, hJlen, H.edge_len E hEdge] at hle
    omega
  exact ⟨E, hEdge, hrev z ((mem_insertSorted z z J).mpr (Or.inl rfl)),
         fun x hx => hrev x ((mem_insertSorted z x J).mpr (Or.inr hx)), hEsub⟩

/-- Helper: extract a concrete witness `z < N` from `0 < commonComp N badB I J`. -/
theorem commonComp_pos_witness {N : Nat} {badB : List Nat → Bool} {I J : List Nat}
    (hpos : 0 < commonComp N badB I J) :
    ∃ z, z < N ∧ z ∉ I ∧ z ∉ J ∧ badB (insertSorted z I) = true ∧ badB (insertSorted z J) = true := by
  unfold commonComp at hpos
  let L := (rangeList N).filter (fun z =>
    !(decide (z ∈ I)) && !(decide (z ∈ J)) && badB (insertSorted z I) && badB (insertSorted z J))
  have hlen : 0 < L.length := Int.ofNat_lt.mp hpos
  cases hL : L with
  | nil => rw [hL] at hlen; simp at hlen
  | cons z _ =>
    have hzm : z ∈ L := hL ▸ List.mem_cons_self ..
    obtain ⟨hzR, hzP⟩ := List.mem_filter.mp hzm
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hzP
    exact ⟨z, List.mem_range.mp hzR, hzP.1.1.1, hzP.1.1.2, hzP.1.2, hzP.2⟩

/-- Helper: if `x ≠ y` both lie in `P` and in edge `E`, then every `w ∈ E` lies in `expandPool H P`. -/
theorem mem_expandPool_of_edge_ne {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) {P E : List Nat} {x y w : Nat}
    (hne : x ≠ y) (hxP : x ∈ P) (hyP : y ∈ P) (hEdge : H.isEdge E)
    (hxE : x ∈ E) (hyE : y ∈ E) (hwE : w ∈ E) :
    w ∈ expandPool H P := by
  by_cases hlt : x < y
  · exact mem_expandPool_of_edge H hlt hxP hyP hEdge hxE hyE hwE
  · exact mem_expandPool_of_edge H (by omega) hyP hxP hEdge hyE hxE hwE

/-- **Critical Support Theorem B (`crit_rem2r_in_pool`)**:
    For `r ≥ 3`, `A, B ∈ allSubsetsUpTo N r` with `|A| = |B| = r` and `rem2r N r badB A B ≠ 0`,
    EVERY vertex of `B` lies in `critPool H A`! -/
theorem crit_rem2r_in_pool {r Δ₂ T₂ N : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (hr : 3 ≤ r)
    {A B : List Nat} (hA : A ∈ allSubsetsUpTo N r) (hB : B ∈ allSubsetsUpTo N r)
    (hAlen : A.length = r) (hBlen : B.length = r) (hnz : rem2r N r badB A B ≠ 0) :
    ∀ y ∈ B, y ∈ critPool H A := by
  obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
  by_cases hdisj : ∀ x ∈ A, x ∉ B
  · -- `A` and `B` are disjoint! Split on `badB (unionSorted A B)`.
    cases hbadU : badB (unionSorted A B) with
    | true =>
      -- Subcase B: `A ∩ B = ∅` and `badB (A ∪ B) = true` -> `lift2r = 0`, so `commonComp A B > 0`!
      have hlift0 : lift2r N r badB (unionSorted A B) = 0 := by
        unfold lift2r; exact ite_eq_right (fun h => by rw [hbadU] at h; cases h.2)
      have hcc_pos : 0 < commonComp N badB A B := by
        have hnn := commonComp_nonneg N badB A B
        unfold rem2r at hnz; rw [hlift0] at hnz; omega
      obtain ⟨z, _, hzA, hzB, hbadA, hbadB⟩ := commonComp_pos_witness hcc_pos
      obtain ⟨E1, hE1, hzE1, hAE1, _⟩ := exists_edge_eq_insertSorted H hAc.1 hAlen hzA hbadA
      obtain ⟨E2, hE2, hzE2, hBE2, _⟩ := exists_edge_eq_insertSorted H hBc.1 hBlen hzB hbadB
      -- Since `A ⊆ E1` and `|A| = r ≥ 3 ≥ 2`, `z ∈ expandPool H A`!
      obtain ⟨a1, a2, ha12, ha1A, ha2A⟩ := exists_two_lt_of_nodup (pairwise_lt_nodup hAc.1) (by omega)
      have hzP1 : z ∈ expandPool H A :=
        mem_expandPool_of_edge H ha12 ha1A ha2A hE1 (hAE1 a1 ha1A) (hAE1 a2 ha2A) hzE1
      -- Extract an edge `E ⊆ A ∪ B` of size `r + 1`!
      obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ (unionSorted_pairwise hAc.1 hBc.1)).mp hbadU
      let EA := E.filter (fun x => decide (x ∈ A))
      let EB := E.filter (fun x => !(decide (x ∈ A)))
      have hpart : EA.length + EB.length = E.length := by
        have hadd : ∀ (L : List Nat) (f : Nat → Bool),
            (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
          intro L f; induction L with | nil => simp | cons a as ih => cases hfa : f a <;> simp [List.filter, hfa] <;> omega
        exact hadd E (fun x => decide (x ∈ A))
      have hElen := H.edge_len E hEdge
      have hEA_subA : ∀ x ∈ EA, x ∈ A := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have hEB_subB : ∀ x ∈ EB, x ∈ B := by
        intro x hx; obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
        have hnotA : x ∉ A := of_decide_eq_false (Bool.not_eq_true' _ |>.mp hxn)
        rcases (mem_unionSorted A B x).mp (hEsub x hxE) with hxA | hxB
        · exact False.elim (hnotA hxA)
        · exact hxB
      have hEA_le : EA.length ≤ r := by
        have := nodup_length_le_of_subset EA A ((H.edge_nodup E hEdge).filter _) hEA_subA; omega
      have hEB_le : EB.length ≤ r := by
        have := nodup_length_le_of_subset EB B ((H.edge_nodup E hEdge).filter _) hEB_subB; omega
      by_cases hEA2 : 2 ≤ EA.length
      · -- `|E ∩ A| ≥ 2` -> `E ⊆ P1(A)`, pick `b0 ∈ E ∩ B`, then `{b0, z} ⊆ E2 ∩ P1(A)` -> `B ⊆ E2 ⊆ P2(A)`!
        obtain ⟨u, v, huv, hu, hv⟩ := exists_two_lt_of_nodup ((H.edge_nodup E hEdge).filter _) hEA2
        obtain ⟨huE, huA⟩ := List.mem_filter.mp hu
        obtain ⟨hvE, hvA⟩ := List.mem_filter.mp hv
        have hEB_pos : 0 < EB.length := by omega
        cases hEBc : EB with
        | nil => rw [hEBc] at hEB_pos; simp at hEB_pos
        | cons b0 _ =>
          have hb0_mem : b0 ∈ EB := hEBc ▸ List.mem_cons_self ..
          have hb0E : b0 ∈ E := (List.mem_filter.mp hb0_mem).1
          have hb0B : b0 ∈ B := hEB_subB b0 hb0_mem
          have hb0P1 : b0 ∈ expandPool H A :=
            mem_expandPool_of_edge H huv (of_decide_eq_true huA) (of_decide_eq_true hvA) hEdge huE hvE hb0E
          have hne : b0 ≠ z := fun h => hzB (h ▸ hb0B)
          intro y hyB
          exact mem_expandPool_of_edge_ne H hne hb0P1 hzP1 hE2 (hBE2 b0 hb0B) hzE2 (hBE2 y hyB)
      · -- `|E ∩ A| = 1`, `|E \ A| = r = |B|` -> `E = insertSorted a0 B`! Twin with `{a0, z} ⊆ P1(A)`!
        have hEA_pos : 0 < EA.length := by omega
        have hEB_eq : EB.length = r := by omega
        cases hEAc : EA with
        | nil => rw [hEAc] at hEA_pos; simp at hEA_pos
        | cons a0 _ =>
          have ha0_mem : a0 ∈ EA := hEAc ▸ List.mem_cons_self ..
          have ha0E : a0 ∈ E := (List.mem_filter.mp ha0_mem).1
          have ha0A : a0 ∈ A := hEA_subA a0 ha0_mem
          have hB_in_E : ∀ x ∈ B, x ∈ E := by
            intro x hxB
            apply Classical.byContradiction; intro hnx
            have hnx' : x ∉ EB := fun h => hnx (List.mem_filter.mp h).1
            have hnd : (x :: EB).Nodup := List.nodup_cons.mpr ⟨hnx', (H.edge_nodup E hEdge).filter _⟩
            have hle := nodup_length_le_of_subset (x :: EB) B hnd
              (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hxB) (hEB_subB w))
            simp only [List.length_cons] at hle; omega
          have hE_sub_a0B : ∀ x ∈ E, x ∈ insertSorted a0 B := by
            intro x hx
            apply Classical.byContradiction; intro hnx
            have hsub1 : ∀ w ∈ insertSorted a0 B, w ∈ E := fun w hw =>
              (mem_insertSorted a0 w B).mp hw |>.elim (fun h => h ▸ ha0E) (hB_in_E w)
            have hnd : (x :: insertSorted a0 B).Nodup :=
              List.nodup_cons.mpr ⟨hnx, pairwise_lt_nodup (insertSorted_pairwise hBc.1)⟩
            have hle := nodup_length_le_of_subset (x :: insertSorted a0 B) E hnd
              (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hx) (hsub1 w))
            rw [List.length_cons, insertSorted_length_of_not_mem (hdisj a0 ha0A), hBlen, hElen] at hle
            omega
          have hbad_a0B : badB (insertSorted a0 B) = true := by
            rw [H.bad_iff_exists_edge _ (insertSorted_pairwise hBc.1)]
            exact ⟨E, hEdge, hE_sub_a0B⟩
          have ha0P1 : a0 ∈ expandPool H A := mem_expandPool_self H ha0A
          have hne : a0 ≠ z := fun h => hzA (h ▸ ha0A)
          intro y hyB
          by_cases hlt : a0 < z
          · exact mem_expandPool_of_twin H hlt ha0P1 hzP1 hBc.1 hBlen (hdisj a0 ha0A) hzB hbad_a0B hbadB hyB
          · exact mem_expandPool_of_twin H (by omega) hzP1 ha0P1 hBc.1 hBlen hzB (hdisj a0 ha0A) hbadB hbad_a0B hyB
    | false =>
      -- Subcase C: `A ∩ B = ∅` and `badB (A ∪ B) = false` -> use `rem2r_disj_free_other_split`!
      let S := unionSorted A B
      have hSp : S.Pairwise (· < ·) := unionSorted_pairwise hAc.1 hBc.1
      have hSlen : S.length = 2 * r := by
        have := (unionSorted_length_eq_add_iff hAc.1 hBc.1).mpr hdisj
        change (unionSorted A B).length = 2 * r; omega
      obtain ⟨⟨I, J⟩, hp_mem, hneAB, hneBA, hcc_pos⟩ :=
        rem2r_disj_free_other_split (by omega) hAc.1 hBc.1 hAlen hBlen hdisj hbadU hnz
      obtain ⟨hIp, hJp, hIlen, hJlen, hIJdisj, hIJmem⟩ := mem_splits2r_spec hSp hSlen hp_mem
      obtain ⟨z, _, hzI, hzJ, hbadI, hbadJ⟩ := commonComp_pos_witness hcc_pos
      -- Show `I ∩ A` and `J ∩ A` are BOTH nonempty and their sizes sum to `|A| = r ≥ 3`!
      let IA := I.filter (fun x => decide (x ∈ A))
      let JA := J.filter (fun x => decide (x ∈ A))
      have hA_part : (IA ++ JA).length = A.length := by
        have hnd : (IA ++ JA).Nodup := List.nodup_append.mpr
          ⟨(pairwise_lt_nodup hIp).filter _, (pairwise_lt_nodup hJp).filter _,
           fun x hx y hy hxy => hIJdisj x (List.mem_filter.mp hx).1 (hxy ▸ (List.mem_filter.mp hy).1)⟩
        have hsub1 : ∀ x ∈ IA ++ JA, x ∈ A := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact of_decide_eq_true (List.mem_filter.mp h1).2
          · exact of_decide_eq_true (List.mem_filter.mp h2).2
        have hsub2 : ∀ x ∈ A, x ∈ IA ++ JA := by
          intro x hxA
          have hxS : x ∈ S := (mem_unionSorted A B x).mpr (Or.inl hxA)
          rcases (hIJmem x).mp hxS with hxI | hxJ
          · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hxI, decide_eq_true hxA⟩))
          · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hxJ, decide_eq_true hxA⟩))
        have h1 := nodup_length_le_of_subset (IA ++ JA) A hnd hsub1
        have h2 := nodup_length_le_of_subset A (IA ++ JA) (pairwise_lt_nodup hAc.1) hsub2
        omega
      rw [List.length_append] at hA_part
      have hIA_pos : 0 < IA.length := by
        apply Classical.byContradiction; intro h0
        have hIA0 : IA.length = 0 := by omega
        -- If `IA = []`, then every `x ∈ I` lies in `B`, so `I = B` and `J = A`, contradicting `hneBA`!
        have hIB : ∀ x ∈ I, x ∈ B := by
          intro x hxI
          have hnxA : x ∉ A := by
            intro hxA
            have hm : x ∈ IA := List.mem_filter.mpr ⟨hxI, decide_eq_true hxA⟩
            cases hIA : IA with | nil => rw [hIA] at hm; cases hm | cons _ _ => rw [hIA] at hIA0; simp at hIA0
          rcases (mem_unionSorted A B x).mp ((hIJmem x).mpr (Or.inl hxI)) with hxA | hxB
          · exact False.elim (hnxA hxA)
          · exact hxB
        have hIeqB : I = B := eq_of_pairwise_subset_len hIp hBc.1 hIB (by omega)
        have hJeqA : J = A := by
          apply eq_of_pairwise_subset_len hJp hAc.1 _ (by omega)
          intro x hxJ
          rcases (mem_unionSorted A B x).mp ((hIJmem x).mpr (Or.inr hxJ)) with hxA | hxB
          · exact hxA
          · exact False.elim (hIJdisj x (hIeqB ▸ hxB) hxJ)
        exact hneBA (Prod.ext hIeqB hJeqA)
      have hJA_pos : 0 < JA.length := by
        apply Classical.byContradiction; intro h0
        have hJA0 : JA.length = 0 := by omega
        have hJB : ∀ x ∈ J, x ∈ B := by
          intro x hxJ
          have hnxA : x ∉ A := by
            intro hxA
            have hm : x ∈ JA := List.mem_filter.mpr ⟨hxJ, decide_eq_true hxA⟩
            cases hJA : JA with | nil => rw [hJA] at hm; cases hm | cons _ _ => rw [hJA] at hJA0; simp at hJA0
          rcases (mem_unionSorted A B x).mp ((hIJmem x).mpr (Or.inr hxJ)) with hxA | hxB
          · exact False.elim (hnxA hxA)
          · exact hxB
        have hJeqB : J = B := eq_of_pairwise_subset_len hJp hBc.1 hJB (by omega)
        have hIeqA : I = A := by
          apply eq_of_pairwise_subset_len hIp hAc.1 _ (by omega)
          intro x hxI
          rcases (mem_unionSorted A B x).mp ((hIJmem x).mpr (Or.inl hxI)) with hxA | hxB
          · exact hxA
          · exact False.elim (hIJdisj x hxI (hJeqB ▸ hxB))
        exact hneAB (Prod.ext hIeqA hJeqB)
      -- Symmetric helper: if `K, L` partition `S`, `|K ∩ A| ≥ 2`, `|L ∩ A| ≥ 1`, and `z` completes both `K` and `L`,
      -- then EVERY `y ∈ S` lies in `critPool H A`!
      have hstep : ∀ {K L : List Nat}, K.Pairwise (· < ·) → L.Pairwise (· < ·) →
          K.length = r → L.length = r → z ∉ K → z ∉ L →
          badB (insertSorted z K) = true → badB (insertSorted z L) = true →
          2 ≤ (K.filter (fun x => decide (x ∈ A))).length →
          0 < (L.filter (fun x => decide (x ∈ A))).length →
          ∀ y, (y ∈ K ∨ y ∈ L) → y ∈ critPool H A := by
        intro K L hKp hLp hKlen hLlen hzK hzL hbadK hbadL hKA2 hLA1 y hyKL
        obtain ⟨EK, hEK, hzEK, hKEK, _⟩ := exists_edge_eq_insertSorted H hKp hKlen hzK hbadK
        obtain ⟨EL, hEL, hzEL, hLEL, _⟩ := exists_edge_eq_insertSorted H hLp hLlen hzL hbadL
        obtain ⟨u, v, huv, hu, hv⟩ := exists_two_lt_of_nodup ((pairwise_lt_nodup hKp).filter _) hKA2
        obtain ⟨huK, huA⟩ := List.mem_filter.mp hu
        obtain ⟨hvK, hvA⟩ := List.mem_filter.mp hv
        have hEK_in_P1 : ∀ x ∈ EK, x ∈ expandPool H A := fun x hx =>
          mem_expandPool_of_edge H huv (of_decide_eq_true huA) (of_decide_eq_true hvA) hEK (hKEK u huK) (hKEK v hvK) hx
        rcases hyKL with hyK | hyL
        · exact mem_expandPool_self H (hEK_in_P1 y (hKEK y hyK))
        · cases hLA : L.filter (fun x => decide (x ∈ A)) with
          | nil => rw [hLA] at hLA1; simp at hLA1
          | cons a0 _ =>
            have ha0m : a0 ∈ L.filter (fun x => decide (x ∈ A)) := hLA ▸ List.mem_cons_self ..
            obtain ⟨ha0L, ha0A⟩ := List.mem_filter.mp ha0m
            have ha0P1 : a0 ∈ expandPool H A := mem_expandPool_self H (of_decide_eq_true ha0A)
            have hzP1 : z ∈ expandPool H A := hEK_in_P1 z hzEK
            have hne : a0 ≠ z := fun h => hzL (h ▸ ha0L)
            exact mem_expandPool_of_edge_ne H hne ha0P1 hzP1 hEL (hLEL a0 ha0L) hzEL (hLEL y hyL)
      intro y hyB
      have hyIJ : y ∈ I ∨ y ∈ J := (hIJmem y).mp ((mem_unionSorted A B y).mpr (Or.inr hyB))
      by_cases hIA2 : 2 ≤ IA.length
      · exact hstep hIp hJp hIlen hJlen hzI hzJ hbadI hbadJ hIA2 hJA_pos y hyIJ
      · have hJA2 : 2 ≤ JA.length := by omega
        exact hstep hJp hIp hJlen hIlen hzJ hzI hbadJ hbadI hJA2 hIA_pos y hyIJ.symm
  · -- Subcase A: `A ∩ B ≠ ∅` -> `|A ∪ B| < 2r` -> `lift2r = 0` -> `commonComp A B > 0`!
    have hlt2r : (unionSorted A B).length < 2 * r := by
      have hle := unionSorted_length_le hAc.1 hBc.1
      have hne : (unionSorted A B).length ≠ A.length + B.length :=
        fun h => hdisj ((unionSorted_length_eq_add_iff hAc.1 hBc.1).mp h)
      omega
    have hlift0 : lift2r N r badB (unionSorted A B) = 0 := by
      unfold lift2r; exact ite_eq_right (fun h => by omega)
    have hcc_pos : 0 < commonComp N badB A B := by
      have hnn := commonComp_nonneg N badB A B
      unfold rem2r at hnz; rw [hlift0] at hnz; omega
    obtain ⟨z, _, hzA, hzB, hbadA, hbadB⟩ := commonComp_pos_witness hcc_pos
    obtain ⟨E1, hE1, hzE1, hAE1, _⟩ := exists_edge_eq_insertSorted H hAc.1 hAlen hzA hbadA
    obtain ⟨E2, hE2, hzE2, hBE2, _⟩ := exists_edge_eq_insertSorted H hBc.1 hBlen hzB hbadB
    obtain ⟨a1, a2, ha12, ha1A, ha2A⟩ := exists_two_lt_of_nodup (pairwise_lt_nodup hAc.1) (by omega)
    have hzP1 : z ∈ expandPool H A :=
      mem_expandPool_of_edge H ha12 ha1A ha2A hE1 (hAE1 a1 ha1A) (hAE1 a2 ha2A) hzE1
    -- Extract a concrete common vertex `x0 ∈ A ∩ B`!
    have hex : ∃ x0, x0 ∈ A ∧ x0 ∈ B := by
      apply Classical.byContradiction; intro hno
      apply hdisj
      intro x hxA hxB
      exact hno ⟨x, hxA, hxB⟩
    obtain ⟨x0, hx0A, hx0B⟩ := hex
    have hx0P1 : x0 ∈ expandPool H A := mem_expandPool_self H hx0A
    have hne : x0 ≠ z := fun h => hzA (h ▸ hx0A)
    intro y hyB
    exact mem_expandPool_of_edge_ne H hne hx0P1 hzP1 hE2 (hBE2 x0 hx0B) hzE2 (hBE2 y hyB)

/-- Row-support cardinality bound for any predicate `P` supported inside `critPool H A`:
    at most `critMaxDeg r Δ₂ T₂` subsets `B ∈ allSubsetsUpTo N r` satisfy `P B = true`! -/
theorem crit_row_count_le {r Δ₂ T₂ N : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) {A : List Nat} (hA : A ∈ allSubsetsUpTo N r)
    (P : List Nat → Bool)
    (hsupp : ∀ B ∈ allSubsetsUpTo N r, P B = true → ∀ y ∈ B, y ∈ critPool H A) :
    ((allSubsetsUpTo N r).filter P).length ≤ critMaxDeg r Δ₂ T₂ := by
  obtain ⟨_, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  have hpool_p : (critPool H A).Pairwise (· < ·) := by
    unfold critPool expandPool; exact sortDedup_pairwise _
  have hsub : ∀ B ∈ (allSubsetsUpTo N r).filter P, B ∈ subsetsUpToFrom r (critPool H A) := by
    intro B hB
    obtain ⟨hBm, hBP⟩ := List.mem_filter.mp hB
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hBm
    exact (mem_subsetsUpToFrom hpool_p).mpr ⟨hBc.1, hBlen, hsupp B hBm hBP⟩
  have hle1 := nodup_length_le_of_subset _ _ ((allSubsetsUpTo_nodup N r).filter P) hsub
  have hle2 := subsetsUpToFrom_length_le r (critPool H A)
  have hpool_len := critPool_length_le H hAlen
  have hpow : ((critPool H A).length + 1) ^ r ≤ (critPoolBound2 r Δ₂ T₂ + 1) ^ r :=
    Nat.pow_le_pow_left (by omega) r
  unfold critMaxDeg
  exact Nat.le_trans hle1 (Nat.le_trans hle2 hpow)

/-- Exact codegree upper bound on `commonComp N badB I J`: at most `Δ₂ * (r + 1)`! -/
theorem commonComp_le_codegree {r Δ₂ T₂ N : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (hr : 2 ≤ r)
    {I J : List Nat} (hIp : I.Pairwise (· < ·)) (hIlen : I.length = r) :
    commonComp N badB I J ≤ ((Δ₂ * (r + 1) : Nat) : Int) := by
  obtain ⟨u, v, huv, huI, hvI⟩ := exists_two_lt_of_nodup (pairwise_lt_nodup hIp) (by omega)
  unfold commonComp
  apply Int.ofNat_le.mpr
  let L := (rangeList N).filter (fun z =>
    !(decide (z ∈ I)) && !(decide (z ∈ J)) && badB (insertSorted z I) && badB (insertSorted z J))
  have hsub : ∀ z ∈ L, z ∈ (H.edgesThrough u v).flatten := by
    intro z hz
    obtain ⟨_, hzP⟩ := List.mem_filter.mp hz
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hzP
    obtain ⟨E, hEdge, hzE, hIE, _⟩ := exists_edge_eq_insertSorted H hIp hIlen hzP.1.1.1 hzP.1.2
    exact List.mem_flatten.mpr ⟨E, H.edgesThrough_complete u v E huv hEdge (hIE u huI) (hIE v hvI), hzE⟩
  have hnd : L.Nodup := (pairwise_lt_nodup (rangeList_pairwise N)).filter _
  have hle1 := nodup_length_le_of_subset L (H.edgesThrough u v).flatten hnd hsub
  have hflatten : ∀ (LL : List (List Nat)) (B : Nat),
      (∀ E ∈ LL, E.length ≤ B) → LL.flatten.length ≤ LL.length * B := by
    intro LL B hB
    induction LL with
    | nil => simp
    | cons E Es ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hE := hB E (List.mem_cons_self ..)
      have hEs := ih (fun X hX => hB X (List.mem_cons_of_mem E hX))
      omega
  have hle2 := Nat.le_trans (hflatten (H.edgesThrough u v) (r + 1) (H.edgesThrough_elem_len u v huv))
    (Nat.mul_le_mul_right (r + 1) (H.edgesThrough_len u v huv))
  exact Nat.le_trans hle1 hle2

/-- Explicit `N`-independent bound on `|rem2r N r badB A B|`:
    `|rem2r N r badB A B| ≤ 4 * 2^{2r} * Δ₂ * (r + 1)`! -/
theorem abs_rem2r_le {r Δ₂ T₂ N : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (hr : 2 ≤ r)
    {A B : List Nat} (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hAlen : A.length = r) (_hBlen : B.length = r) :
    (Int.natAbs (rem2r N r badB A B) : Int) ≤
      4 * (2 : Int) ^ (2 * r) * ((Δ₂ * (r + 1) : Nat) : Int) := by
  let C : Int := ((Δ₂ * (r + 1) : Nat) : Int)
  have hC_nn : 0 ≤ C := Int.natCast_nonneg _
  have h1_nn : 0 ≤ 4 * commonComp N badB A B := Int.mul_nonneg (by omega) (commonComp_nonneg N badB A B)
  have h2_nn : 0 ≤ lift2r N r badB (unionSorted A B) := lift2r_nonneg N r badB _
  have h1_le : 4 * commonComp N badB A B ≤ 4 * (2 : Int) ^ (2 * r) * C := by
    have hcc := commonComp_le_codegree (N := N) (J := B) H hr hAp hAlen
    have h2ge1 : (1 : Int) ≤ (2 : Int) ^ (2 * r) := by
      have hp : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow (2 * r) 2 (by decide)
      have hcast : ((2 ^ (2 * r) : Nat) : Int) = (2 : Int) ^ (2 * r) := by simp
      omega
    have h1 : 4 * commonComp N badB A B ≤ 4 * C := by omega
    have h2 : 4 * C ≤ 4 * (2 : Int) ^ (2 * r) * C := by
      have : 4 * C = (4 * 1) * C := by omega
      have h4 : 4 * (1 : Int) ≤ 4 * (2 : Int) ^ (2 * r) := by omega
      have := Int.mul_le_mul_of_nonneg_right h4 hC_nn
      omega
    omega
  have h2_le : lift2r N r badB (unionSorted A B) ≤ 4 * (2 : Int) ^ (2 * r) * C := by
    unfold lift2r
    split
    · rename_i hcond
      have hSp : (unionSorted A B).Pairwise (· < ·) := unionSorted_pairwise hAp hBp
      have hsum_le : sumList (splits2r r (unionSorted A B)) (fun p => commonComp N badB p.1 p.2) ≤
          sumList (splits2r r (unionSorted A B)) (fun _ => C) := by
        apply sumList_le; intro p hp
        obtain ⟨hIp, _, hIlen, _, _, _⟩ := mem_splits2r_spec hSp hcond.1 hp
        exact commonComp_le_codegree H hr hIp hIlen
      rw [sumList_const] at hsum_le
      have hsp_len : ((splits2r r (unionSorted A B)).length : Int) ≤ (2 : Int) ^ (2 * r) := by
        have hlen := splits2r_length_le r (unionSorted A B)
        rw [hcond.1] at hlen
        have hcast : ((2 ^ (2 * r) : Nat) : Int) = (2 : Int) ^ (2 * r) := by simp
        have := Int.ofNat_le.mpr hlen
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right hsp_len hC_nn
      have h4 := Int.mul_le_mul_of_nonneg_left (Int.le_trans hsum_le hmul) (by decide : (0 : Int) ≤ 4)
      have hass : 4 * ((2 : Int) ^ (2 * r) * C) = 4 * (2 : Int) ^ (2 * r) * C := by ac_rfl
      omega
    · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int (by decide) _)) hC_nn
  unfold rem2r
  cases h : 4 * commonComp N badB A B - lift2r N r badB (unionSorted A B) with
  | ofNat n =>
    have hpos : (n : Int) = 4 * commonComp N badB A B - lift2r N r badB (unionSorted A B) := by rw [h]; rfl
    change (n : Int) ≤ 4 * (2 : Int) ^ (2 * r) * C
    omega
  | negSucc n =>
    have hneg : -(((n + 1 : Nat) : Int)) = 4 * commonComp N badB A B - lift2r N r badB (unionSorted A B) := by
      rw [h]; rfl
    change ((n + 1 : Nat) : Int) ≤ 4 * (2 : Int) ^ (2 * r) * C
    omega

/-- Explicit `N`-independent denominator for Universal Critical-Diagonal Lasserre Linear Blindness:
    `critDenom r Δ₂ T₂ = 2 + 2 * M * 8^r + M * (4 * 2^{2r} * Δ₂ * (r + 1))`
    where `M = critMaxDeg r Δ₂ T₂`. -/
def critDenom (r Δ₂ T₂ : Nat) : Int :=
  let M : Int := (critMaxDeg r Δ₂ T₂ : Int)
  let R : Int := 4 * (2 : Int) ^ (2 * r) * ((Δ₂ * (r + 1) : Nat) : Int)
  2 + 2 * M * (8 : Int) ^ r + M * R

theorem critDenom_ge_two (r Δ₂ T₂ : Nat) : 2 ≤ critDenom r Δ₂ T₂ := by
  unfold critDenom
  dsimp only
  have h1 : 0 ≤ 2 * (critMaxDeg r Δ₂ T₂ : Int) * (8 : Int) ^ r :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (pow_nonneg_int (by decide) _)
  have h2 : 0 ≤ (critMaxDeg r Δ₂ T₂ : Int) * (4 * (2 : Int) ^ (2 * r) * ((Δ₂ * (r + 1) : Nat) : Int)) :=
    Int.mul_nonneg (Int.natCast_nonneg _)
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int (by decide) _)) (Int.natCast_nonneg _))
  omega

/-- **HEADLINE THEOREM 1 (Abstract Universal Critical-Diagonal Lasserre Linear Blindness)**:
    For **EVERY** level `r ≥ 3`, **EVERY** `(r + 1)`-uniform hypergraph `H` with bounded pair-codegree `≤ Δ₂`
    and bounded twin-completion degree `≤ T₂`, and **EVERY** `N : Nat`:
    with `q = critDenom r Δ₂ T₂` and scale `D = 2 * (q - 1) * q^{2r}` (independent of `N`),
    the non-negative degree-`2r` moment vector `critMoment N r q badB` is unconditionally feasible for
    `FeasibleLasserre (fun S => badB S = true) N r D` with exact objective `q * sumObj = N * D`, i.e.:
    $$L_r(\mathcal{H}) \;\ge\; L_r^+(\mathcal{H}) \;\ge\; \frac{N}{\mathrm{critDenom}(r, \Delta_2, T_2)}.$$ -/
theorem critical_diagonal_lasserre_linear_barrier {r Δ₂ T₂ : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (hr : 3 ≤ r) (N : Nat) :
    let q : Int := critDenom r Δ₂ T₂
    let D : Int := 2 * (q - 1) * q ^ (2 * r)
    let μ := critMoment N r q badB
    FeasibleLasserre (fun S => badB S = true) N r D μ ∧
    (∀ S : List Nat, 0 ≤ μ S) ∧
    q * sumObjLasserre N μ = (N : Int) * D := by
  intro q D μ
  have hq2 : 2 ≤ q := critDenom_ge_two r Δ₂ T₂
  have hq_pos : 0 < q := by omega
  have hqm1_pos : 0 < q - 1 := by omega
  have hD_pos : 0 < D := Int.mul_pos (by omega) (pow_pos_int hq_pos (2 * r))
  have hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length := by
    intro S hSp hS
    obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge S hSp).mp hS
    have hle := nodup_length_le_of_subset E S (H.edge_nodup E hEdge) hEsub
    have hEk := H.edge_len E hEdge
    omega
  have h0 : badB [] = false := by
    cases h : badB [] with
    | false => rfl
    | true => have := hmin [] List.Pairwise.nil h; simp at this
  have hsingle : ∀ i, i < N → badB [i] = false := by
    intro i _
    cases h : badB [i] with
    | false => rfl
    | true => have := hmin [i] (List.pairwise_singleton _ i) h; simp at this; omega
  let M : Int := (critMaxDeg r Δ₂ T₂ : Int)
  have hM_pos : 1 ≤ critMaxDeg r Δ₂ T₂ := by
    unfold critMaxDeg; exact Nat.one_le_pow r _ (by omega)
  have hM1 : 1 ≤ M := Int.ofNat_le.mpr hM_pos
  have hM_nn : 0 ≤ M := by omega
  let R : Int := 4 * (2 : Int) ^ (2 * r) * ((Δ₂ * (r + 1) : Nat) : Int)
  have hR_nn : 0 ≤ R :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int (by decide) _)) (Int.natCast_nonneg _)
  refine ⟨⟨hD_pos, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `μ [] = D`
    have hlift0 : lift2r N r badB [] = 0 := by unfold lift2r; exact ite_eq_right (fun h => by simp at h; omega)
    dsimp only [μ, critMoment, D]
    rw [hlift0, Int.add_zero]
    simp [bernoulliMoment, h0]
  · -- `bad_zero`
    intro S _ _ hbad
    have hlift0 : lift2r N r badB S = 0 := by unfold lift2r; exact ite_eq_right (fun h => by rw [hbad] at h; cases h.2)
    dsimp only [μ, critMoment]
    rw [hlift0, Int.add_zero]
    simp [bernoulliMoment, hbad]
  · -- `psd`: apply `quad_critMoment_split`, prove Part 1 ≥ 0 (weighted AM-GM) and Part 2 ≥ 0 (unweighted AM-GM)!
    intro v
    rw [quad_critMoment_split hr hq2 hmin v]
    let U := mobiusU N r 1 q v
    have hT0 : 0 ≤ 2 * (q - 1) * sumList (allSubsetsUpTo N r) (fun A => if A.length = 0 then U A * U A else 0) :=
      Int.mul_nonneg (by omega) (sumList_nonneg (fun A _ => by split; exact sq_nonneg _; exact Int.le_refl 0))
    have hT1 : 0 ≤ (q - 1) * (q - 1) * sumList (allSubsetsUpTo N r) (fun A => if A.length = 1 then U A * U A else 0) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
        (sumList_nonneg (fun A _ => by split; exact sq_nonneg _; exact Int.le_refl 0))
    have hTQ : 0 ≤ Q1Sum N r q badB U := Q1Sum_nonneg N r q badB U
    have hTspare : 0 ≤ (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
        if 2 ≤ A.length ∧ A.length < r then (q - 1) ^ A.length * (U A * U A) else 0) :=
      Int.mul_nonneg (by omega) (sumList_nonneg (fun A _ => by
        split
        · exact Int.mul_nonneg (pow_nonneg_int (by omega) _) (sq_nonneg _)
        · exact Int.le_refl 0))
    -- **PART 1 (`2 ≤ |A|, |B| ≤ r` `deltaInt` domination)**:
    -- Prove `2 * ∑_{2 ≤ |A|,|B|} U A * U B * Δ(A, B) ≤ ∑_{2 ≤ |A|} (q - 1)^|A| * U A^2`!
    have hPart1 :
        2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) ≤
        sumList (allSubsetsUpTo N r) (fun A =>
          if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) := by
      have hsq_key : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
          (2 * M * deltaInt 1 q badB A B) * (2 * M * deltaInt 1 q badB A B) ≤
          (q - 1) ^ A.length * (q - 1) ^ B.length := by
        intro A hA B hB
        obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
        have habs := abs_deltaInt_le (k := r + 1) (by decide : (0 : Int) < 1) (by omega : (1 : Int) ≤ q) hmin hAc.1 hBc.1
        by_cases hkAB : r + 1 ≤ A.length + B.length
        · rw [ite_eq_left hkAB] at habs
          have h1pow : (1 : Int) ^ (r + 1) = 1 := by
            have hp : ∀ n : Nat, (1 : Int) ^ n = 1 := fun n => by
              induction n with | zero => simp | succ m ih => rw [Int.pow_succ, ih]; decide
            exact hp (r + 1)
          rw [h1pow, Int.mul_one] at habs
          let s := A.length + B.length
          have hdel_sq : deltaInt 1 q badB A B * deltaInt 1 q badB A B =
              (Int.natAbs (deltaInt 1 q badB A B) : Int) * (Int.natAbs (deltaInt 1 q badB A B) : Int) := by
            cases h : deltaInt 1 q badB A B with
            | ofNat n => simp
            | negSucc n => change Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat ((n + 1) * (n + 1)); rfl
          have hB_nn : 0 ≤ (2 : Int) ^ s * q ^ (s - (r + 1)) :=
            Int.mul_nonneg (pow_nonneg_int (by decide) s) (pow_nonneg_int (by omega) _)
          have h1 : (2 * M * deltaInt 1 q badB A B) * (2 * M * deltaInt 1 q badB A B) ≤
              (2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) := by
            have hl : (2 * M * deltaInt 1 q badB A B) * (2 * M * deltaInt 1 q badB A B) =
                (2 * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) *
                (2 * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by
              calc (2 * M * deltaInt 1 q badB A B) * (2 * M * deltaInt 1 q badB A B)
                  = (2 * M * (2 * M)) * (deltaInt 1 q badB A B * deltaInt 1 q badB A B) := by ac_rfl
                _ = (2 * M * (2 * M)) * ((Int.natAbs (deltaInt 1 q badB A B) : Int) * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by rw [hdel_sq]
                _ = (2 * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) * (2 * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by ac_rfl
            rw [hl]
            have hm1 : 2 * M * (Int.natAbs (deltaInt 1 q badB A B) : Int) ≤ 2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1))) :=
              Int.mul_le_mul_of_nonneg_left habs (by omega)
            have hm2 : 0 ≤ 2 * M * (Int.natAbs (deltaInt 1 q badB A B) : Int) :=
              Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
            exact Int.mul_le_mul hm1 hm1 hm2 (Int.mul_nonneg (by omega) hB_nn)
          have h2s_pos : 0 < (2 : Int) ^ s := pow_pos_int (by decide) s
          suffices hmul2s :
              (2 : Int) ^ s * ((2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1))))) ≤
              (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) by
            have hdiff : (2 : Int) ^ s *
                (((q - 1) ^ A.length * (q - 1) ^ B.length) -
                 ((2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))))) ≥ 0 := by
              rw [Int.mul_sub]; omega
            by_cases hneg : ((q - 1) ^ A.length * (q - 1) ^ B.length) <
                ((2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))))
            · have hsub : ((q - 1) ^ A.length * (q - 1) ^ B.length) -
                  ((2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1))))) < 0 := by omega
              have hlt := Int.mul_neg_of_pos_of_neg h2s_pos hsub; omega
            · omega
          have hrhs : (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) = (2 * (q - 1)) ^ s := by
            rw [← Int.pow_add]
            change (2 : Int) ^ s * (q - 1) ^ s = (2 * (q - 1)) ^ s
            induction s with
            | zero => simp
            | succ n ih =>
              rw [Int.pow_succ, Int.pow_succ, Int.pow_succ]
              calc (2 : Int) ^ n * 2 * ((q - 1) ^ n * (q - 1))
                  = ((2 : Int) ^ n * (q - 1) ^ n) * (2 * (q - 1)) := by ac_rfl
                _ = (2 * (q - 1)) ^ n * (2 * (q - 1)) := by rw [ih]
          rw [hrhs]
          have hq_le_2qm1 : q ^ s ≤ (2 * (q - 1)) ^ s := pow_le_pow_left_int (by omega) (by omega) s
          have h8s_eq : (2 : Int) ^ s * ((2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1))))) =
              ((2 * M) * (2 * M) * (8 : Int) ^ s) * q ^ (2 * (s - (r + 1))) := by
            have h23 : (2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s = (8 : Int) ^ s := by
              induction s with
              | zero => rfl
              | succ n ih =>
                rw [Int.pow_succ, Int.pow_succ]
                have h8 : (8 : Int) = 2 * 2 * 2 := by decide
                calc (2 : Int) ^ n * 2 * ((2 : Int) ^ n * 2) * ((2 : Int) ^ n * 2)
                    = ((2 : Int) ^ n * (2 : Int) ^ n * (2 : Int) ^ n) * (2 * 2 * 2) := by ac_rfl
                  _ = (8 : Int) ^ n * 8 := by rw [ih, h8]
            have hq2' : q ^ (s - (r + 1)) * q ^ (s - (r + 1)) = q ^ (2 * (s - (r + 1))) := by
              rw [← Int.pow_add, show (s - (r + 1)) + (s - (r + 1)) = 2 * (s - (r + 1)) by omega]
            calc (2 : Int) ^ s * ((2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (2 * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))))
                = ((2 * M) * (2 * M) * ((2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s)) * (q ^ (s - (r + 1)) * q ^ (s - (r + 1))) := by ac_rfl
              _ = ((2 * M) * (2 * M) * (8 : Int) ^ s) * q ^ (2 * (s - (r + 1))) := by rw [h23, hq2']
          rw [h8s_eq]
          have hexp_s : s = 2 * (s - (r + 1)) + (2 * (r + 1) - s) := by omega
          have hq_split : q ^ s = q ^ (2 * (r + 1) - s) * q ^ (2 * (s - (r + 1))) := by
            conv => lhs; rw [hexp_s]
            rw [Int.pow_add, Int.mul_comm]
          have h2ks_ge2 : 2 ≤ 2 * (r + 1) - s := by omega
          have hq2_le : q * q ≤ q ^ (2 * (r + 1) - s) := by
            have h1' : q ^ 2 ≤ q ^ (2 * (r + 1) - s) := pow_le_pow_right_int (by omega) h2ks_ge2
            have h2' : q ^ 2 = q * q := by simp [Int.pow_succ]
            omega
          have hM8_le_q : 2 * M * (8 : Int) ^ r ≤ q := by
            have hMR_nn : 0 ≤ M * R := Int.mul_nonneg hM_nn hR_nn
            change 2 * M * (8 : Int) ^ r ≤ 2 + 2 * M * (8 : Int) ^ r + M * R
            omega
          have hM8_sq : (2 * M) * (2 * M) * (8 : Int) ^ s ≤ q * q := by
            have h8sle : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * r) := pow_le_pow_right_int (by decide) (by omega)
            have h82r : (8 : Int) ^ (2 * r) = (8 : Int) ^ r * (8 : Int) ^ r := by
              rw [← Int.pow_add, show r + r = 2 * r by omega]
            have hMM_nn : 0 ≤ (2 * M) * (2 * M) := Int.mul_nonneg (by omega) (by omega)
            have hM8_nn : 0 ≤ 2 * M * (8 : Int) ^ r := Int.mul_nonneg (by omega) (pow_nonneg_int (by decide) r)
            calc (2 * M) * (2 * M) * (8 : Int) ^ s
                ≤ (2 * M) * (2 * M) * (8 : Int) ^ (2 * r) := Int.mul_le_mul_of_nonneg_left h8sle hMM_nn
              _ = (2 * M * (8 : Int) ^ r) * (2 * M * (8 : Int) ^ r) := by rw [h82r]; ac_rfl
              _ ≤ q * q := Int.mul_le_mul hM8_le_q hM8_le_q hM8_nn (by omega)
          have hq2sk_nn : 0 ≤ q ^ (2 * (s - (r + 1))) := pow_nonneg_int (by omega) _
          have hfinal : ((2 * M) * (2 * M) * (8 : Int) ^ s) * q ^ (2 * (s - (r + 1))) ≤ q ^ s := by
            rw [hq_split]
            exact Int.mul_le_mul_of_nonneg_right (by omega) hq2sk_nn
          omega
        · rw [ite_eq_right hkAB] at habs
          have hze : deltaInt 1 q badB A B = 0 := by omega
          rw [hze, Int.mul_zero, Int.zero_mul]
          exact Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _)
      let P1 : List Nat → List Nat → Bool := fun A B =>
        decide (2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0)
      have hpair1' : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
          4 * M * (if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0) ≤
          (if P1 A B then (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B) else 0) := by
        intro A hA B hB
        by_cases hc : 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0
        · have hPt : P1 A B = true := decide_eq_true hc
          rw [ite_eq_left ⟨hc.1, hc.2.1⟩, hPt, ite_eq_left rfl]
          have hd := (quad_dom_abs (pow_nonneg_int (by omega) A.length)
            (pow_nonneg_int (by omega) B.length) (hsq_key A hA B hB) (U A) (U B)).2
          have heq : 4 * M * (U A * U B * deltaInt 1 q badB A B) =
              2 * (U A * U B * (2 * M * deltaInt 1 q badB A B)) := by
            change (2 * 2 : Int) * M * (U A * U B * deltaInt 1 q badB A B) = _; ac_rfl
          omega
        · have hPf : P1 A B = false := decide_eq_false hc
          rw [hPf, ite_eq_right Bool.false_ne_true]
          by_cases h2 : 2 ≤ A.length ∧ 2 ≤ B.length
          · have hze : deltaInt 1 q badB A B = 0 := by
              apply Classical.byContradiction; intro hnz; exact hc ⟨h2.1, h2.2, hnz⟩
            rw [ite_eq_left h2, hze, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
          · rw [ite_eq_right h2, Int.mul_zero]; exact Int.le_refl 0
      have hsum1 :
          4 * M * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) ≤
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if P1 A B then (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B) else 0)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro A hA
        rw [← sumList_mul_left]
        exact sumList_le (fun B hB => hpair1' A hA B hB)
      have hP1sym : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r, P1 A B = P1 B A := by
        intro A hA B hB
        obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
        dsimp only [P1]
        rw [deltaInt_symm 1 q badB hAc.1 hBc.1]
        by_cases hc : 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB B A ≠ 0
        · rw [decide_eq_true hc, decide_eq_true ⟨hc.2.1, hc.1, hc.2.2⟩]
        · rw [decide_eq_false hc, decide_eq_false (fun h => hc ⟨h.2.1, h.1, h.2.2⟩)]
      have hsplit1 :
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if P1 A B then (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B) else 0)) =
          2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if P1 A B then (q - 1) ^ A.length * (U A * U A) else 0)) := by
        have h1 : ∀ A ∈ allSubsetsUpTo N r,
            sumList (allSubsetsUpTo N r) (fun B =>
              if P1 A B then (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B) else 0) =
            sumList (allSubsetsUpTo N r) (fun B => if P1 A B then (q - 1) ^ A.length * (U A * U A) else 0) +
            sumList (allSubsetsUpTo N r) (fun B => if P1 A B then (q - 1) ^ B.length * (U B * U B) else 0) := by
          intro A _; rw [← sumList_add]; exact sumList_congr (fun B _ => by cases P1 A B <;> simp)
        rw [sumList_congr h1, sumList_add]
        have h2 : sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B => if P1 A B then (q - 1) ^ B.length * (U B * U B) else 0)) =
            sumList (allSubsetsUpTo N r) (fun B =>
              sumList (allSubsetsUpTo N r) (fun A => if P1 B A then (q - 1) ^ B.length * (U B * U B) else 0)) := by
          rw [sumList_swap]
          apply sumList_congr; intro B hB
          apply sumList_congr; intro A hA
          rw [hP1sym A hA B hB]
        rw [h2]; omega
      have hrow1 :
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if P1 A B then (q - 1) ^ A.length * (U A * U A) else 0)) ≤
          M * sumList (allSubsetsUpTo N r) (fun A =>
            if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro A hA
        by_cases hA2 : 2 ≤ A.length
        · rw [ite_eq_left hA2]
          have hterm_nn : 0 ≤ (q - 1) ^ A.length * (U A * U A) :=
            Int.mul_nonneg (pow_nonneg_int (by omega) _) (sq_nonneg _)
          have hle1 := sumList_indicator_le_count (L := allSubsetsUpTo N r)
            (f := fun B => if P1 A B then (q - 1) ^ A.length * (U A * U A) else 0) (P1 A) hterm_nn
            (fun B _ hPf => by rw [hPf]; rfl)
            (fun B _ hPt => by rw [hPt]; exact Int.le_refl _)
          have hdeg := crit_row_count_le H hA (P1 A) (fun B hB hPt => by
            have hc := of_decide_eq_true hPt
            exact crit_deltaInt_in_pool H hA hB hc.1 hc.2.2)
          have hdeg_i : (((allSubsetsUpTo N r).filter (P1 A)).length : Int) ≤ M := Int.ofNat_le.mpr hdeg
          have hmul := Int.mul_le_mul_of_nonneg_right hdeg_i hterm_nn
          omega
        · rw [ite_eq_right hA2, Int.mul_zero]
          have hzero : sumList (allSubsetsUpTo N r) (fun B => if P1 A B then (q - 1) ^ A.length * (U A * U A) else 0) = 0 := by
            apply sumList_eq_zero; intro B _
            have hPf : P1 A B = false := decide_eq_false (fun h => hA2 h.1)
            rw [hPf]; rfl
          omega
      -- Cancel `2 * M > 0` from `2 * M * (2 * S_del) ≤ 2 * M * S_diag`!
      have h2M_pos : 0 < 2 * M := by omega
      have hcomb : 2 * M * (2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0))) ≤
          2 * M * sumList (allSubsetsUpTo N r) (fun A =>
            if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) := by
        have h4m : 4 * M * sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) =
            2 * M * (2 * sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0))) := by ac_rfl
        have h2m : 2 * (M * sumList (allSubsetsUpTo N r) (fun A =>
              if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)) =
            2 * M * sumList (allSubsetsUpTo N r) (fun A =>
              if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) := by ac_rfl
        omega
      apply Classical.byContradiction; intro hlt
      have hsub : sumList (allSubsetsUpTo N r) (fun A => if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) -
          2 * sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B =>
            if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) < 0 := by omega
      have hneg := Int.mul_neg_of_pos_of_neg h2M_pos hsub
      rw [Int.mul_sub] at hneg; omega
    -- **PART 2 (`|A| = |B| = r` `rem2r` domination)**:
    -- Prove `∑_{|A|=r,|B|=r} U A * U B * rem2r A B ≤ ∑_{|A|=r} (q - 1) * (q - 1)^r * U A^2`!
    have hPart2 :
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if A.length = r ∧ B.length = r then U A * U B * rem2r N r badB A B else 0)) ≤
        sumList (allSubsetsUpTo N r) (fun A =>
          if A.length = r then (q - 1) * (q - 1) ^ r * (U A * U A) else 0) := by
      let P2 : List Nat → List Nat → Bool := fun A B =>
        decide (A.length = r ∧ B.length = r ∧ rem2r N r badB A B ≠ 0)
      have hpair2 : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
          2 * (if A.length = r ∧ B.length = r then U A * U B * rem2r N r badB A B else 0) ≤
          (if P2 A B then R * (U A * U A) + R * (U B * U B) else 0) := by
        intro A hA B hB
        obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
        by_cases hc : A.length = r ∧ B.length = r ∧ rem2r N r badB A B ≠ 0
        · have hPt : P2 A B = true := decide_eq_true hc
          rw [ite_eq_left ⟨hc.1, hc.2.1⟩, hPt, ite_eq_left rfl]
          have habs := abs_rem2r_le (N := N) H (by omega) hAc.1 hBc.1 hc.1 hc.2.1
          have hsq : rem2r N r badB A B * rem2r N r badB A B ≤ R * R := by
            have hrem_sq : rem2r N r badB A B * rem2r N r badB A B =
                (Int.natAbs (rem2r N r badB A B) : Int) * (Int.natAbs (rem2r N r badB A B) : Int) := by
              cases h : rem2r N r badB A B with
              | ofNat n => simp
              | negSucc n => change Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat ((n + 1) * (n + 1)); rfl
            rw [hrem_sq]
            exact Int.mul_le_mul habs habs (Int.natCast_nonneg _) hR_nn
          exact (quad_dom_abs hR_nn hR_nn hsq (U A) (U B)).2
        · have hPf : P2 A B = false := decide_eq_false hc
          rw [hPf, ite_eq_right Bool.false_ne_true]
          by_cases h2 : A.length = r ∧ B.length = r
          · have hze : rem2r N r badB A B = 0 := by apply Classical.byContradiction; intro hnz; exact hc ⟨h2.1, h2.2, hnz⟩
            rw [ite_eq_left h2, hze, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
          · rw [ite_eq_right h2, Int.mul_zero]; exact Int.le_refl 0
      have hsum2 :
          2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if A.length = r ∧ B.length = r then U A * U B * rem2r N r badB A B else 0)) ≤
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if P2 A B then R * (U A * U A) + R * (U B * U B) else 0)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro A hA
        rw [← sumList_mul_left]
        exact sumList_le (fun B hB => hpair2 A hA B hB)
      have hP2sym : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r, P2 A B = P2 B A := by
        intro A hA B hB
        obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
        dsimp only [P2]
        rw [rem2r_symm N r badB hAc.1 hBc.1]
        by_cases hc : A.length = r ∧ B.length = r ∧ rem2r N r badB B A ≠ 0
        · rw [decide_eq_true hc, decide_eq_true ⟨hc.2.1, hc.1, hc.2.2⟩]
        · rw [decide_eq_false hc, decide_eq_false (fun h => hc ⟨h.2.1, h.1, h.2.2⟩)]
      have hsplit2 :
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if P2 A B then R * (U A * U A) + R * (U B * U B) else 0)) =
          2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if P2 A B then R * (U A * U A) else 0)) := by
        have h1 : ∀ A ∈ allSubsetsUpTo N r,
            sumList (allSubsetsUpTo N r) (fun B =>
              if P2 A B then R * (U A * U A) + R * (U B * U B) else 0) =
            sumList (allSubsetsUpTo N r) (fun B => if P2 A B then R * (U A * U A) else 0) +
            sumList (allSubsetsUpTo N r) (fun B => if P2 A B then R * (U B * U B) else 0) := by
          intro A _; rw [← sumList_add]; exact sumList_congr (fun B _ => by cases P2 A B <;> simp)
        rw [sumList_congr h1, sumList_add]
        have h2 : sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B => if P2 A B then R * (U B * U B) else 0)) =
            sumList (allSubsetsUpTo N r) (fun B =>
              sumList (allSubsetsUpTo N r) (fun A => if P2 B A then R * (U B * U B) else 0)) := by
          rw [sumList_swap]
          apply sumList_congr; intro B hB
          apply sumList_congr; intro A hA
          rw [hP2sym A hA B hB]
        rw [h2]; omega
      have hMR_le : M * R ≤ (q - 1) * (q - 1) ^ r := by
        have h1 : M * R ≤ q - 1 := by
          have h8_nn : 0 ≤ 2 * M * (8 : Int) ^ r :=
            Int.mul_nonneg (by omega) (pow_nonneg_int (by decide) _)
          change M * R ≤ (2 + 2 * M * (8 : Int) ^ r + M * R) - 1
          omega
        have hpow_ge1 : 1 ≤ (q - 1) ^ r := by
          have := pow_le_pow_left_int (by decide : (0 : Int) ≤ 1) (by omega : (1 : Int) ≤ q - 1) r
          have h1p : ∀ n : Nat, (1 : Int) ^ n = 1 := fun n => by
            induction n with | zero => rfl | succ m ih => rw [Int.pow_succ, ih]; decide
          rw [h1p] at this; exact this
        have h2 : q - 1 ≤ (q - 1) * (q - 1) ^ r := by
          have := Int.mul_le_mul_of_nonneg_left hpow_ge1 (by omega : 0 ≤ q - 1)
          rw [Int.mul_one] at this; exact this
        omega
      have hrow2 :
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if P2 A B then R * (U A * U A) else 0)) ≤
          sumList (allSubsetsUpTo N r) (fun A =>
            if A.length = r then (q - 1) * (q - 1) ^ r * (U A * U A) else 0) := by
        apply sumList_le; intro A hA
        by_cases hAr : A.length = r
        · rw [ite_eq_left hAr]
          have hterm_nn : 0 ≤ R * (U A * U A) := Int.mul_nonneg hR_nn (sq_nonneg _)
          have hle1 := sumList_indicator_le_count (L := allSubsetsUpTo N r)
            (f := fun B => if P2 A B then R * (U A * U A) else 0) (P2 A) hterm_nn
            (fun B _ hPf => by rw [hPf]; rfl)
            (fun B _ hPt => by rw [hPt]; exact Int.le_refl _)
          have hdeg := crit_row_count_le H hA (P2 A) (fun B hB hPt => by
            have hc := of_decide_eq_true hPt
            exact crit_rem2r_in_pool H hr hA hB hc.1 hc.2.1 hc.2.2)
          have hdeg_i : (((allSubsetsUpTo N r).filter (P2 A)).length : Int) ≤ M := Int.ofNat_le.mpr hdeg
          have hmul1 := Int.mul_le_mul_of_nonneg_right hdeg_i hterm_nn
          have hmul2 := Int.mul_le_mul_of_nonneg_right hMR_le (sq_nonneg (U A))
          have hass : M * (R * (U A * U A)) = M * R * (U A * U A) := by ac_rfl
          omega
        · rw [ite_eq_right hAr]
          have hzero : sumList (allSubsetsUpTo N r) (fun B => if P2 A B then R * (U A * U A) else 0) = 0 := by
            apply sumList_eq_zero; intro B _
            have hPf : P2 A B = false := decide_eq_false (fun h => hAr h.1)
            rw [hPf]; rfl
          omega
      omega
    have hP1_mul : 0 ≤ (q - 1) * (
        sumList (allSubsetsUpTo N r) (fun A => if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)
        - 2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0))) :=
      Int.mul_nonneg (by omega) (by omega)
    dsimp only [U] at hT0 hT1 hTQ hTspare hPart1 hPart2 hP1_mul
    omega
  · -- Nonnegativity `∀ S, 0 ≤ μ S`
    intro S
    dsimp only [μ, critMoment]
    have h1 := Int.mul_nonneg (by omega : 0 ≤ 2 * (q - 1))
      (bernoulliMoment_nonneg (r := r) (p := 1) (q := q) (by decide) (by omega) badB S)
    have h2 := lift2r_nonneg N r badB S
    omega
  · -- Exact linear objective `q * sumObjLasserre N μ = N * D`
    have hobj : sumObjLasserre N μ = 2 * (q - 1) * sumObjLasserre N (bernoulliMoment r 1 q badB) := by
      unfold sumObjLasserre
      rw [← sumList_mul_left]
      apply sumList_congr; intro i _
      have hlift0 : lift2r N r badB [i] = 0 := by
        unfold lift2r; exact ite_eq_right (fun h => by simp at h; omega)
      dsimp only [μ, critMoment]
      rw [hlift0, Int.add_zero]
    rw [hobj]
    have hb := bernoulliMoment_sumObj N r (by omega) 1 q badB hsingle
    rw [Int.one_mul] at hb
    dsimp only [D]
    calc q * (2 * (q - 1) * sumObjLasserre N (bernoulliMoment r 1 q badB))
        = 2 * (q - 1) * (q * sumObjLasserre N (bernoulliMoment r 1 q badB)) := by ac_rfl
      _ = 2 * (q - 1) * ((N : Int) * q ^ (2 * r)) := by rw [hb]
      _ = (N : Int) * (2 * (q - 1) * q ^ (2 * r)) := by ac_rfl

/-! ## Section 6. `H_{r+1}(N)` Twin-Completion Rigidity (`T₂ = 1`) & Universal `L_r^+(H_{r+1}(N)) = Ω_r(N)` -/

/-- Unique twin-completion candidate for `(r + 1)`-APs (`r ≥ 3`):
    for `u < v`, an `r`-set `J` has BOTH `u ∪ J` and `v ∪ J` as `(r + 1)`-APs if and only if
    `(r + 1) ∣ (v - u)` and `J = [u + d, u + 2d, ..., u + rd]` where `d = (v - u) / (r + 1)`! -/
def kapTwinThrough (r u v : Nat) : List (List Nat) :=
  if u < v ∧ (v - u) % (r + 1) = 0 then
    let d := (v - u) / (r + 1)
    [(List.range r).map (fun t => u + (t + 1) * d)]
  else []

/-- Helper: `(List.range (m + 1)).map (fun t => a + t * d)` equals `a :: (List.range m).map (fun t => a + (t + 1) * d)`. -/
theorem range_map_ap_succ (m a d : Nat) :
    (List.range (m + 1)).map (fun t => a + t * d) =
    a :: (List.range m).map (fun t => a + (t + 1) * d) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.zero_mul, Nat.add_zero]
  rfl

/-- Helper: `(List.range k).map (fun t => a + t * d)` is strictly increasing when `0 < d`. -/
theorem range_map_ap_pairwise (k a d : Nat) (hd : 0 < d) :
    ((List.range k).map (fun t => a + t * d)).Pairwise (· < ·) := by
  induction k generalizing a with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    rw [range_map_ap_succ]
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      have : 1 * d ≤ (t + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    · have hEq : (List.range m).map (fun t => a + (t + 1) * d) =
          (List.range m).map (fun t => (a + d) + t * d) := by
        apply List.map_congr_left; intro t _
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hEq]; exact ih (a + d)

/-- Helper: 4-position head-gap rigidity for inserting one element `u ∉ J` into a sorted `r`-set `J` (`r ≥ 3`)
    to form an `(r + 1)`-AP `(a, d)`. -/
theorem ap_insert_head_rigid {r a d u j0 j1 j2 : Nat} {rest : List Nat}
    (hr : 3 ≤ r)
    (hp : (j0 :: j1 :: j2 :: rest).Pairwise (· < ·))
    (hu : u ∉ j0 :: j1 :: j2 :: rest)
    (heq : insertSorted u (j0 :: j1 :: j2 :: rest) = (List.range (r + 1)).map (fun t => a + t * d)) :
    min (j1 - j0) (j2 - j1) = d ∧ ((u < j0 ∧ u = a ∧ j0 = a + d) ∨ (j0 < u ∧ j0 = a)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  -- Unfold first 4 elements of `(List.range (r' + 4)).map (fun t => a + t * d)`!
  have hmap4 : (List.range (r' + 3 + 1)).map (fun t => a + t * d) =
      a :: (a + d) :: (a + 2 * d) :: (a + 3 * d) :: (List.range r').map (fun t => a + (t + 4) * d) := by
    rw [range_map_ap_succ]
    have h1 : (List.range (r' + 3)).map (fun t => a + (t + 1) * d) =
        (List.range (r' + 3)).map (fun t => (a + d) + t * d) :=
      List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [h1, range_map_ap_succ]
    have h2 : (List.range (r' + 2)).map (fun t => (a + d) + (t + 1) * d) =
        (List.range (r' + 2)).map (fun t => (a + 2 * d) + t * d) :=
      List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [h2, range_map_ap_succ]
    have h3 : (List.range (r' + 1)).map (fun t => (a + 2 * d) + (t + 1) * d) =
        (List.range (r' + 1)).map (fun t => (a + 3 * d) + t * d) :=
      List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [h3, range_map_ap_succ]
    congr 4
    exact List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.add_mul]; omega)
  rw [hmap4] at heq
  have hne0 : u ≠ j0 := fun h => hu (h ▸ List.mem_cons_self ..)
  have hne1 : u ≠ j1 := fun h => hu (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hne2 : u ≠ j2 := fun h => hu (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [List.pairwise_cons] at hp
  have hj01 : j0 < j1 := hp.1 j1 (List.mem_cons_self ..)
  have hp1 := List.pairwise_cons.mp hp.2
  have hj12 : j1 < j2 := hp1.1 j2 (List.mem_cons_self ..)
  by_cases h0 : u < j0
  · have hins : insertSorted u (j0 :: j1 :: j2 :: rest) = u :: j0 :: j1 :: j2 :: rest := by
      simp [insertSorted, h0]
    rw [hins] at heq
    injection heq with e0 t1; injection t1 with e1 t2; injection t2 with e2 t3; injection t3 with e3 _
    exact ⟨by omega, Or.inl ⟨h0, e0, e1⟩⟩
  · have hgt0 : j0 < u := by omega
    by_cases h1 : u < j1
    · have hins : insertSorted u (j0 :: j1 :: j2 :: rest) = j0 :: u :: j1 :: j2 :: rest := by
        simp [insertSorted, h0, hne0, h1]
      rw [hins] at heq
      injection heq with e0 t1; injection t1 with e1 t2; injection t2 with e2 t3; injection t3 with e3 _
      exact ⟨by omega, Or.inr ⟨hgt0, e0⟩⟩
    · have hgt1 : j1 < u := by omega
      by_cases h2 : u < j2
      · have hins : insertSorted u (j0 :: j1 :: j2 :: rest) = j0 :: j1 :: u :: j2 :: rest := by
          simp [insertSorted, h0, hne0, h1, hne1, h2]
        rw [hins] at heq
        injection heq with e0 t1; injection t1 with e1 t2; injection t2 with e2 t3; injection t3 with e3 _
        exact ⟨by omega, Or.inr ⟨hgt0, e0⟩⟩
      · have hins : insertSorted u (j0 :: j1 :: j2 :: rest) = j0 :: j1 :: j2 :: insertSorted u rest := by
          simp [insertSorted, h0, hne0, h1, hne1, h2, hne2]
        rw [hins] at heq
        injection heq with e0 t1; injection t1 with e1 t2; injection t2 with e2 _
        exact ⟨by omega, Or.inr ⟨hgt0, e0⟩⟩

/-- **Exact `T₂ = 1` Twin-Completion Rigidity for `H_{r+1}(N)` (`∀ r ≥ 3`)**:
    `H_{r+1}(N)` is an instance of `CriticalDiagonalHypergraph r ((r + 1) * r / 2) 1 (hasKAPBool (r + 1))`! -/
def kapCriticalHypergraph (r : Nat) (hr : 3 ≤ r) :
    CriticalDiagonalHypergraph r ((r + 1) * r / 2) 1 (hasKAPBool (r + 1)) where
  toBoundedCodegreeHypergraph := kapHypergraph (r + 1) (by omega)
  twinsThrough := kapTwinThrough r
  twinsThrough_len := fun u v _ => by
    unfold kapTwinThrough; split <;> simp
  twinsThrough_elem_len := fun u v _ J hJ => by
    unfold kapTwinThrough at hJ
    split at hJ
    · simp only [List.mem_singleton] at hJ; subst hJ; simp
    · cases hJ
  twinsThrough_complete := by
    intro u v J huv hJp hJlen huJ hvJ hbadU hbadV
    -- Extract sorted AP equality for BOTH `insertSorted u J` and `insertSorted v J`!
    obtain ⟨a1, d1, hd1, hall1⟩ := (hasKAPBool_eq_true_iff (by omega : 2 ≤ r + 1)).mp hbadU
    obtain ⟨a2, d2, hd2, hall2⟩ := (hasKAPBool_eq_true_iff (by omega : 2 ≤ r + 1)).mp hbadV
    let E1 := (List.range (r + 1)).map (fun t => a1 + t * d1)
    let E2 := (List.range (r + 1)).map (fun t => a2 + t * d2)
    have hEq1 : insertSorted u J = E1 := by
      apply Eq.symm
      apply eq_of_pairwise_subset_len (range_map_ap_pairwise (r + 1) a1 d1 hd1) (insertSorted_pairwise hJp)
      · intro x hx
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
        exact hall1 t (List.mem_range.mp ht)
      · rw [insertSorted_length_of_not_mem huJ, hJlen]; simp
    have hEq2 : insertSorted v J = E2 := by
      apply Eq.symm
      apply eq_of_pairwise_subset_len (range_map_ap_pairwise (r + 1) a2 d2 hd2) (insertSorted_pairwise hJp)
      · intro x hx
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
        exact hall2 t (List.mem_range.mp ht)
      · rw [insertSorted_length_of_not_mem hvJ, hJlen]; simp
    -- Unpack first 3 elements `j0 :: j1 :: j2 :: rest` of `J` (`|J| = r ≥ 3`)!
    cases hJ : J with
    | nil => rw [hJ] at hJlen; simp at hJlen; omega
    | cons j0 t1 =>
      cases t1 with
      | nil => rw [hJ] at hJlen; simp at hJlen; omega
      | cons j1 t2 =>
        cases t2 with
        | nil => rw [hJ] at hJlen; simp at hJlen; omega
        | cons j2 rest =>
          rw [hJ] at hJp huJ hvJ hEq1 hEq2
          obtain ⟨hd1_eq, hcase1⟩ := ap_insert_head_rigid hr hJp huJ hEq1
          obtain ⟨hd2_eq, hcase2⟩ := ap_insert_head_rigid hr hJp hvJ hEq2
          have hd_eq : d1 = d2 := by omega
          subst hd_eq
          -- Eliminate `a1 = a2`!
          have ha_ne : a1 ≠ a2 := by
            intro haeq
            have heqUV : insertSorted u (j0 :: j1 :: j2 :: rest) = insertSorted v (j0 :: j1 :: j2 :: rest) := by
              rw [hEq1, hEq2]; simp [E1, E2, haeq]
            have hu_in_v : u ∈ insertSorted v (j0 :: j1 :: j2 :: rest) :=
              heqUV ▸ (mem_insertSorted u u _).mpr (Or.inl rfl)
            rcases (mem_insertSorted v u _).mp hu_in_v with rfl | huin
            · omega
            · exact huJ huin
          -- Only `(u < j0 ∧ u = a1 ∧ j0 = a1 + d1)` AND `(j0 < v ∧ j0 = a2)` can hold!
          have honly : u < j0 ∧ u = a1 ∧ j0 = a1 + d1 ∧ a2 = u + d1 := by
            rcases hcase1 with ⟨hu1, hua1, hj0a1⟩ | ⟨hgtu, hj0a1⟩
            · rcases hcase2 with ⟨_, _, hj0a2⟩ | ⟨_, hj0a2⟩
              · omega
              · exact ⟨hu1, hua1, hj0a1, by omega⟩
            · rcases hcase2 with ⟨hv1, _, _⟩ | ⟨_, hj0a2⟩
              · omega
              · omega
          obtain ⟨hult, hua1, _, ha2eq⟩ := honly
          subst hua1
          -- Now `insertSorted u J = u :: J = u :: (List.range r).map (u + (t + 1) * d1)`!
          have hins_u : insertSorted u (j0 :: j1 :: j2 :: rest) = u :: (j0 :: j1 :: j2 :: rest) := by
            simp [insertSorted, hult]
          rw [hins_u] at hEq1
          dsimp only [E1] at hEq1
          rw [range_map_ap_succ] at hEq1
          injection hEq1 with _ hJ_eq
          -- Determine `v = u + (r + 1) * d1` from `v ∈ E2` and `v ∉ J`!
          have hv_in_E2 : v ∈ E2 := hEq2 ▸ (mem_insertSorted v v _).mpr (Or.inl rfl)
          rcases List.mem_map.mp hv_in_E2 with ⟨t, ht, hvt⟩
          have ht_lt : t < r + 1 := List.mem_range.mp ht
          have ht_eq_r : t = r := by
            apply Classical.byContradiction; intro hne
            have ht_r : t < r := by omega
            have hv_in_J : v ∈ j0 :: j1 :: j2 :: rest := by
              rw [hJ_eq]
              refine List.mem_map.mpr ⟨t, List.mem_range.mpr ht_r, ?_⟩
              rw [← hvt, ha2eq, Nat.add_mul, Nat.one_mul]; omega
            exact hvJ hv_in_J
          have hv_eq : v = u + (r + 1) * d1 := by
            rw [← hvt, ht_eq_r, ha2eq, Nat.add_mul, Nat.one_mul]; omega
          have hsub_eq : v - u = (r + 1) * d1 := by omega
          have hmod : (v - u) % (r + 1) = 0 := by rw [hsub_eq, Nat.mul_mod_right]
          have hdiv : (v - u) / (r + 1) = d1 := by
            rw [hsub_eq, Nat.mul_div_right d1 (by omega)]
          unfold kapTwinThrough
          rw [ite_eq_left ⟨huv, hmod⟩]
          simp only [List.mem_singleton, hdiv]
          exact hJ_eq

/-- **HEADLINE THEOREM 2 (Universal All-Level Critical-Diagonal Lasserre Linear Blindness for APs)**:
    For **EVERY** Lasserre level `r ≥ 3` (Degree-`2r` Sum-of-Squares!) and **EVERY** `N : Nat`,
    with `q = critDenom r ((r + 1) * r / 2) 1` and `D = 2 * (q - 1) * q^{2r}` (independent of `N`),
    there exists a non-negative integer-scaled degree-`2r` moment vector `μ` feasible for
    `FeasibleLasserre (HasKAP (r + 1)) N r D μ` with exact objective `q * sumObj = N * D`, i.e.:
    $$\forall r \ge 3,\;\forall N \in \mathbb{N},\qquad L_r(H_{r+1}(N)) \;\ge\; L_r^+(H_{r+1}(N)) \;\ge\; c_r \cdot N \quad (c_r = 1/\mathrm{critDenom}(r, \tbinom{r+1}{2}, 1) > 0).$$
    This unconditionally crosses the pure-Bernoulli `r = k - 2` wall to the **critical diagonal `r = k - 1`**
    simultaneously for EVERY `r ≥ 3` (Degree-6 SoS on 4-APs, Degree-8 SoS on 5-APs, Degree-10 SoS on 6-APs, ...)! -/
theorem lasserre_critical_diagonal_all_r_all_N (r N : Nat) (hr : 3 ≤ r) :
    let q : Int := critDenom r ((r + 1) * r / 2) 1
    let D : Int := 2 * (q - 1) * q ^ (2 * r)
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP (r + 1)) N r D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D := by
  intro q D
  have h := critical_diagonal_lasserre_linear_barrier (kapCriticalHypergraph r hr) hr N
  refine ⟨critMoment N r q (hasKAPBool (r + 1)), ?_, h.2.1, h.2.2⟩
  exact ⟨h.1.D_pos, h.1.norm, fun S hSc hSlen hbad =>
    h.1.bad_zero S hSc hSlen ((hasKAPBool_eq_true_iff (by omega)).mpr hbad), h.1.psd⟩

/-- **Corollary 1 (Degree-8 SoS Linear Blindness on 5-APs — World-First `L_4^+(H_5(N)) = Ω(N)`)**:
    For every `N : Nat`, Level-4 Lasserre (Degree-8 Sum-of-Squares) on the 5-AP hypergraph `H_5(N)`
    has linear value `L_4(H_5(N)) ≥ L_4^+(H_5(N)) ≥ N / critDenom 4 10 1`. -/
theorem lasserre4_H5_linear_barrier_all_N (N : Nat) :
    let q : Int := critDenom 4 10 1
    let D : Int := 2 * (q - 1) * q ^ 8
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 5) N 4 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D :=
  lasserre_critical_diagonal_all_r_all_N 4 N (by decide)

/-- **Corollary 2 (Degree-10 SoS Linear Blindness on 6-APs — World-First `L_5^+(H_6(N)) = Ω(N)`)**:
    For every `N : Nat`, Level-5 Lasserre (Degree-10 Sum-of-Squares) on the 6-AP hypergraph `H_6(N)`
    has linear value `L_5(H_6(N)) ≥ L_5^+(H_6(N)) ≥ N / critDenom 5 15 1`. -/
theorem lasserre5_H6_linear_barrier_all_N (N : Nat) :
    let q : Int := critDenom 5 15 1
    let D : Int := 2 * (q - 1) * q ^ 10
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 6) N 5 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D :=
  lasserre_critical_diagonal_all_r_all_N 5 N (by decide)

/-- **Corollary 3 (Degree-12 SoS Linear Blindness on 7-APs — World-First `L_6^+(H_7(N)) = Ω(N)`)**:
    For every `N : Nat`, Level-6 Lasserre (Degree-12 Sum-of-Squares) on the 7-AP hypergraph `H_7(N)`
    has linear value `L_6(H_7(N)) ≥ L_6^+(H_7(N)) ≥ N / critDenom 6 21 1`. -/
theorem lasserre6_H7_linear_barrier_all_N (N : Nat) :
    let q : Int := critDenom 6 21 1
    let D : Int := 2 * (q - 1) * q ^ 12
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 7) N 6 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D :=
  lasserre_critical_diagonal_all_r_all_N 6 N (by decide)

/-- **Corollary 4 (Subsumes Degree-6 SoS Linear Blindness on 4-APs `L_3^+(H_4(N)) = Ω(N)` for ALL `N`)**:
    Specializing `r = 3` recovers unconditional Degree-6 SoS linear blindness on `H_4(N)` directly
    from the universal theorem (while Paper 8's `Lasserre3H4Final.lean` gives the sharp constant `N / 17`). -/
theorem lasserre3_H4_from_universal (N : Nat) :
    let q : Int := critDenom 3 6 1
    let D : Int := 2 * (q - 1) * q ^ 6
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 4) N 3 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D :=
  lasserre_critical_diagonal_all_r_all_N 3 N (by decide)

end UniversalCriticalLasserre
