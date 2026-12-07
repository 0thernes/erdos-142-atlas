-- SPDX-License-Identifier: Apache-2.0
import UniversalCriticalLasserre
import SubKrawtchoukUniversalLoc

/-!
# Universal All-Order Full-Localizing Critical-Diagonal Lasserre Blindness (`k = r + 1`, All `r ≥ 3`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Breakthrough: Closing the Full-Localizing Critical Diagonal `k = r + 1` With ZERO Density Loss

Prior to this module:
- Paper 12 (`KrawtchoukLocalizingHypergraphs`) proved full-localizing Lasserre barriers ONLY for `k ≥ 2r`.
- Paper 14 (`Lasserre2LocalizingH3`, `Lasserre3LocalizingH4`) proved full-localizing barriers ONLY
  for the two fixed low orders `r = 2, k = 3` and `r = 3, k = 4`.
- Paper 15 (`SubKrawtchoukUniversalLoc`) proved universal full-localizing barriers ONLY on the
  strict sub-diagonal `k ≥ r + 2`, stopping one step short of the critical diagonal `k = r + 1`.
- Paper 13 (`UniversalCriticalLasserre`) proved the critical diagonal `k = r + 1` for all `r ≥ 3`,
  but ONLY for the unlocalized moment relaxation `L_r^+` (without hyperedge localizing matrices).

Here we close the **ENTIRE INFINITE FULL-LOCALIZING CRITICAL DIAGONAL `k = r + 1` (`∀ r ≥ 3`)**
with **ZERO DENSITY LOSS** relative to `UniversalCriticalLasserre.critDenom`:

1. **Exact Shifted-Bernoulli Möbius Rank-1 Identity (`quadShift_muBern_mobius`, ALL `m, u, q`):**
   $$\sum_{I, J \in \mathcal{R}_m} v_I v_J \cdot q^{2(m+1) - |I \cup J \cup \{u\}|}
     = q \sum_{\substack{A \in \mathcal{R}_m \\ u \notin A}} (q - 1)^{|A|}
       \Bigl(U_A + \mathbf{1}_{|A| < m} (q - 1) U_{A \cup \{u\}}\Bigr)^2.$$
2. **Universal Pure-Integer Localizing Quarter-Slack Theorem (`bernoulli_loc_quarter_slack`):**
   With zero Krawtchouk roots and zero division, for EVERY `t ≥ 2`, `k ≥ 2`, `k`-subset `P ⊆ [0, N)`,
   `q ≥ 4(k - 1)(2k - 1)`, and every `v` whose Order-`(t - 1)` Möbius vector `U` vanishes on subsets
   meeting `P` in `≥ k - 1` points (automatic for `k = t + 1`; enforced by Zero-Row Reduction for
   super-critical `k = t` in `LasserreSuperCriticalAllK`):
   $$q^2 \sum_{A \in \mathcal{R}_{t-1}} (q - 1)^{|A|} U_A^2 \;\le\; 4 \cdot \mathrm{quadLocalizing}(k, t, N, P, \mathrm{muBern}\ 1\ q\ t, v).$$
3. **Exact `lift2r` Vanishing + Critical Shifted Pinning (`|E \ B| ≥ (r + 1) - (r - 1) = 2`):**
   Every Order-`(r - 1)` localizing query has size `≤ 2r - 1 < 2r`, so `lift2r = 0` identically
   and `critMoment N r q badB = 2(q - 1) · bernoulliMoment r 1 q badB` on every localizing matrix!
   The `q^4` exponent margin (`2(r + 1) - (2r - 2) = 4`) is swallowed directly by `critDenom r Δ₂ T₂`!
4. **Main Machine-Checked Theorems:**
   - `critical_diagonal_full_loc_barrier`: Full `FeasibleHyperLocLasserre (r + 1) r N E` for EVERY
     `r ≥ 3`, EVERY `(r + 1)`-uniform `(Δ₂, T₂)` hypergraph, and EVERY `N : Nat` at exact `critDenom`.
   - `lasserre_critical_diagonal_full_loc_all_r`: Full `FeasibleLocLasserre (r + 1) r N` on `H_{r+1}(N)`
     for EVERY `r ≥ 3` and EVERY `N : Nat`, yielding the first full-localizing Degree-8 `L_4^{loc+}(H_5)`,
     Degree-10 `L_5^{loc+}(H_6)`, and Degree-12 `L_6^{loc+}(H_7)` linear blindness barriers!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

namespace LasserreLocalizingCriticalAllR

open HigherOrderLasserreBarrier UniversalCriticalLasserre SubKrawtchoukUniversalLoc

/-! ## Section 1. Exact Shifted-Bernoulli Möbius Rank-1 Identity -/

private theorem one_pow_int' : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Int.pow_succ, one_pow_int' n]; rfl

private theorem insertSorted_mem_allSubsetsUpTo {N m u : Nat} {A : List Nat}
    (hu : u < N) (hA : A ∈ allSubsetsUpTo N m) (huA : u ∉ A) (hAlt : A.length < m) :
    insertSorted u A ∈ allSubsetsUpTo N m := by
  obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
  apply mem_allSubsetsUpTo.mpr
  refine ⟨⟨insertSorted_pairwise hAc.1, fun x hx => ?_⟩, ?_⟩
  · rcases (mem_insertSorted u x A).mp hx with rfl | hxA
    · exact hu
    · exact hAc.2 x hxA
  · rw [HigherOrderLasserreBarrier.insertSorted_length_of_not_mem huA]; omega

private theorem erase_mem_allSubsetsUpTo {N m u : Nat} {B : List Nat}
    (hB : B ∈ allSubsetsUpTo N m) :
    B.erase u ∈ allSubsetsUpTo N m := by
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  apply mem_allSubsetsUpTo.mpr
  refine ⟨⟨hBc.1.erase u, fun x hx => hBc.2 x (List.mem_of_mem_erase hx)⟩, ?_⟩
  have hle : (B.erase u).length ≤ B.length := List.length_erase_le
  omega

private theorem insertSorted_erase_eq_self {u : Nat} {B : List Nat}
    (hBp : B.Pairwise (· < ·)) (huB : u ∈ B) :
    insertSorted u (B.erase u) = B := by
  apply eq_of_pairwise_equiv (insertSorted_pairwise (hBp.erase u)) hBp
  intro x
  rw [mem_insertSorted]
  by_cases hxu : x = u
  · subst hxu; exact ⟨fun _ => huB, fun _ => Or.inl rfl⟩
  · rw [List.mem_erase_of_ne hxu]
    exact ⟨fun h => h.elim (fun he => absurd he hxu) id, Or.inr⟩

private theorem erase_insertSorted_eq_self {u : Nat} {A : List Nat}
    (hAp : A.Pairwise (· < ·)) (huA : u ∉ A) :
    (insertSorted u A).erase u = A := by
  apply eq_of_pairwise_equiv ((insertSorted_pairwise hAp).erase u) hAp
  intro x
  by_cases hxu : x = u
  · subst hxu
    exact ⟨fun h => False.elim (List.Nodup.not_mem_erase (pairwise_lt_nodup (insertSorted_pairwise hAp)) h),
           fun h => False.elim (huA h)⟩
  · rw [List.mem_erase_of_ne hxu, mem_insertSorted]
    exact ⟨fun h => h.elim (fun he => absurd he hxu) id, Or.inr⟩

private theorem length_insertSorted_of_mem {u : Nat} {L : List Nat}
    (hLp : L.Pairwise (· < ·)) (huL : u ∈ L) :
    (insertSorted u L).length = L.length := by
  have heq : insertSorted u L = L := by
    apply eq_of_pairwise_equiv (insertSorted_pairwise hLp) hLp
    intro x; rw [mem_insertSorted]
    exact ⟨fun h => h.elim (fun he => he ▸ huL) id, Or.inr⟩
  rw [heq]

/-- Helper: shifted Möbius linear combination for `u ∉ A` simplifies to a single `sumList` over `I ⊇ A`. -/
private theorem mobius_shift_linear {N m u : Nat} (_hu : u < N) (q : Int) (v : List Nat → Int)
    {A : List Nat} (hA : A ∈ allSubsetsUpTo N m) (huA : u ∉ A) :
    mobiusU N m 1 q v A +
      (if A.length < m then (q - 1) * mobiusU N m 1 q v (insertSorted u A) else 0) =
    sumList (allSubsetsUpTo N m) (fun I =>
      if A.all (fun x => decide (x ∈ I)) then
        (if decide (u ∈ I) then q else 1) * q ^ (m - I.length) * v I
      else 0) := by
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  by_cases hlt : A.length < m
  · rw [ite_eq_left hlt]
    unfold mobiusU
    rw [← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro I hI
    obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
    by_cases hAI : A.all (fun x => decide (x ∈ I)) = true
    · have hAsub : ∀ x ∈ A, x ∈ I := fun x hx => of_decide_eq_true (List.all_eq_true.mp hAI x hx)
      rw [ite_eq_left hAI, ite_eq_left hAI]
      by_cases huI : u ∈ I
      · have hAuI : (insertSorted u A).all (fun x => decide (x ∈ I)) = true :=
          List.all_eq_true.mpr (fun x hx => decide_eq_true
            ((mem_insertSorted u x A).mp hx |>.elim (fun h => h ▸ huI) (hAsub x)))
        rw [ite_eq_left hAuI, decide_eq_true huI, ite_eq_left rfl, one_pow_int', Int.one_mul]
        grind
      · have hAuF : (insertSorted u A).all (fun x => decide (x ∈ I)) = false := by
          cases h : (insertSorted u A).all (fun x => decide (x ∈ I))
          · rfl
          · exfalso
            exact huI (of_decide_eq_true (List.all_eq_true.mp h u ((mem_insertSorted u u A).mpr (Or.inl rfl))))
        rw [hAuF, decide_eq_false huI]; simp [one_pow_int']
    · have hAuF : (insertSorted u A).all (fun x => decide (x ∈ I)) = false := by
        cases h : (insertSorted u A).all (fun x => decide (x ∈ I))
        · rfl
        · exfalso; apply hAI
          exact List.all_eq_true.mpr (fun x hx =>
            List.all_eq_true.mp h x ((mem_insertSorted u x A).mpr (Or.inr hx)))
      have hAIF : A.all (fun x => decide (x ∈ I)) = false := Bool.eq_false_iff.mpr hAI
      rw [hAIF, hAuF]; simp
  · rw [ite_eq_right hlt, Int.add_zero]
    unfold mobiusU
    apply sumList_congr; intro I hI
    obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
    by_cases hAI : A.all (fun x => decide (x ∈ I)) = true
    · have hAsub : ∀ x ∈ A, x ∈ I := fun x hx => of_decide_eq_true (List.all_eq_true.mp hAI x hx)
      have huNotI : u ∉ I := by
        intro huI
        have hnd : (u :: A).Nodup := List.nodup_cons.mpr ⟨huA, pairwise_lt_nodup hAc.1⟩
        have hsub : ∀ x ∈ u :: A, x ∈ I := fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h ▸ huI) (hAsub x)
        have hle := nodup_length_le_of_subset (u :: A) I hnd hsub
        simp only [List.length_cons] at hle; omega
      rw [ite_eq_left hAI, decide_eq_false huNotI, ite_eq_right Bool.false_ne_true, one_pow_int', Int.one_mul]; simp [hAI]
    · have hAIF : A.all (fun x => decide (x ∈ I)) = false := Bool.eq_false_iff.mpr hAI
      rw [hAIF]; simp

/-- **THEOREM 1 (`quadShift_muBern_mobius`, Exact Shifted-Bernoulli Möbius Rank-1 Identity)**:
    For EVERY `N m u : Nat` (`u < N`), EVERY `q : Int`, and EVERY `v : List Nat → Int`:
    $$\sum_{I, J \in \mathcal{R}_m} v_I v_J \cdot q^{2(m+1) - |I \cup J \cup \{u\}|}
      = q \sum_{\substack{A \in \mathcal{R}_m \\ u \notin A}} (q - 1)^{|A|}
        \Bigl(U_A + \mathbf{1}_{|A| < m} (q - 1) U_{A \cup \{u\}}\Bigr)^2.$$ -/
theorem quadShift_muBern_mobius {N m u : Nat} (hu : u < N) (q : Int) (v : List Nat → Int) :
    sumList (allSubsetsUpTo N m) (fun I =>
      sumList (allSubsetsUpTo N m) (fun J =>
        v I * v J * q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length))) =
    q * sumList (allSubsetsUpTo N m) (fun A =>
      if decide (u ∈ A) then 0
      else
        let U := mobiusU N m 1 q v
        let term := U A + if A.length < m then (q - 1) * U (insertSorted u A) else 0
        (q - 1) ^ A.length * (term * term)) := by
  symm
  -- Expand each `term * term` as a double sum over `I, J` and swap `A` inside `(I, J)`!
  have hexp :
      q * sumList (allSubsetsUpTo N m) (fun A =>
        if decide (u ∈ A) then 0
        else
          let U := mobiusU N m 1 q v
          let term := U A + if A.length < m then (q - 1) * U (insertSorted u A) else 0
          (q - 1) ^ A.length * (term * term)) =
      sumList (allSubsetsUpTo N m) (fun I =>
        sumList (allSubsetsUpTo N m) (fun J =>
          v I * v J *
            (q * (if decide (u ∈ I) then q else 1) * (if decide (u ∈ J) then q else 1) *
              q ^ (m - I.length) * q ^ (m - J.length) *
              sumList (allSubsetsUpTo N m) (fun A =>
                if !(decide (u ∈ A)) && A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)) then
                  (q - 1) ^ A.length
                else 0)))) := by
    rw [← sumList_mul_left]
    have hpt : ∀ A ∈ allSubsetsUpTo N m,
        q * (if decide (u ∈ A) then 0
          else
            let U := mobiusU N m 1 q v
            let term := U A + if A.length < m then (q - 1) * U (insertSorted u A) else 0
            (q - 1) ^ A.length * (term * term)) =
        sumList (allSubsetsUpTo N m) (fun I =>
          sumList (allSubsetsUpTo N m) (fun J =>
            v I * v J *
              (q * (if decide (u ∈ I) then q else 1) * (if decide (u ∈ J) then q else 1) *
                q ^ (m - I.length) * q ^ (m - J.length) *
                (if !(decide (u ∈ A)) && A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)) then
                  (q - 1) ^ A.length
                else 0)))) := by
      intro A hA
      by_cases huA : u ∈ A
      · rw [decide_eq_true huA, ite_eq_left rfl, Int.mul_zero]
        symm; apply sumList_eq_zero; intro I _; apply sumList_eq_zero; intro J _; simp
      · rw [decide_eq_false huA, ite_eq_right Bool.false_ne_true]
        dsimp only
        rw [mobius_shift_linear hu q v hA huA]
        let fI : List Nat → Int := fun I =>
          if A.all (fun x => decide (x ∈ I)) then
            (if decide (u ∈ I) then q else 1) * q ^ (m - I.length) * v I
          else 0
        have hsq : sumList (allSubsetsUpTo N m) fI * sumList (allSubsetsUpTo N m) fI =
            sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J => fI I * fI J)) := by
          rw [← sumList_mul_right]
          apply sumList_congr; intro I _
          rw [← sumList_mul_left]
        rw [hsq, ← sumList_mul_left, ← sumList_mul_left]
        apply sumList_congr; intro I _
        rw [← sumList_mul_left, ← sumList_mul_left]
        apply sumList_congr; intro J _
        dsimp only [fI]
        cases hAI : A.all (fun x => decide (x ∈ I)) <;> cases hAJ : A.all (fun x => decide (x ∈ J))
        · simp
        · simp
        · simp
        · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]; ac_rfl
    rw [sumList_congr hpt, sumList_swap]
    apply sumList_congr; intro I _
    rw [sumList_swap]
    apply sumList_congr; intro J _
    rw [← sumList_mul_left, ← sumList_mul_left]
  rw [hexp]
  -- Evaluate the inner sum over `A ⊆ (I ∩ J).erase u` via `sumList_powerList_binom`!
  apply sumList_congr; intro I hI
  apply sumList_congr; intro J hJ
  congr 1
  obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
  obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
  let C := interSorted I J
  have hCp : C.Pairwise (· < ·) := interSorted_pairwise hIc.1
  let Cu := C.erase u
  have hCup : Cu.Pairwise (· < ·) := hCp.erase u
  have hCuSubI : ∀ x ∈ Cu, x ∈ I := fun x hx => (mem_interSorted.mp (List.mem_of_mem_erase hx)).1
  have hCuSubJ : ∀ x ∈ Cu, x ∈ J := fun x hx => (mem_interSorted.mp (List.mem_of_mem_erase hx)).2
  have huNotCu : u ∉ Cu := List.Nodup.not_mem_erase (pairwise_lt_nodup hCp)
  have hpred : ∀ A ∈ allSubsetsUpTo N m,
      (!(decide (u ∈ A)) && A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J))) = true ↔
      A ∈ powerList Cu := by
    intro A hA
    obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    rw [mem_powerList_iff hCup]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨huA, hAI⟩, hAJ⟩
      refine ⟨hAc.1, fun x hx => ?_⟩
      have hxu : x ≠ u := fun h => huA (h ▸ hx)
      exact (List.mem_erase_of_ne hxu).mpr (mem_interSorted.mpr ⟨hAI x hx, hAJ x hx⟩)
    · rintro ⟨_, hsub⟩
      exact ⟨⟨fun huA => huNotCu (hsub u huA), fun x hx => hCuSubI x (hsub x hx)⟩,
             fun x hx => hCuSubJ x (hsub x hx)⟩
  have hsubCu : ∀ A ∈ powerList Cu, A ∈ allSubsetsUpTo N m := by
    intro A hA
    obtain ⟨hAp, hAsub⟩ := (mem_powerList_iff hCup).mp hA
    apply mem_allSubsetsUpTo.mpr
    refine ⟨⟨hAp, fun x hx => hIc.2 x (hCuSubI x (hAsub x hx))⟩, ?_⟩
    have hle := nodup_length_le_of_subset A I (pairwise_lt_nodup hAp) (fun x hx => hCuSubI x (hAsub x hx))
    omega
  have hgen : ∀ (M₁ M₂ : List (List Nat)) (g : List Nat → Int),
      M₁.Nodup → M₂.Nodup → (∀ a ∈ M₂, a ∈ M₁) →
      sumList M₁ (fun a => if decide (a ∈ M₂) then g a else 0) = sumList M₂ g := by
    intro M₁ M₂ g h1 h2 hsub
    induction M₂ generalizing M₁ with
    | nil => simp [sumList, sumList_zero]
    | cons a as ih =>
      rw [List.nodup_cons] at h2
      have ha1 : a ∈ M₁ := hsub a (List.mem_cons_self ..)
      rw [sumList_cons]
      have hsplit : sumList M₁ (fun x => if decide (x ∈ a :: as) then g x else 0) =
          sumList M₁ (fun x => if x = a then g x else 0) +
          sumList M₁ (fun x => if decide (x ∈ as) then g x else 0) := by
        rw [← sumList_add]; apply sumList_congr; intro x _
        by_cases hxa : x = a
        · subst hxa; simp [h2.1]
        · simp [hxa]
      rw [hsplit, sumList_single h1 ha1 g, ih M₁ h1 h2.2 (fun y hy => hsub y (List.mem_cons_of_mem a hy))]
  have hsum_eq : sumList (allSubsetsUpTo N m) (fun A =>
      if !(decide (u ∈ A)) && A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)) then
        (q - 1) ^ A.length
      else 0) = q ^ Cu.length := by
    have hc : ∀ A ∈ allSubsetsUpTo N m,
        (if !(decide (u ∈ A)) && A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)) then
          (q - 1) ^ A.length else 0) =
        (if decide (A ∈ powerList Cu) then (q - 1) ^ A.length else 0) := by
      intro A hA
      by_cases hmem : A ∈ powerList Cu
      · rw [ite_eq_left ((hpred A hA).mpr hmem), decide_eq_true hmem, ite_eq_left rfl]
      · have hbf : (!(decide (u ∈ A)) && A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J))) = false := by
          cases hb : (!(decide (u ∈ A)) && A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)))
          · rfl
          · exact False.elim (hmem ((hpred A hA).mp hb))
        rw [hbf, decide_eq_false hmem]
    rw [sumList_congr hc, hgen (allSubsetsUpTo N m) (powerList Cu) (fun A => (q - 1) ^ A.length)
        (allSubsetsUpTo_nodup N m) (powerList_nodup hCup) hsubCu]
    have hbin := sumList_powerList_binom Cu (q - 1) 1
    have hrew : sumList (powerList Cu) (fun A => (q - 1) ^ A.length * (1 : Int) ^ (Cu.length - A.length)) =
        sumList (powerList Cu) (fun A => (q - 1) ^ A.length) :=
      sumList_congr (fun A _ => by rw [one_pow_int', Int.mul_one])
    rw [hrew, show (q - 1) + 1 = q by omega] at hbin
    exact hbin
  rw [hsum_eq]
  -- Match the exact power of `q` across all 4 cases of `(u ∈ I, u ∈ J)`!
  have hlenUI : (unionSorted I J).length + C.length = I.length + J.length :=
    length_union_add_inter hIc.1 hJc.1
  have hUp : (unionSorted I J).Pairwise (· < ·) := unionSorted_pairwise hIc.1 hJc.1
  by_cases huI : u ∈ I <;> by_cases huJ : u ∈ J
  · have huU : u ∈ unionSorted I J := (mem_unionSorted I J u).mpr (Or.inl huI)
    have huC : u ∈ C := mem_interSorted.mpr ⟨huI, huJ⟩
    have hCul : Cu.length + 1 = C.length := by
      dsimp only [Cu]; rw [List.length_erase_of_mem huC]
      have hpos := List.length_pos_of_mem huC; omega
    have hUlen := length_insertSorted_of_mem hUp huU
    rw [decide_eq_true huI, decide_eq_true huJ, ite_eq_left rfl, hUlen]
    have hq3 : q * q * q = q ^ 3 := by simp [Int.pow_succ]
    rw [hq3, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
    congr 1; omega
  · have huU : u ∈ unionSorted I J := (mem_unionSorted I J u).mpr (Or.inl huI)
    have huNotC : u ∉ C := fun h => huJ (mem_interSorted.mp h).2
    have hCul : Cu.length = C.length := by dsimp only [Cu]; rw [List.erase_of_not_mem huNotC]
    have hUlen := length_insertSorted_of_mem hUp huU
    rw [decide_eq_true huI, decide_eq_false huJ, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
        Int.mul_one, hUlen, hCul]
    have hq2 : q * q = q ^ 2 := by simp [Int.pow_succ]
    rw [hq2, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
    congr 1; omega
  · have huU : u ∈ unionSorted I J := (mem_unionSorted I J u).mpr (Or.inr huJ)
    have huNotC : u ∉ C := fun h => huI (mem_interSorted.mp h).1
    have hCul : Cu.length = C.length := by dsimp only [Cu]; rw [List.erase_of_not_mem huNotC]
    have hUlen := length_insertSorted_of_mem hUp huU
    rw [decide_eq_false huI, decide_eq_true huJ, ite_eq_right Bool.false_ne_true, ite_eq_left rfl,
        Int.mul_one, hUlen, hCul]
    have hq2 : q * q = q ^ 2 := by simp [Int.pow_succ]
    rw [hq2, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
    congr 1; omega
  · have huNotU : u ∉ unionSorted I J := fun h =>
      ((mem_unionSorted I J u).mp h).elim huI huJ
    have huNotC : u ∉ C := fun h => huI (mem_interSorted.mp h).1
    have hCul : Cu.length = C.length := by dsimp only [Cu]; rw [List.erase_of_not_mem huNotC]
    have hUlen := HigherOrderLasserreBarrier.insertSorted_length_of_not_mem huNotU
    rw [decide_eq_false huI, decide_eq_false huJ, ite_eq_right Bool.false_ne_true,
        Int.mul_one, Int.mul_one, hUlen, hCul]
    have hq1 : q = q ^ 1 := (Int.pow_one q).symm
    conv => lhs; arg 1; arg 1; arg 1; rw [hq1]
    rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
    congr 1; omega

/-! ## Section 2. Universal Pure-Integer Localizing Quarter-Slack Theorem -/

/-- Pure-integer Cauchy–Schwarz split for a single shifted rank-1 square:
    `M * (x + y)^2 ≤ M * (M + 1) * x^2 + (M + 1) * y^2` for all `M ≥ 1`. -/
private theorem int_amgm_rank1_split (M x y : Int) :
    M * ((x + y) * (x + y)) ≤ M * (M + 1) * (x * x) + (M + 1) * (y * y) := by
  have hsq : 0 ≤ (M * x - y) * (M * x - y) := sq_nonneg _
  have hid : M * (M + 1) * (x * x) + (M + 1) * (y * y) - M * ((x + y) * (x + y)) =
      (M * x - y) * (M * x - y) := by grind
  omega

/-- Reindexing bijection `{A ∈ R_m : u ∉ A, |A| < m} ≅ {B ∈ R_m : u ∈ B}` via `A ↦ insertSorted u A`. -/
private theorem sumList_reindex_insertSorted {N m u : Nat} (hu : u < N) (f : List Nat → Int) :
    sumList (allSubsetsUpTo N m) (fun A =>
      if !(decide (u ∈ A)) && decide (A.length < m) then f (insertSorted u A) else 0) =
    sumList (allSubsetsUpTo N m) (fun B =>
      if decide (u ∈ B) then f B else 0) := by
  let L₁ := (allSubsetsUpTo N m).filter (fun A => !(decide (u ∈ A)) && decide (A.length < m))
  let L₂ := (allSubsetsUpTo N m).filter (fun B => decide (u ∈ B))
  have hsum_filt : ∀ (L : List (List Nat)) (p : List Nat → Bool) (g : List Nat → Int),
      sumList L (fun x => if p x then g x else 0) = sumList (L.filter p) g := by
    intro L p g; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [sumList, List.filter_cons]
      cases p x <;> simp [sumList, ih]
  rw [hsum_filt _ _ (fun A => f (insertSorted u A)), hsum_filt _ _ f]
  have hmap : sumList (L₁.map (insertSorted u)) f = sumList L₁ (fun A => f (insertSorted u A)) := by
    induction L₁ with
    | nil => rfl
    | cons x xs ih => simp [List.map_cons, sumList, ih]
  rw [← hmap]
  have hinj : ∀ A₁ A₂, A₁ ∈ L₁ → A₂ ∈ L₁ → insertSorted u A₁ = insertSorted u A₂ → A₁ = A₂ := by
    intro A₁ A₂ h1 h2 heq
    obtain ⟨hA1m, hA1p⟩ := List.mem_filter.mp h1
    obtain ⟨hA2m, hA2p⟩ := List.mem_filter.mp h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hA1p hA2p
    have h1' := erase_insertSorted_eq_self (mem_allSubsetsUpTo.mp hA1m).1.1 hA1p.1
    have h2' := erase_insertSorted_eq_self (mem_allSubsetsUpTo.mp hA2m).1.1 hA2p.1
    rw [← h1', ← h2', heq]
  have hnd1 : L₁.Nodup := (allSubsetsUpTo_nodup N m).filter _
  have hnd_map : (L₁.map (insertSorted u)).Nodup := by
    have haux : ∀ (L : List (List Nat)), L.Nodup → (∀ x y, x ∈ L → y ∈ L → insertSorted u x = insertSorted u y → x = y) →
        (L.map (insertSorted u)).Nodup := by
      intro L hnd hi; induction L with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun x y hx hy => hi x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))⟩
        obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
        exact hnd.1 (hi b a (List.mem_cons_of_mem a hb) (List.mem_cons_self ..) hba ▸ hb)
    exact haux L₁ hnd1 hinj
  have hnd2 : L₂.Nodup := (allSubsetsUpTo_nodup N m).filter _
  apply sumList_nodup_perm hnd_map hnd2
  intro B
  constructor
  · intro hBm
    obtain ⟨A, hA1, rfl⟩ := List.mem_map.mp hBm
    obtain ⟨hAm, hAp⟩ := List.mem_filter.mp hA1
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hAp
    exact List.mem_filter.mpr ⟨insertSorted_mem_allSubsetsUpTo hu hAm hAp.1 hAp.2,
      decide_eq_true ((mem_insertSorted u u A).mpr (Or.inl rfl))⟩
  · intro hB2
    obtain ⟨hBm, hBp⟩ := List.mem_filter.mp hB2
    have huB : u ∈ B := of_decide_eq_true hBp
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hBm
    refine List.mem_map.mpr ⟨B.erase u, ?_, insertSorted_erase_eq_self hBc.1 huB⟩
    refine List.mem_filter.mpr ⟨erase_mem_allSubsetsUpTo hBm, ?_⟩
    have hnot : u ∉ B.erase u := List.Nodup.not_mem_erase (pairwise_lt_nodup hBc.1)
    have hlt : (B.erase u).length < m := by
      rw [List.length_erase_of_mem huB]
      have hpos := List.length_pos_of_mem huB; omega
    simp [hnot, hlt]

/-- **THEOREM 2 (`bernoulli_loc_quarter_slack`, Universal Pure-Integer Localizing Quarter-Slack)**:
    For EVERY `t ≥ 2`, `k ≥ 2`, strictly increasing `k`-subset `P ⊆ [0, N)`, integer
    `q ≥ 4 * (k - 1) * (2 * (k - 1) + 1)`, and EVERY vector `v` whose Order-`(t - 1)` Möbius
    vector `U` vanishes on every subset meeting `P` in `≥ k - 1` vertices:
      `q^2 * ∑_{A ∈ R_{t-1}} (q - 1)^|A| * U_A^2 ≤ 4 * quadLocalizing k t N P (muBern 1 q t) v`.
    (Shared by BOTH Link 2 at `k = t + 1` where `hactive` is vacuous, AND Link 3 at `k = t`
    after Zero-Row Reduction!) -/
theorem bernoulli_loc_quarter_slack {k t N : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k)
    {P : List Nat} (_hPsi : LasserreLocalizingExact.StrictInc P) (hPlen : P.length = k)
    (hPlt : ∀ u ∈ P, u < N)
    {q : Int} (hq : (4 * (k - 1) * (2 * (k - 1) + 1) : Int) ≤ q)
    (v : List Nat → Int)
    (hactive : ∀ A ∈ allSubsetsUpTo N (t - 1),
      k - 1 ≤ (P.filter (fun u => decide (u ∈ A))).length →
      mobiusU N (t - 1) 1 q v A = 0) :
    q ^ 2 * sumList (allSubsetsUpTo N (t - 1)) (fun A =>
      (q - 1) ^ A.length * (mobiusU N (t - 1) 1 q v A * mobiusU N (t - 1) 1 q v A)) ≤
    4 * LasserreLocalizingExact.quadLocalizing k t N P (LasserreLocalizingExact.muBern 1 q t) v := by
  let m := t - 1
  have hm_succ : m + 1 = t := by omega
  let K : Int := (k - 1 : Nat)
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  let M : Int := 2 * K
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hq_ge : 4 * K * (2 * K + 1) ≤ q := by
    have hkcast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    rw [← hkcast] at hq; exact hq
  have hq2 : 2 ≤ q := by
    have h1 : 4 * (1 : Int) * (2 * 1 + 1) ≤ 4 * K * (2 * K + 1) := by
      have : (3 : Int) ≤ 2 * K + 1 := by omega
      have h4 : (4 : Int) ≤ 4 * K := by omega
      have hmul := Int.mul_le_mul h4 this (by decide) (by omega)
      omega
    omega
  let U := mobiusU N m 1 q v
  -- Step 1: Rewrite `quadLocalizing k t N P (muBern 1 q t) v` into Moment minus sum of shifts!
  have hquad_eq : LasserreLocalizingExact.quadLocalizing k t N P (LasserreLocalizingExact.muBern 1 q t) v =
      K * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A))) -
      sumList P (fun u =>
        sumList (allSubsetsUpTo N m) (fun I =>
          sumList (allSubsetsUpTo N m) (fun J =>
            v I * v J * q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length)))) := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    rw [sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N m) (allSubsetsUpTo_nodup N m)
        (mem_rowsUpTo_iff_mem_allSubsetsUpTo N m)]
    have hrow : ∀ I ∈ allSubsetsUpTo N m,
        sumList (LasserreLocalizingExact.rowsUpTo N m) (fun J =>
          v I * v J * (((k : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
            sumList P (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))) =
        K * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun J =>
          v I * v J * ((1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length)))) -
        sumList P (fun u => sumList (allSubsetsUpTo N m) (fun J =>
          v I * v J * q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length))) := by
      intro I hI
      rw [sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N m) (allSubsetsUpTo_nodup N m)
          (mem_rowsUpTo_iff_mem_allSubsetsUpTo N m)]
      obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
      have hsplit : ∀ J ∈ allSubsetsUpTo N m,
          v I * v J * (((k : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
            sumList P (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u]))) =
          K * (q ^ 2 * (v I * v J * ((1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length)))) -
          sumList P (fun u => v I * v J * q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length)) := by
        intro J hJ
        obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
        have hlenUI : (unionSorted I J).length ≤ 2 * m := by
          have := unionSorted_length_le hIc.1 hJc.1; omega
        have hKeq : (k : Int) - 1 = K := by dsimp only [K]; omega
        have hmu1 : LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) =
            q ^ 2 * ((1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length)) := by
          rw [setUnion_eq_unionSorted hIc.1 hJc.1]
          unfold LasserreLocalizingExact.muBern
          rw [one_pow_int', Int.one_mul, Int.one_mul, ← Int.pow_add]
          congr 1; omega
        have hmu2 : sumList P (fun u =>
            LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) =
            sumList P (fun u => q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length)) := by
          apply sumList_congr; intro u _
          rw [setUnion_eq_unionSorted hIc.1 hJc.1, setUnion_singleton_eq_insertSorted (unionSorted_pairwise hIc.1 hJc.1) u]
          unfold LasserreLocalizingExact.muBern
          rw [one_pow_int', Int.one_mul, hm_succ]
        rw [hKeq, hmu1, hmu2, Int.mul_sub, ← sumList_mul_left]; congr 1; ac_rfl
      rw [sumList_congr hsplit, sumList_sub, ← sumList_mul_left, ← sumList_mul_left, sumList_swap]
    rw [sumList_congr hrow, sumList_sub, sumList_mul_left, sumList_mul_left]
    congr 1
    · congr 2
      have hdiag := quad_bernoulli_mobius_decomp (p := 1) N m (by omega : 0 < q) (fun _ => false) v
      have hLHS_eq : quadLasserre N m (bernoulliMoment m 1 q (fun _ => false)) v =
          sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
            v I * v J * ((1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length)))) := by
        unfold quadLasserre bernoulliMoment; rfl
      have hRHS_eq : sumList (allSubsetsUpTo N m) (fun A => (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) -
          sumList (allSubsetsUpTo N m) (fun A => sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (fun _ => false) A B)) =
          sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A)) := by
        have hdel0 : ∀ A B, deltaInt 1 q (fun _ => false) A B = 0 := fun A B => by
          unfold deltaInt; apply sumList_eq_zero; intro _ _; apply sumList_eq_zero; intro _ _; rfl
        have hzero : sumList (allSubsetsUpTo N m) (fun A => sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (fun _ => false) A B)) = 0 := by
          apply sumList_eq_zero; intro A _; apply sumList_eq_zero; intro B _; rw [hdel0, Int.mul_zero]
        rw [hzero, Int.sub_zero]
        exact sumList_congr (fun A _ => by rw [one_pow_int', Int.one_mul])
      rw [← hLHS_eq, hdiag]; exact hRHS_eq
    · exact sumList_swap _ _ _
  -- Step 2: Upper bound `M * quadShift u` for EVERY `u ∈ P` via `quadShift_muBern_mobius` + `int_amgm_rank1_split`!
  have hshift_le : ∀ u ∈ P,
      M * sumList (allSubsetsUpTo N m) (fun I =>
        sumList (allSubsetsUpTo N m) (fun J =>
          v I * v J * q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length))) ≤
      sumList (allSubsetsUpTo N m) (fun A =>
        (if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) *
          ((q - 1) ^ A.length * (U A * U A))) := by
    intro u huP
    have huN : u < N := hPlt u huP
    rw [quadShift_muBern_mobius huN q v]
    have hrew : M * (q * sumList (allSubsetsUpTo N m) (fun A =>
        if decide (u ∈ A) then 0
        else
          let term := U A + if A.length < m then (q - 1) * U (insertSorted u A) else 0
          (q - 1) ^ A.length * (term * term))) =
        sumList (allSubsetsUpTo N m) (fun A =>
          if decide (u ∈ A) then 0
          else
            let term := U A + if A.length < m then (q - 1) * U (insertSorted u A) else 0
            q * (q - 1) ^ A.length * (M * (term * term))) := by
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro A _
      cases decide (u ∈ A)
      · dsimp only; ac_rfl
      · simp
    rw [hrew]
    have hpt_le : sumList (allSubsetsUpTo N m) (fun A =>
        if decide (u ∈ A) then 0
        else
          let term := U A + if A.length < m then (q - 1) * U (insertSorted u A) else 0
          q * (q - 1) ^ A.length * (M * (term * term))) ≤
        sumList (allSubsetsUpTo N m) (fun A =>
          (if !(decide (u ∈ A)) then M * (M + 1) * q * ((q - 1) ^ A.length * (U A * U A)) else 0) +
          (if !(decide (u ∈ A)) && decide (A.length < m) then
            (M + 1) * q ^ 2 * ((q - 1) ^ (insertSorted u A).length * (U (insertSorted u A) * U (insertSorted u A)))
          else 0)) := by
      apply sumList_le; intro A hA
      by_cases huA : u ∈ A
      · simp [huA]
      · simp only [decide_eq_false huA, Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
        have hqnn : 0 ≤ q * (q - 1) ^ A.length := Int.mul_nonneg (by omega) (pow_nonneg_int (by omega) _)
        by_cases hlt : A.length < m
        · rw [ite_eq_left hlt, decide_eq_true hlt, ite_eq_left rfl]
          have ham := int_amgm_rank1_split M (U A) ((q - 1) * U (insertSorted u A))
          have hmul := Int.mul_le_mul_of_nonneg_left ham hqnn
          have hlen_ins : (insertSorted u A).length = A.length + 1 := HigherOrderLasserreBarrier.insertSorted_length_of_not_mem huA
          have h1 : q * (q - 1) ^ A.length * (M * (M + 1) * (U A * U A)) =
              M * (M + 1) * q * ((q - 1) ^ A.length * (U A * U A)) := by ac_rfl
          have h2 : q * (q - 1) ^ A.length * ((M + 1) * (((q - 1) * U (insertSorted u A)) * ((q - 1) * U (insertSorted u A)))) ≤
              (M + 1) * q ^ 2 * ((q - 1) ^ (insertSorted u A).length * (U (insertSorted u A) * U (insertSorted u A))) := by
            have hq2' : q ^ 2 = q * q := by simp [Int.pow_succ]
            rw [hlen_ins, hq2', Int.pow_succ]
            have hL : q * (q - 1) ^ A.length * ((M + 1) * (((q - 1) * U (insertSorted u A)) * ((q - 1) * U (insertSorted u A)))) =
                ((M + 1) * q * (q - 1)) * (((q - 1) ^ A.length * (q - 1)) * (U (insertSorted u A) * U (insertSorted u A))) := by ac_rfl
            have hR : (M + 1) * (q * q) * (((q - 1) ^ A.length * (q - 1)) * (U (insertSorted u A) * U (insertSorted u A))) =
                ((M + 1) * q * q) * (((q - 1) ^ A.length * (q - 1)) * (U (insertSorted u A) * U (insertSorted u A))) := by ac_rfl
            rw [hL, hR]
            have hcoeff : (M + 1) * q * (q - 1) ≤ (M + 1) * q * q :=
              Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
            exact Int.mul_le_mul_of_nonneg_right hcoeff
              (Int.mul_nonneg (Int.mul_nonneg (pow_nonneg_int (by omega) _) (by omega)) (sq_nonneg _))
          exact Int.le_trans hmul (by rw [Int.mul_add, h1]; exact Int.add_le_add_left h2 _)
        · rw [ite_eq_right hlt, Int.add_zero, decide_eq_false hlt, ite_eq_right Bool.false_ne_true, Int.add_zero]
          have hle1 : M ≤ M * (M + 1) := by
            have : M * 1 ≤ M * (M + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
          have hL : q * (q - 1) ^ A.length * (M * (U A * U A)) =
              M * (q * ((q - 1) ^ A.length * (U A * U A))) := by ac_rfl
          have hR : M * (M + 1) * q * ((q - 1) ^ A.length * (U A * U A)) =
              (M * (M + 1)) * (q * ((q - 1) ^ A.length * (U A * U A))) := by ac_rfl
          rw [hL, hR]
          exact Int.mul_le_mul_of_nonneg_right hle1 (Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nonneg_int (by omega) _) (sq_nonneg _)))
    have hsplit_eq :
        sumList (allSubsetsUpTo N m) (fun A =>
          (if !(decide (u ∈ A)) then M * (M + 1) * q * ((q - 1) ^ A.length * (U A * U A)) else 0) +
          (if !(decide (u ∈ A)) && decide (A.length < m) then
            (M + 1) * q ^ 2 * ((q - 1) ^ (insertSorted u A).length * (U (insertSorted u A) * U (insertSorted u A)))
          else 0)) =
        sumList (allSubsetsUpTo N m) (fun A =>
          (if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) *
            ((q - 1) ^ A.length * (U A * U A))) := by
      rw [sumList_add, sumList_reindex_insertSorted huN (fun B => (M + 1) * q ^ 2 * ((q - 1) ^ B.length * (U B * U B))),
          ← sumList_add]
      apply sumList_congr; intro A _
      cases decide (u ∈ A) <;> simp
    rw [hsplit_eq] at hpt_le; exact hpt_le
  -- Step 3: Sum over `u ∈ P` and compare per-`A` coefficient against `M * K * q^2`!
  have hsum_shifts :
      M * sumList P (fun u =>
        sumList (allSubsetsUpTo N m) (fun I =>
          sumList (allSubsetsUpTo N m) (fun J =>
            v I * v J * q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length)))) ≤
      sumList (allSubsetsUpTo N m) (fun A =>
        sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) *
          ((q - 1) ^ A.length * (U A * U A))) := by
    rw [← sumList_mul_left]
    have h1 := sumList_le (L := P) (fun u hu => hshift_le u hu)
    rw [sumList_swap] at h1
    have h2 : sumList (allSubsetsUpTo N m) (fun A =>
        sumList P (fun u => (if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) *
          ((q - 1) ^ A.length * (U A * U A)))) =
        sumList (allSubsetsUpTo N m) (fun A =>
          sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) *
            ((q - 1) ^ A.length * (U A * U A))) :=
      sumList_congr (fun A _ => sumList_mul_right _ _ _)
    rw [h2] at h1; exact h1
  -- Step 4: Multiply `quadLocalizing` by `4 * K = 2 * M` and check each `A` clears `K * q^2`!
  have hperA : ∀ A ∈ allSubsetsUpTo N m,
      (K * q ^ 2) * ((q - 1) ^ A.length * (U A * U A)) ≤
      (2 * M * K * q ^ 2 - 2 * sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q)) *
        ((q - 1) ^ A.length * (U A * U A)) := by
    intro A hA
    by_cases hU0 : U A = 0
    · rw [hU0, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
    · have hcA_lt : (P.filter (fun u => decide (u ∈ A))).length < k - 1 := by
        apply Classical.byContradiction; intro hge
        exact hU0 (hactive A hA (by omega))
      let cA : Int := ((P.filter (fun u => decide (u ∈ A))).length : Int)
      have hcA_le : cA ≤ K - 1 := by dsimp only [cA, K]; omega
      have hcnt_P : sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) ≤
          cA * ((M + 1) * q ^ 2) + (k : Int) * (M * (M + 1) * q) := by
        have hsplit : ∀ (L : List Nat),
            sumList L (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) =
            ((L.filter (fun u => decide (u ∈ A))).length : Int) * ((M + 1) * q ^ 2) +
            ((L.filter (fun u => !(decide (u ∈ A)))).length : Int) * (M * (M + 1) * q) := by
          intro L; induction L with
          | nil => simp [sumList]
          | cons x xs ih =>
            simp only [sumList, List.filter_cons, ih]
            cases decide (x ∈ A) <;> simp <;> grind
        rw [hsplit P]
        have hfl_le : ((P.filter (fun u => !(decide (u ∈ A)))).length : Int) ≤ (k : Int) := by
          have := List.length_filter_le (fun u => !(decide (u ∈ A))) P
          rw [hPlen] at this; exact Int.ofNat_le.mpr this
        have hnn : 0 ≤ M * (M + 1) * q := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hm := Int.mul_le_mul_of_nonneg_right hfl_le hnn
        dsimp only [cA]; omega
      have hcA_mul : cA * ((M + 1) * q ^ 2) ≤ (K - 1) * ((M + 1) * q ^ 2) :=
        Int.mul_le_mul_of_nonneg_right hcA_le (Int.mul_nonneg (by omega) (pow_nonneg_int (by omega) 2))
      have hq2_gap : (K + 1) * q ^ 2 ≤ 2 * (M * K * q ^ 2 - (K - 1) * ((M + 1) * q ^ 2) - (k : Int) * (M * (M + 1) * q)) := by
        have hkK : (k : Int) = K + 1 := by dsimp only [K]; omega
        have hq_sq : q ^ 2 = q * q := by simp [Int.pow_succ]
        have hdiff_id : 2 * (M * K * q ^ 2 - (K - 1) * ((M + 1) * q ^ 2) - (k : Int) * (M * (M + 1) * q)) - (K + 1) * q ^ 2 =
            (K + 1) * q * (q - 4 * K * (2 * K + 1)) := by
          rw [hkK, hq_sq]; dsimp only [M]; grind
        have hnn : 0 ≤ (K + 1) * q * (q - 4 * K * (2 * K + 1)) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        omega
      have hcoeff : K * q ^ 2 ≤ 2 * M * K * q ^ 2 - 2 * sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) := by
        have hq2_nn : 0 ≤ q ^ 2 := pow_nonneg_int (by omega) 2
        have hK_le : K * q ^ 2 ≤ (K + 1) * q ^ 2 := Int.mul_le_mul_of_nonneg_right (by omega) hq2_nn
        have h2M : 2 * M * K * q ^ 2 = 2 * (M * K * q ^ 2) := by ac_rfl
        omega
      exact Int.mul_le_mul_of_nonneg_right hcoeff
        (Int.mul_nonneg (pow_nonneg_int (by omega) _) (sq_nonneg _))
  have hsum_A := sumList_le (L := allSubsetsUpTo N m) hperA
  have hLHS_rew : sumList (allSubsetsUpTo N m) (fun A => (K * q ^ 2) * ((q - 1) ^ A.length * (U A * U A))) =
      K * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A))) := by
    rw [sumList_mul_left, Int.mul_assoc]
  have hRHS_rew : sumList (allSubsetsUpTo N m) (fun A =>
      (2 * M * K * q ^ 2 - 2 * sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q)) *
        ((q - 1) ^ A.length * (U A * U A))) =
      2 * M * (K * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A)))) -
      2 * sumList (allSubsetsUpTo N m) (fun A =>
        sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) *
          ((q - 1) ^ A.length * (U A * U A))) := by
    have hsub1 : ∀ A ∈ allSubsetsUpTo N m,
        (2 * M * K * q ^ 2 - 2 * sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q)) *
          ((q - 1) ^ A.length * (U A * U A)) =
        2 * M * K * q ^ 2 * ((q - 1) ^ A.length * (U A * U A)) -
        2 * (sumList P (fun u => if decide (u ∈ A) then (M + 1) * q ^ 2 else M * (M + 1) * q) *
          ((q - 1) ^ A.length * (U A * U A))) := fun A _ => by grind
    rw [sumList_congr hsub1, sumList_sub, sumList_mul_left, sumList_mul_left]
    congr 1; ac_rfl
  rw [hLHS_rew, hRHS_rew] at hsum_A
  have h4K : K * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A))) ≤
      K * (4 * LasserreLocalizingExact.quadLocalizing k t N P (LasserreLocalizingExact.muBern 1 q t) v) := by
    rw [hquad_eq]
    have h2M_eq : K * (4 * (K * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A))) -
        sumList P (fun u => sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
          v I * v J * q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length)))))) =
        2 * M * (K * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A)))) -
        2 * (M * sumList P (fun u => sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
          v I * v J * q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length))))) := by
      dsimp only [M]; grind
    rw [h2M_eq]; omega
  exact Int.le_of_mul_le_mul_left h4K (by omega : 0 < K)

/-! ## Section 3. Critical-Diagonal Shifted Pinning (`k = r + 1`) & Symmetric AM-GM Domination -/

private theorem two_mul_pow_eq' (q : Int) (s : Nat) :
    (2 : Int) ^ s * (q - 1) ^ s = (2 * (q - 1)) ^ s := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ]
    calc (2 : Int) ^ n * 2 * ((q - 1) ^ n * (q - 1))
        = ((2 : Int) ^ n * (q - 1) ^ n) * (2 * (q - 1)) := by ac_rfl
      _ = (2 * (q - 1)) ^ n * (2 * (q - 1)) := by rw [ih]

private theorem two_cube_pow_eq' (s : Nat) :
    (2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s = (8 : Int) ^ s := by
  induction s with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have h8 : (8 : Int) = 2 * 2 * 2 := by decide
    calc (2 : Int) ^ n * 2 * ((2 : Int) ^ n * 2) * ((2 : Int) ^ n * 2)
        = ((2 : Int) ^ n * (2 : Int) ^ n * (2 : Int) ^ n) * (2 * 2 * 2) := by ac_rfl
      _ = (8 : Int) ^ n * 8 := by rw [ih, h8]

private theorem sq_eq_natAbs_sq' (x : Int) : x * x = (Int.natAbs x : Int) * (Int.natAbs x : Int) := by
  cases x with
  | ofNat n => simp
  | negSucc n => change Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat ((n + 1) * (n + 1)); rfl

/-- Public reusable symmetric AM-GM domination lemma over `allSubsetsUpTo N r`. -/
theorem symmetric_amgm_dom_pub {N r : Nat} {q S C M : Int}
    (hq2 : 2 ≤ q) (hS : 0 ≤ S) (_hC : 0 < C) (hM : 1 ≤ M)
    (D : List Nat → List Nat → Int) (U : List Nat → Int)
    (hDsym : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r, D A B = D B A)
    (hdeg : ∀ A ∈ allSubsetsUpTo N r,
      ((allSubsetsUpTo N r).filter (fun B => decide (D A B ≠ 0))).length ≤ Int.toNat M)
    (hsq : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
      (C * M * D A B) * (C * M * D A B) ≤ (S * S) * ((q - 1) ^ A.length * (q - 1) ^ B.length)) :
    C * sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B)) ≤
    S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A)) ∧
    -(C * sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B))) ≤
    S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A)) := by
  let Pnz : List Nat → List Nat → Bool := fun A B => decide (D A B ≠ 0)
  have hM_toNat : (Int.toNat M : Int) = M := by omega
  have hpair : ∀ (sgn : Int), (sgn = 1 ∨ sgn = -1) →
      ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
        2 * (M * (sgn * (C * (U A * U B * D A B)))) ≤
        (if Pnz A B then S * (q - 1) ^ A.length * (U A * U A) + S * (q - 1) ^ B.length * (U B * U B) else 0) := by
    intro sgn hsgn A hA B hB
    by_cases hze : D A B = 0
    · have hPf : Pnz A B = false := decide_eq_false (fun h => h hze)
      rw [hPf, ite_eq_right Bool.false_ne_true, hze]
      simp only [Int.mul_zero]; exact Int.le_refl 0
    · have hPt : Pnz A B = true := decide_eq_true hze
      rw [hPt, ite_eq_left rfl]
      have hsqAB : (C * M * D A B) * (C * M * D A B) ≤
          (S * (q - 1) ^ A.length) * (S * (q - 1) ^ B.length) := by
        have h0 := hsq A hA B hB
        have hre : (S * S) * ((q - 1) ^ A.length * (q - 1) ^ B.length) =
            (S * (q - 1) ^ A.length) * (S * (q - 1) ^ B.length) := by ac_rfl
        omega
      have ha_nn : 0 ≤ S * (q - 1) ^ A.length := Int.mul_nonneg hS (pow_nonneg_int (by omega) _)
      have hb_nn : 0 ≤ S * (q - 1) ^ B.length := Int.mul_nonneg hS (pow_nonneg_int (by omega) _)
      have hd := quad_dom_abs ha_nn hb_nn hsqAB (U A) (U B)
      rcases hsgn with rfl | rfl
      · have heq : 2 * (M * (1 * (C * (U A * U B * D A B)))) = 2 * (U A * U B * (C * M * D A B)) := by ac_rfl
        have hd2 := hd.2; rw [heq]; grind
      · have heq : 2 * (M * (-1 * (C * (U A * U B * D A B)))) = -(2 * (U A * U B * (C * M * D A B))) := by
          have : M * (-1 * (C * (U A * U B * D A B))) = -(U A * U B * (C * M * D A B)) := by grind
          rw [this, Int.mul_neg]
        have hd1 := hd.1; rw [heq]; grind
  have hmain : ∀ sgn : Int, (sgn = 1 ∨ sgn = -1) →
      sgn * (C * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B))) ≤
      S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A)) := by
    intro sgn hsgn
    have hsum1 :
        2 * M * (sgn * (C * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B)))) ≤
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then S * (q - 1) ^ A.length * (U A * U A) + S * (q - 1) ^ B.length * (U B * U B) else 0)) := by
      have hrew : 2 * M * (sgn * (C * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B)))) =
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B => 2 * (M * (sgn * (C * (U A * U B * D A B)))))) := by
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left]
        apply sumList_congr; intro A _
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left]
        apply sumList_congr; intro B _; ac_rfl
      rw [hrew]
      exact sumList_le (fun A hA => sumList_le (fun B hB => hpair sgn hsgn A hA B hB))
    have hPsym : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r, Pnz A B = Pnz B A := by
      intro A hA B hB; dsimp only [Pnz]; rw [hDsym A hA B hB]
    have hsplit :
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then S * (q - 1) ^ A.length * (U A * U A) + S * (q - 1) ^ B.length * (U B * U B) else 0)) =
        2 * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then S * (q - 1) ^ A.length * (U A * U A) else 0)) := by
      have h1 : ∀ A ∈ allSubsetsUpTo N r,
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then S * (q - 1) ^ A.length * (U A * U A) + S * (q - 1) ^ B.length * (U B * U B) else 0) =
          sumList (allSubsetsUpTo N r) (fun B => if Pnz A B then S * (q - 1) ^ A.length * (U A * U A) else 0) +
          sumList (allSubsetsUpTo N r) (fun B => if Pnz A B then S * (q - 1) ^ B.length * (U B * U B) else 0) := by
        intro A _; rw [← sumList_add]; apply sumList_congr; intro B _; cases Pnz A B <;> simp
      rw [sumList_congr h1, sumList_add]
      have h2 : sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B => if Pnz A B then S * (q - 1) ^ B.length * (U B * U B) else 0)) =
          sumList (allSubsetsUpTo N r) (fun B =>
            sumList (allSubsetsUpTo N r) (fun A => if Pnz B A then S * (q - 1) ^ B.length * (U B * U B) else 0)) := by
        rw [sumList_swap]
        apply sumList_congr; intro B hB; apply sumList_congr; intro A hA; rw [hPsym A hA B hB]
      rw [h2]; omega
    have hrow :
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then S * (q - 1) ^ A.length * (U A * U A) else 0)) ≤
        M * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))) := by
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_le; intro A hA
      have hterm_nn : 0 ≤ S * (q - 1) ^ A.length * (U A * U A) :=
        Int.mul_nonneg (Int.mul_nonneg hS (pow_nonneg_int (by omega) _)) (sq_nonneg _)
      have hle1 := sumList_indicator_le_count (L := allSubsetsUpTo N r)
        (f := fun B => if Pnz A B then S * (q - 1) ^ A.length * (U A * U A) else 0) (Pnz A) hterm_nn
        (fun B _ hPf => by rw [hPf]; rfl) (fun B _ hPt => by rw [hPt]; exact Int.le_refl _)
      have hdeg_i : (((allSubsetsUpTo N r).filter (Pnz A)).length : Int) ≤ M := by
        have h1' := Int.ofNat_le.mpr (hdeg A hA); rw [hM_toNat] at h1'; exact h1'
      have hmul := Int.mul_le_mul_of_nonneg_right hdeg_i hterm_nn
      have hre : M * (S * ((q - 1) ^ A.length * (U A * U A))) = M * (S * (q - 1) ^ A.length * (U A * U A)) := by ac_rfl
      omega
    have h2M_pos : 0 < 2 * M := by omega
    have hcomb : 2 * M * (sgn * (C * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B)))) ≤
        2 * M * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))) := by
      have hre : 2 * (M * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A)))) =
          2 * M * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))) := by ac_rfl
      omega
    exact Int.le_of_mul_le_mul_left hcomb h2M_pos
  have hpos := hmain 1 (Or.inl rfl)
  have hneg := hmain (-1) (Or.inr rfl)
  rw [Int.one_mul] at hpos
  have hne : -1 * (C * sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B))) =
      -(C * sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B))) := by omega
  rw [hne] at hneg
  exact ⟨hpos, hneg⟩

/-- Critical-diagonal shifted pinning: at `k = t + 1` (and all `k ≥ t + 1`), `|B| ≤ t - 1` still
    forces `|E \ B| ≥ k - (t - 1) ≥ 2`, pinning every nonzero `deltaShiftInt` column `B` inside
    `neighborPool H (insertSorted u A)`! -/
theorem deltaShiftInt_nonzero_subset_neighborPool_crit {k Δ₂ N t u : Nat} {q : Int} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (_ht : 2 ≤ t) (hkt : t + 1 ≤ k)
    {A B : List Nat} (hA : A ∈ allSubsetsUpTo N (t - 1)) (hB : B ∈ allSubsetsUpTo N (t - 1))
    (hnz : deltaShiftInt u q badB A B ≠ 0) :
    ∀ y ∈ B, y ∈ neighborPool H (insertSorted u A) := by
  obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  let Au := insertSorted u A
  intro y hyB
  by_cases hyAu : y ∈ Au
  · unfold neighborPool; rw [mem_sortDedup, List.mem_append]; exact Or.inl hyAu
  · have hyA : y ∉ A := fun h => hyAu ((mem_insertSorted u y A).mpr (Or.inr h))
    have hyu : y ≠ u := fun h => hyAu ((mem_insertSorted u y A).mpr (Or.inl h))
    by_cases hhit : ∃ E, H.isEdge E ∧ y ∈ E ∧ ∀ x ∈ E, x ∈ insertSorted u (unionSorted A B)
    · rcases hhit with ⟨E, hEdge, hyE, hEsub⟩
      let EAu := E.filter (fun x => !(decide (x ∈ B)))
      have hEAu_sub : ∀ x ∈ EAu, x ∈ Au := by
        intro x hx; obtain ⟨hxE, hxnotB⟩ := List.mem_filter.mp hx
        have hnotB : x ∉ B := of_decide_eq_false ((Bool.not_eq_true' _).mp hxnotB)
        have hmem := hEsub x hxE
        simp only [mem_insertSorted, mem_unionSorted] at hmem
        rcases hmem with hxu | hxA | hxB
        · rw [hxu]; exact (mem_insertSorted u u A).mpr (Or.inl rfl)
        · exact (mem_insertSorted u x A).mpr (Or.inr hxA)
        · exact False.elim (hnotB hxB)
      have hEAu_len : 2 ≤ EAu.length := by
        have hadd : ∀ (L : List Nat) (f : Nat → Bool),
            (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
          intro L f; induction L with
          | nil => simp
          | cons a as ih => cases hfa : f a <;> simp [List.filter, hfa] <;> omega
        have hpart := hadd E (fun x => decide (x ∈ B))
        have hEB_le : (E.filter (fun x => decide (x ∈ B))).length ≤ B.length :=
          nodup_length_le_of_subset _ B ((H.edge_nodup E hEdge).filter _)
            (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
        have hElen := H.edge_len E hEdge
        dsimp only [EAu]; omega
      have hEAu_nod : EAu.Nodup := (H.edge_nodup E hEdge).filter _
      obtain ⟨v1, v2, hv12, hv1m, hv2m⟩ := exists_two_lt_of_nodup hEAu_nod hEAu_len
      have hEin := H.edgesThrough_complete v1 v2 E hv12 hEdge
        (List.mem_filter.mp hv1m).1 (List.mem_filter.mp hv2m).1
      unfold neighborPool; rw [mem_sortDedup, List.mem_append]; right
      rw [List.mem_flatMap]; refine ⟨v1, hEAu_sub v1 hv1m, ?_⟩
      rw [List.mem_flatMap]; refine ⟨v2, List.mem_filter.mpr ⟨hEAu_sub v2 hv2m, decide_eq_true hv12⟩, ?_⟩
      rw [List.mem_flatten]; exact ⟨E, hEin, hyE⟩
    · exfalso; apply hnz
      apply deltaShiftInt_eq_zero_of_unhit u q badB hAc.1 hBc.1 hyB hyA hyu
      intro I hI J' hJ'
      obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAc.1).mp hI
      obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff (hBc.1.erase y)).mp hJ'
      have hU1p : (insertSorted u (unionSorted I (insertSorted y J'))).Pairwise (· < ·) :=
        insertSorted_pairwise (unionSorted_pairwise hIp (insertSorted_pairwise hJ'p))
      have hU2p : (insertSorted u (unionSorted I J')).Pairwise (· < ·) :=
        insertSorted_pairwise (unionSorted_pairwise hIp hJ'p)
      cases h1 : badB (insertSorted u (unionSorted I (insertSorted y J'))) <;>
        cases h2 : badB (insertSorted u (unionSorted I J'))
      · rfl
      · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU2p).mp h2
        have h1' : badB (insertSorted u (unionSorted I (insertSorted y J'))) = true := by
          rw [H.bad_iff_exists_edge _ hU1p]
          refine ⟨E, hEdge, fun x hx => ?_⟩
          have hm := hEsub x hx
          simp only [mem_insertSorted, mem_unionSorted] at hm ⊢; grind
        rw [h1'] at h1; cases h1
      · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU1p).mp h1
        have hyE : y ∈ E := by
          by_cases hy : y ∈ E
          · exact hy
          · exfalso
            have h2' : badB (insertSorted u (unionSorted I J')) = true := by
              rw [H.bad_iff_exists_edge _ hU2p]
              refine ⟨E, hEdge, fun x hx => ?_⟩
              have hm := hEsub x hx
              simp only [mem_insertSorted, mem_unionSorted] at hm ⊢
              rcases hm with rfl | hI' | rfl | hJ''
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hI')
              · exact False.elim (hy hx)
              · exact Or.inr (Or.inr hJ'')
            rw [h2'] at h2; cases h2
        have hEsubAB : ∀ x ∈ E, x ∈ insertSorted u (unionSorted A B) := by
          intro x hx
          have hm := hEsub x hx
          simp only [mem_insertSorted, mem_unionSorted] at hm ⊢
          rcases hm with rfl | hI' | rfl | hJ''
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (hIs x hI'))
          · exact Or.inr (Or.inr hyB)
          · exact Or.inr (Or.inr (List.mem_of_mem_erase (hJ's x hJ'')))
        exact False.elim (hhit ⟨E, hEdge, hyE, hEsubAB⟩)
      · rfl

/-- Critical-diagonal shifted row-support bound (`k ≥ t + 1`, Order `t - 1`). -/
theorem deltaShiftInt_row_support_le_crit {k Δ₂ N t u : Nat} {q : Int} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (ht : 2 ≤ t) (hkt : t + 1 ≤ k)
    {A : List Nat} (hA : A ∈ allSubsetsUpTo N (t - 1)) :
    ((allSubsetsUpTo N (t - 1)).filter (fun B => decide (deltaShiftInt u q badB A B ≠ 0))).length ≤
    maxDeltaDegree t k Δ₂ := by
  obtain ⟨_, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  let Au := insertSorted u A
  have hAu_len : Au.length ≤ t := by
    have hins : ∀ (x : Nat) (L : List Nat), (insertSorted x L).length ≤ L.length + 1 := by
      intro x L; induction L with
      | nil => exact Nat.le_refl 1
      | cons a as ih =>
        unfold insertSorted
        by_cases h1 : x < a
        · rw [ite_eq_left h1]; simp
        · by_cases h2 : x = a
          · rw [ite_eq_right h1, ite_eq_left h2]; simp
          · rw [ite_eq_right h1, ite_eq_right h2]; simp; omega
    have := hins u A; dsimp only [Au]; omega
  let pool := neighborPool H Au
  have hpool_p : pool.Pairwise (· < ·) := sortDedup_pairwise _
  let cands := subsetsUpToFrom (t - 1) pool
  have hsub : ∀ B ∈ (allSubsetsUpTo N (t - 1)).filter (fun B => decide (deltaShiftInt u q badB A B ≠ 0)),
      B ∈ cands := by
    intro B hB
    rw [List.mem_filter, decide_eq_true_eq] at hB
    obtain ⟨hBm, hnz⟩ := hB
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hBm
    rw [mem_subsetsUpToFrom hpool_p]
    exact ⟨hBc.1, hBlen, deltaShiftInt_nonzero_subset_neighborPool_crit H ht hkt hA hBm hnz⟩
  have hle1 : ((allSubsetsUpTo N (t - 1)).filter (fun B => decide (deltaShiftInt u q badB A B ≠ 0))).length ≤ cands.length :=
    nodup_length_le_of_subset _ cands ((allSubsetsUpTo_nodup N (t - 1)).filter _) hsub
  have hle2 : cands.length ≤ (pool.length + 1) ^ (t - 1) := subsetsUpToFrom_length_le (t - 1) pool
  have hpool_len : pool.length ≤ t + t * t * (Δ₂ * k) := by
    have h0 := neighborPool_length_le H Au
    have hmul : Au.length * Au.length ≤ t * t := Nat.mul_le_mul hAu_len hAu_len
    have hmul2 : Au.length * Au.length * (Δ₂ * k) ≤ t * t * (Δ₂ * k) := Nat.mul_le_mul_right _ hmul
    dsimp only [pool]; omega
  have hpow1 : (pool.length + 1) ^ (t - 1) ≤ (t + t * t * (Δ₂ * k) + 1) ^ (t - 1) :=
    Nat.pow_le_pow_left (by omega) (t - 1)
  have hpow2 : (t + t * t * (Δ₂ * k) + 1) ^ (t - 1) ≤ (t + t * t * (Δ₂ * k) + 1) ^ t :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans hpow1 hpow2))

/-! ## Section 4. Zero-Loss Critical-Diagonal Localizing PSD & Master Theorems (`∀ r ≥ 3`) -/

/-- Exact vanishing of `lift2r` on every set of length `< 2 * r`. -/
theorem lift2r_eq_zero_of_len_lt_2r (N r : Nat) (badB : List Nat → Bool) {S : List Nat}
    (hlt : S.length < 2 * r) : lift2r N r badB S = 0 := by
  unfold lift2r
  exact ite_eq_right (fun h => by omega)

/-- Parameter dominance: `maxDeltaDegree r (r + 1) Δ₂ ≤ critMaxDeg r Δ₂ T₂` for all `r, Δ₂, T₂`. -/
theorem maxDeltaDegree_le_critMaxDeg (r Δ₂ T₂ : Nat) :
    maxDeltaDegree r (r + 1) Δ₂ ≤ critMaxDeg r Δ₂ T₂ := by
  unfold maxDeltaDegree critMaxDeg critPoolBound2 critPoolBound1
  dsimp only
  apply Nat.pow_le_pow_left
  have h1 : r + r * r * (Δ₂ * (r + 1)) ≤ r + r * r * (Δ₂ * (r + 1) + T₂ * r) := by
    have : Δ₂ * (r + 1) ≤ Δ₂ * (r + 1) + T₂ * r := Nat.le_add_right _ _
    have hm := Nat.mul_le_mul_left (r * r) this
    omega
  omega

/-- Parameter dominance: `critDenom r Δ₂ T₂` automatically dominates `4 * r * (2 * r + 1)` for all `r ≥ 3`. -/
theorem critDenom_ge_quarter_slack {r Δ₂ T₂ : Nat} (hr : 3 ≤ r) :
    (4 * ((r + 1) - 1) * (2 * ((r + 1) - 1) + 1) : Int) ≤ critDenom r Δ₂ T₂ := by
  have hM : (r + 1) ^ r ≤ critMaxDeg r Δ₂ T₂ := by
    unfold critMaxDeg critPoolBound2 critPoolBound1
    dsimp only; apply Nat.pow_le_pow_left; omega
  have hM3 : (r + 1) * (r + 1) ≤ critMaxDeg r Δ₂ T₂ := by
    have h1 : (r + 1) ^ 2 ≤ (r + 1) ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (r + 1) ^ 2 = (r + 1) * (r + 1) := by simp [Nat.pow_succ]
    omega
  have h8r : (512 : Int) ≤ (8 : Int) ^ r := by
    have h1 : (8 : Int) ^ 3 ≤ (8 : Int) ^ r := pow_le_pow_right_int (by decide) hr
    have h2 : (8 : Int) ^ 3 = 512 := by decide
    omega
  have hMR_nn : 0 ≤ (critMaxDeg r Δ₂ T₂ : Int) * (4 * (2 : Int) ^ (2 * r) * ((Δ₂ * (r + 1) : Nat) : Int)) :=
    Int.mul_nonneg (Int.natCast_nonneg _)
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int (by decide) _)) (Int.natCast_nonneg _))
  have hprod : 2 * (((r + 1) * (r + 1) : Nat) : Int) * 512 ≤ 2 * (critMaxDeg r Δ₂ T₂ : Int) * (8 : Int) ^ r := by
    have h1 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hM3) (by decide : (0 : Int) ≤ 2)
    exact Int.mul_le_mul h1 h8r (by decide) (by omega)
  have hquad : (4 * ((r + 1) - 1) * (2 * ((r + 1) - 1) + 1) : Int) ≤ 2 * (((r + 1) * (r + 1) : Nat) : Int) * 512 := by
    have hr_eq : (((r + 1) - 1 : Nat) : Int) = (r : Int) := by omega
    have hsq_r : (((r + 1) * (r + 1) : Nat) : Int) = (r : Int) * (r : Int) + 2 * (r : Int) + 1 := by
      push_cast; grind
    rw [hsq_r]
    have hnn : 0 ≤ (r : Int) * (r : Int) := sq_nonneg _
    grind
  unfold critDenom; dsimp only; omega

/-- Parameter dominance: `(r + 1) * maxDeltaDegree r (r + 1) Δ₂ * 8^r ≤ critDenom^2` for all `r ≥ 3`. -/
theorem critDenom_sq_ge_loc_pert {r Δ₂ T₂ : Nat} (hr : 3 ≤ r) :
    ((r + 1 : Nat) : Int) * (maxDeltaDegree r (r + 1) Δ₂ : Int) * (8 : Int) ^ r ≤
    critDenom r Δ₂ T₂ * critDenom r Δ₂ T₂ := by
  let q := critDenom r Δ₂ T₂
  have hq2 : 2 ≤ q := critDenom_ge_two r Δ₂ T₂
  have hM_le : (maxDeltaDegree r (r + 1) Δ₂ : Int) ≤ (critMaxDeg r Δ₂ T₂ : Int) :=
    Int.ofNat_le.mpr (maxDeltaDegree_le_critMaxDeg r Δ₂ T₂)
  have hMR_nn : 0 ≤ (critMaxDeg r Δ₂ T₂ : Int) * (4 * (2 : Int) ^ (2 * r) * ((Δ₂ * (r + 1) : Nat) : Int)) :=
    Int.mul_nonneg (Int.natCast_nonneg _)
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int (by decide) _)) (Int.natCast_nonneg _))
  have h8r_nn : 0 ≤ (8 : Int) ^ r := pow_nonneg_int (by decide) r
  have hM8_le : (maxDeltaDegree r (r + 1) Δ₂ : Int) * (8 : Int) ^ r ≤ q := by
    have h1 : (maxDeltaDegree r (r + 1) Δ₂ : Int) * (8 : Int) ^ r ≤ (critMaxDeg r Δ₂ T₂ : Int) * (8 : Int) ^ r :=
      Int.mul_le_mul_of_nonneg_right hM_le h8r_nn
    have h2 : (critMaxDeg r Δ₂ T₂ : Int) * (8 : Int) ^ r ≤ 2 * (critMaxDeg r Δ₂ T₂ : Int) * (8 : Int) ^ r := by
      have hnn := Int.mul_nonneg (Int.natCast_nonneg (critMaxDeg r Δ₂ T₂)) h8r_nn
      have hre : 2 * (critMaxDeg r Δ₂ T₂ : Int) * (8 : Int) ^ r = 2 * ((critMaxDeg r Δ₂ T₂ : Int) * (8 : Int) ^ r) := by ac_rfl
      omega
    dsimp only [q]; unfold critDenom; dsimp only; omega
  have hr1_le : ((r + 1 : Nat) : Int) ≤ q := by
    have hq_sl := critDenom_ge_quarter_slack (Δ₂ := Δ₂) (T₂ := T₂) hr
    have hr_sq : ((r + 1 : Nat) : Int) ≤ (4 * ((r + 1) - 1) * (2 * ((r + 1) - 1) + 1) : Int) := by
      have : (r : Int) * (r : Int) ≥ 9 := by
        have := Int.mul_le_mul (by omega : (3 : Int) ≤ r) (by omega : (3 : Int) ≤ r) (by decide) (by omega)
        omega
      grind
    dsimp only [q]; omega
  have hmul := Int.mul_le_mul hr1_le hM8_le
    (Int.mul_nonneg (Int.natCast_nonneg _) h8r_nn) (by omega)
  have hre : ((r + 1 : Nat) : Int) * ((maxDeltaDegree r (r + 1) Δ₂ : Int) * (8 : Int) ^ r) =
      ((r + 1 : Nat) : Int) * (maxDeltaDegree r (r + 1) Δ₂ : Int) * (8 : Int) ^ r := by ac_rfl
  rw [hre] at hmul; exact hmul

/-- **CORE LOCALIZING PSD THEOREM AT CRITICAL DIAGONAL `k = r + 1` (`critMoment_loc_psd`)**:
    For EVERY `r ≥ 3`, EVERY `H : CriticalDiagonalHypergraph r Δ₂ T₂ badB`, EVERY `N : Nat`,
    and EVERY strictly increasing `(r + 1)`-subset `P ⊆ [0, N)`, the EXACT SAME moment vector
    `critMoment N r (critDenom r Δ₂ T₂) badB` from `UniversalCriticalLasserre` satisfies
      `0 ≤ quadLocalizing (r + 1) r N P (critMoment N r (critDenom r Δ₂ T₂) badB) v`
    for ALL `v : List Nat → Int`! -/
theorem critMoment_loc_psd {r Δ₂ T₂ N : Nat} {badB : List Nat → Bool}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (hr : 3 ≤ r)
    {P : List Nat} (hPsi : LasserreLocalizingExact.StrictInc P) (hPlen : P.length = r + 1)
    (hPlt : ∀ u ∈ P, u < N) (v : List Nat → Int) :
    0 ≤ LasserreLocalizingExact.quadLocalizing (r + 1) r N P
      (critMoment N r (critDenom r Δ₂ T₂) badB) v := by
  let q : Int := critDenom r Δ₂ T₂
  have hq2 : 2 ≤ q := critDenom_ge_two r Δ₂ T₂
  have hqm1_pos : 0 < q - 1 := by omega
  let m := r - 1
  have hm_succ : m + 1 = r := by omega
  -- Step 1: On EVERY Order-`(r - 1)` localizing query (`|I ∪ J| ≤ 2r - 2`, `|I ∪ J ∪ {u}| ≤ 2r - 1 < 2r`),
  -- `lift2r = 0`, so `critMoment = 2 * (q - 1) * bernoulliMoment r 1 q badB`!
  have hfactor : LasserreLocalizingExact.quadLocalizing (r + 1) r N P (critMoment N r q badB) v =
      2 * (q - 1) * LasserreLocalizingExact.quadLocalizing (r + 1) r N P (bernoulliMoment r 1 q badB) v := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    rw [← sumList_mul_left]
    apply sumList_congr; intro I hI
    rw [← sumList_mul_left]
    apply sumList_congr; intro J hJ
    obtain ⟨hIsi, _, hIlen⟩ := LasserreLocalizingExact.mem_rowsUpTo_iff.mp hI
    obtain ⟨hJsi, _, hJlen⟩ := LasserreLocalizingExact.mem_rowsUpTo_iff.mp hJ
    have hIp := (strictInc_iff_pairwise I).mp hIsi
    have hJp := (strictInc_iff_pairwise J).mp hJsi
    have hUI_eq : LasserreLocalizingExact.setUnion I J = unionSorted I J := setUnion_eq_unionSorted hIp hJp
    have hUI_len : (unionSorted I J).length ≤ 2 * m := by
      have := unionSorted_length_le hIp hJp; omega
    have hcm1 : critMoment N r q badB (LasserreLocalizingExact.setUnion I J) =
        2 * (q - 1) * bernoulliMoment r 1 q badB (LasserreLocalizingExact.setUnion I J) := by
      rw [hUI_eq]; unfold critMoment
      rw [lift2r_eq_zero_of_len_lt_2r N r badB (by omega), Int.add_zero]
    have hcm2 : sumList P (fun u => critMoment N r q badB (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) =
        2 * (q - 1) * sumList P (fun u => bernoulliMoment r 1 q badB (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro u _
      rw [hUI_eq, setUnion_singleton_eq_insertSorted (unionSorted_pairwise hIp hJp) u]
      have hins_le : (insertSorted u (unionSorted I J)).length ≤ (unionSorted I J).length + 1 := by
        by_cases hu : u ∈ unionSorted I J
        · rw [length_insertSorted_of_mem (unionSorted_pairwise hIp hJp) hu]; omega
        · rw [HigherOrderLasserreBarrier.insertSorted_length_of_not_mem hu]; exact Nat.le_refl _
      unfold critMoment
      rw [lift2r_eq_zero_of_len_lt_2r N r badB (by omega), Int.add_zero]
    rw [hcm1, hcm2]; grind
  rw [hfactor]
  apply Int.mul_nonneg (by omega : 0 ≤ 2 * (q - 1))
  -- Step 2: Split `bernoulliMoment = muBern - err` and expand `err` in Order-`m` Möbius basis `U`!
  let err : List Nat → Int := fun S => if badB S then LasserreLocalizingExact.muBern 1 q r S else 0
  have hloc_split :
      LasserreLocalizingExact.quadLocalizing (r + 1) r N P (bernoulliMoment r 1 q badB) v =
      LasserreLocalizingExact.quadLocalizing (r + 1) r N P (LasserreLocalizingExact.muBern 1 q r) v -
      LasserreLocalizingExact.quadLocalizing (r + 1) r N P err v := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    rw [← sumList_sub]; apply sumList_congr; intro I _
    rw [← sumList_sub]; apply sumList_congr; intro J _
    rw [← Int.mul_sub]; congr 1
    have hsub_u : sumList P (fun u => bernoulliMoment r 1 q badB (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) =
        sumList P (fun u => LasserreLocalizingExact.muBern 1 q r (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) -
        sumList P (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) := by
      rw [← sumList_sub]; apply sumList_congr; intro u _
      rw [bernoulliMoment_one_eq]; dsimp only [err]
      cases badB (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u]) <;> simp
    rw [bernoulliMoment_one_eq, hsub_u]; dsimp only [err]
    cases badB (LasserreLocalizingExact.setUnion I J) <;> simp <;> grind
  let U := mobiusU N m 1 q v
  let diagSum := sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A))
  have herr_eq : LasserreLocalizingExact.quadLocalizing (r + 1) r N P err v =
      (r : Int) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q badB A B))) -
      sumList P (fun u => sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q badB A B))) := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    rw [sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N m) (allSubsetsUpTo_nodup N m)
        (mem_rowsUpTo_iff_mem_allSubsetsUpTo N m)]
    have hinner : ∀ I ∈ allSubsetsUpTo N m,
        sumList (LasserreLocalizingExact.rowsUpTo N m) (fun J =>
          v I * v J * ((((r + 1 : Nat) : Int) - 1) * err (LasserreLocalizingExact.setUnion I J) -
            sumList P (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))) =
        sumList (allSubsetsUpTo N m) (fun J =>
          (r : Int) * (q ^ 2 * (v I * v J * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) -
          sumList P (fun u => v I * v J * (if badB (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0))) := by
      intro I hI
      rw [sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N m) (allSubsetsUpTo_nodup N m)
          (mem_rowsUpTo_iff_mem_allSubsetsUpTo N m)]
      obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
      apply sumList_congr; intro J hJ
      obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
      have hlenUI : (unionSorted I J).length ≤ 2 * m := by
        have := unionSorted_length_le hIc.1 hJc.1; omega
      have hre1 : ((((r + 1 : Nat) : Int) - 1)) = (r : Int) := by omega
      have herr1 : err (LasserreLocalizingExact.setUnion I J) =
          q ^ 2 * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0) := by
        rw [setUnion_eq_unionSorted hIc.1 hJc.1]; dsimp only [err]
        cases badB (unionSorted I J)
        · simp
        · unfold LasserreLocalizingExact.muBern
          simp only [↓reduceIte, one_pow_int', Int.one_mul, ← Int.pow_add]; congr 1; omega
      have herr2 : sumList P (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) =
          sumList P (fun u => if badB (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0) := by
        apply sumList_congr; intro u _
        rw [setUnion_eq_unionSorted hIc.1 hJc.1, setUnion_singleton_eq_insertSorted (unionSorted_pairwise hIc.1 hJc.1) u]
        dsimp only [err]
        cases badB (insertSorted u (unionSorted I J))
        · rfl
        · unfold LasserreLocalizingExact.muBern; rw [one_pow_int', Int.one_mul, hm_succ]
      rw [hre1, herr1, herr2, Int.mul_sub, ← sumList_mul_left]; congr 1; ac_rfl
    rw [sumList_congr hinner]
    have hsplit_sub : sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
        (r : Int) * (q ^ 2 * (v I * v J * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) -
        sumList P (fun u => v I * v J * (if badB (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0)))) =
        (r : Int) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
          v I * v J * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0)))) -
        sumList P (fun u => sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
          v I * v J * (if badB (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0)))) := by
      have h1 : ∀ I ∈ allSubsetsUpTo N m,
          sumList (allSubsetsUpTo N m) (fun J =>
            (r : Int) * (q ^ 2 * (v I * v J * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) -
            sumList P (fun u => v I * v J * (if badB (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0))) =
          (r : Int) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun J =>
            v I * v J * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) -
          sumList P (fun u => sumList (allSubsetsUpTo N m) (fun J =>
            v I * v J * (if badB (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0))) := by
        intro I _; rw [sumList_sub, ← sumList_mul_left, ← sumList_mul_left, sumList_swap]
      rw [sumList_congr h1, sumList_sub, ← sumList_mul_left, ← sumList_mul_left, sumList_swap]
    rw [hsplit_sub]
    have hD1 : sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
        v I * v J * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) =
        sumList (allSubsetsUpTo N m) (fun A => sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q badB A B)) := by
      have hd_raw := quad_bernoulli_mobius_decomp (p := 1) N m (by omega : 0 < q) badB v
      have hd_pure := quad_bernoulli_mobius_decomp (p := 1) N m (by omega : 0 < q) (fun _ => false) v
      have hdel0 : sumList (allSubsetsUpTo N m) (fun A => sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (fun _ => false) A B)) = 0 := by
        apply sumList_eq_zero; intro A _; apply sumList_eq_zero; intro B _
        have : deltaInt 1 q (fun _ => false) A B = 0 := by
          unfold deltaInt; apply sumList_eq_zero; intro _ _; apply sumList_eq_zero; intro _ _; rfl
        rw [this, Int.mul_zero]
      have hdiff : quadLasserre N m (bernoulliMoment m 1 q (fun _ => false)) v - quadLasserre N m (bernoulliMoment m 1 q badB) v =
          sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
            v I * v J * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) := by
        unfold quadLasserre bernoulliMoment
        rw [← sumList_sub]; apply sumList_congr; intro I _
        rw [← sumList_sub]; apply sumList_congr; intro J _
        cases badB (unionSorted I J) <;> simp
      dsimp only [U] at hdel0 ⊢; omega
    have hD2 : sumList P (fun u => sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
        v I * v J * (if badB (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0)))) =
        sumList P (fun u => sumList (allSubsetsUpTo N m) (fun A => sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q badB A B))) :=
      sumList_congr (fun u _ => quad_bad_shift_eq_sum_deltaShiftInt N m u (by omega : 0 < q) badB v)
    rw [hD1, hD2]
  -- Step 3: Apply `bernoulli_loc_quarter_slack` + `symmetric_amgm_dom_pub` for `deltaInt` and `deltaShiftInt`!
  have hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length := by
    intro S hSp hS
    obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge S hSp).mp hS
    have hle := nodup_length_le_of_subset E S (H.edge_nodup E hEdge) hEsub
    have hEk := H.edge_len E hEdge; omega
  have hM_pos : 1 ≤ maxDeltaDegree r (r + 1) Δ₂ := Nat.one_le_pow r _ (by omega)
  let M : Int := (maxDeltaDegree r (r + 1) Δ₂ : Int)
  have hM1 : 1 ≤ M := Int.ofNat_le.mpr hM_pos
  have hM_nn : 0 ≤ M := by omega
  have hq2_dom := critDenom_sq_ge_loc_pert (Δ₂ := Δ₂) (T₂ := T₂) hr
  -- Bound 1: `8 * r * ∑ U A U B Δ(A, B) ≤ diagSum`
  have hMainDom :
      (8 * (r : Int)) * sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q badB A B)) ≤ diagSum := by
    have hC_pos : 0 < (8 * (r : Int)) := by omega
    have hdom := (symmetric_amgm_dom_pub (N := N) (r := m) (q := q) (S := 1) (C := 8 * (r : Int)) (M := M)
      hq2 (by decide) hC_pos hM1 (deltaInt 1 q badB) U
      (fun A hA B hB => deltaInt_symm 1 q badB (mem_allSubsetsUpTo.mp hA).1.1 (mem_allSubsetsUpTo.mp hB).1.1)
      (fun A hA => by
        have h1 := deltaInt_row_support_le (p := 1) (q := q) (r := m) H.toBoundedCodegreeHypergraph (by omega) hA
        have hmono : maxDeltaDegree m (r + 1) Δ₂ ≤ maxDeltaDegree r (r + 1) Δ₂ := by
          unfold maxDeltaDegree
          have hbase : m + m * m * (Δ₂ * (r + 1)) + 1 ≤ r + r * r * (Δ₂ * (r + 1)) + 1 := by
            have hsq : m * m ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
            have hm := Nat.mul_le_mul_right (Δ₂ * (r + 1)) hsq; omega
          exact Nat.le_trans (Nat.pow_le_pow_left hbase m) (Nat.pow_le_pow_right (by omega) (by omega))
        have hto : Int.toNat M = maxDeltaDegree r (r + 1) Δ₂ := rfl
        rw [hto]; exact Nat.le_trans h1 hmono)
      (fun A hA B hB => by
        obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
        have habs := abs_deltaInt_le (k := r + 1) (by decide : (0 : Int) < 1) (by omega : (1 : Int) ≤ q) hmin hAc.1 hBc.1
        rw [Int.one_mul, Int.one_mul]
        by_cases hkAB : r + 1 ≤ A.length + B.length
        · rw [ite_eq_left hkAB, one_pow_int', Int.mul_one] at habs
          let s := A.length + B.length
          let C : Int := 8 * (r : Int)
          have hCM_nn : 0 ≤ C * M := Int.mul_nonneg (by omega) hM_nn
          have hB_nn : 0 ≤ (2 : Int) ^ s * q ^ (s - (r + 1)) :=
            Int.mul_nonneg (pow_nonneg_int (by decide) s) (pow_nonneg_int (by omega) _)
          have h1 : (C * M * deltaInt 1 q badB A B) * (C * M * deltaInt 1 q badB A B) ≤
              (C * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (C * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) := by
            have hl : (C * M * deltaInt 1 q badB A B) * (C * M * deltaInt 1 q badB A B) =
                (C * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) *
                (C * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by
              calc (C * M * deltaInt 1 q badB A B) * (C * M * deltaInt 1 q badB A B)
                  = (C * M * (C * M)) * (deltaInt 1 q badB A B * deltaInt 1 q badB A B) := by ac_rfl
                _ = (C * M * (C * M)) * ((Int.natAbs (deltaInt 1 q badB A B) : Int) * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by rw [sq_eq_natAbs_sq' (deltaInt 1 q badB A B)]
                _ = (C * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) * (C * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by ac_rfl
            rw [hl]
            exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left habs hCM_nn) (Int.mul_le_mul_of_nonneg_left habs hCM_nn)
              (Int.mul_nonneg hCM_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hCM_nn hB_nn)
          have h2s_pos : 0 < (2 : Int) ^ s := pow_pos_int (by decide) s
          suffices hmul2s :
              (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (C * M * ((2 : Int) ^ s * q ^ (s - (r + 1))))) ≤
              (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) by
            exact Int.le_trans h1 (Int.le_of_mul_le_mul_left hmul2s h2s_pos)
          rw [← Int.pow_add, show A.length + B.length = s from rfl, two_mul_pow_eq']
          have hq_le : q ^ s ≤ (2 * (q - 1)) ^ s := pow_le_pow_left_int (by omega) (by omega) s
          have h8s : (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (C * M * ((2 : Int) ^ s * q ^ (s - (r + 1))))) =
              (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * (s - (r + 1))) := by
            have hq2' : q ^ (s - (r + 1)) * q ^ (s - (r + 1)) = q ^ (2 * (s - (r + 1))) := by
              rw [← Int.pow_add, show (s - (r + 1)) + (s - (r + 1)) = 2 * (s - (r + 1)) by omega]
            calc (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))) * (C * M * ((2 : Int) ^ s * q ^ (s - (r + 1)))))
                = (C * M * (C * M) * ((2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s)) * (q ^ (s - (r + 1)) * q ^ (s - (r + 1))) := by ac_rfl
              _ = (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * (s - (r + 1))) := by rw [two_cube_pow_eq', hq2']
          rw [h8s]
          -- Exponent margin: `2(r + 1) - s ≥ 2(r + 1) - (2r - 2) = 4`!
          have hexp_s : s = 2 * (s - (r + 1)) + (2 * (r + 1) - s) := by omega
          have hq_split : q ^ s = q ^ (2 * (r + 1) - s) * q ^ (2 * (s - (r + 1))) := by
            conv => lhs; rw [hexp_s]; rw [Int.pow_add, Int.mul_comm]
          have hq4_le : (q * q) * (q * q) ≤ q ^ (2 * (r + 1) - s) := by
            have h1' : q ^ 4 ≤ q ^ (2 * (r + 1) - s) := pow_le_pow_right_int (by omega) (by omega)
            have h4' : q ^ 4 = (q * q) * (q * q) := by simp [Int.pow_succ]; ac_rfl
            omega
          have hCM8_le : C * M * (8 : Int) ^ m ≤ q * q := by
            have h8eq : C * M * (8 : Int) ^ m = (r : Int) * M * (8 : Int) ^ r := by
              dsimp only [C]; rw [← hm_succ, Int.pow_succ]; ac_rfl
            rw [h8eq]
            have hle1 : (r : Int) * M * (8 : Int) ^ r ≤ ((r + 1 : Nat) : Int) * M * (8 : Int) ^ r :=
              Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right (by omega) hM_nn) (pow_nonneg_int (by decide) r)
            exact Int.le_trans hle1 hq2_dom
          have hCM8_sq : C * M * (C * M) * (8 : Int) ^ s ≤ (q * q) * (q * q) := by
            have h8sle : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * m) := pow_le_pow_right_int (by decide) (by omega)
            have h82m : (8 : Int) ^ (2 * m) = (8 : Int) ^ m * (8 : Int) ^ m := by
              rw [← Int.pow_add, show m + m = 2 * m by omega]
            calc C * M * (C * M) * (8 : Int) ^ s
                ≤ C * M * (C * M) * (8 : Int) ^ (2 * m) := Int.mul_le_mul_of_nonneg_left h8sle (Int.mul_nonneg hCM_nn hCM_nn)
              _ = (C * M * (8 : Int) ^ m) * (C * M * (8 : Int) ^ m) := by rw [h82m]; ac_rfl
              _ ≤ (q * q) * (q * q) := Int.mul_le_mul hCM8_le hCM8_le
                  (Int.mul_nonneg hCM_nn (pow_nonneg_int (by decide) m)) (Int.mul_nonneg (by omega) (by omega))
          have hfin : (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * (s - (r + 1))) ≤ q ^ s := by
            rw [hq_split]; exact Int.mul_le_mul_of_nonneg_right (by omega) (pow_nonneg_int (by omega) _)
          omega
        · rw [ite_eq_right hkAB] at habs
          have hze : deltaInt 1 q badB A B = 0 := by omega
          rw [hze, Int.mul_zero, Int.zero_mul]
          exact Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _))).1
    rw [Int.one_mul] at hdom; exact hdom
  -- Bound 2: For every `u ∈ P`, `- 8 * (r + 1) * ∑ U A U B Δ_u(A, B) ≤ q^2 * diagSum`
  have hShiftDom : ∀ u : Nat,
      -(8 * ((r + 1 : Nat) : Int) * sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q badB A B))) ≤
      q ^ 2 * diagSum := by
    intro u
    let C : Int := 8 * ((r + 1 : Nat) : Int)
    have hC_pos : 0 < C := by dsimp only [C]; omega
    exact (symmetric_amgm_dom_pub (N := N) (r := m) (q := q) (S := q ^ 2) (C := C) (M := M)
      hq2 (pow_nonneg_int (by omega) 2) hC_pos hM1 (deltaShiftInt u q badB) U
      (fun A hA B hB => deltaShiftInt_symm u q badB (mem_allSubsetsUpTo.mp hA).1.1 (mem_allSubsetsUpTo.mp hB).1.1)
      (fun A hA => by
        have h1 := deltaShiftInt_row_support_le_crit (t := r) (k := r + 1) (u := u) (q := q)
          H.toBoundedCodegreeHypergraph (by omega) (Nat.le_refl _) hA
        have hto : Int.toNat M = maxDeltaDegree r (r + 1) Δ₂ := rfl
        rw [hto]; exact h1)
      (fun A hA B hB => by
        obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
        have habs := abs_deltaShiftInt_le (q := q) (by omega : (1 : Int) ≤ q) (k := r + 1) (u := u) hmin hAc.1 hBc.1
        by_cases hkAB : r + 1 ≤ A.length + B.length + 1
        · rw [ite_eq_left hkAB] at habs
          let s := A.length + B.length
          let e := s + 2 - (r + 1)
          have hCM_nn : 0 ≤ C * M := Int.mul_nonneg (by omega) hM_nn
          have hB_nn : 0 ≤ (2 : Int) ^ s * q ^ e := Int.mul_nonneg (pow_nonneg_int (by decide) s) (pow_nonneg_int (by omega) e)
          have h1 : (C * M * deltaShiftInt u q badB A B) * (C * M * deltaShiftInt u q badB A B) ≤
              (C * M * ((2 : Int) ^ s * q ^ e)) * (C * M * ((2 : Int) ^ s * q ^ e)) := by
            have hl : (C * M * deltaShiftInt u q badB A B) * (C * M * deltaShiftInt u q badB A B) =
                (C * M * (Int.natAbs (deltaShiftInt u q badB A B) : Int)) *
                (C * M * (Int.natAbs (deltaShiftInt u q badB A B) : Int)) := by
              calc (C * M * deltaShiftInt u q badB A B) * (C * M * deltaShiftInt u q badB A B)
                  = (C * M * (C * M)) * (deltaShiftInt u q badB A B * deltaShiftInt u q badB A B) := by ac_rfl
                _ = (C * M * (C * M)) * ((Int.natAbs (deltaShiftInt u q badB A B) : Int) * (Int.natAbs (deltaShiftInt u q badB A B) : Int)) := by rw [sq_eq_natAbs_sq' (deltaShiftInt u q badB A B)]
                _ = (C * M * (Int.natAbs (deltaShiftInt u q badB A B) : Int)) * (C * M * (Int.natAbs (deltaShiftInt u q badB A B) : Int)) := by ac_rfl
            rw [hl]
            exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left habs hCM_nn) (Int.mul_le_mul_of_nonneg_left habs hCM_nn)
              (Int.mul_nonneg hCM_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hCM_nn hB_nn)
          have h2s_pos : 0 < (2 : Int) ^ s := pow_pos_int (by decide) s
          suffices hmul2s :
              (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ e)) * (C * M * ((2 : Int) ^ s * q ^ e))) ≤
              (2 : Int) ^ s * ((q ^ 2 * q ^ 2) * ((q - 1) ^ A.length * (q - 1) ^ B.length)) by
            exact Int.le_trans h1 (Int.le_of_mul_le_mul_left hmul2s h2s_pos)
          have hrhs : (2 : Int) ^ s * ((q ^ 2 * q ^ 2) * ((q - 1) ^ A.length * (q - 1) ^ B.length)) =
              q ^ 4 * (2 * (q - 1)) ^ s := by
            have hq4 : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← Int.pow_add]
            rw [hq4, ← Int.pow_add, show A.length + B.length = s from rfl]
            calc (2 : Int) ^ s * (q ^ 4 * (q - 1) ^ s)
                = q ^ 4 * ((2 : Int) ^ s * (q - 1) ^ s) := by ac_rfl
              _ = q ^ 4 * (2 * (q - 1)) ^ s := by rw [two_mul_pow_eq']
          rw [hrhs]
          have hq4s_le : q ^ (4 + s) ≤ q ^ 4 * (2 * (q - 1)) ^ s := by
            rw [Int.pow_add]
            exact Int.mul_le_mul_of_nonneg_left (pow_le_pow_left_int (by omega) (by omega) s) (pow_nonneg_int (by omega) 4)
          have h8s : (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ e)) * (C * M * ((2 : Int) ^ s * q ^ e))) =
              (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * e) := by
            have hqe : q ^ e * q ^ e = q ^ (2 * e) := by rw [← Int.pow_add, show e + e = 2 * e by omega]
            calc (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ e)) * (C * M * ((2 : Int) ^ s * q ^ e)))
                = (C * M * (C * M) * ((2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s)) * (q ^ e * q ^ e) := by ac_rfl
              _ = (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * e) := by rw [two_cube_pow_eq', hqe]
          rw [h8s]
          -- Exponent identity: `4 + s = 2 * e + (2*(r + 1) - s)` with `2*(r + 1) - s ≥ 4`!
          have hexp_s : 4 + s = 2 * e + (2 * (r + 1) - s) := by dsimp only [e]; omega
          have hq_split : q ^ (4 + s) = q ^ (2 * (r + 1) - s) * q ^ (2 * e) := by
            conv => lhs; rw [hexp_s]; rw [Int.pow_add, Int.mul_comm]
          have hq4_le : (q * q) * (q * q) ≤ q ^ (2 * (r + 1) - s) := by
            have h1' : q ^ 4 ≤ q ^ (2 * (r + 1) - s) := pow_le_pow_right_int (by omega) (by omega)
            have h4' : q ^ 4 = (q * q) * (q * q) := by simp [Int.pow_succ]; ac_rfl
            omega
          have hCM8_le : C * M * (8 : Int) ^ m ≤ q * q := by
            have h8eq : C * M * (8 : Int) ^ m = ((r + 1 : Nat) : Int) * M * (8 : Int) ^ r := by
              dsimp only [C]; rw [← hm_succ, Int.pow_succ]; ac_rfl
            rw [h8eq]; exact hq2_dom
          have hCM8_sq : C * M * (C * M) * (8 : Int) ^ s ≤ (q * q) * (q * q) := by
            have h8sle : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * m) := pow_le_pow_right_int (by decide) (by omega)
            have h82m : (8 : Int) ^ (2 * m) = (8 : Int) ^ m * (8 : Int) ^ m := by
              rw [← Int.pow_add, show m + m = 2 * m by omega]
            calc C * M * (C * M) * (8 : Int) ^ s
                ≤ C * M * (C * M) * (8 : Int) ^ (2 * m) := Int.mul_le_mul_of_nonneg_left h8sle (Int.mul_nonneg hCM_nn hCM_nn)
              _ = (C * M * (8 : Int) ^ m) * (C * M * (8 : Int) ^ m) := by rw [h82m]; ac_rfl
              _ ≤ (q * q) * (q * q) := Int.mul_le_mul hCM8_le hCM8_le
                  (Int.mul_nonneg hCM_nn (pow_nonneg_int (by decide) m)) (Int.mul_nonneg (by omega) (by omega))
          have hfin : (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * e) ≤ q ^ (4 + s) := by
            rw [hq_split]; exact Int.mul_le_mul_of_nonneg_right (by omega) (pow_nonneg_int (by omega) _)
          omega
        · rw [ite_eq_right hkAB] at habs
          have hze : deltaShiftInt u q badB A B = 0 := by omega
          rw [hze, Int.mul_zero, Int.zero_mul]
          exact Int.mul_nonneg (Int.mul_nonneg (pow_nonneg_int (by omega) 2) (pow_nonneg_int (by omega) 2))
            (Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _)))).2
  -- Step 4: Combine quarter-slack (`4 * quad_muBern ≥ q^2 * diagSum`) with `8 * err ≤ 2 * q^2 * diagSum`!
  have hMainScaled : 8 * ((r : Int) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A =>
      sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q badB A B)))) ≤ q ^ 2 * diagSum := by
    have h1 := Int.mul_le_mul_of_nonneg_left hMainDom (pow_nonneg_int (by omega : 0 ≤ q) 2)
    have hre : q ^ 2 * (8 * (r : Int) * sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q badB A B))) =
        8 * ((r : Int) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A =>
          sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q badB A B)))) := by ac_rfl
    omega
  have hSumShift : -(8 * sumList P (fun u => sumList (allSubsetsUpTo N m) (fun A =>
      sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q badB A B)))) ≤ q ^ 2 * diagSum := by
    have hr1_pos : (0 : Int) < ((r + 1 : Nat) : Int) := by omega
    have hmul : ((r + 1 : Nat) : Int) * (-(8 * sumList P (fun u => sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q badB A B))))) ≤
        ((r + 1 : Nat) : Int) * (q ^ 2 * diagSum) := by
      have hrew : ((r + 1 : Nat) : Int) * (-(8 * sumList P (fun u => sumList (allSubsetsUpTo N m) (fun A =>
          sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q badB A B))))) =
          sumList P (fun u => -(8 * ((r + 1 : Nat) : Int) * sumList (allSubsetsUpTo N m) (fun A =>
            sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q badB A B)))) := by
        have hneg_mul : ∀ (c : Int) (L : List Nat) (f : Nat → Int),
            c * (-(8 * sumList L f)) = sumList L (fun x => -(8 * c * f x)) := by
          intro c L f; induction L with
          | nil => simp [sumList]
          | cons x xs ih => simp only [sumList]; rw [← ih]; grind
        exact hneg_mul _ P _
      rw [hrew]
      have hle := sumList_le (L := P) (fun u _ => hShiftDom u)
      rw [sumList_const, hPlen] at hle; exact hle
    exact Int.le_of_mul_le_mul_left hmul hr1_pos
  have herr_le : 8 * LasserreLocalizingExact.quadLocalizing (r + 1) r N P err v ≤ 2 * (q ^ 2 * diagSum) := by
    rw [herr_eq, Int.mul_sub]; omega
  have hslack := bernoulli_loc_quarter_slack (k := r + 1) (t := r) (N := N) (by omega) (by omega)
    hPsi hPlen hPlt (critDenom_ge_quarter_slack (Δ₂ := Δ₂) (T₂ := T₂) hr) v (fun A hA hlen => by
      exfalso
      have hAlen := (mem_allSubsetsUpTo.mp hA).2
      have hPp := (strictInc_iff_pairwise P).mp hPsi
      have hle := nodup_length_le_of_subset (P.filter (fun u => decide (u ∈ A))) A
        ((pairwise_lt_nodup hPp).filter _) (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2)
      omega)
  have h8nn : 0 ≤ 8 * LasserreLocalizingExact.quadLocalizing (r + 1) r N P (bernoulliMoment r 1 q badB) v := by
    rw [hloc_split, Int.mul_sub]
    dsimp only [diagSum, U, m, q] at herr_le ⊢; omega
  omega

/-- **HEADLINE THEOREM 1 — UNIVERSAL FULL-LOCALIZING CRITICAL-DIAGONAL HYPERGRAPH BARRIER (`∀ r ≥ 3`)**:
    For EVERY Lasserre order `r ≥ 3`, EVERY `(r + 1)`-uniform `(Δ₂, T₂)` hypergraph `H`, EVERY `N : Nat`,
    and EVERY `E` backed by `H`: the EXACT SAME `critMoment N r (critDenom r Δ₂ T₂) badB` from
    `UniversalCriticalLasserre` satisfies FULL `FeasibleHyperLocLasserre (r + 1) r N E` (Order-`r`
    moment PSD `M_r ⪰ 0`, `μ ≥ 0`, exact hyperedge vanishing, AND ALL Order-`(r - 1)` localizing
    matrices `M_{r-1}((r - ∑_{u ∈ e} x_u) · μ) ⪰ 0`) with **ZERO density loss** (`N / critDenom`)! -/
theorem critical_diagonal_full_loc_barrier {r Δ₂ T₂ N : Nat} {badB : List Nat → Bool}
    {E : List (List Nat)}
    (H : CriticalDiagonalHypergraph r Δ₂ T₂ badB) (hr : 3 ≤ r)
    (hE : KrawtchoukLocalizingHypergraphs.IsUniformHypergraph (r + 1) N E)
    (hE_edges : ∀ e ∈ E, H.isEdge e) :
    let q : Int := critDenom r Δ₂ T₂
    let D : Int := 2 * (q - 1) * q ^ (2 * r)
    ∃ μ : List Nat → Int,
      KrawtchoukLocalizingHypergraphs.FeasibleHyperLocLasserre (r + 1) r N E D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D := by
  intro q D
  have hbase := critical_diagonal_lasserre_linear_barrier H hr N
  refine ⟨critMoment N r q badB, ⟨hbase.1.D_pos, hbase.1.norm, ?_, ?_, ?_⟩, hbase.2.1, ?_⟩
  · -- `edge_zero`
    intro e he S hSsi hsub _
    have hSp := (strictInc_iff_pairwise S).mp hSsi
    have hbad : badB S = true := (H.bad_iff_exists_edge S hSp).mpr ⟨e, hE_edges e he, hsub⟩
    unfold critMoment lift2r bernoulliMoment; simp [hbad]
  · -- `moment_psd`
    intro v; rw [quadMoment_eq_quadLasserre]; exact hbase.1.psd v
  · -- `loc_psd`
    intro e he v
    obtain ⟨hesi, helen, helt⟩ := hE e he
    exact critMoment_loc_psd H hr hesi helen helt v
  · -- objective
    rw [sumObj_LLE_eq_sumObjLasserre]; exact hbase.2.2

/-- **HEADLINE THEOREM 2 — UNIVERSAL FULL-LOCALIZING CRITICAL-DIAGONAL `H_{r+1}(N)` BARRIER (`∀ r ≥ 3`)**:
    For EVERY Lasserre order `r ≥ 3` and EVERY `N : Nat`:
      `L_r^{loc+}(H_{r+1}(N)) ≥ N / critDenom r ((r + 1) * r / 2) 1`
    with BOTH `M_r(μ) ⪰ 0` AND ALL Order-`(r - 1)` `(r + 1)`-AP localizing matrices PSD! -/
theorem lasserre_critical_diagonal_full_loc_all_r (r N : Nat) (hr : 3 ≤ r) :
    let q : Int := critDenom r ((r + 1) * r / 2) 1
    let D : Int := 2 * (q - 1) * q ^ (2 * r)
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre (r + 1) r N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D := by
  intro q D
  let H := kapCriticalHypergraph r hr
  have hbase := critical_diagonal_lasserre_linear_barrier H hr N
  refine ⟨critMoment N r q (hasKAPBool (r + 1)), ⟨hbase.1.D_pos, hbase.1.norm, ?_, ?_, ?_⟩, hbase.2.1, ?_⟩
  · -- `ap_zero`
    intro S hSsi hSlt hSlen hkap
    have hSp := (strictInc_iff_pairwise S).mp hSsi
    have hbad : hasKAPBool (r + 1) S = true := (hasKAPBool_eq_true_iff (by omega)).mpr hkap
    exact hbase.1.bad_zero S ⟨hSp, hSlt⟩ hSlen hbad
  · -- `moment_psd`
    intro v; rw [quadMoment_eq_quadLasserre]; exact hbase.1.psd v
  · -- `loc_psd`
    intro a d hd hbound v
    exact critMoment_loc_psd H hr (LasserreLocalizingExact.strictInc_apList hd)
      (LasserreLocalizingExact.apList_length (r + 1) a d)
      (fun u hu => by
        rcases LasserreLocalizingExact.mem_apList_iff.mp hu with ⟨i, hi, rfl⟩
        have : i * d ≤ (r + 1 - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega) v
  · -- objective
    rw [sumObj_LLE_eq_sumObjLasserre]; exact hbase.2.2

/-- **Corollary 2A (World-First Degree-8 Full-Localizing SoS on 5-APs `L_4^{loc+}(H_5(N)) = Ω(N)`)**. -/
theorem lasserre4_H5_full_loc_all_N (N : Nat) :
    let q : Int := critDenom 4 10 1
    let D : Int := 2 * (q - 1) * q ^ 8
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 5 4 N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D :=
  lasserre_critical_diagonal_full_loc_all_r 4 N (by decide)

/-- **Corollary 2B (World-First Degree-10 Full-Localizing SoS on 6-APs `L_5^{loc+}(H_6(N)) = Ω(N)`)**. -/
theorem lasserre5_H6_full_loc_all_N (N : Nat) :
    let q : Int := critDenom 5 15 1
    let D : Int := 2 * (q - 1) * q ^ 10
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 6 5 N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D :=
  lasserre_critical_diagonal_full_loc_all_r 5 N (by decide)

/-- **Corollary 2C (World-First Degree-12 Full-Localizing SoS on 7-APs `L_6^{loc+}(H_7(N)) = Ω(N)`)**. -/
theorem lasserre6_H7_full_loc_all_N (N : Nat) :
    let q : Int := critDenom 6 21 1
    let D : Int := 2 * (q - 1) * q ^ 12
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 7 6 N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D :=
  lasserre_critical_diagonal_full_loc_all_r 6 N (by decide)

end LasserreLocalizingCriticalAllR
