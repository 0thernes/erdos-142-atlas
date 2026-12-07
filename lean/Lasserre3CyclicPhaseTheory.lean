/-
  Lasserre3CyclicPhaseTheory.lean — Link 2 Core Theory (v0.23.0)

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; strictly standard axioms; no `sorry`, no `native_decide`.

  Core deductive engine for the Degree-6 (Lasserre-3) Cyclic Phase Transition on `H_3(Z/pZ)`:
    1. Pure unconstrained `CyclicLasserre p r D μ` (NO nonnegativity assumption `0 ≤ μ S` on
       `|S| > r` — strictly stronger than `Lasserre3Theory.CyclicLasserrePos`!).
       Derives BOTH `0 ≤ μ S ≤ D` (for `|S| ≤ r`) and `-D ≤ μ S ≤ D` (for `|S| ≤ 2*r`)
       purely from moment-matrix PSDness (`sos`).
    2. Unconditional `AGL(1, F_p)` symmetrization (`aglAvg_feasible_unconstrained`) and pure-integer
       `DualCert` verifier `checkDualCertUnconstrained` + soundness theorem
       `checkDualCertUnconstrained_sound` (certifying pure unconstrained `L_3(H_3(Z/pZ))`!).
    3. Exact kernel-checked `r_3(Z/23Z) = 6` (`exact_r3_Z23_eq_6`), via witness `{0, 1, 3, 4, 9, 10}`
       and `AGL(1, F_23)`-reduced exhaustive branch-and-bound refutation of all 7-subsets.
    4. Exact pure-`Int` Symmetric Matrix Cholesky+SDD Soundness (`checkSymmMatPSD_sound`)
       and Symmetric Congruence SDD Soundness (`symm_congruence_sdd_sound`).
-/

import Lasserre3Theory

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Lasserre3CyclicPhase

open Lasserre3CyclicSOS

/-! ## Section 1. Pure Unconstrained `CyclicLasserre` (No Sign Assumption on `|S| > r`) -/

/-- Pure unconstrained Order-`r` (Degree-`2r`) Lasserre SDP relaxation on `H_3(Z/pZ)`.
    Unlike `CyclicLasserrePos`, NO nonnegativity or upper-bound constraint is imposed on `μ S`
    for `r < |S| ≤ 2*r`; all moment bounds are derived directly from `sos`! -/
structure CyclicLasserre (p r : Nat) (D : Int) (μ : Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ 0 = D
  ap3_zero : ∀ S, has3APMod p S → μ S = 0
  sos : ∀ poly : List (Int × Nat),
    (∀ ct ∈ poly, isSubP p ct.2 ∧ popcountP p ct.2 ≤ r) →
    0 ≤ sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2)))

/-- Every nonnegative Lasserre-`r` pseudodistribution (`L_r^+`) is a valid pure Lasserre-`r`
    pseudodistribution (`L_r`), so any upper bound on `CyclicLasserre` automatically bounds
    both `CyclicLasserrePos` and integer cap sets `α_3(Z/pZ)`! -/
theorem CyclicLasserrePos.toCyclicLasserre {p r : Nat} {D : Int} {μ : Nat → Int}
    (h : CyclicLasserrePos p r D μ) : CyclicLasserre p r D μ where
  D_pos := h.D_pos
  norm := h.norm
  ap3_zero := h.ap3_zero
  sos := h.sos

theorem indicator_feasible_unconstrained (p r A : Nat) (hfree : is3APFreeMod p A) :
    CyclicLasserre p r 1 (indicator A) :=
  CyclicLasserrePos.toCyclicLasserre (indicator_feasible p r A hfree)

private theorem isSubP_zero (p : Nat) : isSubP p 0 := by
  intro i hi; simp at hi

private theorem popcountP_zero (p : Nat) : popcountP p 0 = 0 := by
  unfold popcountP
  have h : (List.range p).filter (fun i => (0 : Nat).testBit i) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  rw [h]; rfl

/-- From `sos` alone: for any `S ⊆ Z/pZ` with `|S| ≤ r`, `0 ≤ μ S ∧ μ S ≤ D`! -/
theorem CyclicLasserre.bounds_le_r {p r : Nat} {D : Int} {μ : Nat → Int}
    (hμ : CyclicLasserre p r D μ) {S : Nat} (hsub : isSubP p S) (hpop : popcountP p S ≤ r) :
    0 ≤ μ S ∧ μ S ≤ D := by
  have h0 : 0 ≤ μ S := by
    have hs := hμ.sos [(1, S)] (by intro ct hct; simp at hct; subst hct; exact ⟨hsub, hpop⟩)
    simp only [sumList, Nat.or_self, Int.one_mul, Int.add_zero] at hs
    exact hs
  have h1 : μ S ≤ D := by
    have hs := hμ.sos [(1, 0), (-1, S)] (by
      intro ct hct
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
      rcases hct with rfl | rfl
      · exact ⟨isSubP_zero p, by rw [popcountP_zero]; omega⟩
      · exact ⟨hsub, hpop⟩)
    simp only [sumList, Nat.zero_or, Nat.or_zero, Nat.or_self, hμ.norm] at hs
    omega
  exact ⟨h0, h1⟩

/-- Constructive bit-split of a bitmask `S` into `I ||| J = S` with `popcountP p I ≤ r`
    and `popcountP p J ≤ popcountP p S - r` (hence both `≤ r` when `popcountP p S ≤ 2*r`)! -/
private def splitMaskAux (S : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | n + 1, cap =>
    if S.testBit n then
      if 0 < cap then
        let (I, J) := splitMaskAux S n (cap - 1)
        (I ||| (1 <<< n), J)
      else
        let (I, J) := splitMaskAux S n 0
        (I, J ||| (1 <<< n))
    else
      splitMaskAux S n cap

private theorem splitMaskAux_spec (S : Nat) :
    ∀ (n cap : Nat),
      let (I, J) := splitMaskAux S n cap
      (∀ i, I.testBit i = true → i < n ∧ S.testBit i = true) ∧
      (∀ i, J.testBit i = true → i < n ∧ S.testBit i = true) ∧
      (∀ i < n, (I ||| J).testBit i = S.testBit i) ∧
      ((List.range n).filter (fun i => I.testBit i)).length ≤ cap ∧
      ((List.range n).filter (fun i => I.testBit i)).length +
      ((List.range n).filter (fun i => J.testBit i)).length =
      ((List.range n).filter (fun i => S.testBit i)).length ∧
      (cap ≤ ((List.range n).filter (fun i => S.testBit i)).length →
        ((List.range n).filter (fun i => I.testBit i)).length = cap) := by
  intro n
  induction n with
  | zero =>
    intro cap
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · intro i hi; omega
    · simp
    · simp
    · intro h; simp at h; subst h; simp
  | succ m ih =>
    intro cap
    have hbit_self : ∀ k, (1 <<< k).testBit k = true := by
      intro k; rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
    have hbit_ne : ∀ k i, k ≠ i → (1 <<< k).testBit i = false := by
      intro k i hne; rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false hne]
    have hfilt_or : ∀ (X : Nat) (hX : ∀ i, X.testBit i = true → i < m),
        ((List.range (m + 1)).filter (fun i => (X ||| (1 <<< m)).testBit i)).length =
        ((List.range m).filter (fun i => X.testBit i)).length + 1 := by
      intro X hX
      rw [List.range_succ, List.filter_append, List.length_append]
      have h1 : (List.range m).filter (fun i => (X ||| (1 <<< m)).testBit i) =
          (List.range m).filter (fun i => X.testBit i) := by
        apply List.filter_congr; intro i hi
        have him : i < m := List.mem_range.mp hi
        rw [Nat.testBit_or, hbit_ne m i (by omega), Bool.or_false]
      have h2 : ([m].filter (fun i => (X ||| (1 <<< m)).testBit i)).length = 1 := by
        simp
      rw [h1, h2]
    have hfilt_keep : ∀ (X : Nat) (hX : ∀ i, X.testBit i = true → i < m),
        ((List.range (m + 1)).filter (fun i => X.testBit i)).length =
        ((List.range m).filter (fun i => X.testBit i)).length := by
      intro X hX
      rw [List.range_succ, List.filter_append, List.length_append]
      have hm_f : X.testBit m = false := by
        cases h : X.testBit m
        · rfl
        · exfalso; have := hX m h; omega
      simp [hm_f]
    have hfilt_S : ((List.range (m + 1)).filter (fun i => S.testBit i)).length =
        ((List.range m).filter (fun i => S.testBit i)).length + (if S.testBit m then 1 else 0) := by
      rw [List.range_succ, List.filter_append, List.length_append]
      cases h : S.testBit m <;> simp [h]
    simp only [splitMaskAux]
    cases hSm : S.testBit m with
    | false =>
      have hrec := ih cap
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hrec with ⟨hI, hJ, hU, hIcap, hsum, hsat⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; have := hI i hi; exact ⟨by omega, this.2⟩
      · intro i hi; have := hJ i hi; exact ⟨by omega, this.2⟩
      · intro i hi
        by_cases him : i = m
        · rw [him]
          have hiI : (splitMaskAux S m cap).1.testBit m = false := by
            cases h : (splitMaskAux S m cap).1.testBit m; rfl; exfalso; have := hI m h; omega
          have hiJ : (splitMaskAux S m cap).2.testBit m = false := by
            cases h : (splitMaskAux S m cap).2.testBit m; rfl; exfalso; have := hJ m h; omega
          rw [Nat.testBit_or, hiI, hiJ, hSm]; rfl
        · exact hU i (by omega)
      · rw [hfilt_keep _ (fun i hi => (hI i hi).1)]; exact hIcap
      · rw [hfilt_keep _ (fun i hi => (hI i hi).1), hfilt_keep _ (fun i hi => (hJ i hi).1), hfilt_S, hSm]; simp; omega
      · intro hc; rw [hfilt_S, hSm] at hc; simp at hc; rw [hfilt_keep _ (fun i hi => (hI i hi).1)]; exact hsat hc
    | true =>
      simp only [↓reduceIte]
      by_cases hcp : 0 < cap
      · simp only [hcp, ↓reduceIte]
        have hrec := ih (cap - 1)
        rcases hrec with ⟨hI, hJ, hU, hIcap, hsum, hsat⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [Nat.testBit_or] at hi
          rcases Bool.or_eq_true_iff.mp hi with hi1 | hi2
          · have := hI i hi1; exact ⟨by omega, this.2⟩
          · by_cases him : i = m
            · rw [him]; exact ⟨by omega, hSm⟩
            · rw [hbit_ne m i (by omega)] at hi2; cases hi2
        · intro i hi; have := hJ i hi; exact ⟨by omega, this.2⟩
        · intro i hi
          by_cases him : i = m
          · rw [him, Nat.testBit_or, Nat.testBit_or, hbit_self m, hSm]; simp
          · rw [Nat.testBit_or, Nat.testBit_or, hbit_ne m i (by omega), Bool.or_false, ← Nat.testBit_or]
            exact hU i (by omega)
        · rw [hfilt_or _ (fun i hi => (hI i hi).1)]; omega
        · rw [hfilt_or _ (fun i hi => (hI i hi).1), hfilt_keep _ (fun i hi => (hJ i hi).1), hfilt_S, hSm]; simp; omega
        · intro hc; rw [hfilt_S, hSm] at hc; simp at hc
          rw [hfilt_or _ (fun i hi => (hI i hi).1), hsat (by omega)]; omega
      · simp only [hcp, ↓reduceIte]
        have hrec := ih 0
        rcases hrec with ⟨hI, hJ, hU, hIcap, hsum, hsat⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi; have := hI i hi; exact ⟨by omega, this.2⟩
        · intro i hi
          rw [Nat.testBit_or] at hi
          rcases Bool.or_eq_true_iff.mp hi with hi1 | hi2
          · have := hJ i hi1; exact ⟨by omega, this.2⟩
          · by_cases him : i = m
            · rw [him]; exact ⟨by omega, hSm⟩
            · rw [hbit_ne m i (by omega)] at hi2; cases hi2
        · intro i hi
          by_cases him : i = m
          · rw [him, Nat.testBit_or, Nat.testBit_or, hbit_self m, hSm]; simp
          · rw [Nat.testBit_or, Nat.testBit_or, hbit_ne m i (by omega), Bool.or_false, ← Nat.testBit_or]
            exact hU i (by omega)
        · rw [hfilt_keep _ (fun i hi => (hI i hi).1)]; omega
        · rw [hfilt_keep _ (fun i hi => (hI i hi).1), hfilt_or _ (fun i hi => (hJ i hi).1), hfilt_S, hSm]; simp; omega
        · intro _; rw [hfilt_keep _ (fun i hi => (hI i hi).1)]; omega

/-- From `sos` alone: for EVERY `S ⊆ Z/pZ` with `|S| ≤ 2 * r`, `-D ≤ μ S ∧ μ S ≤ D`! -/
theorem CyclicLasserre.bounds_abs_2r {p r : Nat} {D : Int} {μ : Nat → Int}
    (hμ : CyclicLasserre p r D μ) {S : Nat} (hsub : isSubP p S) (hpop : popcountP p S ≤ 2 * r) :
    -D ≤ μ S ∧ μ S ≤ D := by
  have hsp := splitMaskAux_spec S p r
  let I := (splitMaskAux S p r).1
  let J := (splitMaskAux S p r).2
  rcases hsp with ⟨hI, hJ, hU, hIcap, hsum, hsat⟩
  have hIsub : isSubP p I := fun i hi => (hI i hi).1
  have hJsub : isSubP p J := fun i hi => (hJ i hi).1
  have hIpop : popcountP p I ≤ r := hIcap
  have hJpop : popcountP p J ≤ r := by
    unfold popcountP at hpop ⊢
    dsimp only [I, J] at hIcap hsum hsat ⊢
    by_cases hge : r ≤ ((List.range p).filter (fun i => S.testBit i)).length
    · have := hsat hge; omega
    · omega
  have hIJ_eq : I ||| J = S := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hip : i < p
    · exact hU i hip
    · have hiI : I.testBit i = false := by cases h : I.testBit i; rfl; exfalso; exact hip (hIsub i h)
      have hiJ : J.testBit i = false := by cases h : J.testBit i; rfl; exfalso; exact hip (hJsub i h)
      have hiS : S.testBit i = false := by cases h : S.testBit i; rfl; exfalso; exact hip (hsub i h)
      rw [Nat.testBit_or, hiI, hiJ, hiS]; rfl
  have hbdI := hμ.bounds_le_r hIsub hIpop
  have hbdJ := hμ.bounds_le_r hJsub hJpop
  have hplus := hμ.sos [(1, I), (1, J)] (by
    intro ct hct
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
    rcases hct with rfl | rfl
    · exact ⟨hIsub, hIpop⟩
    · exact ⟨hJsub, hJpop⟩)
  have hminus := hμ.sos [(1, I), (-1, J)] (by
    intro ct hct
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
    rcases hct with rfl | rfl
    · exact ⟨hIsub, hIpop⟩
    · exact ⟨hJsub, hJpop⟩)
  simp only [sumList, Nat.or_self, Nat.or_comm J I, hIJ_eq] at hplus hminus
  omega

/-- `AGL(1, F_p)` symmetrization preserves pure unconstrained `CyclicLasserre p r`! -/
theorem aglAvg_feasible_unconstrained {p r : Nat} {invTab : List Nat} {D : Int} {μ : Nat → Int}
    (hP : PrimeInvSpec p invTab) (hμ : CyclicLasserre p r D μ) :
    CyclicLasserre p r (((p - 1) * p : Nat) * D) (aglAvg p invTab μ) := by
  have hp : 0 < p := by have := hP.p_ge; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hG : (0 : Int) < ((p - 1) * p : Nat) :=
      int_ofNat_pos (Nat.mul_pos (by have := hP.p_ge; omega) hp)
    exact Int.mul_pos hG hμ.D_pos
  · unfold aglAvg
    have h1 : ∀ a0 ∈ List.range (p - 1),
        sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b 0)) = (p : Int) * D := by
      intro a0 _
      have h2 : ∀ b ∈ List.range p, μ (affMap p (invTab.getD (a0 + 1) 0) b 0) = D := by
        intro b _; rw [affMap_zero, hμ.norm]
      rw [sumList_congr h2, sumList_const, List.length_range]
    rw [sumList_congr h1, sumList_const, List.length_range]
    simp [Int.natCast_mul, Int.mul_assoc]
  · intro S h3
    unfold aglAvg
    apply sumList_eq_zero; intro a0 ha0
    have ha0' : a0 < p - 1 := List.mem_range.mp ha0
    have hinv := hP.inv_ok (a0 + 1) (by omega) (by omega)
    apply sumList_eq_zero; intro b _
    exact hμ.ap3_zero _ (has3APMod_affMap hp hinv.2.2 h3)
  · intro poly hpoly
    unfold aglAvg
    have hswap1 : sumList poly (fun ct1 => sumList poly (fun ct2 =>
          ct1.1 * ct2.1 * sumList (List.range (p - 1)) (fun a0 =>
            sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2)))))) =
        sumList (List.range (p - 1)) (fun a0 => sumList (List.range p) (fun b =>
          sumList poly (fun ct1 => sumList poly (fun ct2 =>
            ct1.1 * ct2.1 * μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2)))))) := by
      have h1 : ∀ ct1 ∈ poly,
          sumList poly (fun ct2 => ct1.1 * ct2.1 * sumList (List.range (p - 1)) (fun a0 =>
            sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2))))) =
          sumList (List.range (p - 1)) (fun a0 => sumList (List.range p) (fun b =>
            sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2))))) := by
        intro ct1 _
        have h2 : ∀ ct2 ∈ poly,
            ct1.1 * ct2.1 * sumList (List.range (p - 1)) (fun a0 =>
              sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2)))) =
            sumList (List.range (p - 1)) (fun a0 => sumList (List.range p) (fun b =>
              ct1.1 * ct2.1 * μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2)))) := by
          intro ct2 _
          rw [← sumList_mul_left]; apply sumList_congr; intro a0 _; rw [← sumList_mul_left]
        rw [sumList_congr h2, sumList_swap]
        apply sumList_congr; intro a0 _; rw [sumList_swap]
      rw [sumList_congr h1, sumList_swap]
      apply sumList_congr; intro a0 _; rw [sumList_swap]
    rw [hswap1]
    apply sumList_nonneg; intro a0 ha0
    have ha0' : a0 < p - 1 := List.mem_range.mp ha0
    have hinv := hP.inv_ok (a0 + 1) (by omega) (by omega)
    apply sumList_nonneg; intro b _
    let poly' := poly.map (fun ct => (ct.1, affMap p (invTab.getD (a0 + 1) 0) b ct.2))
    have hok' : ∀ ct ∈ poly', isSubP p ct.2 ∧ popcountP p ct.2 ≤ r := by
      intro ct hct
      rcases List.mem_map.mp hct with ⟨ct0, hct0, rfl⟩
      refine ⟨isSubP_affMap _ _ _ _, ?_⟩
      rw [popcountP_affMap hp hinv.2.2]
      exact (hpoly ct0 hct0).2
    have hmap_eq : sumList poly (fun ct1 => sumList poly (fun ct2 =>
          ct1.1 * ct2.1 * μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2)))) =
        sumList poly' (fun ct1 => sumList poly' (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) := by
      dsimp only [poly']
      rw [sumList_map]
      apply sumList_congr; intro ct1 _
      rw [sumList_map]
      apply sumList_congr; intro ct2 _
      rw [affMap_or]
    rw [hmap_eq]
    exact hμ.sos poly' hok'

/-! ### Pure Unconstrained `DualCert` Verifier (`checkDualCertUnconstrained`) -/

/-- Exact verifier for pure unconstrained `CyclicLasserre c.p 3 D μ`!
    Differs from `Lasserre3Theory.checkDualCert` in ONE strictly stronger respect:
    for orbits `o ≥ 2` with `popcountP c.p orb > 3`, adds `|tot.get o|` (NOT `max(0, tot.get o)`),
    requiring ZERO nonnegativity assumption on `|S| ≥ 4`! -/
def checkDualCertUnconstrained (c : DualCert) (num ubDen : Int) : Bool :=
  let m := c.reps.length
  let nOrbs := c.orbReps.length
  let orbTrie := ITrie2.ofNatListAux 0 .empty c.orbReps
  checkPrimeInv c.p c.invTab &&
  decide (2 ≤ nOrbs) &&
  decide (nOrbs ≤ 1024) &&
  (c.orbReps.getD 0 99 == 0) &&
  (c.orbReps.getD 1 99 == 1) &&
  (c.reps.all (fun r => isSubPB c.p r && decide (popcountP c.p r ≤ 3))) &&
  (c.orbReps.all (fun o => isSubPB c.p o && decide (popcountP c.p o ≤ 6))) &&
  decide (c.repWits.length == m) &&
  decide (c.pairWits.length == m) &&
  decide (c.cosTab.length == c.p) &&
  decide (c.sinTab.length == c.p) &&
  ((List.range m).all (fun j =>
    let (a, b, oid) := c.repWits.getD j (0, 0, nOrbs)
    decide (1 ≤ a) && decide (a < c.p) && decide (b < c.p) && decide (oid < nOrbs) &&
    ((affMap c.p (c.invTab.getD a 0) b (c.reps.getD j 0) : Int) == orbTrie.get oid))) &&
  ((List.range m).all (fun i =>
    let row_i := c.pairWits.getD i []
    decide (row_i.length == m - i) &&
    ((List.range (m - i)).all (fun dj =>
      let j := i + dj
      let pw_ij := row_i.getD dj []
      decide (pw_ij.length == c.p) &&
      ((List.range c.p).all (fun t =>
        checkPairWitFast c.p c.invTab nOrbs orbTrie
          (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))
          (pw_ij.getD t (.ap3 0 0 0)))))))) &&
  (c.terms.all (fun t => match t with | .b0 w _ _ => decide (0 ≤ w) | .b1 w _ _ => decide (0 ≤ w))) &&
  (let rcc := autoCorr c.p c.cosTab c.cosTab
   let rcs := autoCorr c.p c.cosTab c.sinTab
   let rsc := autoCorr c.p c.sinTab c.cosTab
   let rss := autoCorr c.p c.sinTab c.sinTab
   let tot := c.terms.foldl (fun acc t =>
     match t with
     | .b0 w v0 u => addRowB0 c w v0 u acc
     | .b1 w av bv => addRowB1 c rcc rcs rsc rss w av bv acc) ITrie2.empty
   let B := -tot.get 1
   let absSlack := sumList (List.range (nOrbs - 2)) (fun k0 =>
     let o := c.orbReps.getD (k0 + 2) 0
     let v := tot.get (k0 + 2)
     if popcountP c.p o ≤ 3 then
       if 0 < v then v else 0
     else
       if v < 0 then -v else v)
   let A := tot.get 0 + absSlack
   decide (0 < ubDen) && decide (0 < B) && decide ((c.p : Int) * A * ubDen ≤ num * B))

private theorem getD_mem_loc {α : Type} (L : List α) (i : Nat) (d : α) (hi : i < L.length) :
    L.getD i d ∈ L := by
  rw [list_getD_eq_getElem L i d hi]
  exact List.getElem_mem hi

private theorem dot_trie_add_loc (nOrbs : Nat) (hn : nOrbs ≤ 1024) (acc : ITrie2) (idx : Nat) (delta : Int) (y : Nat → Int)
    (hidx : idx < nOrbs) :
    sumList (List.range nOrbs) (fun k => (acc.add idx delta).get k * y k) =
      sumList (List.range nOrbs) (fun k => acc.get k * y k) + delta * y idx := by
  have hidx1024 : idx < 1024 := by omega
  have h1 : ∀ k ∈ List.range nOrbs,
      (acc.add idx delta).get k * y k =
        acc.get k * y k + (if k = idx then delta * y idx else 0) := by
    intro k _
    rw [ITrie2.get_add acc idx k delta hidx1024]
    by_cases hki : k = idx
    · subst hki; simp only [↓reduceIte, Int.add_mul]
    · simp only [hki, ↓reduceIte, Int.add_zero]
  rw [sumList_congr h1, sumList_add]
  congr 1
  have hdelta : ∀ n : Nat, idx < n →
      sumList (List.range n) (fun k => if k = idx then delta * y idx else 0) = delta * y idx := by
    intro n; induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro hlt
      rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
      by_cases hmi : m = idx
      · subst hmi
        have hzero : sumList (List.range m) (fun k => if k = m then delta * y m else 0) = 0 := by
          apply sumList_eq_zero; intro k hk
          have : k < m := List.mem_range.mp hk
          simp [show k ≠ m by omega]
        rw [hzero, Int.zero_add]; simp
      · have h0 : (if m = idx then delta * y idx else 0) = 0 := by simp [hmi]
        rw [ih (by omega), h0, Int.add_zero]
  exact hdelta nOrbs hidx

private theorem dot_addRowB0_loc (c : DualCert) (w v0 : Int) (u : List Int) (y : Nat → Int)
    (hrep : ∀ j < c.reps.length, (c.repWits.getD j (1, 0, 0)).2.2 < c.orbReps.length)
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length)
    (hn2 : 2 ≤ c.orbReps.length) (hn1024 : c.orbReps.length ≤ 1024) (acc : ITrie2) :
    sumList (List.range c.orbReps.length) (fun k => (addRowB0 c w v0 u acc).get k * y k) =
      sumList (List.range c.orbReps.length) (fun k => acc.get k * y k) + w * evalB0Direct c v0 u y := by
  let nO := c.orbReps.length
  let m := c.reps.length
  let pI : Int := (c.p : Int)
  have hfold_gen : ∀ {α : Type} (L : List α) (step : ITrie2 → α → ITrie2) (val : α → Int) (a0 : ITrie2),
      (∀ a x, x ∈ L →
        sumList (List.range nO) (fun k => (step a x).get k * y k) =
          sumList (List.range nO) (fun k => a.get k * y k) + val x) →
      sumList (List.range nO) (fun k => (L.foldl step a0).get k * y k) =
        sumList (List.range nO) (fun k => a0.get k * y k) + sumList L val := by
    intro α L step val
    induction L with
    | nil => intro a0 _; simp [sumList]
    | cons x xs ih =>
      intro a0 hst
      have h1d := hst a0 x (List.mem_cons_self ..)
      have h2d := ih (step a0 x) (fun a z hz => hst a z (List.mem_cons_of_mem x hz))
      simp only [List.foldl_cons, sumList]
      rw [h2d, h1d]; omega
  unfold addRowB0 evalB0Direct
  let a1 := acc.add 0 (w * v0 * v0)
  have ha1_dot : sumList (List.range nO) (fun k => a1.get k * y k) =
      sumList (List.range nO) (fun k => acc.get k * y k) + w * (v0 * v0 * y 0) := by
    rw [dot_trie_add_loc nO hn1024 acc 0 (w * v0 * v0) y (by omega)]; simp [Int.mul_assoc]
  let a2 := (List.range m).foldl (fun a j =>
    let uj := u.getD j 0
    if uj == 0 then a else
      let oid := (c.repWits.getD j (1, 0, 0)).2.2
      a.add oid (w * (2 * pI * v0 * uj))) a1
  have ha2 := hfold_gen (List.range m)
    (fun a j => let uj := u.getD j 0; if uj == 0 then a else
      let oid := (c.repWits.getD j (1, 0, 0)).2.2
      a.add oid (w * (2 * pI * v0 * uj)))
    (fun j => w * (2 * pI * v0 * u.getD j 0 * y (c.repWits.getD j (1, 0, 0)).2.2)) a1
    (by
      intro a j hj
      have hj' : j < m := List.mem_range.mp hj
      by_cases huz : u.getD j 0 = 0
      · simp only [huz, beq_self_eq_true, ↓reduceIte]; simp
      · have hne : (u.getD j 0 == 0) = false := beq_false_of_ne huz
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [dot_trie_add_loc nO hn1024 a _ _ y (hrep j hj')]
        simp [Int.mul_assoc])
  have ha3 := hfold_gen (List.range m)
    (fun a i =>
      let ui := u.getD i 0
      if ui == 0 then a else
        let row_i := c.pairWits.getD i []
        (List.range (m - i)).foldl (fun a2 dj =>
          let j := i + dj
          let uj := u.getD j 0
          if uj == 0 then a2 else
            let mult : Int := w * pI * ui * uj * (if i == j then 1 else 2)
            let pw_ij := row_i.getD dj []
            pw_ij.foldl (fun a3 pw =>
              match pw with
              | .ap3 _ _ _ => a3
              | .orb _ _ oid => a3.add oid mult) a2) a)
    (fun i => w * sumList (List.range (m - i)) (fun dj =>
      let j := i + dj
      let mult : Int := pI * u.getD i 0 * u.getD j 0 * (if i == j then 1 else 2)
      let pw_ij := (c.pairWits.getD i []).getD dj []
      sumList (List.range c.p) (fun t =>
        match pw_ij.getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => mult * y oid))) a2
    (by
      intro a i hi
      have hi' : i < m := List.mem_range.mp hi
      by_cases hui : u.getD i 0 = 0
      · have h0 : sumList (List.range (m - i)) (fun dj =>
            let j := i + dj
            let mult : Int := pI * u.getD i 0 * u.getD j 0 * (if i == j then 1 else 2)
            let pw_ij := (c.pairWits.getD i []).getD dj []
            sumList (List.range c.p) (fun t =>
              match pw_ij.getD t (.ap3 0 0 0) with
              | .ap3 _ _ _ => 0
              | .orb _ _ oid => mult * y oid)) = 0 := by
          apply sumList_eq_zero; intro dj _
          apply sumList_eq_zero; intro t _
          cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
          | ap3 _ _ _ => rfl
          | orb _ _ _ => dsimp only; rw [hui]; simp
        have hbt : (u.getD i 0 == 0) = true := beq_iff_eq.mpr hui
        simp only [hbt, ↓reduceIte]
        rw [h0, Int.mul_zero, Int.add_zero]
      · have hneI : (u.getD i 0 == 0) = false := beq_false_of_ne hui
        simp only [hneI, Bool.false_eq_true, ↓reduceIte]
        rw [← sumList_mul_left]
        apply hfold_gen (List.range (m - i)) _ _ a
        intro a' dj hdj
        have hdj' : dj < m - i := List.mem_range.mp hdj
        by_cases huj : u.getD (i + dj) 0 = 0
        · have h0 : sumList (List.range c.p) (fun t =>
              match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
              | .ap3 _ _ _ => 0
              | .orb _ _ oid => pI * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2) * y oid) = 0 := by
            apply sumList_eq_zero; intro t _
            cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
            | ap3 _ _ _ => rfl
            | orb _ _ _ => dsimp only; rw [huj]; simp
          have hbtJ : (u.getD (i + dj) 0 == 0) = true := beq_iff_eq.mpr huj
          simp only [hbtJ, ↓reduceIte]
          rw [h0, Int.mul_zero, Int.add_zero]
        · have hneJ : (u.getD (i + dj) 0 == 0) = false := beq_false_of_ne huj
          simp only [hneJ, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hlen_pw, hmem_pw⟩ := hpw i hi' dj hdj'
          have hpw_res := hfold_gen ((c.pairWits.getD i []).getD dj [])
            (fun a3 pw => match pw with
              | .ap3 _ _ _ => a3
              | .orb _ _ oid => a3.add oid (w * pI * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2)))
            (fun pw => match pw with
              | .ap3 _ _ _ => 0
              | .orb _ _ oid => w * (pI * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2) * y oid))
            a'
            (by
              intro a3 pw hpw_in
              have hok := hmem_pw pw hpw_in
              cases pw with
              | ap3 _ _ _ => simp
              | orb _ _ oid =>
                rw [dot_trie_add_loc nO hn1024 a3 oid _ y hok]
                simp [Int.mul_assoc])
          rw [hpw_res, ← sumList_mul_left]
          congr 1
          have hidx : ∀ (L : List PairWit) (f : PairWit → Int),
              sumList L f = sumList (List.range L.length) (fun t => f (L.getD t (.ap3 0 0 0))) := by
            intro L f; induction L with
            | nil => rfl
            | cons z zs ih =>
              simp only [sumList, List.length_cons, List.range_succ_eq_map, sumList_cons, sumList_map]; congr 1
          rw [hidx, hlen_pw]
          apply sumList_congr; intro t _
          cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) <;> simp)
  have h2_eq := ha2
  have h3_eq := ha3
  rw [sumList_mul_left] at h2_eq h3_eq
  exact h3_eq.trans (by
    have h2' : sumList (List.range nO) (fun k => a2.get k * y k) =
        sumList (List.range nO) (fun k => a1.get k * y k) +
        w * sumList (List.range m) (fun j => 2 * pI * v0 * u.getD j 0 * y (c.repWits.getD j (1, 0, 0)).2.2) := h2_eq
    rw [h2', ha1_dot]
    dsimp only [nO, m, pI]
    simp only [Int.mul_add, Int.add_assoc]; rfl)

private theorem dot_addRowB1_loc (c : DualCert) (rcc rcs rsc rss : List Int) (w : Int) (av bv : List Int)
    (y : Nat → Int)
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length)
    (hn1024 : c.orbReps.length ≤ 1024) (acc : ITrie2) :
    sumList (List.range c.orbReps.length) (fun k => (addRowB1 c rcc rcs rsc rss w av bv acc).get k * y k) =
      sumList (List.range c.orbReps.length) (fun k => acc.get k * y k) + w * evalB1Direct c rcc rcs rsc rss av bv y := by
  let nO := c.orbReps.length
  let m := c.reps.length
  have hfold_gen : ∀ {α : Type} (L : List α) (step : ITrie2 → α → ITrie2) (val : α → Int) (a0 : ITrie2),
      (∀ a x, x ∈ L →
        sumList (List.range nO) (fun k => (step a x).get k * y k) =
          sumList (List.range nO) (fun k => a.get k * y k) + val x) →
      sumList (List.range nO) (fun k => (L.foldl step a0).get k * y k) =
        sumList (List.range nO) (fun k => a0.get k * y k) + sumList L val := by
    intro α L step val
    induction L with
    | nil => intro a0 _; simp [sumList]
    | cons x xs ih =>
      intro a0 hst
      have h1d := hst a0 x (List.mem_cons_self ..)
      have h2d := ih (step a0 x) (fun a z hz => hst a z (List.mem_cons_of_mem x hz))
      simp only [List.foldl_cons, sumList]
      rw [h2d, h1d]; omega
  unfold addRowB1 evalB1Direct
  dsimp only
  rw [← sumList_mul_left]
  apply hfold_gen (List.range m) _ _ acc
  intro a i hi
  have hi' : i < m := List.mem_range.mp hi
  by_cases hzi : av.getD i 0 = 0 ∧ bv.getD i 0 = 0
  · have h0 : sumList (List.range (m - i)) (fun dj =>
        sumList (List.range c.p) (fun t =>
          match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
          | .ap3 _ _ _ => 0
          | .orb _ _ oid =>
              (if i == i + dj then 1 else 2) *
              (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
               bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0) * y oid)) = 0 := by
      apply sumList_eq_zero; intro dj _; apply sumList_eq_zero; intro t _
      cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
      | ap3 _ _ _ => rfl
      | orb _ _ _ => rw [hzi.1, hzi.2]; simp
    have hbtI : (av.getD i 0 == 0 && bv.getD i 0 == 0) = true := by
      rw [beq_iff_eq.mpr hzi.1, beq_iff_eq.mpr hzi.2]; rfl
    simp only [hbtI, ↓reduceIte]
    have h0_eq : w * sumList (List.range (m - i)) (fun dj =>
        sumList (List.range c.p) (fun t =>
          match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
          | .ap3 _ _ _ => 0
          | .orb _ _ oid =>
              (if i == i + dj then 1 else 2) *
              (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
               bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0) * y oid)) = 0 := by
      rw [h0, Int.mul_zero]
    exact (Int.add_zero _).symm.trans (congrArg (fun z => sumList (List.range nO) (fun k => a.get k * y k) + z) h0_eq.symm)
  · have hcond : (av.getD i 0 == 0 && bv.getD i 0 == 0) = false := by
      cases h1 : (av.getD i 0 == 0) <;> cases h2 : (bv.getD i 0 == 0) <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [← sumList_mul_left]
    apply hfold_gen (List.range (m - i)) _ _ a
    intro a' dj hdj
    have hdj' : dj < m - i := List.mem_range.mp hdj
    by_cases hzj : av.getD (i + dj) 0 = 0 ∧ bv.getD (i + dj) 0 = 0
    · have h0 : sumList (List.range c.p) (fun t =>
          match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
          | .ap3 _ _ _ => 0
          | .orb _ _ oid =>
              (if i == i + dj then 1 else 2) *
              (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
               bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0) * y oid) = 0 := by
        apply sumList_eq_zero; intro t _
        cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
        | ap3 _ _ _ => rfl
        | orb _ _ _ => rw [hzj.1, hzj.2]; simp
      have hbtJ : (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) = true := by
        rw [beq_iff_eq.mpr hzj.1, beq_iff_eq.mpr hzj.2]; rfl
      simp only [hbtJ, ↓reduceIte]
      have h0_eq : w * sumList (List.range c.p) (fun t =>
          match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
          | .ap3 _ _ _ => 0
          | .orb _ _ oid =>
              (if i == i + dj then 1 else 2) *
              (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
               bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0) * y oid) = 0 := by
        rw [h0, Int.mul_zero]
      exact (Int.add_zero _).symm.trans (congrArg (fun z => sumList (List.range nO) (fun k => a'.get k * y k) + z) h0_eq.symm)
    · have hcondJ : (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) = false := by
        cases h1 : (av.getD (i + dj) 0 == 0) <;> cases h2 : (bv.getD (i + dj) 0 == 0) <;> simp_all
      simp only [hcondJ, Bool.false_eq_true, ↓reduceIte]
      rw [← sumList_mul_left]
      obtain ⟨hlen_pw, hmem_pw⟩ := hpw i hi' dj hdj'
      apply hfold_gen (List.range c.p) _ _ a'
      intro a3 t ht
      have ht' : t < c.p := List.mem_range.mp ht
      have hpw_mem : ((c.pairWits.getD i []).getD dj []).getD t (PairWit.ap3 0 0 0) ∈ (c.pairWits.getD i []).getD dj [] :=
        getD_mem_loc _ t (PairWit.ap3 0 0 0) (by omega)
      have hok := hmem_pw _ hpw_mem
      cases hpw_eq : ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
      | ap3 _ _ _ => simp
      | orb _ _ oid =>
        rw [hpw_eq] at hok
        rw [dot_trie_add_loc nO hn1024 a3 oid _ y hok]
        simp [Int.mul_assoc]

private theorem shift_mu_inv_loc {p : Nat} {invTab : List Nat}
    (hP : PrimeInvSpec p invTab) {μ : Nat → Int}
    (hinv : ∀ a b S, 1 ≤ a → a < p → μ (affMap p (invTab.getD a 0) b S) = μ S)
    (t S : Nat) : μ (shiftMask p t S) = μ S := by
  have hp := hP.p_ge
  have hinv1 : invTab.getD 1 0 = 1 := by
    have h0 := hP.inv_ok 1 (by omega) (by omega)
    rw [Nat.one_mul, Nat.mod_eq_of_lt h0.2.1] at h0
    exact h0.2.2
  unfold shiftMask
  rw [← hinv1]
  exact hinv 1 t S (by omega) (by omega)

private theorem shiftMask_shiftMask_loc {p : Nat} (hp : 2 ≤ p) (t1 t2 S : Nat) :
    shiftMask p t1 (shiftMask p t2 S) = shiftMask p ((t1 + t2) % p) S := by
  have hp0 : 0 < p := by omega
  have h1 : (1 * 1) % p = 1 := Nat.mod_eq_of_lt (by omega)
  unfold shiftMask
  have hcomp := affMap_comp hp0 h1 h1 S (b1 := t1) (b2 := t2)
  simpa [Nat.one_mul, Nat.add_comm, Nat.mod_eq_of_lt (show 1 < p by omega)] using hcomp

private theorem shift_symm_loc {p : Nat} (hp : 2 ≤ p) (t A B : Nat) (hA : isSubP p A) :
    shiftMask p t (B ||| shiftMask p ((p - t % p) % p) A) = A ||| shiftMask p t B := by
  have hp0 : 0 < p := by omega
  rw [shiftMask, affMap_or]
  have h0 : shiftMask p t (shiftMask p ((p - t % p) % p) A) = A := by
    rw [shiftMask_shiftMask_loc hp]
    have hmod : (t + (p - t % p) % p) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod]
      have ht : t % p < p := Nat.mod_lt t hp0
      cases ht0 : t % p with
      | zero => simp [Nat.mod_self]
      | succ k =>
        have hlt : p - (k + 1) < p := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1' : k + 1 + (p - (k + 1)) = p := by omega
        rw [h1', Nat.mod_self]
    rw [hmod]
    apply Nat.eq_of_testBit_eq; intro y
    rw [shiftMask, affMap, testBit_setBitsFrom]
    by_cases hy : y < p
    · simp only [hy, ↓reduceIte, Nat.one_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · simp only [hy, ↓reduceIte]
      cases hAy : A.testBit y with
      | false => rfl
      | true => exact absurd (hA y hAy) hy
  change shiftMask p t B ||| shiftMask p t (shiftMask p ((p - t % p) % p) A) = A ||| shiftMask p t B
  rw [h0, Nat.or_comm]

private theorem tri_collapse_loc (n : Nat) (F : Nat → Nat → Int)
    (hF : ∀ i < n, ∀ j < n, F j i = F i j) :
    sumList (List.range n) (fun i => sumList (List.range n) (fun j => F i j)) =
    sumList (List.range n) (fun i => sumList (List.range (n - i)) (fun dj =>
      (if i == i + dj then 1 else 2) * F i (i + dj))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hFk : ∀ i < k, ∀ j < k, F j i = F i j := fun i hi j hj => hF i (by omega) j (by omega)
    have hlhs : sumList (List.range (k + 1)) (fun i => sumList (List.range (k + 1)) (fun j => F i j)) =
        sumList (List.range k) (fun i => sumList (List.range k) (fun j => F i j)) +
        sumList (List.range k) (fun i => 2 * F i k) + F k k := by
      have houter : sumList (List.range (k + 1)) (fun i => sumList (List.range (k + 1)) (fun j => F i j)) =
          sumList (List.range k) (fun i => sumList (List.range (k + 1)) (fun j => F i j)) +
          sumList (List.range (k + 1)) (fun j => F k j) := by
        let g := fun i => sumList (List.range (k + 1)) (fun j => F i j)
        change sumList (List.range (k + 1)) g = sumList (List.range k) g + g k
        rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
      rw [houter]
      have h1 : sumList (List.range k) (fun i => sumList (List.range (k + 1)) (fun j => F i j)) =
          sumList (List.range k) (fun i => sumList (List.range k) (fun j => F i j)) +
          sumList (List.range k) (fun i => F i k) := by
        rw [← sumList_add]; apply sumList_congr; intro i _
        rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
      have h2 : sumList (List.range (k + 1)) (fun j => F k j) =
          sumList (List.range k) (fun i => F i k) + F k k := by
        rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
        congr 1; apply sumList_congr; intro i hi
        exact hF i (by have := List.mem_range.mp hi; omega) k (by omega)
      have h3 : sumList (List.range k) (fun i => 2 * F i k) =
          sumList (List.range k) (fun i => F i k) + sumList (List.range k) (fun i => F i k) := by
        rw [← sumList_add]; apply sumList_congr; intro i _; omega
      rw [h1, h2, h3]; omega
    have hrhs : sumList (List.range (k + 1)) (fun i => sumList (List.range (k + 1 - i)) (fun dj =>
          (if i == i + dj then 1 else 2) * F i (i + dj))) =
        sumList (List.range k) (fun i => sumList (List.range (k - i)) (fun dj =>
          (if i == i + dj then 1 else 2) * F i (i + dj))) +
        sumList (List.range k) (fun i => 2 * F i k) + F k k := by
      rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
      have hlast : sumList (List.range (k + 1 - k)) (fun dj => (if k == k + dj then 1 else 2) * F k (k + dj)) = F k k := by
        have : k + 1 - k = 1 := by omega
        rw [this]; simp [sumList]
      rw [hlast]
      have hbody : sumList (List.range k) (fun i => sumList (List.range (k + 1 - i)) (fun dj =>
            (if i == i + dj then 1 else 2) * F i (i + dj))) =
          sumList (List.range k) (fun i => sumList (List.range (k - i)) (fun dj =>
            (if i == i + dj then 1 else 2) * F i (i + dj))) +
          sumList (List.range k) (fun i => 2 * F i k) := by
        rw [← sumList_add]; apply sumList_congr; intro i hi
        have hi' : i < k := List.mem_range.mp hi
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub, List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
        have hadd : i + (k - i) = k := by omega
        have hne : (i == k) = false := beq_false_of_ne (by omega)
        rw [hadd, hne]; simp
      rw [hbody]
    rw [hlhs, hrhs, ih hFk]

private theorem mod_sub_of_ge {a p : Nat} (h1 : p ≤ a) (h2 : a < 2 * p) : a % p = a - p := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_left_inv_loc {p : Nat} (hp : 0 < p) (m0 : Nat) {t : Nat} (ht : t < p) :
    ((m0 + t) % p + p - m0 % p) % p = t := by
  have hm : m0 % p < p := Nat.mod_lt m0 hp
  have h1 : (m0 + t) % p = (m0 % p + t) % p := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ht]
  rw [h1]
  by_cases hlt : m0 % p + t < p
  · rw [Nat.mod_eq_of_lt hlt]
    have : m0 % p + t + p - m0 % p = t + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have hsub : (m0 % p + t) % p = m0 % p + t - p := mod_sub_of_ge (by omega) (by omega)
    rw [hsub]
    have : m0 % p + t - p + p - m0 % p = t := by omega
    rw [this, Nat.mod_eq_of_lt ht]

private theorem mod_add_right_inv_loc {p : Nat} (hp : 0 < p) (m0 : Nat) {m1 : Nat} (hm1 : m1 < p) :
    (m0 + (m1 + p - m0 % p) % p) % p = m1 := by
  have hm : m0 % p < p := Nat.mod_lt m0 hp
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases hlt : m0 % p ≤ m1
  · have h1 : (m1 + p - m0 % p) % p = m1 - m0 % p := by
      have : m1 + p - m0 % p = (m1 - m0 % p) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : m0 % p + (m1 - m0 % p) = m1 := by omega
    rw [this, Nat.mod_eq_of_lt hm1]
  · have h1 : (m1 + p - m0 % p) % p = m1 + p - m0 % p := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : m0 % p + (m1 + p - m0 % p) = m1 + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm1]

private theorem evalB0_uncon_nonneg (c : DualCert) (D : Int) (μ : Nat → Int)
    (hP : PrimeInvSpec c.p c.invTab)
    (hμ : CyclicLasserre c.p 3 D μ)
    (hinv : ∀ a b S, 1 ≤ a → a < c.p → μ (affMap c.p (c.invTab.getD a 0) b S) = μ S)
    (horb0 : c.orbReps.getD 0 0 = 0)
    (hreps : ∀ r ∈ c.reps, isSubP c.p r ∧ popcountP c.p r ≤ 3)
    (hrepW : ∀ j < c.reps.length, μ (c.reps.getD j 0) = μ (c.orbReps.getD (c.repWits.getD j (1, 0, 0)).2.2 0))
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i, ∀ t < c.p,
      μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD (i + dj) 0)) =
        match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => μ (c.orbReps.getD oid 0))
    (v0 : Int) (u : List Int) :
    0 ≤ evalB0Direct c v0 u (fun k => μ (c.orbReps.getD k 0)) := by
  have hp0 : 0 < c.p := by have := hP.p_ge; omega
  have hp2 : 2 ≤ c.p := by have := hP.p_ge; omega
  have h1inv : (1 * 1) % c.p = 1 := Nat.mod_eq_of_lt (by omega)
  let m := c.reps.length
  let tail := (List.range m).flatMap (fun j => (List.range c.p).map (fun t => (u.getD j 0, shiftMask c.p t (c.reps.getD j 0))))
  let poly : List (Int × Nat) := (v0, 0) :: tail
  have hpoly_ok : ∀ ct ∈ poly, isSubP c.p ct.2 ∧ popcountP c.p ct.2 ≤ 3 := by
    intro ct hct
    simp only [poly, List.mem_cons] at hct
    rcases hct with rfl | htail
    · exact ⟨isSubP_zero c.p, by rw [popcountP_zero]; omega⟩
    · rcases List.mem_flatMap.mp htail with ⟨j, hj, hmap⟩
      rcases List.mem_map.mp hmap with ⟨t, _, rfl⟩
      have hrm : c.reps.getD j 0 ∈ c.reps := getD_mem_loc c.reps j 0 (List.mem_range.mp hj)
      refine ⟨isSubP_affMap _ _ _ _, ?_⟩
      rw [shiftMask, popcountP_affMap hp0 h1inv]
      exact (hreps _ hrm).2
  have hsos := hμ.sos poly hpoly_ok
  have hexp : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
      evalB0Direct c v0 u (fun k => μ (c.orbReps.getD k 0)) := by
    have hsplit : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
        v0 * v0 * μ 0 +
        2 * sumList tail (fun ct => v0 * ct.1 * μ ct.2) +
        sumList tail (fun ct1 => sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) := by
      simp only [poly, sumList, Nat.zero_or]
      have hswap : sumList tail (fun ct1 => v0 * ct1.1 * μ (ct1.2 ||| 0) +
            sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
          sumList tail (fun ct => v0 * ct.1 * μ ct.2) +
          sumList tail (fun ct1 => sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) := by
        rw [sumList_add]; congr 1
        apply sumList_congr; intro ct _; rw [Nat.or_zero]
      have hcm : sumList tail (fun ct1 => ct1.1 * v0 * μ (ct1.2 ||| 0) +
            sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
          sumList tail (fun ct1 => v0 * ct1.1 * μ (ct1.2 ||| 0) +
            sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) := by
        apply sumList_congr; intro ct _; rw [Int.mul_comm ct.1 v0]
      rw [hcm, hswap]; omega
    have hlin : 2 * sumList tail (fun ct => v0 * ct.1 * μ ct.2) =
        sumList (List.range m) (fun j => 2 * (c.p : Int) * v0 * u.getD j 0 * μ (c.orbReps.getD (c.repWits.getD j (1, 0, 0)).2.2 0)) := by
      dsimp only [tail]
      rw [sumList_flatMap, ← sumList_mul_left]
      apply sumList_congr; intro j hj
      have hj' : j < m := List.mem_range.mp hj
      rw [sumList_map]
      have hconst : ∀ t ∈ List.range c.p,
          v0 * u.getD j 0 * μ (shiftMask c.p t (c.reps.getD j 0)) =
            v0 * u.getD j 0 * μ (c.orbReps.getD (c.repWits.getD j (1, 0, 0)).2.2 0) := by
        intro t _; rw [shift_mu_inv_loc hP hinv t, hrepW j hj']
      rw [sumList_congr hconst, sumList_const, List.length_range]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    let F : Nat → Nat → Int := fun i j =>
      sumList (List.range c.p) (fun m0 => sumList (List.range c.p) (fun m1 =>
        u.getD i 0 * u.getD j 0 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0))))
    have hFsymm : ∀ i < m, ∀ j < m, F j i = F i j := by
      intro i _ j _
      dsimp only [F]; rw [sumList_swap]
      apply sumList_congr; intro m0 _; apply sumList_congr; intro m1 _
      rw [Int.mul_comm (u.getD j 0) (u.getD i 0), Nat.or_comm]
    have hpair : ∀ i < m, ∀ j < m, F i j =
        (c.p : Int) * u.getD i 0 * u.getD j 0 * sumList (List.range c.p) (fun t =>
          μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
      intro i hi j hj
      have h1 : ∀ m0 ∈ List.range c.p,
          sumList (List.range c.p) (fun m1 =>
            u.getD i 0 * u.getD j 0 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0))) =
          u.getD i 0 * u.getD j 0 * sumList (List.range c.p) (fun t =>
            μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
        intro m0 _
        rw [sumList_mul_left]
        congr 1
        rw [← sumList_range_bij c.p
          (fun t => (m0 + t) % c.p) (fun m1 => (m1 + c.p - m0 % c.p) % c.p)
          (fun m1 => μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0)))
          (fun t ht => ⟨Nat.mod_lt _ hp0, mod_add_left_inv_loc hp0 m0 ht⟩)
          (fun m1 hm1 => ⟨Nat.mod_lt _ hp0, mod_add_right_inv_loc hp0 m0 hm1⟩)]
        apply sumList_congr; intro t _
        rw [← shiftMask_shiftMask_loc hp2 m0 t (c.reps.getD j 0)]
        have hmerge : shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m0 (shiftMask c.p t (c.reps.getD j 0)) =
            shiftMask c.p m0 (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0)) := by
          unfold shiftMask; exact (affMap_or _ _ _ _ _).symm
        rw [hmerge]
        exact shift_mu_inv_loc hP hinv m0 _
      dsimp only [F]
      rw [sumList_congr h1, sumList_const, List.length_range]
      simp [Int.mul_assoc]
    have hquad : sumList tail (fun ct1 => sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
        sumList (List.range m) (fun i => sumList (List.range (m - i)) (fun dj =>
          let j := i + dj
          let mult : Int := (c.p : Int) * u.getD i 0 * u.getD j 0 * (if i == j then 1 else 2)
          sumList (List.range c.p) (fun t =>
            match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
            | .ap3 _ _ _ => 0
            | .orb _ _ oid => mult * μ (c.orbReps.getD oid 0)))) := by
      have h1 : sumList tail (fun ct1 => sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
          sumList (List.range m) (fun i => sumList (List.range m) (fun j => F i j)) := by
        dsimp only [tail]
        rw [sumList_flatMap]; apply sumList_congr; intro i _; rw [sumList_map]
        have h2 : ∀ m0 ∈ List.range c.p,
            sumList tail (fun ct2 => u.getD i 0 * ct2.1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| ct2.2)) =
            sumList (List.range m) (fun j => sumList (List.range c.p) (fun m1 =>
              u.getD i 0 * u.getD j 0 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0)))) := by
          intro m0 _; dsimp only [tail]; rw [sumList_flatMap]; apply sumList_congr; intro j _; rw [sumList_map]
        rw [sumList_congr h2, sumList_swap]
      rw [h1, tri_collapse_loc m F hFsymm]
      apply sumList_congr; intro i hi
      have hi' : i < m := List.mem_range.mp hi
      apply sumList_congr; intro dj hdj
      have hdj' : dj < m - i := List.mem_range.mp hdj
      rw [hpair i hi' (i + dj) (by omega), ← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro t ht
      rw [hpw i hi' dj hdj' t (List.mem_range.mp ht)]
      cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
      | ap3 _ _ _ => simp
      | orb _ _ oid => simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hsplit, hlin, hquad]
    unfold evalB0Direct; dsimp only [m]; rw [horb0]; rfl
  rw [← hexp]; exact hsos

private theorem evalB1_uncon_nonneg (c : DualCert) (D : Int) (μ : Nat → Int)
    (hP : PrimeInvSpec c.p c.invTab)
    (hμ : CyclicLasserre c.p 3 D μ)
    (hinv : ∀ a b S, 1 ≤ a → a < c.p → μ (affMap c.p (c.invTab.getD a 0) b S) = μ S)
    (hreps : ∀ r ∈ c.reps, isSubP c.p r ∧ popcountP c.p r ≤ 3)
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i, ∀ t < c.p,
      μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD (i + dj) 0)) =
        match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => μ (c.orbReps.getD oid 0))
    (av bv : List Int) :
    0 ≤ evalB1Direct c (autoCorr c.p c.cosTab c.cosTab) (autoCorr c.p c.cosTab c.sinTab)
          (autoCorr c.p c.sinTab c.cosTab) (autoCorr c.p c.sinTab c.sinTab)
          av bv (fun k => μ (c.orbReps.getD k 0)) := by
  have hp0 : 0 < c.p := by have := hP.p_ge; omega
  have hp2 : 2 ≤ c.p := by have := hP.p_ge; omega
  have h1inv : (1 * 1) % c.p = 1 := Nat.mod_eq_of_lt (by omega)
  let m := c.reps.length
  let fVal : Nat → Nat → Int := fun j m0 =>
    av.getD j 0 * c.cosTab.getD m0 0 + bv.getD j 0 * c.sinTab.getD m0 0
  let poly : List (Int × Nat) :=
    (List.range m).flatMap (fun j => (List.range c.p).map (fun m0 => (fVal j m0, shiftMask c.p m0 (c.reps.getD j 0))))
  have hpoly_ok : ∀ ct ∈ poly, isSubP c.p ct.2 ∧ popcountP c.p ct.2 ≤ 3 := by
    intro ct hct
    rcases List.mem_flatMap.mp hct with ⟨j, hj, hmap⟩
    rcases List.mem_map.mp hmap with ⟨m0, _, rfl⟩
    have hrm : c.reps.getD j 0 ∈ c.reps := getD_mem_loc c.reps j 0 (List.mem_range.mp hj)
    refine ⟨isSubP_affMap _ _ _ _, ?_⟩
    rw [shiftMask, popcountP_affMap hp0 h1inv]
    exact (hreps _ hrm).2
  have hsos := hμ.sos poly hpoly_ok
  have hac : ∀ (f g : List Int) (t : Nat), t < c.p →
      (autoCorr c.p f g).getD t 0 = sumList (List.range c.p) (fun k => f.getD k 0 * g.getD ((k + t) % c.p) 0) := by
    intro f g t ht
    unfold autoCorr; rw [list_getD_eq_getElem _ _ _ (by simp [ht])]; simp
  have hpair : ∀ i < m, ∀ j < m,
      sumList (List.range c.p) (fun m0 => sumList (List.range c.p) (fun m1 =>
        fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0)))) =
      sumList (List.range c.p) (fun t =>
        (sumList (List.range c.p) (fun m0 => fVal i m0 * fVal j ((m0 + t) % c.p))) *
        μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
    intro i hi j hj
    have h1 : ∀ m0 ∈ List.range c.p,
        sumList (List.range c.p) (fun m1 =>
          fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0))) =
        sumList (List.range c.p) (fun t =>
          fVal i m0 * fVal j ((m0 + t) % c.p) * μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
      intro m0 _
      rw [← sumList_range_bij c.p
        (fun t => (m0 + t) % c.p) (fun m1 => (m1 + c.p - m0 % c.p) % c.p)
        (fun m1 => fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0)))
        (fun t ht => ⟨Nat.mod_lt _ hp0, mod_add_left_inv_loc hp0 m0 ht⟩)
        (fun m1 hm1 => ⟨Nat.mod_lt _ hp0, mod_add_right_inv_loc hp0 m0 hm1⟩)]
      apply sumList_congr; intro t _
      congr 1
      rw [← shiftMask_shiftMask_loc hp2 m0 t (c.reps.getD j 0)]
      have hmerge : shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m0 (shiftMask c.p t (c.reps.getD j 0)) =
          shiftMask c.p m0 (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0)) := by
        unfold shiftMask; exact (affMap_or _ _ _ _ _).symm
      rw [hmerge]
      exact shift_mu_inv_loc hP hinv m0 _
    rw [sumList_congr h1, sumList_swap]
    apply sumList_congr; intro t _
    rw [sumList_mul_right]
  have hcorr : ∀ i j t, t < c.p →
      sumList (List.range c.p) (fun m0 => fVal i m0 * fVal j ((m0 + t) % c.p)) =
      av.getD i 0 * av.getD j 0 * (autoCorr c.p c.cosTab c.cosTab).getD t 0 +
      av.getD i 0 * bv.getD j 0 * (autoCorr c.p c.cosTab c.sinTab).getD t 0 +
      bv.getD i 0 * av.getD j 0 * (autoCorr c.p c.sinTab c.cosTab).getD t 0 +
      bv.getD i 0 * bv.getD j 0 * (autoCorr c.p c.sinTab c.sinTab).getD t 0 := by
    intro i j t ht
    rw [hac _ _ t ht, hac _ _ t ht, hac _ _ t ht, hac _ _ t ht]
    rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left]
    rw [← sumList_add, ← sumList_add, ← sumList_add]
    apply sumList_congr; intro m0 _
    dsimp only [fVal]
    simp only [Int.add_mul, Int.mul_add]
    have e1 : av.getD i 0 * c.cosTab.getD m0 0 * (av.getD j 0 * c.cosTab.getD ((m0 + t) % c.p) 0) =
        av.getD i 0 * av.getD j 0 * (c.cosTab.getD m0 0 * c.cosTab.getD ((m0 + t) % c.p) 0) := by ac_rfl
    have e2 : av.getD i 0 * c.cosTab.getD m0 0 * (bv.getD j 0 * c.sinTab.getD ((m0 + t) % c.p) 0) =
        av.getD i 0 * bv.getD j 0 * (c.cosTab.getD m0 0 * c.sinTab.getD ((m0 + t) % c.p) 0) := by ac_rfl
    have e3 : bv.getD i 0 * c.sinTab.getD m0 0 * (av.getD j 0 * c.cosTab.getD ((m0 + t) % c.p) 0) =
        bv.getD i 0 * av.getD j 0 * (c.sinTab.getD m0 0 * c.cosTab.getD ((m0 + t) % c.p) 0) := by ac_rfl
    have e4 : bv.getD i 0 * c.sinTab.getD m0 0 * (bv.getD j 0 * c.sinTab.getD ((m0 + t) % c.p) 0) =
        bv.getD i 0 * bv.getD j 0 * (c.sinTab.getD m0 0 * c.sinTab.getD ((m0 + t) % c.p) 0) := by ac_rfl
    rw [e1, e2, e3, e4]; omega
  let F : Nat → Nat → Int := fun i j =>
    sumList (List.range c.p) (fun m0 => sumList (List.range c.p) (fun m1 =>
      fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0))))
  have hFsymm : ∀ i < m, ∀ j < m, F j i = F i j := by
    intro i _ j _; dsimp only [F]; rw [sumList_swap]
    apply sumList_congr; intro m0 _; apply sumList_congr; intro m1 _
    rw [Int.mul_comm (fVal j m1) (fVal i m0), Nat.or_comm]
  have hexp : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
      evalB1Direct c (autoCorr c.p c.cosTab c.cosTab) (autoCorr c.p c.cosTab c.sinTab)
        (autoCorr c.p c.sinTab c.cosTab) (autoCorr c.p c.sinTab c.sinTab)
        av bv (fun k => μ (c.orbReps.getD k 0)) := by
    have h1 : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
        sumList (List.range m) (fun i => sumList (List.range m) (fun j => F i j)) := by
      dsimp only [poly]
      rw [sumList_flatMap]; apply sumList_congr; intro i _; rw [sumList_map]
      have h2 : ∀ m0 ∈ List.range c.p,
          sumList poly (fun ct2 => fVal i m0 * ct2.1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| ct2.2)) =
          sumList (List.range m) (fun j => sumList (List.range c.p) (fun m1 =>
            fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0)))) := by
        intro m0 _; dsimp only [poly]; rw [sumList_flatMap]; apply sumList_congr; intro j _; rw [sumList_map]
      rw [sumList_congr h2, sumList_swap]
    rw [h1, tri_collapse_loc m F hFsymm]
    unfold evalB1Direct
    apply sumList_congr; intro i hi
    have hi' : i < m := List.mem_range.mp hi
    apply sumList_congr; intro dj hdj
    have hdj' : dj < m - i := List.mem_range.mp hdj
    dsimp only [F]
    rw [hpair i hi' (i + dj) (by omega), ← sumList_mul_left]
    apply sumList_congr; intro t ht
    have ht' : t < c.p := List.mem_range.mp ht
    rw [hcorr i (i + dj) t ht', hpw i hi' dj hdj' t ht']
    cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
    | ap3 _ _ _ => simp
    | orb _ _ oid => simp [Int.mul_assoc]
  rw [← hexp]; exact hsos

private theorem evalPairWit_uncon_eq_mu {p : Nat} {invTab orbReps : List Nat} {D : Int} {μ : Nat → Int}
    (hμ : CyclicLasserre p 3 D μ)
    (hinv : ∀ a b S, 1 ≤ a → a < p → μ (affMap p (invTab.getD a 0) b S) = μ S)
    {mask : Nat} {pw : PairWit}
    (hchk : checkPairWit p invTab orbReps mask pw = true) :
    μ mask = pairWitVal orbReps μ pw := by
  cases pw with
  | ap3 a b c =>
    simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩, hap⟩, hma⟩, hmb⟩, hmc⟩ := hchk
    exact hμ.ap3_zero mask ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hap, hma, hmb, hmc⟩
  | orb a b oid =>
    simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨ha1, hap⟩, _⟩, _⟩, heq⟩ := hchk
    dsimp only [pairWitVal]
    rw [← heq, hinv a b mask ha1 hap]

/-- **SOUNDNESS THEOREM FOR PURE UNCONSTRAINED `L_3(H_3(Z/pZ))`:**
    Any `DualCert` passing `checkDualCertUnconstrained c num ubDen = true` unconditionally
    certifies `ubDen * ∑_{x < p} μ_0({x}) ≤ num * D_0` for EVERY feasible pure unconstrained
    Order-3 (Degree-6) Lasserre pseudodistribution `CyclicLasserre c.p 3 D_0 μ_0` —
    with ZERO symmetry assumption, ZERO nonnegativity assumption on `|S| ≥ 4`, ZERO floats,
    and ZERO complex numbers! -/
theorem checkDualCertUnconstrained_sound (c : DualCert) (num ubDen : Int)
    (hchk : checkDualCertUnconstrained c num ubDen = true) :
    ∀ (D0 : Int) (μ0 : Nat → Int), CyclicLasserre c.p 3 D0 μ0 →
      ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x)) ≤ num * D0 := by
  unfold checkDualCertUnconstrained at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP_b, hnO_b⟩, hn1024_b⟩, ho0_b⟩, ho1_b⟩, hreps_b⟩, horbs_b⟩, _⟩, _⟩, _⟩, _⟩,
          hrepW_b⟩, hpw_b⟩, hterms_b⟩, hfin_b⟩ := hchk
  have hP : PrimeInvSpec c.p c.invTab := checkPrimeInv_sound c.p c.invTab hP_b
  have hnO : 2 ≤ c.orbReps.length := of_decide_eq_true hnO_b
  have hn1024 : c.orbReps.length ≤ 1024 := of_decide_eq_true hn1024_b
  have ho0 : c.orbReps.getD 0 0 = 0 := by
    have h0 := beq_iff_eq.mp ho0_b
    rw [list_getD_eq_getElem _ _ _ (by omega)] at h0 ⊢; exact h0
  have ho1 : c.orbReps.getD 1 0 = 1 := by
    have h1 := beq_iff_eq.mp ho1_b
    rw [list_getD_eq_getElem _ _ _ (by omega)] at h1 ⊢; exact h1
  have hreps : ∀ r ∈ c.reps, isSubP c.p r ∧ popcountP c.p r ≤ 3 := by
    intro r hr
    have h := (List.all_eq_true.mp hreps_b) r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨isSubP_of_isSubPB h.1, h.2⟩
  have horbs : ∀ o ∈ c.orbReps, isSubP c.p o ∧ popcountP c.p o ≤ 6 := by
    intro o ho
    have h := (List.all_eq_true.mp horbs_b) o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨isSubP_of_isSubPB h.1, h.2⟩
  simp only [decide_eq_true_eq] at hfin_b
  obtain ⟨⟨hubPos, hBpos⟩, hineq⟩ := hfin_b
  intro D0 μ0 hμ0
  let D := ((c.p - 1) * c.p : Nat) * D0
  let μ := aglAvg c.p c.invTab μ0
  have hμ : CyclicLasserre c.p 3 D μ := aglAvg_feasible_unconstrained hP hμ0
  have hinv : ∀ a b S, 1 ≤ a → a < c.p → μ (affMap c.p (c.invTab.getD a 0) b S) = μ S :=
    fun a b S ha1 hap => aglAvg_inv hP μ0 a b S ha1 hap
  let y : Nat → Int := fun k => μ (c.orbReps.getD k 0)
  have hrepOid : ∀ j < c.reps.length, (c.repWits.getD j (1, 0, 0)).2.2 < c.orbReps.length := by
    intro j hj
    have h := (List.all_eq_true.mp hrepW_b) j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hjL : j < c.repWits.length := by
      by_cases hlt : j < c.repWits.length
      · exact hlt
      · exfalso; have ha := h.1.1.1.1; rw [list_getD_eq_default _ _ _ (by omega)] at ha; omega
    have heqD : c.repWits.getD j (1, 0, 0) = c.repWits.getD j (0, 0, c.orbReps.length) := by
      rw [list_getD_eq_getElem _ _ _ hjL, list_getD_eq_getElem _ _ _ hjL]
    rw [heqD]; exact h.1.2
  have hrepW : ∀ j < c.reps.length, μ (c.reps.getD j 0) = μ (c.orbReps.getD (c.repWits.getD j (1, 0, 0)).2.2 0) := by
    intro j hj
    have h := (List.all_eq_true.mp hrepW_b) j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hjL : j < c.repWits.length := by
      by_cases hlt : j < c.repWits.length
      · exact hlt
      · exfalso; have ha := h.1.1.1.1; rw [list_getD_eq_default _ _ _ (by omega)] at ha; omega
    have heqD : c.repWits.getD j (1, 0, 0) = c.repWits.getD j (0, 0, c.orbReps.length) := by
      rw [list_getD_eq_getElem _ _ _ hjL, list_getD_eq_getElem _ _ _ hjL]
    have htr := ITrie2.get_ofNatList c.orbReps (c.repWits.getD j (0, 0, c.orbReps.length)).2.2 hn1024 h.1.2
    have h2 : (affMap c.p (c.invTab.getD (c.repWits.getD j (0, 0, c.orbReps.length)).1 0) (c.repWits.getD j (0, 0, c.orbReps.length)).2.1 (c.reps.getD j 0) : Int) =
        (c.orbReps.getD (c.repWits.getD j (0, 0, c.orbReps.length)).2.2 0 : Int) := by
      rw [← htr]; exact h.2
    have h2N := Int.ofNat.inj h2
    rw [heqD, ← h2N, hinv _ _ _ h.1.1.1.1 h.1.1.1.2]
  have hpw_meta : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      (∀ t < c.p, checkPairWit c.p c.invTab c.orbReps
        (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD (i + dj) 0))
        (((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0)) = true) := by
    intro i hi dj hdj
    have h1 := (List.all_eq_true.mp hpw_b) i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.2 dj (List.mem_range.mpr hdj)
    simp only [decide_eq_true_eq, beq_iff_eq] at h2
    exact ⟨h2.1, fun t ht => checkPairWit_of_fast c.p c.invTab c.orbReps hn1024 _ _ (h2.2 t (List.mem_range.mpr ht))⟩
  have hpw_oid : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length := by
    intro i hi dj hdj
    obtain ⟨hlen, hchk_t⟩ := hpw_meta i hi dj hdj
    refine ⟨hlen, ?_⟩
    intro pw hmem
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
    have hchk := hchk_t t (by omega)
    have hget : ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) = ((c.pairWits.getD i []).getD dj [])[t] :=
      list_getD_eq_getElem _ _ _ ht
    rw [hget] at hchk
    cases hpw_at : ((c.pairWits.getD i []).getD dj [])[t] with
    | ap3 _ _ _ => trivial
    | orb a b oid =>
      rw [hpw_at] at hchk
      simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk.1.2
  have hpw_mu : ∀ i < c.reps.length, ∀ dj < c.reps.length - i, ∀ t < c.p,
      μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD (i + dj) 0)) =
        match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => μ (c.orbReps.getD oid 0) := by
    intro i hi dj hdj t ht
    have h := evalPairWit_uncon_eq_mu hμ hinv ((hpw_meta i hi dj hdj).2 t ht)
    cases hpw_at : ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
    | ap3 a b c' => rw [hpw_at] at h; exact h
    | orb a b oid => rw [hpw_at] at h; exact h
  let rcc := autoCorr c.p c.cosTab c.cosTab
  let rcs := autoCorr c.p c.cosTab c.sinTab
  let rsc := autoCorr c.p c.sinTab c.cosTab
  let rss := autoCorr c.p c.sinTab c.sinTab
  let stepFn := fun (acc : ITrie2) (t : SOSTerm) =>
    match t with
    | .b0 w v0 u => addRowB0 c w v0 u acc
    | .b1 w av bv => addRowB1 c rcc rcs rsc rss w av bv acc
  have hfold_nonneg : ∀ (ts : List SOSTerm) (acc : ITrie2),
      0 ≤ sumList (List.range c.orbReps.length) (fun k => acc.get k * y k) →
      (∀ t ∈ ts, match t with | .b0 w _ _ => 0 ≤ w | .b1 w _ _ => 0 ≤ w) →
      0 ≤ sumList (List.range c.orbReps.length) (fun k => (ts.foldl stepFn acc).get k * y k) := by
    intro ts; induction ts with
    | nil => intro acc hnn _; exact hnn
    | cons t ts ih =>
      intro acc hnn hts
      have hw := hts t (List.mem_cons_self ..)
      have hts' := fun t' ht' => hts t' (List.mem_cons_of_mem t ht')
      cases t with
      | b0 w v0 u =>
        have hdot1 := dot_addRowB0_loc c w v0 u y hrepOid hpw_oid hnO hn1024 acc
        have hpos := evalB0_uncon_nonneg c D μ hP hμ hinv ho0 hreps hrepW hpw_mu v0 u
        have hwpos : 0 ≤ w * evalB0Direct c v0 u y := Int.mul_nonneg hw hpos
        exact ih _ (by dsimp only [stepFn]; rw [hdot1]; omega) hts'
      | b1 w av bv =>
        have hdot1 := dot_addRowB1_loc c rcc rcs rsc rss w av bv y hpw_oid hn1024 acc
        have hpos := evalB1_uncon_nonneg c D μ hP hμ hinv hreps hpw_mu av bv
        have hwpos : 0 ≤ w * evalB1Direct c rcc rcs rsc rss av bv y := Int.mul_nonneg hw hpos
        exact ih _ (by dsimp only [stepFn]; rw [hdot1]; omega) hts'
  have hinit_nn : 0 ≤ sumList (List.range c.orbReps.length) (fun k => ITrie2.empty.get k * y k) := by
    have h0 : ∀ k ∈ List.range c.orbReps.length, ITrie2.empty.get k * y k = 0 := by
      intro k _; simp [ITrie2.get_empty]
    rw [sumList_congr h0, sumList_zero]; exact Int.le_refl 0
  have hterms_ok : ∀ t ∈ c.terms, match t with | .b0 w _ _ => 0 ≤ w | .b1 w _ _ => 0 ≤ w := by
    intro t ht
    have h := (List.all_eq_true.mp hterms_b) t ht
    cases t with
    | b0 w _ _ => exact of_decide_eq_true h
    | b1 w _ _ => exact of_decide_eq_true h
  let tot := c.terms.foldl stepFn ITrie2.empty
  have htot_nn : 0 ≤ sumList (List.range c.orbReps.length) (fun k => tot.get k * y k) :=
    hfold_nonneg c.terms ITrie2.empty hinit_nn hterms_ok
  have hsplit_tot : sumList (List.range c.orbReps.length) (fun k => tot.get k * y k) =
      tot.get 0 * y 0 + tot.get 1 * y 1 +
      sumList (List.range (c.orbReps.length - 2)) (fun k0 => tot.get (k0 + 2) * y (k0 + 2)) := by
    have hlen : c.orbReps.length = (c.orbReps.length - 2) + 2 := by omega
    have hshift : ∀ n (f : Nat → Int), sumList (List.range (n + 2)) f =
        f 0 + f 1 + sumList (List.range n) (fun k => f (k + 2)) := by
      intro n f
      have h1 : List.range (n + 2) = 0 :: 1 :: (List.range n).map (fun k => k + 2) := by
        rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      rw [h1, sumList_cons, sumList_cons, sumList_map]; omega
    have h1 := hshift (c.orbReps.length - 2) (fun k => tot.get k * y k)
    rwa [← hlen] at h1
  rw [hsplit_tot] at htot_nn
  -- Pure PSD-derived bounds: `0 ≤ y ≤ D` for `|O| ≤ 3`, and `-D ≤ y ≤ D` for `|O| ≤ 6`!
  have htail_le : sumList (List.range (c.orbReps.length - 2)) (fun k0 => tot.get (k0 + 2) * y (k0 + 2)) ≤
      sumList (List.range (c.orbReps.length - 2)) (fun k0 =>
        (let o := c.orbReps.getD (k0 + 2) 0
         let v := tot.get (k0 + 2)
         if popcountP c.p o ≤ 3 then (if 0 < v then v else 0)
         else (if v < 0 then -v else v)) * D) := by
    apply sumList_le; intro k0 hk0
    have hk0' : k0 + 2 < c.orbReps.length := by have := List.mem_range.mp hk0; omega
    have hmemO : c.orbReps.getD (k0 + 2) 0 ∈ c.orbReps := getD_mem_loc c.orbReps (k0 + 2) 0 hk0'
    have hOspec := horbs _ hmemO
    by_cases hle3 : popcountP c.p (c.orbReps.getD (k0 + 2) 0) ≤ 3
    · simp only [hle3, ↓reduceIte]
      have hbd := hμ.bounds_le_r hOspec.1 hle3
      by_cases hpos : 0 < tot.get (k0 + 2)
      · simp only [hpos, ↓reduceIte]
        exact Int.mul_le_mul_of_nonneg_left hbd.2 (by omega)
      · simp only [hpos, ↓reduceIte, Int.zero_mul]
        have h1 : 0 ≤ (-tot.get (k0 + 2)) * y (k0 + 2) := Int.mul_nonneg (by omega) hbd.1
        rw [Int.neg_mul] at h1; omega
    · simp only [hle3, ↓reduceIte]
      have hbd := hμ.bounds_abs_2r hOspec.1 (by omega)
      by_cases hneg : tot.get (k0 + 2) < 0
      · simp only [hneg, ↓reduceIte]
        have h1 : (-tot.get (k0 + 2)) * (-y (k0 + 2)) ≤ (-tot.get (k0 + 2)) * D :=
          Int.mul_le_mul_of_nonneg_left (by dsimp only [y]; omega) (by omega)
        rw [Int.neg_mul_neg] at h1; exact h1
      · simp only [hneg, ↓reduceIte]
        exact Int.mul_le_mul_of_nonneg_left hbd.2 (by omega)
  rw [sumList_mul_right] at htail_le
  have hy0 : y 0 = D := by dsimp only [y]; rw [ho0, hμ.norm]
  have hy1 : y 1 = μ 1 := by dsimp only [y]; rw [ho1]
  let B := -tot.get 1
  let absSlack := sumList (List.range (c.orbReps.length - 2)) (fun k0 =>
    let o := c.orbReps.getD (k0 + 2) 0
    let v := tot.get (k0 + 2)
    if popcountP c.p o ≤ 3 then (if 0 < v then v else 0) else (if v < 0 then -v else v))
  let A := tot.get 0 + absSlack
  have hBy1 : B * μ 1 ≤ A * D := by
    dsimp only [B, A, absSlack]
    dsimp only at htail_le
    rw [hy0, hy1] at htot_nn
    rw [Int.neg_mul, Int.add_mul]
    omega
  have hpPos : (0 : Int) < (c.p : Int) := by have := hP.p_ge; omega
  have hstep1 : B * (ubDen * ((c.p : Int) * μ 1)) ≤ ((c.p : Int) * A * ubDen) * D := by
    have hmul := Int.mul_le_mul_of_nonneg_left hBy1 (Int.mul_nonneg (by omega) (by omega) : 0 ≤ (c.p : Int) * ubDen)
    have hl : (c.p : Int) * ubDen * (B * μ 1) = B * (ubDen * ((c.p : Int) * μ 1)) := by ac_rfl
    have hr : (c.p : Int) * ubDen * (A * D) = ((c.p : Int) * A * ubDen) * D := by ac_rfl
    rw [← hl, ← hr]; exact hmul
  have hstep2 : ((c.p : Int) * A * ubDen) * D ≤ (num * B) * D :=
    Int.mul_le_mul_of_nonneg_right hineq (by have := hμ.D_pos; omega)
  have hstep3 : B * (ubDen * ((c.p : Int) * μ 1)) ≤ B * (num * D) := by
    have hr : (num * B) * D = B * (num * D) := by ac_rfl
    rw [← hr]; exact Int.le_trans hstep1 hstep2
  have hcancelB : ubDen * ((c.p : Int) * μ 1) ≤ num * D :=
    Int.le_of_mul_le_mul_left hstep3 hBpos
  rw [aglAvg_obj hP μ0] at hcancelB
  have hGpos : (0 : Int) < ((c.p - 1) * c.p : Nat) :=
    int_ofNat_pos (Nat.mul_pos (by have := hP.p_ge; omega) (by have := hP.p_ge; omega))
  have hfinal : (((c.p - 1) * c.p : Nat) : Int) * (ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x))) ≤
      (((c.p - 1) * c.p : Nat) : Int) * (num * D0) := by
    have hl : (((c.p - 1) * c.p : Nat) : Int) * (ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x))) =
        ubDen * ((((c.p - 1) * c.p : Nat) : Int) * sumList (List.range c.p) (fun x => μ0 (1 <<< x))) := by ac_rfl
    have hr : (((c.p - 1) * c.p : Nat) : Int) * (num * D0) = num * D := by dsimp only [D]; ac_rfl
    rw [hl, hr]; exact hcancelB
  exact Int.le_of_mul_le_mul_left hfinal hGpos

/-! ## Section 2. Exact Kernel-Checked `r_3(Z/23Z) = 6` via `AGL(1, F_23)` Branch-and-Bound -/

def invTab_Z23 : List Nat := [0, 1, 12, 8, 6, 14, 4, 10, 3, 18, 7, 21, 2, 16, 5, 20, 13, 19, 9, 17, 15, 11, 22]

theorem primeInv_Z23 : PrimeInvSpec 23 invTab_Z23 :=
  checkPrimeInv_sound 23 invTab_Z23 (by decide)

/-- Witness 6-element 3-AP-free set in `Z/23Z`: `{0, 1, 3, 4, 9, 10}` (`mask = 1563`). -/
def witness_Z23_6 : Nat := 1563

/-- Decidable 3-AP test on `Z/pZ` for any `p`. -/
def has3APModB (p S : Nat) : Bool :=
  (List.range p).any (fun a =>
    S.testBit a &&
    (List.range p).any (fun b =>
      (a != b) && S.testBit b &&
      (let c := (2 * b + p - a) % p
       (c != a) && (c != b) && S.testBit c)))

theorem has3APModB_of_has3APMod {p S : Nat} (h : has3APMod p S) : has3APModB p S = true := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hap, hSa, hSb, hSc⟩ := h
  unfold has3APModB
  rw [List.any_eq_true]
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  simp only [hSa, Bool.true_and, List.any_eq_true]
  refine ⟨b, List.mem_range.mpr hb, ?_⟩
  have hceq : (2 * b + p - a) % p = c := by
    have h1 : (a + (2 * b + p - a)) % p = (2 * b) % p := by
      have : a + (2 * b + p - a) = 2 * b + p := by omega
      rw [this, Nat.add_mod_right]
    have h2 : (a + (2 * b + p - a) % p) % p = (a + c) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, hap]
    have hlt : (2 * b + p - a) % p < p := Nat.mod_lt _ (by omega)
    let x := (2 * b + p - a) % p
    change x = c
    have hx : x < p := hlt
    have h2' : (a + x) % p = (a + c) % p := h2
    by_cases hax : a + x < p <;> by_cases hac' : a + c < p
    · rw [Nat.mod_eq_of_lt hax, Nat.mod_eq_of_lt hac'] at h2'; omega
    · rw [Nat.mod_eq_of_lt hax, mod_sub_of_ge (by omega) (by omega)] at h2'; omega
    · rw [mod_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt hac'] at h2'; omega
    · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at h2'; omega
  simp [hab, hSb, hceq, Ne.symm hac, Ne.symm hbc, hSc]

theorem is3APFreeMod_of_has3APModB_false {p S : Nat} (h : has3APModB p S = false) :
    is3APFreeMod p S := by
  intro hap
  have ht := has3APModB_of_has3APMod hap
  rw [h] at ht; cases ht

/-- Exact affine-normal-form lemma: for any prime `p` (`PrimeInvSpec p invTab`) and any `A ⊆ Z/pZ`
    with `2 ≤ popcountP p A`, there exists an affine image `A'` containing BOTH `0` and `1`
    with identical size and preserving 3-AP-freeness! -/
theorem exists_affMap_01 {p : Nat} {invTab : List Nat} (hP : PrimeInvSpec p invTab)
    {A : Nat} (hfree : is3APFreeMod p A) (hge2 : 2 ≤ popcountP p A) :
    ∃ A' : Nat, isSubP p A' ∧ is3APFreeMod p A' ∧
      popcountP p A' = popcountP p A ∧ A'.testBit 0 = true ∧ A'.testBit 1 = true := by
  have hp : 0 < p := by have := hP.p_ge; omega
  unfold popcountP at hge2
  cases hf : (List.range p).filter (fun i => A.testBit i) with
  | nil => rw [hf] at hge2; simp at hge2
  | cons x rest =>
    cases rest with
    | nil => rw [hf] at hge2; simp at hge2
    | cons y _ =>
      have hpw : ((List.range p).filter (fun i => A.testBit i)).Pairwise (· < ·) := by
        have hr : ∀ n, (List.range n).Pairwise (· < ·) := by
          intro n; induction n with
          | zero => exact List.Pairwise.nil
          | succ m ih =>
            rw [List.range_succ, List.pairwise_append]
            refine ⟨ih, by simp, fun u hu v hv => ?_⟩
            rw [List.mem_range] at hu; rw [List.mem_singleton] at hv; omega
        exact (hr p).filter _
      rw [hf, List.pairwise_cons] at hpw
      have hxy : x < y := hpw.1 y (List.mem_cons_self ..)
      have hx_in : x ∈ (List.range p).filter (fun i => A.testBit i) := by rw [hf]; exact List.mem_cons_self ..
      have hy_in : y ∈ (List.range p).filter (fun i => A.testBit i) := by rw [hf]; exact List.mem_cons_of_mem x (List.mem_cons_self ..)
      rw [List.mem_filter, List.mem_range] at hx_in hy_in
      let d := y - x
      have hd1 : 1 ≤ d := by omega
      have hdp : d < p := by omega
      let a := invTab.getD d 0
      have hinvD := hP.inv_ok d hd1 hdp
      have ha1 : 1 ≤ a := hinvD.1
      have hap : a < p := hinvD.2.1
      have hinvA := hP.inv_ok a ha1 hap
      have hda : (d * a) % p = 1 := hinvD.2.2
      have had : (a * d) % p = 1 := by rw [Nat.mul_comm]; exact hda
      -- Notice `invTab.getD a 0 = d`!
      have haInv_eq : invTab.getD a 0 = d := by
        let c := invTab.getD a 0
        have hc : (a * c) % p = 1 := hinvA.2.2
        have h1 : (d * ((a * c) % p)) % p = d := by
          rw [hc, Nat.mul_one, Nat.mod_eq_of_lt hdp]
        have h2 : (d * ((a * c) % p)) % p = c := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hda, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hinvA.2.1]
        exact h2.symm.trans h1
      let b := (p - (a * x) % p) % p
      let A' := affMap p (invTab.getD a 0) b A
      refine ⟨A', isSubP_affMap _ _ _ _, ?_, ?_, ?_, ?_⟩
      · -- 3-AP-freeness preserved (apply inverse affine map `d * (·) + x`!)
        intro hap'
        have hback := has3APMod_affMap hp hda (b := x) hap'
        have hcomp := affMap_comp hp hda hinvA.2.2 A (b1 := x) (b2 := b)
        -- Actually simpler: direct check that `affMap p d b` preserves 3-AP via inverse `affMap p a x`!
        have haxb : (a * x + b) % p = 0 := by
          dsimp only [b]
          rw [Nat.add_mod, Nat.mod_mod]
          cases h0 : (a * x) % p with
          | zero => simp
          | succ k =>
            have hk : k + 1 < p := by rw [← h0]; exact Nat.mod_lt _ hp
            rw [Nat.mod_eq_of_lt (by omega : p - (k + 1) < p)]
            have : k + 1 + (p - (k + 1)) = p := by omega
            rw [this, Nat.mod_self]
        have hba : (d * b + x) % p = 0 := by
          have hmul : (d * (a * x + b)) % p = 0 := by
            rw [Nat.mul_mod, haxb, Nat.mul_zero, Nat.zero_mod]
          have hda1 : (d * (a * x)) % p = x := by
            calc (d * (a * x)) % p = ((d * a) * x) % p := by rw [Nat.mul_assoc]
              _ = (((d * a) % p) * x) % p := (Nat.mod_mul_mod _ _ _).symm
              _ = x % p := by rw [hda, Nat.one_mul]
              _ = x := Nat.mod_eq_of_lt hx_in.1
          rw [Nat.mul_add, Nat.add_mod, hda1] at hmul
          rw [Nat.add_comm, Nat.add_mod, Nat.mod_eq_of_lt hx_in.1]
          exact hmul
        have hrec_lt : ∀ u < p, (affMap p a x A').testBit u = A.testBit u := by
          intro u hu
          dsimp only [A']
          rw [affMap_comp hp hda hinvA.2.2]
          have hinv_id : (invTab.getD a 0 * a) % p = 1 := by rw [haInv_eq]; exact hda
          rw [hinv_id, hba, affMap, testBit_setBitsFrom]
          simp only [hu, ↓reduceIte, Nat.one_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        obtain ⟨u1, u2, u3, h1, h2, h3, hne12, hne13, hne23, hap_eq, hb1, hb2, hb3⟩ := hback
        rw [hrec_lt u1 h1] at hb1
        rw [hrec_lt u2 h2] at hb2
        rw [hrec_lt u3 h3] at hb3
        exact hfree ⟨u1, u2, u3, h1, h2, h3, hne12, hne13, hne23, hap_eq, hb1, hb2, hb3⟩
      · exact popcountP_affMap hp hinvA.2.2 A
      · -- `A'.testBit 0 = true`
        dsimp only [A']; rw [affMap, testBit_setBitsFrom, haInv_eq]
        simp only [hp, ↓reduceIte]
        have h0eq : (d * ((0 + p - b % p) % p)) % p = x := by
          have hb_lt : b < p := Nat.mod_lt _ hp
          rw [Nat.mod_eq_of_lt hb_lt]
          have h1 : (p - b) % p = (a * x) % p := by
            dsimp only [b]
            cases hax : (a * x) % p with
            | zero => simp [Nat.mod_self]
            | succ k =>
              have hk : k + 1 < p := by rw [← hax]; exact Nat.mod_lt _ hp
              rw [Nat.mod_eq_of_lt (by omega : p - (k + 1) < p)]
              have : p - (p - (k + 1)) = k + 1 := by omega
              rw [this, Nat.mod_eq_of_lt hk]
          rw [Nat.zero_add, h1]
          calc (d * ((a * x) % p)) % p = (d * (a * x)) % p := Nat.mul_mod_mod _ _ _
            _ = ((d * a) * x) % p := by rw [Nat.mul_assoc]
            _ = (((d * a) % p) * x) % p := (Nat.mod_mul_mod _ _ _).symm
            _ = x % p := by rw [hda, Nat.one_mul]
            _ = x := Nat.mod_eq_of_lt hx_in.1
        rw [h0eq]; exact hx_in.2
      · -- `A'.testBit 1 = true`
        dsimp only [A']; rw [affMap, testBit_setBitsFrom, haInv_eq]
        have h1p : 1 < p := by have := hP.p_ge; omega
        simp only [h1p, ↓reduceIte]
        have h1eq : (d * ((1 + p - b % p) % p)) % p = y := by
          have hb_lt : b < p := Nat.mod_lt _ hp
          rw [Nat.mod_eq_of_lt hb_lt]
          have h1 : (1 + p - b) % p = (1 + (a * x) % p) % p := by
            dsimp only [b]
            cases hax : (a * x) % p with
            | zero => simp [Nat.add_mod_right]
            | succ k =>
              have hk : k + 1 < p := by rw [← hax]; exact Nat.mod_lt _ hp
              rw [Nat.mod_eq_of_lt (by omega : p - (k + 1) < p)]
              have : 1 + p - (p - (k + 1)) = 1 + (k + 1) := by omega
              rw [this]
          rw [h1]
          calc (d * ((1 + (a * x) % p) % p)) % p
              = (d * (1 + (a * x) % p)) % p := Nat.mul_mod_mod _ _ _
            _ = (d + d * ((a * x) % p)) % p := by rw [Nat.mul_add, Nat.mul_one]
            _ = (d % p + (d * ((a * x) % p)) % p) % p := Nat.add_mod _ _ _
            _ = (d % p + (d * (a * x)) % p) % p := by rw [Nat.mul_mod_mod]
            _ = (d + x) % p := by
                have hda1 : (d * (a * x)) % p = x := by
                  calc (d * (a * x)) % p = ((d * a) * x) % p := by rw [Nat.mul_assoc]
                    _ = (((d * a) % p) * x) % p := (Nat.mod_mul_mod _ _ _).symm
                    _ = x % p := by rw [hda, Nat.one_mul]
                    _ = x := Nat.mod_eq_of_lt hx_in.1
                rw [hda1, Nat.mod_eq_of_lt hdp]
            _ = y := by
                have hdy : d + x = y := by omega
                rw [hdy, Nat.mod_eq_of_lt hy_in.1]
        rw [h1eq]; exact hy_in.2

/-- Fast bitmask compatibility check for extending a 3-AP-free set `mask ⊆ [0, nxt)` by `nxt`. -/
def canAddMod (p inv2 mask nxt : Nat) : Bool :=
  (List.range nxt).all (fun a =>
    if !mask.testBit a then true
    else
      let c1 := (2 * nxt + p - a) % p
      let c2 := (2 * a + p - nxt) % p
      let c3 := ((a + nxt) * inv2) % p
      !mask.testBit c1 && !mask.testBit c2 && !mask.testBit c3)

/-- Exhaustive branch-and-bound verifier: returns `true` iff NO 3-AP-free subset of `[0, p)`
    extending `mask` (whose bits lie in `[0, nxt)`) has `≥ rem` elements in `[nxt, p)`. -/
def no3APFreeExt (p inv2 : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, mask, nxt, rem =>
    if rem == 0 then false
    else if p < nxt + rem then true
    else
      let takeOk :=
        if canAddMod p inv2 mask nxt then
          no3APFreeExt p inv2 fuel (mask ||| (1 <<< nxt)) (nxt + 1) (rem - 1)
        else true
      takeOk && no3APFreeExt p inv2 fuel mask (nxt + 1) rem

private theorem not_canAddMod_of_3ap_with {p inv2 mask nxt : Nat}
    (hp : 3 ≤ p) (hinv2 : (2 * inv2) % p = 1) (hnxt : nxt < p)
    {A : Nat} (hsub : ∀ i < nxt, A.testBit i = mask.testBit i)
    (hmask_lt : ∀ i, mask.testBit i = true → i < nxt)
    (hAnxt : A.testBit nxt = true) (hfree : is3APFreeMod p A) :
    canAddMod p inv2 mask nxt = true := by
  unfold canAddMod
  rw [List.all_eq_true]
  intro a ha
  have halt : a < nxt := List.mem_range.mp ha
  cases hma : mask.testBit a with
  | false => simp
  | true =>
    have hAa : A.testBit a = true := by rw [hsub a halt]; exact hma
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases hc1 : mask.testBit ((2 * nxt + p - a) % p) with
      | false => rfl
      | true =>
        exfalso
        let c1 := (2 * nxt + p - a) % p
        have hc1_lt : c1 < nxt := hmask_lt c1 hc1
        have hAc1 : A.testBit c1 = true := by rw [hsub c1 hc1_lt]; exact hc1
        have hap : (a + c1) % p = (2 * nxt) % p := by
          dsimp only [c1]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a + (2 * nxt + p - a) = 2 * nxt + p := by omega
          rw [this, Nat.add_mod_right]
        have hne_ac : a ≠ c1 := by
          intro heq
          have h2eq : (2 * a) % p = (2 * nxt) % p := by
            have h2a : a + a = 2 * a := by omega
            rw [← heq, h2a] at hap; exact hap
          have hmul : (inv2 * (2 * a)) % p = (inv2 * (2 * nxt)) % p := by
            rw [Nat.mul_mod, h2eq, ← Nat.mul_mod]
          have h1 : ∀ z < p, (inv2 * (2 * z)) % p = z := by
            intro z hz
            have hcomm : inv2 * (2 * z) = (2 * inv2) * z := by ac_rfl
            rw [hcomm, Nat.mul_mod, hinv2, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hz]
          rw [h1 a (by omega), h1 nxt hnxt] at hmul; omega
        exact hfree ⟨a, nxt, c1, by omega, hnxt, by omega, by omega, hne_ac, by omega, hap, hAa, hAnxt, hAc1⟩
    · cases hc2 : mask.testBit ((2 * a + p - nxt) % p) with
      | false => rfl
      | true =>
        exfalso
        let c2 := (2 * a + p - nxt) % p
        have hc2_lt : c2 < nxt := hmask_lt c2 hc2
        have hAc2 : A.testBit c2 = true := by rw [hsub c2 hc2_lt]; exact hc2
        have hap : (nxt + c2) % p = (2 * a) % p := by
          dsimp only [c2]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : nxt + (2 * a + p - nxt) = 2 * a + p := by omega
          rw [this, Nat.add_mod_right]
        have hne_ac : a ≠ c2 := by
          intro heq
          have h2eq : (nxt + a) % p = (a + a) % p := by
            have h2a : 2 * a = a + a := by omega
            rw [← heq, h2a] at hap; exact hap
          have hax : nxt + a < p ∨ p ≤ nxt + a := Nat.lt_or_ge _ _
          have haa : a + a < p ∨ p ≤ a + a := Nat.lt_or_ge _ _
          rcases hax with h1 | h1 <;> rcases haa with h2 | h2
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h2eq; omega
          · rw [Nat.mod_eq_of_lt h1, mod_sub_of_ge (by omega) (by omega)] at h2eq; omega
          · rw [mod_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt h2] at h2eq; omega
          · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at h2eq; omega
        exact hfree ⟨nxt, a, c2, hnxt, by omega, by omega, by omega, by omega, hne_ac, hap, hAnxt, hAa, hAc2⟩
    · cases hc3 : mask.testBit (((a + nxt) * inv2) % p) with
      | false => rfl
      | true =>
        exfalso
        let c3 := ((a + nxt) * inv2) % p
        have hc3_lt : c3 < nxt := hmask_lt c3 hc3
        have hAc3 : A.testBit c3 = true := by rw [hsub c3 hc3_lt]; exact hc3
        have hap : (a + nxt) % p = (2 * c3) % p := by
          dsimp only [c3]
          symm
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hcomm : 2 * ((a + nxt) * inv2) = (2 * inv2) * (a + nxt) := by ac_rfl
          rw [hcomm, Nat.mul_mod, hinv2, Nat.one_mul, Nat.mod_mod]
        have hne_ac : a ≠ c3 := by
          intro heq
          have h2eq : (a + nxt) % p = (a + a) % p := by
            have h2a : 2 * a = a + a := by omega
            rw [← heq, h2a] at hap; exact hap
          have hax : a + nxt < p ∨ p ≤ a + nxt := Nat.lt_or_ge _ _
          have haa : a + a < p ∨ p ≤ a + a := Nat.lt_or_ge _ _
          rcases hax with h1 | h1 <;> rcases haa with h2 | h2
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h2eq; omega
          · rw [Nat.mod_eq_of_lt h1, mod_sub_of_ge (by omega) (by omega)] at h2eq; omega
          · rw [mod_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt h2] at h2eq; omega
          · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at h2eq; omega
        exact hfree ⟨a, c3, nxt, by omega, by omega, hnxt, hne_ac, by omega, by omega, hap, hAa, hAc3, hAnxt⟩

private theorem no3APFreeExt_sound (p inv2 : Nat) (hp : 3 ≤ p) (hinv2 : (2 * inv2) % p = 1) :
    ∀ (fuel mask nxt rem : Nat),
      no3APFreeExt p inv2 fuel mask nxt rem = true →
      ∀ (A : Nat), is3APFreeMod p A →
        (∀ i < nxt, A.testBit i = mask.testBit i) →
        (∀ i, mask.testBit i = true → i < nxt) →
        (((List.range p).filter (fun i => decide (nxt ≤ i) && A.testBit i)).length < rem) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [no3APFreeExt] at h
  | succ f ih =>
    intro mask nxt rem hchk A hfree hagree hlt
    unfold no3APFreeExt at hchk
    by_cases hr0 : rem = 0
    · subst hr0; simp at hchk
    · have hr0b : (rem == 0) = false := beq_false_of_ne hr0
      simp only [hr0b, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hoom : p < nxt + rem
      · -- At most `p - nxt < rem` indices in `[nxt, p)`!
        have hsub : ((List.range p).filter (fun i => decide (nxt ≤ i) && A.testBit i)).length ≤
            ((List.range p).filter (fun i => decide (nxt ≤ i))).length := by
          have hle : ∀ L : List Nat, (L.filter (fun i => decide (nxt ≤ i) && A.testBit i)).length ≤
              (L.filter (fun i => decide (nxt ≤ i))).length := by
            intro L; induction L with
            | nil => exact Nat.le_refl 0
            | cons x xs ihL =>
              simp only [List.filter_cons]
              cases decide (nxt ≤ x) <;> cases A.testBit x <;> simp <;> omega
          exact hle (List.range p)
        have hcnt : ((List.range p).filter (fun i => decide (nxt ≤ i))).length = p - nxt := by
          have hgo : ∀ n, ((List.range n).filter (fun i => decide (nxt ≤ i))).length = n - nxt := by
            intro n; induction n with
            | zero => simp
            | succ m ihm =>
              rw [List.range_succ, List.filter_append, List.length_append, ihm]
              by_cases hm : nxt ≤ m <;> simp [hm] <;> omega
          exact hgo p
        omega
      · simp only [hoom, ↓reduceIte, Bool.and_eq_true] at hchk
        have hnxt_lt : nxt < p := by omega
        -- Split count at `i = nxt` vs `i ≥ nxt + 1`!
        have hsplit : ((List.range p).filter (fun i => decide (nxt ≤ i) && A.testBit i)).length =
            (if A.testBit nxt then 1 else 0) +
            ((List.range p).filter (fun i => decide (nxt + 1 ≤ i) && A.testBit i)).length := by
          have hgo : ∀ n, nxt < n →
              ((List.range n).filter (fun i => decide (nxt ≤ i) && A.testBit i)).length =
              (if A.testBit nxt then 1 else 0) +
              ((List.range n).filter (fun i => decide (nxt + 1 ≤ i) && A.testBit i)).length := by
            intro n; induction n with
            | zero => intro h; omega
            | succ m ihm =>
              intro hm
              rw [List.range_succ, List.filter_append, List.length_append,
                  List.filter_append, List.length_append]
              by_cases hmeq : m = nxt
              · subst hmeq
                have h0a : (List.range m).filter (fun i => decide (m ≤ i) && A.testBit i) = [] := by
                  apply List.filter_eq_nil_iff.mpr; intro i hi
                  have := List.mem_range.mp hi; simp [show ¬(m ≤ i) by omega]
                have h0b : (List.range m).filter (fun i => decide (m + 1 ≤ i) && A.testBit i) = [] := by
                  apply List.filter_eq_nil_iff.mpr; intro i hi
                  have := List.mem_range.mp hi; simp [show ¬(m + 1 ≤ i) by omega]
                rw [h0a, h0b]
                cases hAm : A.testBit m <;> simp [hAm, show ¬(m + 1 ≤ m) by omega]
              · have h1 : nxt < m := by omega
                rw [ihm h1]
                have hge1 : nxt ≤ m := by omega
                have hge2 : nxt + 1 ≤ m := by omega
                cases hAm : A.testBit m <;> simp [hAm, hge1, hge2] <;> omega
          exact hgo p hnxt_lt
        rw [hsplit]
        cases hAnxt : A.testBit nxt with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          apply ih mask (nxt + 1) rem hchk.2 A hfree
          · intro i hi
            by_cases hin : i = nxt
            · rw [hin]
              have hmf : mask.testBit nxt = false := by
                cases h : mask.testBit nxt; rfl; exfalso; have := hlt nxt h; omega
              rw [hAnxt, hmf]
            · exact hagree i (by omega)
          · intro i hi; have := hlt i hi; omega
        | true =>
          simp only [↓reduceIte]
          have hcan := not_canAddMod_of_3ap_with hp hinv2 hnxt_lt hagree hlt hAnxt hfree
          have htake := hchk.1
          simp only [hcan, ↓reduceIte] at htake
          have hrec := ih (mask ||| (1 <<< nxt)) (nxt + 1) (rem - 1) htake A hfree
            (by
              intro i hi
              rw [Nat.testBit_or]
              by_cases hin : i = nxt
              · subst hin; rw [hAnxt, Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
              · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.or_false]
                exact hagree i (by omega))
            (by
              intro i hi
              rw [Nat.testBit_or] at hi
              rcases Bool.or_eq_true_iff.mp hi with h1 | h2
              · have := hlt i h1; omega
              · by_cases hin : i = nxt
                · omega
                · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false (by omega)] at h2; cases h2)
          omega

private theorem no3APFreeExt_Z23_checked : no3APFreeExt 23 12 30 3 2 5 = true := by decide

/-- **EXACT KERNEL-CHECKED `r_3(Z/23Z) = 6`:**
    (1) Witness `{0, 1, 3, 4, 9, 10}` (`mask = 1563`) is a 3-AP-free 6-subset of `Z/23Z`, AND
    (2) Every 3-AP-free subset of `Z/23Z` has size `≤ 6`! -/
theorem exact_r3_Z23_eq_6 :
    (isSubP 23 witness_Z23_6 ∧ is3APFreeMod 23 witness_Z23_6 ∧ popcountP 23 witness_Z23_6 = 6) ∧
    (∀ A : Nat, is3APFreeMod 23 A → popcountP 23 A ≤ 6) := by
  refine ⟨⟨isSubP_of_isSubPB (by decide), is3APFreeMod_of_has3APModB_false (by decide), by decide⟩, ?_⟩
  intro A hfree
  by_cases hlt2 : popcountP 23 A < 2
  · omega
  · obtain ⟨A', _, hfree', hpop', h0, h1⟩ := exists_affMap_01 primeInv_Z23 hfree (by omega)
    have hrem := no3APFreeExt_sound 23 12 (by decide) (by decide) 30 3 2 5
      no3APFreeExt_Z23_checked A' hfree'
      (by
        intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [h0]; rfl
        · rw [h1]; rfl)
      (by
        intro i hi
        by_cases h : i < 2
        · exact h
        · exfalso
          have h3 : (3 : Nat) = 1 ||| (1 <<< 1) := rfl
          have : (3 : Nat).testBit i = false := by
            have hlt : 3 < 2 ^ i := by
              have h22 : 4 ≤ 2 ^ i := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
              omega
            exact Nat.testBit_lt_two_pow hlt
          rw [this] at hi; cases hi)
    -- Split `popcountP 23 A'` into `{0, 1}` + `[2, 23)`!
    have hsp : popcountP 23 A' = 2 + ((List.range 23).filter (fun i => decide (2 ≤ i) && A'.testBit i)).length := by
      unfold popcountP
      have hr : List.range 23 = 0 :: 1 :: (List.range 21).map (fun k => k + 2) := by decide
      rw [hr]
      simp only [List.filter_cons, h0, h1, ↓reduceIte, List.length_cons]
      have hf : ((List.range 21).map (fun k => k + 2)).filter (fun i => A'.testBit i) =
          ((List.range 21).map (fun k => k + 2)).filter (fun i => decide (2 ≤ i) && A'.testBit i) := by
        apply List.filter_congr; intro i hi
        rcases List.mem_map.mp hi with ⟨k, _, rfl⟩
        simp
      rw [hf]
      have h0f : (decide (2 ≤ 0) && true) = false := rfl
      have h1f : (decide (2 ≤ 1) && true) = false := rfl
      simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte]
      omega
    omega

/-! ## Section 3. Pure-`Int` Symmetric Matrix Cholesky+SDD & Congruence Soundness -/

/-- Exact integer check that a symmetric `n × n` matrix `M` satisfies `S^2 * M = Q^T Q + R`
    with `R` diagonally dominant (`∑_{j≠i} |R_{ij}| ≤ R_{ii}` for every `0 ≤ i < n`). -/
def checkSymmMatPSD (S : Int) (M : List (List Int)) (qCols : List (List Int)) : Bool :=
  let n := M.length
  let S2 := S * S
  (List.range n).all (fun i =>
    let rowI := M.getD i []
    let qi := qCols.getD i []
    let rii := S2 * rowI.getD i 0 - dotList qi qi
    let offSum := sumList (List.range n) (fun j =>
      if j == i then 0 else
        let qj := qCols.getD j []
        let rij := S2 * rowI.getD j 0 - dotList qi qj
        if rij < 0 then -rij else rij)
    decide (offSum ≤ rii))

private theorem dotList_symm_loc : ∀ (a b : List Int), dotList a b = dotList b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [dotList, Int.mul_comm x y, dotList_symm_loc xs ys]

private theorem dotList_eq_sum_loc (K : Nat) (a b : List Int) (ha : a.length ≤ K) (hb : b.length ≤ K) :
    dotList a b = sumList (List.range K) (fun k => a.getD k 0 * b.getD k 0) := by
  induction K generalizing a b with
  | zero => cases a <;> cases b <;> simp at ha hb <;> rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, sumList_cons, sumList_map]
    cases a with
    | nil => simp only [dotList, List.getD_nil, Int.zero_mul, Int.zero_add]; exact (sumList_zero _).symm
    | cons x xs =>
      cases b with
      | nil => simp only [dotList, List.getD_nil, Int.mul_zero, Int.zero_add]; exact (sumList_zero _).symm
      | cons y ys =>
        simp only [dotList, List.getD_cons_zero, List.getD_cons_succ]
        simp only [List.length_cons] at ha hb
        rw [ih xs ys (by omega) (by omega)]

private theorem int_sq_nn (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg h1 h1
    rwa [Int.neg_mul_neg] at h2

/-- General pure-`Int` Gershgorin / Diagonal Dominance PSD Theorem:
    any symmetric integer matrix `R` on `0..n-1` satisfying `∑_{j≠i} |R i j| ≤ R i i`
    for all `i < n` is unconditionally PSD (`∀ u, 0 ≤ ∑_i ∑_j u i * u j * R i j`)! -/
theorem symm_diag_dom_psd (n : Nat) (R : Nat → Nat → Int)
    (hRsymm : ∀ i < n, ∀ j < n, R i j = R j i)
    (hdom : ∀ i < n, sumList (List.range n) (fun j => if j == i then 0 else if R i j < 0 then -R i j else R i j) ≤ R i i) :
    ∀ u : Nat → Int, 0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
  intro u
  let absR : Nat → Nat → Int := fun i j => if R i j < 0 then -R i j else R i j
  let sgnR : Nat → Nat → Int := fun i j => if R i j < 0 then -1 else 1
  have hpair_id : ∀ i j,
      absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)) =
      absR i j * (u i * u i) + absR i j * (u j * u j) + 2 * (u i * u j * R i j) := by
    intro i j; dsimp only [absR, sgnR]; split
    · simp only [Int.neg_mul, Int.one_mul, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_neg]
      have h1 : R i j * (u i * u j) = u i * u j * R i j := Int.mul_comm _ _
      have h2 : R i j * (u j * u i) = u i * u j * R i j := by rw [Int.mul_comm (u j) (u i), Int.mul_comm]
      omega
    · simp only [Int.one_mul, Int.mul_add, Int.add_mul]
      have h1 : R i j * (u i * u j) = u i * u j * R i j := Int.mul_comm _ _
      have h2 : R i j * (u j * u i) = u i * u j * R i j := by rw [Int.mul_comm (u j) (u i), Int.mul_comm]
      omega
  have hsum_sq : 0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      if j == i then 0 else absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)))) := by
    apply sumList_nonneg; intro i _; apply sumList_nonneg; intro j _
    split; · exact Int.le_refl 0
    · exact Int.mul_nonneg (by dsimp only [absR]; split <;> omega) (int_sq_nn _)
  have hdiag_nn : 0 ≤ sumList (List.range n) (fun i =>
      2 * ((R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i))) := by
    apply sumList_nonneg; intro i hi
    have hd := hdom i (List.mem_range.mp hi)
    have h1 := Int.mul_nonneg (by dsimp only [absR]; omega : 0 ≤ R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) (int_sq_nn (u i))
    omega
  have hexp1 : sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
        if j == i then 0 else absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)))) =
      sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) +
      sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u j * u j))) +
      2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else u i * u j * R i j)) := by
    have hA : ∀ i j, (if j == i then (0 : Int) else absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j))) =
        (if j == i then 0 else absR i j * (u i * u i)) +
        (if j == i then 0 else absR i j * (u j * u j)) +
        (if j == i then 0 else 2 * (u i * u j * R i j)) := by
      intro i j; by_cases hji : (j == i) = true
      · simp [hji]
      · simp [hji, hpair_id]
    have hB : ∀ i, sumList (List.range n) (fun j => if j == i then 0 else 2 * (u i * u j * R i j)) =
        2 * sumList (List.range n) (fun j => if j == i then 0 else u i * u j * R i j) := by
      intro i; rw [← sumList_mul_left]; apply sumList_congr; intro j _; split <;> omega
    simp only [hA, sumList_add, hB, sumList_mul_left]
  have hsym_abs : sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u j * u j))) =
      sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) := by
    rw [sumList_swap]
    apply sumList_congr; intro j hj; apply sumList_congr; intro i hi
    have heq_b : (j == i) = (i == j) := by
      by_cases h : j = i
      · subst h; simp
      · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    have habs_s : absR i j = absR j i := by
      dsimp only [absR]; rw [hRsymm i (List.mem_range.mp hi) j (List.mem_range.mp hj)]
    rw [heq_b, habs_s]
  have hcomb : ∀ i,
      2 * ((R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i)) +
      2 * sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i)) =
      2 * (u i * u i * R i i) := by
    intro i
    have hfac : sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i)) =
        (sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i) := by
      rw [← sumList_mul_right]; apply sumList_congr; intro j _; split <;> simp
    rw [hfac, Int.sub_mul]
    have hcm : R i i * (u i * u i) = u i * u i * R i i := Int.mul_comm _ _
    omega
  have hdiag_off : ∀ i ∈ List.range n,
      u i * u i * R i i + sumList (List.range n) (fun j => if j == i then 0 else u i * u j * R i j) =
      sumList (List.range n) (fun j => u i * u j * R i j) := by
    intro i hi
    have hi' : i < n := List.mem_range.mp hi
    have hdelta : ∀ k : Nat, i < k →
        sumList (List.range k) (fun j => u i * u j * R i j) =
        u i * u i * R i i + sumList (List.range k) (fun j => if j == i then 0 else u i * u j * R i j) := by
      intro k; induction k with
      | zero => intro h; omega
      | succ m ih =>
        intro hlt
        rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero,
            sumList_append, sumList_cons, sumList_nil, Int.add_zero]
        by_cases hmi : m = i
        · subst hmi
          have hsame : sumList (List.range m) (fun j => u m * u j * R m j) =
              sumList (List.range m) (fun j => if j == m then 0 else u m * u j * R m j) := by
            apply sumList_congr; intro j hj
            have : j < m := List.mem_range.mp hj
            simp [beq_false_of_ne (show j ≠ m by omega)]
          simp [hsame]; omega
        · have hne : (m == i) = false := beq_false_of_ne hmi
          rw [ih (by omega), hne]; simp; omega
    exact (hdelta n hi').symm
  have h2id :
      sumList (List.range n) (fun i =>
        2 * ((R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i))) +
      sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
        if j == i then 0 else absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)))) =
      2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
    rw [hexp1, hsym_abs]
    have hstep : sumList (List.range n) (fun i =>
          2 * ((R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i))) +
        (sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) +
         sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i)))) =
        2 * sumList (List.range n) (fun i => u i * u i * R i i) := by
      have h2a : sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) +
          sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) =
          sumList (List.range n) (fun i => 2 * sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) := by
        rw [← sumList_add]; apply sumList_congr; intro i _; omega
      rw [h2a, ← sumList_add, ← sumList_mul_left]
      apply sumList_congr; intro i _; exact hcomb i
    have htot : 2 * sumList (List.range n) (fun i => u i * u i * R i i) +
        2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else u i * u j * R i j)) =
        2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
      rw [← Int.mul_add, ← sumList_add]
      congr 1; exact sumList_congr hdiag_off
    omega
  omega

/-- **PURE-`Int` CHOLESKY + GERSHGORIN PSD SOUNDNESS THEOREM:**
    If `M` is symmetric and `checkSymmMatPSD S M qCols = true` (`S > 0`), then `M ⪰ 0`! -/
theorem checkSymmMatPSD_sound (S : Int) (M : List (List Int)) (qCols : List (List Int))
    (hS : 0 < S)
    (hsym : ∀ i < M.length, ∀ j < M.length, (M.getD i []).getD j 0 = (M.getD j []).getD i 0)
    (hqlen : ∀ i < M.length, (qCols.getD i []).length ≤ M.length)
    (hchk : checkSymmMatPSD S M qCols = true) :
    ∀ u : Nat → Int,
      0 ≤ sumList (List.range M.length) (fun i =>
        sumList (List.range M.length) (fun j => u i * u j * (M.getD i []).getD j 0)) := by
  intro u
  let n := M.length
  let S2 := S * S
  let R : Nat → Nat → Int := fun i j =>
    S2 * (M.getD i []).getD j 0 - dotList (qCols.getD i []) (qCols.getD j [])
  have hQ_nn : 0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * dotList (qCols.getD i []) (qCols.getD j []))) := by
    have hQ : sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
        u i * u j * dotList (qCols.getD i []) (qCols.getD j []))) =
        sumList (List.range n) (fun k =>
          (sumList (List.range n) (fun i => u i * (qCols.getD i []).getD k 0)) *
          (sumList (List.range n) (fun j => u j * (qCols.getD j []).getD k 0))) := by
      have h1 : ∀ i ∈ List.range n,
          sumList (List.range n) (fun j => u i * u j * dotList (qCols.getD i []) (qCols.getD j [])) =
          sumList (List.range n) (fun k => sumList (List.range n) (fun j =>
            (u i * (qCols.getD i []).getD k 0) * (u j * (qCols.getD j []).getD k 0))) := by
        intro i hi
        have h2 : ∀ j ∈ List.range n,
            u i * u j * dotList (qCols.getD i []) (qCols.getD j []) =
            sumList (List.range n) (fun k => (u i * (qCols.getD i []).getD k 0) * (u j * (qCols.getD j []).getD k 0)) := by
          intro j hj
          rw [dotList_eq_sum_loc n _ _ (hqlen i (List.mem_range.mp hi)) (hqlen j (List.mem_range.mp hj)), ← sumList_mul_left]
          apply sumList_congr; intro k _; ac_rfl
        rw [sumList_congr h2, sumList_swap]
      rw [sumList_congr h1, sumList_swap]
      apply sumList_congr; intro k _
      have h3 : ∀ i ∈ List.range n,
          sumList (List.range n) (fun j => (u i * (qCols.getD i []).getD k 0) * (u j * (qCols.getD j []).getD k 0)) =
          (u i * (qCols.getD i []).getD k 0) * sumList (List.range n) (fun j => u j * (qCols.getD j []).getD k 0) :=
        fun i _ => sumList_mul_left _ _ _
      rw [sumList_congr h3, sumList_mul_right]
    rw [hQ]; apply sumList_nonneg; intro k _; exact int_sq_nn _
  have hR_nn : 0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
    apply symm_diag_dom_psd n R
    · intro i hi j hj; dsimp only [R]; rw [hsym i hi j hj, dotList_symm_loc]
    · intro i hi
      unfold checkSymmMatPSD at hchk
      exact of_decide_eq_true ((List.all_eq_true.mp hchk) i (List.mem_range.mpr hi))
  have hdecomp : S2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * (M.getD i []).getD j 0)) =
      sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
        u i * u j * dotList (qCols.getD i []) (qCols.getD j []))) +
      sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
    rw [← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro i _
    rw [← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro j _
    dsimp only [R]; rw [Int.mul_sub]
    have hm1 : S2 * (u i * u j * (M.getD i []).getD j 0) = u i * u j * (S2 * (M.getD i []).getD j 0) := by ac_rfl
    omega
  have hmul_nn : 0 ≤ S2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * (M.getD i []).getD j 0)) := by rw [hdecomp]; omega
  have hS2pos : 0 < S2 := Int.mul_pos hS hS
  have h0 : S2 * 0 ≤ S2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * (M.getD i []).getD j 0)) := by rw [Int.mul_zero]; exact hmul_nn
  exact Int.le_of_mul_le_mul_left h0 hS2pos

/-- **PURE-`Int` SYMMETRIC CONGRUENCE SDD SOUNDNESS THEOREM:**
    If `G = R M R^T` (`G a b = ∑_i ∑_j R a i * M i j * R b j`) is symmetric and diagonally
    dominant on `0..n-1`, then for every integer vector `v`, `(R^T v)^T M (R^T v) = v^T G v ≥ 0`!
    This formalizes the exact mathematical soundness of our 4-language `1,795 × 1,795`
    23-circulant integer congruence certificate `G = R M_schur R^T` at `p = 23`! -/
theorem symm_congruence_sdd_sound (n : Nat) (M R : Nat → Nat → Int)
    (hMsym : ∀ i < n, ∀ j < n, M i j = M j i)
    (hdom : ∀ a < n,
      let G := fun x y => sumList (List.range n) (fun i => sumList (List.range n) (fun j => R x i * M i j * R y j))
      sumList (List.range n) (fun b => if b == a then 0 else if G a b < 0 then -G a b else G a b) ≤ G a a) :
    ∀ v : Nat → Int,
      let u : Nat → Int := fun i => sumList (List.range n) (fun a => R a i * v a)
      0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * M i j)) := by
  intro v u
  let G : Nat → Nat → Int := fun a b =>
    sumList (List.range n) (fun i => sumList (List.range n) (fun j => R a i * M i j * R b j))
  have hGsym : ∀ a < n, ∀ b < n, G a b = G b a := by
    intro a _ b _; dsimp only [G]; rw [sumList_swap]
    apply sumList_congr; intro i hi; apply sumList_congr; intro j hj
    rw [hMsym j (List.mem_range.mp hj) i (List.mem_range.mp hi)]; ac_rfl
  have hG_nn := symm_diag_dom_psd n G hGsym hdom v
  have heq : sumList (List.range n) (fun a => sumList (List.range n) (fun b => v a * v b * G a b)) =
      sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * M i j)) := by
    -- Expand both sides into the 4-fold sum `∑_{a,b,i,j} v a * v b * R a i * R b j * M i j`!
    have hL : sumList (List.range n) (fun a => sumList (List.range n) (fun b => v a * v b * G a b)) =
        sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
          sumList (List.range n) (fun a => sumList (List.range n) (fun b =>
            (R a i * v a) * (R b j * v b) * M i j)))) := by
      have h1 : ∀ a ∈ List.range n,
          sumList (List.range n) (fun b => v a * v b * G a b) =
          sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
            sumList (List.range n) (fun b => (R a i * v a) * (R b j * v b) * M i j))) := by
        intro a _
        have h2 : ∀ b ∈ List.range n,
            v a * v b * G a b =
            sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
              (R a i * v a) * (R b j * v b) * M i j)) := by
          intro b _; dsimp only [G]
          rw [← sumList_mul_left]; apply sumList_congr; intro i _
          rw [← sumList_mul_left]; apply sumList_congr; intro j _; ac_rfl
        rw [sumList_congr h2, sumList_swap]
        apply sumList_congr; intro i _; rw [sumList_swap]
      rw [sumList_congr h1, sumList_swap]
      apply sumList_congr; intro i _; rw [sumList_swap]
    rw [hL]
    apply sumList_congr; intro i _; apply sumList_congr; intro j _
    dsimp only [u]
    rw [← sumList_mul_right, ← sumList_mul_right]
    apply sumList_congr; intro a _
    rw [Int.mul_assoc (R a i * v a), ← sumList_mul_right, ← sumList_mul_left]
    apply sumList_congr; intro b _; ac_rfl
  rw [← heq]; exact hG_nn

end Lasserre3CyclicPhase
