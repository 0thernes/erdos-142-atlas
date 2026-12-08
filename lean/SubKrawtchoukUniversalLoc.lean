-- SPDX-License-Identifier: Apache-2.0
import KrawtchoukLocalizingHypergraphs
import HigherOrderLasserreBarrier

/-!
# Universal Sub-Krawtchouk Full-Localizing Lasserre / Degree-`2t` Sum-of-Squares Linear Blindness
  Across ALL Orders `t ≥ 2`, ALL Uniformities `k ≥ t + 2`, and ALL Bounded-Pair-Codegree Hypergraphs

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Breakthrough Beyond the Krawtchouk Critical Boundary `k = 2t`
In `LasserreLocalizingExact.lean` and `KrawtchoukLocalizingHypergraphs.lean`, full localizing
Lasserre barriers `L_t^{\mathrm{loc}+}(H_k(N))` stopped at the critical boundary `k = 2t`,
because for `k ≥ 2t` every localizing matrix query `I ∪ J ∪ {u}` (`|I|, |J| ≤ t - 1`) has
size `≤ 2t - 1 < k`, so forbidden hyperedges never enter the localizing matrices.

This module **shatters the `k = 2t` wall** across ALL Lasserre orders `t ≥ 2` and ALL
uniformities **`k ≥ t + 2`** (where hyperedges genuinely intersect the Order-`(t - 1)` localizing
matrices!) via two elementary structural discoveries:
1. **The One-Line Krawtchouk Shift Identity (`krawtchouk_shift_localizing_slack`)**:
   $$(k - 1)\Bigl((k - 1) - \sum_{u \in P} x_u\Bigr) = \mathbf{1} + \sum_{w \in P} \Bigl((k - 2) - \sum_{u \in P \setminus \{w\}} x_u\Bigr).$$
   Since every deleted `(k - 1)`-subset `P \ {w}` has size `k - 1 ≥ t + 1 > t`, the exact
   Krawtchouk–Lasserre theorem (`LasserreLocalizingExact.localizing_bernoulli_psd_all_N`)
   immediately certifies every summand PSD for `q ≥ k - 1`, leaving a full unattenuated
   Order-`(t - 1)` Bernoulli diagonal `q^2 ∑_{A ∈ R_{t-1}} (q - 1)^{|A|} U_A^2`!
2. **Shifted Order-`(t - 1)` Möbius Support Cancellation (`deltaShiftInt_eq_zero_of_unhit`, `deltaShiftInt_nonzero_subset_neighborPool`)**:
   In the exact integer Order-`(t - 1)` Möbius basis `U_A`, the shifted hyperedge perturbation
   `Δ_u(A, B)` vanishes identically unless every `y ∈ B \ (A ∪ {u})` participates in a hyperedge
   `E ⊆ A ∪ B ∪ {u}`. Because `|E| = k ≥ t + 2` and `|B| ≤ t - 1`, `|E \ B| ≥ 3 ≥ 2`, pinning
   every nonzero column `B` inside `neighborPool H (insertSorted u A)` with `N`-independent
   row degree `≤ (t + t^2 Δ₂ k + 1)^{t - 1}` and exponent margin `2k - s ≥ 6`!

## Headline Machine-Checked Theorems
1. **`hypergraph_subkrawtchouk_loc_barrier`**:
   For EVERY `t ≥ 2`, EVERY `k ≥ t + 2`, EVERY pair-codegree `Δ₂`, EVERY `N : Nat`, and
   EVERY `k`-uniform hypergraph `E` backed by `BoundedCodegreeHypergraph k Δ₂ badB`:
   `L_t^{\mathrm{loc}+}(E) ≥ N / universalLocDenom t k Δ₂`
   (simultaneously certifying `FeasibleHyperLocLasserre k t N E`: `M_t(μ) ⪰ 0`, `μ ≥ 0`,
   `μ(e-superset) = 0`, AND `M_{t-1}((k - 1 - ∑_{u ∈ e} x_u) · μ) ⪰ 0` for EVERY `e ∈ E`).
2. **`lasserre_loc_linear_blindness_all_k_ge_t_plus_2`**:
   For EVERY `t ≥ 2`, EVERY `k ≥ t + 2`, and EVERY `N : Nat`:
   `L_t^{\mathrm{loc}+}(H_k(N)) ≥ N / universalLocDenom t k (k * (k - 1) / 2)`.
3. **Concrete Sub-Krawtchouk Corollaries**:
   - `lasserre3_H5_loc_barrier_all_N`: Degree-6 Full-Localizing SoS on 5-APs (`k = 5 < 6 = 2t`),
   - `lasserre4_H6_loc_barrier_all_N`: Degree-8 Full-Localizing SoS on 6-APs (`k = 6 < 8 = 2t`),
   - `lasserre5_H7_loc_barrier_all_N`: Degree-10 Full-Localizing SoS on 7-APs (`k = 7 < 10 = 2t`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SubKrawtchoukUniversalLoc

open HigherOrderLasserreBarrier

/-! ## Section 1. Exact Bridge Between `LasserreLocalizingExact` and `HigherOrderLasserreBarrier` -/

theorem strictInc_iff_pairwise : ∀ L : List Nat, LasserreLocalizingExact.StrictInc L ↔ L.Pairwise (· < ·)
  | [] => ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | [a] => ⟨fun _ => List.pairwise_singleton _ _, fun _ => trivial⟩
  | a :: b :: xs => by
    constructor
    · intro ⟨hab, hrest⟩
      have hp := (strictInc_iff_pairwise (b :: xs)).mp hrest
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨?_, List.pairwise_cons.mpr hp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hab
      · exact Nat.lt_trans hab (hp.1 z hzs)
    · intro hp
      rw [List.pairwise_cons] at hp
      exact ⟨hp.1 b (List.mem_cons_self ..), (strictInc_iff_pairwise (b :: xs)).mpr hp.2⟩

theorem sumList_LLE_eq {α : Type} (L : List α) (f : α → Int) :
    LasserreLocalizingExact.sumList L f = sumList L f := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [LasserreLocalizingExact.sumList, sumList, ih]

theorem sumList_nodup_perm {α : Type} [DecidableEq α] {L₁ L₂ : List α}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) (f : α → Int) :
    sumList L₁ f = sumList L₂ f := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y _ => exact nomatch ((hiff y).mpr (List.mem_cons_self ..))
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ L₂ := (hiff a).mp (List.mem_cons_self ..)
    have herase : ∀ (Z : List α), a ∈ Z → sumList Z f = f a + sumList (Z.erase a) f := by
      intro Z haZ
      induction Z with
      | nil => nomatch haZ
      | cons b bs ihZ =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head, sumList]
        · have ha_bs : a ∈ bs := by
            rcases List.mem_cons.mp haZ with rfl | h
            · exact absurd rfl hba
            · exact h
          have hne : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumList]
          rw [ihZ ha_bs]; omega
    rw [sumList_cons, herase L₂ ha2]
    congr 1
    apply ih h1.2 (h2.erase a)
    intro z
    have hmemE : z ∈ L₂.erase a ↔ z ∈ L₂ ∧ z ≠ a := by
      constructor
      · intro hz
        have hne : z ≠ a := fun h => by subst h; exact List.Nodup.not_mem_erase h2 hz
        exact ⟨List.mem_of_mem_erase hz, hne⟩
      · rintro ⟨hz2, hne⟩; exact (List.mem_erase_of_ne hne).mpr hz2
    rw [hmemE, ← hiff z, List.mem_cons]
    exact ⟨fun hz => ⟨Or.inr hz, fun h => h1.1 (h ▸ hz)⟩,
           fun ⟨h, hne⟩ => by rcases h with rfl | hz; exact absurd rfl hne; exact hz⟩

theorem setUnion_eq_unionSorted {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    LasserreLocalizingExact.setUnion A B = unionSorted A B := by
  have hAsi := (strictInc_iff_pairwise A).mpr hA
  have hBsi := (strictInc_iff_pairwise B).mpr hB
  apply eq_of_pairwise_lt_mem_iff
    ((strictInc_iff_pairwise _).mp (LasserreLocalizingExact.strictInc_setUnion hAsi hBsi))
    (unionSorted_pairwise hA hB)
  intro x
  rw [LasserreLocalizingExact.mem_setUnion hAsi hBsi, mem_unionSorted]

theorem setUnion_singleton_eq_insertSorted {A : List Nat} (hA : A.Pairwise (· < ·)) (u : Nat) :
    LasserreLocalizingExact.setUnion A [u] = insertSorted u A := by
  have hAsi := (strictInc_iff_pairwise A).mpr hA
  have husi : LasserreLocalizingExact.StrictInc [u] := trivial
  apply eq_of_pairwise_lt_mem_iff
    ((strictInc_iff_pairwise _).mp (LasserreLocalizingExact.strictInc_setUnion hAsi husi))
    (insertSorted_pairwise hA)
  intro x
  rw [LasserreLocalizingExact.mem_setUnion hAsi husi, mem_insertSorted, List.mem_singleton, or_comm]

theorem mem_rowsUpTo_iff_mem_allSubsetsUpTo (N r : Nat) (S : List Nat) :
    S ∈ LasserreLocalizingExact.rowsUpTo N r ↔ S ∈ allSubsetsUpTo N r := by
  rw [LasserreLocalizingExact.mem_rowsUpTo_iff, mem_allSubsetsUpTo]
  unfold IsCanonSet
  rw [strictInc_iff_pairwise]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem quadMoment_eq_quadLasserre (N r : Nat) (μ : List Nat → Int) (v : List Nat → Int) :
    LasserreLocalizingExact.quadMoment N r μ v = quadLasserre N r μ v := by
  unfold LasserreLocalizingExact.quadMoment quadLasserre
  rw [sumList_LLE_eq]
  have houter : sumList (LasserreLocalizingExact.rowsUpTo N r)
      (fun I => LasserreLocalizingExact.sumList (LasserreLocalizingExact.rowsUpTo N r)
        (fun J => v I * v J * μ (LasserreLocalizingExact.setUnion I J))) =
      sumList (allSubsetsUpTo N r)
      (fun I => LasserreLocalizingExact.sumList (LasserreLocalizingExact.rowsUpTo N r)
        (fun J => v I * v J * μ (LasserreLocalizingExact.setUnion I J))) :=
    sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N r) (allSubsetsUpTo_nodup N r)
      (mem_rowsUpTo_iff_mem_allSubsetsUpTo N r) _
  rw [houter]
  apply sumList_congr; intro I hI
  rw [sumList_LLE_eq]
  have hinner := sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N r) (allSubsetsUpTo_nodup N r)
    (mem_rowsUpTo_iff_mem_allSubsetsUpTo N r) (fun J => v I * v J * μ (LasserreLocalizingExact.setUnion I J))
  rw [hinner]
  apply sumList_congr; intro J hJ
  obtain ⟨hIc, _⟩ := mem_allSubsetsUpTo.mp hI
  obtain ⟨hJc, _⟩ := mem_allSubsetsUpTo.mp hJ
  rw [setUnion_eq_unionSorted hIc.1 hJc.1]

theorem sumObj_LLE_eq_sumObjLasserre (N : Nat) (μ : List Nat → Int) :
    LasserreLocalizingExact.sumObj N μ = sumObjLasserre N μ := by
  unfold LasserreLocalizingExact.sumObj sumObjLasserre
  rw [LasserreLocalizingExact.sumRange_eq_sumList_range, sumList_LLE_eq]
  rfl

private theorem one_pow_int : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Int.pow_succ, one_pow_int n]; rfl

theorem bernoulliMoment_one_eq (t : Nat) (q : Int) (badB : List Nat → Bool) (S : List Nat) :
    bernoulliMoment t 1 q badB S = if badB S then 0 else LasserreLocalizingExact.muBern 1 q t S := by
  unfold bernoulliMoment LasserreLocalizingExact.muBern
  rfl

theorem sumList_erase_eq {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {w : α} (hw : w ∈ L)
    (f : α → Int) :
    sumList (L.erase w) f = sumList L f - f w := by
  induction L with
  | nil => nomatch hw
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxw : x = w
    · subst hxw; simp [List.erase_cons_head, sumList]; omega
    · have hw' : w ∈ xs := by
        rcases List.mem_cons.mp hw with rfl | h
        · exact absurd rfl hxw
        · exact h
      have hne : (x == w) = false := beq_false_of_ne hxw
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumList]
      rw [ih hnd.2 hw']; omega

/-! ## Section 2. The One-Line Krawtchouk-Shift Lower Bound on `quadLocalizing (muBern 1 q t)` -/

/-- **KRAWTCHOUK-SHIFT LOCALIZING SLACK THEOREM**:
    For EVERY `t ≥ 2`, `k ≥ t + 2`, strictly increasing `k`-subset `P ⊆ [0, N)`, and `q ≥ k`:
      `((k : Int) - 1) * quadLocalizing k t N P (muBern 1 q t) v ≥ q^2 * ∑_{A ∈ R_{t-1}} (q - 1)^|A| * U_A^2`. -/
theorem krawtchouk_shift_localizing_slack {k t N : Nat} (ht : 2 ≤ t) (hkt : t + 2 ≤ k)
    {P : List Nat} (hPsi : LasserreLocalizingExact.StrictInc P) (hPlen : P.length = k)
    (hPlt : ∀ u ∈ P, u < N) {q : Int} (hq : (k : Int) ≤ q) (v : List Nat → Int) :
    q ^ 2 * sumList (allSubsetsUpTo N (t - 1)) (fun A =>
      (q - 1) ^ A.length * (mobiusU N (t - 1) 1 q v A * mobiusU N (t - 1) 1 q v A)) ≤
    ((k : Int) - 1) * LasserreLocalizingExact.quadLocalizing k t N P (LasserreLocalizingExact.muBern 1 q t) v := by
  have hPp : P.Pairwise (· < ·) := (strictInc_iff_pairwise P).mp hPsi
  have hPnd : P.Nodup := pairwise_lt_nodup hPp
  -- Pointwise identity: `(k - 1) * ((k - 1) μ(U) - ∑_{u ∈ P} μ(U ∪ {u})) = μ(U) + ∑_{w ∈ P} ((k - 2) μ(U) - ∑_{u ∈ P.erase w} μ(U ∪ {u}))`.
  have hpt : ∀ (μ : List Nat → Int) (U : List Nat),
      ((k : Int) - 1) * (((k : Int) - 1) * μ U - sumList P (fun u => μ (LasserreLocalizingExact.setUnion U [u]))) =
      μ U + sumList P (fun w =>
        (((k - 1 : Nat) : Int) - 1) * μ U -
          sumList (P.erase w) (fun u => μ (LasserreLocalizingExact.setUnion U [u]))) := by
    intro μ U
    let g : Nat → Int := fun u => μ (LasserreLocalizingExact.setUnion U [u])
    have hsum_er : sumList P (fun w => sumList (P.erase w) g) = ((k : Int) - 1) * sumList P g := by
      rw [sumList_congr (fun w hw => sumList_erase_eq hPnd hw g), sumList_sub, sumList_const, hPlen]
      grind
    have hsum_c : sumList P (fun _ => (((k - 1 : Nat) : Int) - 1) * μ U) =
        (k : Int) * (((k : Int) - 2) * μ U) := by
      rw [sumList_const, hPlen]
      have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
      rw [hk1]; grind
    rw [sumList_sub, hsum_c, hsum_er]
    grind
  -- Sum the pointwise identity over `I, J ∈ rowsUpTo N (t - 1)`:
  have hdecomp :
      ((k : Int) - 1) * LasserreLocalizingExact.quadLocalizing k t N P (LasserreLocalizingExact.muBern 1 q t) v =
      LasserreLocalizingExact.quadMoment N (t - 1) (LasserreLocalizingExact.muBern 1 q t) v +
      sumList P (fun w =>
        LasserreLocalizingExact.quadLocalizing (k - 1) t N (P.erase w) (LasserreLocalizingExact.muBern 1 q t) v) := by
    unfold LasserreLocalizingExact.quadLocalizing LasserreLocalizingExact.quadMoment
    simp only [sumList_LLE_eq]
    rw [← sumList_mul_left]
    have hstep1 : sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun I =>
        ((k : Int) - 1) * sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun J =>
          v I * v J * (((k : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
            sumList P (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u]))))) =
        sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun I =>
          sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun J =>
            v I * v J * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) +
            sumList P (fun w => v I * v J *
              ((((k - 1 : Nat) : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
                sumList (P.erase w) (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))))) := by
      apply sumList_congr; intro I _
      rw [← sumList_mul_left]
      apply sumList_congr; intro J _
      have h1 := hpt (LasserreLocalizingExact.muBern 1 q t) (LasserreLocalizingExact.setUnion I J)
      calc ((k : Int) - 1) * (v I * v J * (((k : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
              sumList P (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u]))))
          = v I * v J * (((k : Int) - 1) * (((k : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
              sumList P (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))) := by ac_rfl
        _ = v I * v J * (LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) +
              sumList P (fun w => (((k - 1 : Nat) : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
                sumList (P.erase w) (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))) := by rw [h1]
        _ = v I * v J * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) +
              sumList P (fun w => v I * v J * ((((k - 1 : Nat) : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
                sumList (P.erase w) (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))) := by
              rw [Int.mul_add, ← sumList_mul_left]
    rw [hstep1]
    have hsplit : sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun I =>
        sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun J =>
          v I * v J * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) +
          sumList P (fun w => v I * v J *
            ((((k - 1 : Nat) : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
              sumList (P.erase w) (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))))) =
        sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun I =>
          sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun J =>
            v I * v J * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J))) +
        sumList P (fun w => sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun I =>
          sumList (LasserreLocalizingExact.rowsUpTo N (t - 1)) (fun J =>
            v I * v J * ((((k - 1 : Nat) : Int) - 1) * LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion I J) -
              sumList (P.erase w) (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))))) := by
      rw [sumList_congr (fun I _ => sumList_add _ _ _), sumList_add]
      congr 1
      rw [sumList_congr (fun I _ => sumList_swap _ P _), sumList_swap]
    exact hsplit
  -- Each erased localizing term is `≥ 0` by `LasserreLocalizingExact.localizing_bernoulli_psd_all_N`!
  have hsum_nn : 0 ≤ sumList P (fun w =>
      LasserreLocalizingExact.quadLocalizing (k - 1) t N (P.erase w) (LasserreLocalizingExact.muBern 1 q t) v) := by
    apply sumList_nonneg; intro w hw
    have her_si : LasserreLocalizingExact.StrictInc (P.erase w) :=
      (strictInc_iff_pairwise _).mpr (hPp.erase w)
    have her_len : (P.erase w).length = k - 1 := by
      rw [List.length_erase_of_mem hw, hPlen]
    have her_lt : ∀ u ∈ P.erase w, u < N := fun u hu => hPlt u (List.mem_of_mem_erase hu)
    have hbound : ((k - 1 : Nat) : Int) * 1 ≤ (((k - 1) - t : Nat) : Int) * q := by
      have hge1 : (1 : Int) ≤ (((k - 1) - t : Nat) : Int) := by omega
      have h1 : q ≤ (((k - 1) - t : Nat) : Int) * q := by
        have := Int.mul_le_mul_of_nonneg_right hge1 (by omega : 0 ≤ q)
        simpa using this
      omega
    exact LasserreLocalizingExact.localizing_bernoulli_psd_all_N (by omega) (by omega)
      her_si her_len her_lt (by decide) (by omega) (by omega) hbound v
  -- Relate `quadMoment N (t - 1) (muBern 1 q t) v` to `q^2 * ∑ (q - 1)^|A| U_A^2`!
  have hmom_eq : LasserreLocalizingExact.quadMoment N (t - 1) (LasserreLocalizingExact.muBern 1 q t) v =
      q ^ 2 * sumList (allSubsetsUpTo N (t - 1)) (fun A =>
        (q - 1) ^ A.length * (mobiusU N (t - 1) 1 q v A * mobiusU N (t - 1) 1 q v A)) := by
    rw [quadMoment_eq_quadLasserre]
    have hscale : quadLasserre N (t - 1) (LasserreLocalizingExact.muBern 1 q t) v =
        q ^ 2 * quadLasserre N (t - 1) (bernoulliMoment (t - 1) 1 q (fun _ => false)) v := by
      unfold quadLasserre
      rw [← sumList_mul_left]
      apply sumList_congr; intro I hI
      rw [← sumList_mul_left]
      apply sumList_congr; intro J hJ
      obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
      obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
      have hUI := length_union_add_inter hIc.1 hJc.1
      unfold LasserreLocalizingExact.muBern bernoulliMoment
      simp only [Bool.false_eq_true, ↓reduceIte, one_pow_int, Int.one_mul]
      have hexp : 2 * t - (unionSorted I J).length = 2 + (2 * (t - 1) - (unionSorted I J).length) := by omega
      rw [hexp, Int.pow_add]; ac_rfl
    rw [hscale, quad_bernoulli_mobius_decomp N (t - 1) (by omega : 0 < q) (fun _ => false) v]
    have hz : sumList (allSubsetsUpTo N (t - 1)) (fun A =>
        sumList (allSubsetsUpTo N (t - 1)) (fun B =>
          mobiusU N (t - 1) 1 q v A * mobiusU N (t - 1) 1 q v B * deltaInt 1 q (fun _ => false) A B)) = 0 := by
      apply sumList_eq_zero; intro A _
      apply sumList_eq_zero; intro B _
      have hd0 : deltaInt 1 q (fun _ => false) A B = 0 := by
        unfold deltaInt
        exact sumList_eq_zero (fun _ _ => sumList_eq_zero (fun _ _ => rfl))
      rw [hd0, Int.mul_zero]
    rw [hz, Int.sub_zero]
    congr 1
    apply sumList_congr; intro A _
    rw [one_pow_int, Int.one_mul]
  rw [hdecomp, hmom_eq]; omega

/-! ## Section 3. Shifted Order-`(t - 1)` Möbius Perturbation `deltaShiftInt u q badB A B` -/

/-- Pure-integer shifted Möbius perturbation matrix `Δ_u(A, B)` for `x_u · err_t(I ∪ J)`:
    `Δ_u(A, B) = ∑_{I ⊆ A, J ⊆ B} (-1)^{|A\I| + |B\J|} q^{2 + |I| + |J| - |I ∪ J ∪ {u}|} [badB(I ∪ J ∪ {u})]`. -/
def deltaShiftInt (u : Nat) (q : Int) (badB : List Nat → Bool) (A B : List Nat) : Int :=
  sumList (powerList A) (fun I =>
    sumList (powerList B) (fun J =>
      if badB (insertSorted u (unionSorted I J)) then
        (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
        q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
      else 0))

theorem deltaShiftInt_symm (u : Nat) (q : Int) (badB : List Nat → Bool)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    deltaShiftInt u q badB A B = deltaShiftInt u q badB B A := by
  unfold deltaShiftInt
  rw [sumList_swap]
  apply sumList_congr; intro J hJ
  apply sumList_congr; intro I hI
  obtain ⟨hIp, _⟩ := (mem_powerList_iff hA).mp hI
  obtain ⟨hJp, _⟩ := (mem_powerList_iff hB).mp hJ
  rw [unionSorted_comm hIp hJp, Nat.add_comm (A.length - I.length),
      show 2 + I.length + J.length = 2 + J.length + I.length by omega]

/-- Exact shifted quadratic-form identity in the Order-`r` (`r = t - 1`) `p = 1` Möbius basis:
    `∑_{I,J ∈ R_r} v_I v_J [badB(I∪J∪{u})] q^{2(r+1) - |I∪J∪{u}|} = ∑_{A,B ∈ R_r} U_A U_B Δ_u(A, B)`. -/
theorem quad_bad_shift_eq_sum_deltaShiftInt (N r u : Nat) {q : Int} (hq : 0 < q)
    (badB : List Nat → Bool) (v : List Nat → Int) :
    sumList (allSubsetsUpTo N r) (fun I =>
      sumList (allSubsetsUpTo N r) (fun J =>
        v I * v J * (if badB (insertSorted u (unionSorted I J)) then
          q ^ (2 * (r + 1) - (insertSorted u (unionSorted I J)).length) else 0))) =
    sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B =>
        mobiusU N r 1 q v A * mobiusU N r 1 q v B * deltaShiftInt u q badB A B)) := by
  have hq2r_pos : 0 < q ^ (2 * r) := pow_pos_int hq (2 * r)
  suffices hmul :
      q ^ (2 * r) * sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          v I * v J * (if badB (insertSorted u (unionSorted I J)) then
            q ^ (2 * (r + 1) - (insertSorted u (unionSorted I J)).length) else 0))) =
      q ^ (2 * r) * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          mobiusU N r 1 q v A * mobiusU N r 1 q v B * deltaShiftInt u q badB A B)) by
    have hdiff : q ^ (2 * r) * (
        sumList (allSubsetsUpTo N r) (fun I =>
          sumList (allSubsetsUpTo N r) (fun J =>
            v I * v J * (if badB (insertSorted u (unionSorted I J)) then
              q ^ (2 * (r + 1) - (insertSorted u (unionSorted I J)).length) else 0))) -
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            mobiusU N r 1 q v A * mobiusU N r 1 q v B * deltaShiftInt u q badB A B))) = 0 := by
      rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp hdiff with hq0 | h0
    · omega
    · omega
  have hins_len_le : ∀ (x : Nat) (L : List Nat), (insertSorted x L).length ≤ L.length + 1 := by
    intro x L; induction L with
    | nil => exact Nat.le_refl 1
    | cons a as ih =>
      unfold insertSorted
      by_cases h1 : x < a
      · rw [ite_eq_left h1]; simp
      · by_cases h2 : x = a
        · rw [ite_eq_right h1, ite_eq_left h2]; simp
        · rw [ite_eq_right h1, ite_eq_right h2]; simp; omega
  have hlhs1 :
      q ^ (2 * r) * sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          v I * v J * (if badB (insertSorted u (unionSorted I J)) then
            q ^ (2 * (r + 1) - (insertSorted u (unionSorted I J)).length) else 0))) =
      sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
            (if badB (insertSorted u (unionSorted I J)) then
              q ^ (2 * r) * q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length) else 0))) := by
    rw [← sumList_mul_left]
    apply sumList_congr; intro I hI
    rw [← sumList_mul_left]
    apply sumList_congr; intro J hJ
    obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
    obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
    cases badB (insertSorted u (unionSorted I J))
    · simp
    · simp only [↓reduceIte]
      have hUI := length_union_add_inter hIc.1 hJc.1
      have hle := hins_len_le u (unionSorted I J)
      have hexp : 2 * r + (2 * (r + 1) - (insertSorted u (unionSorted I J)).length) =
          (r - I.length) + (r - J.length) + 2 * r +
          (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length) := by omega
      have hqp : q ^ (2 * r) * q ^ (2 * (r + 1) - (insertSorted u (unionSorted I J)).length) =
          q ^ (r - I.length) * q ^ (r - J.length) * q ^ (2 * r) *
          q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length) := by
        rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add, hexp]
      calc q ^ (2 * r) * (v I * v J * q ^ (2 * (r + 1) - (insertSorted u (unionSorted I J)).length))
          = v I * v J * (q ^ (2 * r) * q ^ (2 * (r + 1) - (insertSorted u (unionSorted I J)).length)) := by ac_rfl
        _ = v I * v J * (q ^ (r - I.length) * q ^ (r - J.length) * q ^ (2 * r) *
              q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)) := by rw [hqp]
        _ = (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
              (q ^ (2 * r) * q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)) := by ac_rfl
  rw [hlhs1]
  have hlhs2 :
      sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
            (if badB (insertSorted u (unionSorted I J)) then
              q ^ (2 * r) * q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length) else 0))) =
      q ^ (2 * r) * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          mobiusU N r 1 q v A * mobiusU N r 1 q v B *
            sumList (allSubsetsUpTo N r) (fun I =>
              sumList (allSubsetsUpTo N r) (fun J =>
                if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) &&
                   badB (insertSorted u (unionSorted I J)) then
                  (-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length) *
                  q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
                else 0)))) := by
    have hstep : ∀ I ∈ allSubsetsUpTo N r, ∀ J ∈ allSubsetsUpTo N r,
        (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
          (if badB (insertSorted u (unionSorted I J)) then
            q ^ (2 * r) * q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length) else 0) =
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            q ^ (2 * r) * (mobiusU N r 1 q v A * mobiusU N r 1 q v B *
              (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) &&
                  badB (insertSorted u (unionSorted I J)) then
                (-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length) *
                q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
              else 0)))) := by
      intro I hI J hJ
      rw [← mobius_inversion 1 q v hI, ← mobius_inversion 1 q v hJ]
      rw [← sumList_mul_right, ← sumList_mul_right]
      apply sumList_congr; intro A _
      rw [← sumList_mul_left, ← sumList_mul_right]
      apply sumList_congr; intro B _
      cases hIA : I.all (fun x => decide (x ∈ A)) <;>
        cases hJB : J.all (fun x => decide (x ∈ B)) <;>
        cases hbad : badB (insertSorted u (unionSorted I J)) <;>
        simp <;> ac_rfl
    rw [sumList_congr (fun I hI => sumList_congr (fun J hJ => hstep I hI J hJ))]
    have s1 : ∀ I ∈ allSubsetsUpTo N r,
        sumList (allSubsetsUpTo N r) (fun J =>
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              q ^ (2 * r) * (mobiusU N r 1 q v A * mobiusU N r 1 q v B *
                (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) &&
                    badB (insertSorted u (unionSorted I J)) then
                  (-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length) *
                  q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
                else 0))))) =
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            sumList (allSubsetsUpTo N r) (fun J =>
              q ^ (2 * r) * (mobiusU N r 1 q v A * mobiusU N r 1 q v B *
                (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) &&
                    badB (insertSorted u (unionSorted I J)) then
                  (-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length) *
                  q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
                else 0))))) := by
      intro I _; rw [sumList_swap]; apply sumList_congr; intro A _; rw [sumList_swap]
    rw [sumList_congr s1, sumList_swap, ← sumList_mul_left]
    apply sumList_congr; intro A _
    rw [sumList_swap, ← sumList_mul_left]
    apply sumList_congr; intro B _
    rw [← sumList_mul_left, ← sumList_mul_left]
    apply sumList_congr; intro I _
    rw [← sumList_mul_left, ← sumList_mul_left]
  rw [hlhs2]; congr 1
  apply sumList_congr; intro A hA
  apply sumList_congr; intro B hB
  congr 1
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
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
  have hsubA : ∀ I ∈ powerList A, I ∈ allSubsetsUpTo N r := by
    intro I hI; obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAc.1).mp hI
    apply mem_allSubsetsUpTo.mpr
    exact ⟨⟨hIp, fun x hx => hAc.2 x (hIs x hx)⟩, by have := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIs; omega⟩
  have hsubB : ∀ J ∈ powerList B, J ∈ allSubsetsUpTo N r := by
    intro J hJ; obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hBc.1).mp hJ
    apply mem_allSubsetsUpTo.mpr
    exact ⟨⟨hJp, fun x hx => hBc.2 x (hJs x hx)⟩, by have := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJs; omega⟩
  have hcolI : ∀ I ∈ allSubsetsUpTo N r,
      sumList (allSubsetsUpTo N r) (fun J =>
        if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) &&
           badB (insertSorted u (unionSorted I J)) then
          (-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length) *
          q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
        else 0) =
      if decide (I ∈ powerList A) then
        sumList (powerList B) (fun J =>
          if badB (insertSorted u (unionSorted I J)) then
            (-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length) *
            q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
          else 0)
      else 0 := by
    intro I hI; obtain ⟨hIc, _⟩ := mem_allSubsetsUpTo.mp hI
    have hIA_iff : I.all (fun x => decide (x ∈ A)) = true ↔ I ∈ powerList A := by
      rw [mem_powerList_iff hAc.1, List.all_eq_true]
      exact ⟨fun h => ⟨hIc.1, fun x hx => of_decide_eq_true (h x hx)⟩, fun ⟨_, h⟩ x hx => decide_eq_true (h x hx)⟩
    by_cases hmI : I ∈ powerList A
    · rw [decide_eq_true hmI, ite_eq_left rfl]
      have hIA_t := hIA_iff.mpr hmI
      have hcJ : ∀ J ∈ allSubsetsUpTo N r,
          (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) &&
              badB (insertSorted u (unionSorted I J)) then
            (-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length) *
            q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length) else 0) =
          (if decide (J ∈ powerList B) then
            (if badB (insertSorted u (unionSorted I J)) then
              (-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length) *
              q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length) else 0)
           else 0) := by
        intro J hJ; obtain ⟨hJc, _⟩ := mem_allSubsetsUpTo.mp hJ
        have hJB_iff : J.all (fun x => decide (x ∈ B)) = true ↔ J ∈ powerList B := by
          rw [mem_powerList_iff hBc.1, List.all_eq_true]
          exact ⟨fun h => ⟨hJc.1, fun x hx => of_decide_eq_true (h x hx)⟩, fun ⟨_, h⟩ x hx => decide_eq_true (h x hx)⟩
        by_cases hmJ : J ∈ powerList B
        · rw [hIA_t, hJB_iff.mpr hmJ, decide_eq_true hmJ]; simp
        · have hJB_f : J.all (fun x => decide (x ∈ B)) = false := by
            cases hb : J.all (fun x => decide (x ∈ B)) with
            | false => rfl
            | true => exact False.elim (hmJ (hJB_iff.mp hb))
          rw [hIA_t, hJB_f, decide_eq_false hmJ]; simp
      rw [sumList_congr hcJ]
      exact hgen (allSubsetsUpTo N r) (powerList B) _ (allSubsetsUpTo_nodup N r) (powerList_nodup hBc.1) hsubB
    · have hIA_f : I.all (fun x => decide (x ∈ A)) = false := by
        cases hb : I.all (fun x => decide (x ∈ A)) with
        | false => rfl
        | true => exact False.elim (hmI (hIA_iff.mp hb))
      rw [decide_eq_false hmI, ite_eq_right Bool.false_ne_true]
      apply sumList_eq_zero; intro J _; rw [hIA_f]; rfl
  rw [sumList_congr hcolI, hgen (allSubsetsUpTo N r) (powerList A) _ (allSubsetsUpTo_nodup N r) (powerList_nodup hAc.1) hsubA]
  unfold deltaShiftInt
  apply sumList_congr; intro I _
  apply sumList_congr; intro J _
  cases badB (insertSorted u (unionSorted I J))
  · rfl
  · simp only [↓reduceIte, ← Int.pow_add]

/-- **SHIFTED SUPPORT CANCELLATION LEMMA (`deltaShiftInt_eq_zero_of_unhit`)**:
    If `y ∈ B`, `y ∉ A`, `y ≠ u`, and inserting `y` never flips `badB (insertSorted u (I ∪ J'))`,
    then `deltaShiftInt u q badB A B = 0` identically! -/
theorem deltaShiftInt_eq_zero_of_unhit (u : Nat) (q : Int) (badB : List Nat → Bool)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    {y : Nat} (hyB : y ∈ B) (hyA : y ∉ A) (hyu : y ≠ u)
    (hunhit : ∀ I ∈ powerList A, ∀ J' ∈ powerList (B.erase y),
      badB (insertSorted u (unionSorted I (insertSorted y J'))) =
      badB (insertSorted u (unionSorted I J'))) :
    deltaShiftInt u q badB A B = 0 := by
  unfold deltaShiftInt
  apply sumList_eq_zero; intro I hI
  obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hA).mp hI
  have hyI : y ∉ I := fun h => hyA (hIs y h)
  let B' := B.erase y
  have hB'p : B'.Pairwise (· < ·) := hB.erase y
  have hB'len : B'.length + 1 = B.length := by
    rw [List.length_erase_of_mem hyB]; have := List.length_pos_of_mem hyB; omega
  have hyNotB' : y ∉ B' := List.Nodup.not_mem_erase (pairwise_lt_nodup hB)
  let F : List Nat → Int := fun J =>
    if badB (insertSorted u (unionSorted I J)) then
      (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
      q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
    else 0
  rw [sumList_filter_add (powerList B) (fun J => decide (y ∈ J)) F]
  let L0 := (powerList B).filter (fun J => !(decide (y ∈ J)))
  let L1 := (powerList B).filter (fun J => decide (y ∈ J))
  have hL0_eq : sumList L0 F = sumList (powerList B') F := by
    apply sumList_nodup_perm ((powerList_nodup hB).filter _) (powerList_nodup hB'p)
    intro J
    simp only [List.mem_filter, mem_powerList_iff hB, mem_powerList_iff hB'p, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨hJp, hJs⟩, hyJ⟩
      refine ⟨hJp, fun x hx => (List.mem_erase_of_ne (fun h => by subst h; exact hyJ hx)).mpr (hJs x hx)⟩
    · rintro ⟨hJp, hJs⟩
      exact ⟨⟨hJp, fun x hx => List.mem_of_mem_erase (hJs x hx)⟩, fun hyJ => hyNotB' (hJs y hyJ)⟩
  have hL1_eq : sumList L1 F = sumList ((powerList B').map (insertSorted y)) F := by
    have hmap_nod : ((powerList B').map (insertSorted y)).Nodup := by
      have hinj : ∀ J₁ ∈ powerList B', ∀ J₂ ∈ powerList B', insertSorted y J₁ = insertSorted y J₂ → J₁ = J₂ := by
        intro J₁ h1 J₂ h2 heq
        obtain ⟨h1p, h1s⟩ := (mem_powerList_iff hB'p).mp h1
        obtain ⟨h2p, h2s⟩ := (mem_powerList_iff hB'p).mp h2
        apply eq_of_pairwise_lt_mem_iff h1p h2p
        intro z; have hm : z ∈ insertSorted y J₁ ↔ z ∈ insertSorted y J₂ := by rw [heq]
        rw [mem_insertSorted, mem_insertSorted] at hm
        constructor
        · intro hz1; have hne : z ≠ y := fun h => hyNotB' (h ▸ h1s z hz1)
          rcases hm.mp (Or.inr hz1) with rfl | hz2; exact absurd rfl hne; exact hz2
        · intro hz2; have hne : z ≠ y := fun h => hyNotB' (h ▸ h2s z hz2)
          rcases hm.mpr (Or.inr hz2) with rfl | hz1; exact absurd rfl hne; exact hz1
      have hmap : ∀ (M : List (List Nat)), M.Nodup → (∀ a ∈ M, a ∈ powerList B') → (M.map (insertSorted y)).Nodup := by
        intro M hMn hMs; induction M with
        | nil => exact List.nodup_nil
        | cons a as ihM =>
          rw [List.nodup_cons] at hMn; rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihM hMn.2 (fun z hz => hMs z (List.mem_cons_of_mem a hz))⟩
          intro hm; rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
          have := hinj b (hMs b (List.mem_cons_of_mem a hb)) a (hMs a (List.mem_cons_self ..)) heq
          subst this; exact hMn.1 hb
      exact hmap (powerList B') (powerList_nodup hB'p) (fun _ h => h)
    apply sumList_nodup_perm ((powerList_nodup hB).filter _) hmap_nod
    intro J
    simp only [List.mem_filter, mem_powerList_iff hB, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hJp, hJs⟩, hyJ⟩
      let J' := J.erase y
      have hJ'mem : J' ∈ powerList B' := by
        rw [mem_powerList_iff hB'p]
        refine ⟨hJp.erase y, fun x hx => ?_⟩
        have hne : x ≠ y := fun h => by subst h; exact List.Nodup.not_mem_erase (pairwise_lt_nodup hJp) hx
        exact (List.mem_erase_of_ne hne).mpr (hJs x (List.mem_of_mem_erase hx))
      refine ⟨J', hJ'mem, ?_⟩
      apply eq_of_pairwise_lt_mem_iff (insertSorted_pairwise (hJp.erase y)) hJp
      intro z; rw [mem_insertSorted]
      by_cases hzy : z = y
      · subst hzy; exact ⟨fun _ => hyJ, fun _ => Or.inl rfl⟩
      · simp [hzy, List.mem_erase_of_ne hzy]
    · rintro ⟨J', hJ', rfl⟩
      obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff hB'p).mp hJ'
      refine ⟨⟨insertSorted_pairwise hJ'p, fun x hx => ?_⟩, (mem_insertSorted y y J').mpr (Or.inl rfl)⟩
      rcases (mem_insertSorted y x J').mp hx with rfl | hx'
      · exact hyB
      · exact List.mem_of_mem_erase (hJ's x hx')
  rw [hL1_eq, hL0_eq, sumList_map, ← sumList_add]
  apply sumList_eq_zero; intro J' hJ'
  obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff hB'p).mp hJ'
  have hyNotJ' : y ∉ J' := fun h => hyNotB' (hJ's y h)
  have hJ'leB' : J'.length ≤ B'.length := nodup_length_le_of_subset J' B' (pairwise_lt_nodup hJ'p) hJ's
  have hlen_ins : (insertSorted y J').length = J'.length + 1 := insertSorted_length_of_not_mem hyNotJ'
  -- Key invariance: `insertSorted u (unionSorted I (insertSorted y J')) = insertSorted y (insertSorted u (unionSorted I J'))`!
  have hEqU : insertSorted u (unionSorted I (insertSorted y J')) =
      insertSorted y (insertSorted u (unionSorted I J')) := by
    apply eq_of_pairwise_lt_mem_iff
      (insertSorted_pairwise (unionSorted_pairwise hIp (insertSorted_pairwise hJ'p)))
      (insertSorted_pairwise (insertSorted_pairwise (unionSorted_pairwise hIp hJ'p)))
    intro z; simp only [mem_insertSorted, mem_unionSorted]; grind
  have hyNotBase : y ∉ insertSorted u (unionSorted I J') := by
    intro hm; simp only [mem_insertSorted, mem_unionSorted] at hm
    rcases hm with rfl | hI' | hJ''
    · exact hyu rfl
    · exact hyI hI'
    · exact hyNotJ' hJ''
  have hlen_U : (insertSorted u (unionSorted I (insertSorted y J'))).length =
      (insertSorted u (unionSorted I J')).length + 1 := by
    rw [hEqU]; exact insertSorted_length_of_not_mem hyNotBase
  dsimp only [F]
  rw [hunhit I hI J' hJ', hlen_ins, hlen_U]
  cases badB (insertSorted u (unionSorted I J'))
  · simp
  · simp only [↓reduceIte]
    have hqexp : 2 + I.length + (J'.length + 1) - ((insertSorted u (unionSorted I J')).length + 1) =
        2 + I.length + J'.length - (insertSorted u (unionSorted I J')).length := by omega
    rw [hqexp]
    have hexp : A.length - I.length + (B.length - J'.length) =
        (A.length - I.length + (B.length - (J'.length + 1))) + 1 := by omega
    rw [hexp, Int.pow_succ]
    have hmul : ((-1 : Int) ^ (A.length - I.length + (B.length - (J'.length + 1))) * -1) *
        q ^ (2 + I.length + J'.length - (insertSorted u (unionSorted I J')).length) =
        -((-1 : Int) ^ (A.length - I.length + (B.length - (J'.length + 1))) *
          q ^ (2 + I.length + J'.length - (insertSorted u (unionSorted I J')).length)) := by
      rw [Int.mul_neg, Int.mul_one, Int.neg_mul]
    rw [hmul]; omega

/-- **SHIFTED PINNING LEMMA (`deltaShiftInt_nonzero_subset_neighborPool`)**:
    Whenever `t ≥ 2` and `k ≥ t + 2`, for EVERY `A, B ∈ allSubsetsUpTo N (t - 1)` and EVERY `u : Nat`:
    if `deltaShiftInt u q badB A B ≠ 0`, then EVERY `y ∈ B` belongs to `neighborPool H (insertSorted u A)`! -/
theorem deltaShiftInt_nonzero_subset_neighborPool {k Δ₂ N t u : Nat} {q : Int} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (ht : 2 ≤ t) (hkt : t + 2 ≤ k)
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
      -- `|E \ B| ≥ k - (t - 1) ≥ 3 ≥ 2`, and `E \ B ⊆ Au`!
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
      cases hEq : EAu with
      | nil => rw [hEq] at hEAu_len; simp at hEAu_len
      | cons x1 rest =>
        cases hrest : rest with
        | nil => rw [hEq, hrest] at hEAu_len; simp at hEAu_len
        | cons x2 tl =>
          have hx1 : x1 ∈ EAu := hEq ▸ List.mem_cons_self ..
          have hx2 : x2 ∈ EAu := hEq ▸ List.mem_cons_of_mem x1 (hrest ▸ List.mem_cons_self ..)
          have hne12 : x1 ≠ x2 := by
            rw [hEq, hrest, List.nodup_cons] at hEAu_nod
            intro h; subst h; exact hEAu_nod.1 (List.mem_cons_self ..)
          have hpair : ∃ v1 v2, v1 < v2 ∧ v1 ∈ Au ∧ v2 ∈ Au ∧ v1 ∈ E ∧ v2 ∈ E := by
            by_cases hlt : x1 < x2
            · exact ⟨x1, x2, hlt, hEAu_sub x1 hx1, hEAu_sub x2 hx2, (List.mem_filter.mp hx1).1, (List.mem_filter.mp hx2).1⟩
            · exact ⟨x2, x1, by omega, hEAu_sub x2 hx2, hEAu_sub x1 hx1, (List.mem_filter.mp hx2).1, (List.mem_filter.mp hx1).1⟩
          rcases hpair with ⟨v1, v2, hv12, hv1Au, hv2Au, hv1E, hv2E⟩
          have hEin := H.edgesThrough_complete v1 v2 E hv12 hEdge hv1E hv2E
          unfold neighborPool; rw [mem_sortDedup, List.mem_append]; right
          rw [List.mem_flatMap]; refine ⟨v1, hv1Au, ?_⟩
          rw [List.mem_flatMap]; refine ⟨v2, List.mem_filter.mpr ⟨hv2Au, decide_eq_true hv12⟩, ?_⟩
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
          simp only [mem_insertSorted, mem_unionSorted] at hm ⊢
          grind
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

/-- Shifted row-support bound: for EVERY `A ∈ allSubsetsUpTo N (t - 1)` and EVERY `u : Nat`,
    the number of `B ∈ allSubsetsUpTo N (t - 1)` with `deltaShiftInt u q badB A B ≠ 0` is
    at most `maxDeltaDegree t k Δ₂` (completely independent of `N`!). -/
theorem deltaShiftInt_row_support_le {k Δ₂ N t u : Nat} {q : Int} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (ht : 2 ≤ t) (hkt : t + 2 ≤ k)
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
    exact ⟨hBc.1, hBlen, deltaShiftInt_nonzero_subset_neighborPool H ht hkt hA hBm hnz⟩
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

/-- **SHIFTED ENTRY MAGNITUDE BOUND (`abs_deltaShiftInt_le`)**:
    If `badB S = true → k ≤ S.length` and `1 ≤ q`:
    `|Δ_u(A, B)| ≤ 2^{|A|+|B|} * q^{|A|+|B|+2-k}` when `k ≤ |A| + |B| + 1`, and `0` otherwise! -/
theorem abs_deltaShiftInt_le {q : Int} (hq : 1 ≤ q) {k u : Nat} {badB : List Nat → Bool}
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → k ≤ S.length)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    (Int.natAbs (deltaShiftInt u q badB A B) : Int) ≤
      if k ≤ A.length + B.length + 1 then
        (2 : Int) ^ (A.length + B.length) * q ^ (A.length + B.length + 2 - k)
      else 0 := by
  have hins_len_le : ∀ (x : Nat) (L : List Nat), (insertSorted x L).length ≤ L.length + 1 := by
    intro x L; induction L with
    | nil => exact Nat.le_refl 1
    | cons a as ih =>
      unfold insertSorted
      by_cases h1 : x < a
      · rw [ite_eq_left h1]; simp
      · by_cases h2 : x = a
        · rw [ite_eq_right h1, ite_eq_left h2]; simp
        · rw [ite_eq_right h1, ite_eq_right h2]; simp; omega
  by_cases hkAB : k ≤ A.length + B.length + 1
  · rw [ite_eq_left hkAB]
    unfold deltaShiftInt
    have h1 := sumList_abs_le (powerList A) (fun I =>
      sumList (powerList B) (fun J =>
        if badB (insertSorted u (unionSorted I J)) then
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
        else 0))
    have h2 : sumList (powerList A) (fun I =>
        (Int.natAbs (sumList (powerList B) (fun J =>
          if badB (insertSorted u (unionSorted I J)) then
            (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
            q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
          else 0)) : Int)) ≤
        sumList (powerList A) (fun _ =>
          (2 : Int) ^ B.length * q ^ (A.length + B.length + 2 - k)) := by
      apply sumList_le; intro I hI
      obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hA).mp hI
      have hIlen : I.length ≤ A.length := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIs
      have hb1 := sumList_abs_le (powerList B) (fun J =>
        if badB (insertSorted u (unionSorted I J)) then
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
        else 0)
      have hb2 : sumList (powerList B) (fun J =>
          (Int.natAbs (if badB (insertSorted u (unionSorted I J)) then
            (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
            q ^ (2 + I.length + J.length - (insertSorted u (unionSorted I J)).length)
          else 0) : Int)) ≤
          ((powerList B).length : Int) * q ^ (A.length + B.length + 2 - k) := by
        apply sumList_le_length_mul_of_le; intro J hJ
        obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hB).mp hJ
        have hJlen : J.length ≤ B.length := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJs
        cases hbad : badB (insertSorted u (unionSorted I J))
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero, Int.natCast_zero]
          exact pow_nonneg_int (by omega) _
        · simp only [↓reduceIte]
          have hUk : k ≤ (insertSorted u (unionSorted I J)).length :=
            hmin _ (insertSorted_pairwise (unionSorted_pairwise hIp hJp)) hbad
          have habs_neg1 : ∀ m : Nat, (Int.natAbs ((-1 : Int) ^ m) : Int) = 1 := by
            intro m; induction m with
            | zero => rfl
            | succ n ih => rw [Int.pow_succ, Int.natAbs_mul, Int.natCast_mul, ih]; decide
          rw [Int.natAbs_mul, Int.natCast_mul, habs_neg1, Int.one_mul,
              Int.natAbs_of_nonneg (pow_nonneg_int (by omega) _)]
          exact pow_le_pow_right_int hq (by omega)
      have hlenB : ((powerList B).length : Int) = (2 : Int) ^ B.length := by
        rw [powerList_length]; exact Int.natCast_pow 2 B.length
      rw [hlenB] at hb2; omega
    have h3 : sumList (powerList A) (fun _ => (2 : Int) ^ B.length * q ^ (A.length + B.length + 2 - k)) =
        (2 : Int) ^ (A.length + B.length) * q ^ (A.length + B.length + 2 - k) := by
      rw [sumList_const, powerList_length, Int.natCast_pow, ← Int.mul_assoc]
      have h2cast : ((2 : Nat) : Int) = 2 := rfl
      rw [h2cast, ← Int.pow_add]
    omega
  · rw [ite_eq_right hkAB]
    have hzero : deltaShiftInt u q badB A B = 0 := by
      unfold deltaShiftInt
      apply sumList_eq_zero; intro I hI
      apply sumList_eq_zero; intro J hJ
      obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hA).mp hI
      obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hB).mp hJ
      have hIlen : I.length ≤ A.length := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIs
      have hJlen : J.length ≤ B.length := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJs
      have hUI := length_union_add_inter hIp hJp
      have hle := hins_len_le u (unionSorted I J)
      cases hbad : badB (insertSorted u (unionSorted I J))
      · rfl
      · have hUk := hmin _ (insertSorted_pairwise (unionSorted_pairwise hIp hJp)) hbad; omega
    rw [hzero]; exact Int.le_refl 0

/-! ## Section 4. Universal Sub-Krawtchouk Denominator & Master AM-GM Closures -/

/-- Explicit universal denominator `universalLocDenom t k Δ₂` (completely independent of `N`!)
    simultaneously certifying BOTH full Order-`t` moment PSD `M_t ⪰ 0` AND ALL Order-`(t - 1)`
    hyperedge localizing matrices `M_{t-1}((k - 1 - ∑_{u ∈ e} x_u) · μ) ⪰ 0` for `t ≥ 2, k ≥ t + 2`! -/
def universalLocDenom (t k Δ₂ : Nat) : Int :=
  (k : Int) + 2 + ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) *
    (8 : Int) ^ t * (maxDeltaDegree t k Δ₂ : Int)

private theorem two_mul_pow_eq (q : Int) (s : Nat) :
    (2 : Int) ^ s * (q - 1) ^ s = (2 * (q - 1)) ^ s := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ]
    calc (2 : Int) ^ n * 2 * ((q - 1) ^ n * (q - 1))
        = ((2 : Int) ^ n * (q - 1) ^ n) * (2 * (q - 1)) := by ac_rfl
      _ = (2 * (q - 1)) ^ n * (2 * (q - 1)) := by rw [ih]

private theorem two_cube_pow_eq (s : Nat) :
    (2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s = (8 : Int) ^ s := by
  induction s with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have h8 : (8 : Int) = 2 * 2 * 2 := by decide
    calc (2 : Int) ^ n * 2 * ((2 : Int) ^ n * 2) * ((2 : Int) ^ n * 2)
        = ((2 : Int) ^ n * (2 : Int) ^ n * (2 : Int) ^ n) * (2 * 2 * 2) := by ac_rfl
      _ = (8 : Int) ^ n * 8 := by rw [ih, h8]

private theorem sq_eq_natAbs_sq (x : Int) : x * x = (Int.natAbs x : Int) * (Int.natAbs x : Int) := by
  cases x with
  | ofNat n => simp
  | negSucc n => change Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat ((n + 1) * (n + 1)); rfl

/-- Generic symmetric AM-GM domination lemma for ANY symmetric matrix `D(A, B)` over `allSubsetsUpTo N r`
    with bounded row support `≤ M` and squared entry bound `(C * M * D(A, B))^2 ≤ S^2 * (q - 1)^{|A|+|B|}`! -/
private theorem symmetric_amgm_dom {N r : Nat} {q S C M : Int}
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
      · have heq : 2 * (M * (1 * (C * (U A * U B * D A B)))) =
            2 * (U A * U B * (C * M * D A B)) := by ac_rfl
        have hd2 := hd.2; rw [heq]; grind
      · have heq : 2 * (M * (-1 * (C * (U A * U B * D A B)))) =
            -(2 * (U A * U B * (C * M * D A B))) := by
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

/-- Order-`t` moment PSD holds for EVERY `q ≥ universalDenom t k Δ₂` (not just `q = universalDenom`)! -/
theorem bounded_codegree_moment_psd_of_ge {k Δ₂ N t : Nat} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (hkt : t + 2 ≤ k)
    {q : Int} (hq : universalDenom t k Δ₂ ≤ q) (v : List Nat → Int) :
    0 ≤ quadLasserre N t (bernoulliMoment t 1 q badB) v := by
  have hq2 : 2 ≤ q := Int.le_trans (universalDenom_ge_two t k Δ₂) hq
  have hM_pos : 1 ≤ maxDeltaDegree t k Δ₂ := Nat.one_le_pow t _ (by omega)
  let M : Int := (maxDeltaDegree t k Δ₂ : Int)
  have hM1 : 1 ≤ M := Int.ofNat_le.mpr hM_pos
  have hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → k ≤ S.length := by
    intro S hSp hS
    obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge S hSp).mp hS
    have hle := nodup_length_le_of_subset E S (H.edge_nodup E hEdge) hEsub
    have hEk := H.edge_len E hEdge; omega
  rw [quad_bernoulli_mobius_decomp N t (by omega : 0 < q) badB v]
  let U := mobiusU N t 1 q v
  have hdom := (symmetric_amgm_dom (N := N) (r := t) (q := q) (S := 1) (C := 1) (M := M)
    hq2 (by decide) (by decide) hM1 (deltaInt 1 q badB) U
    (fun A hA B hB => deltaInt_symm 1 q badB (mem_allSubsetsUpTo.mp hA).1.1 (mem_allSubsetsUpTo.mp hB).1.1)
    (fun A hA => by
      have h1 := deltaInt_row_support_le (p := 1) (q := q) H hkt hA
      have hto : Int.toNat M = maxDeltaDegree t k Δ₂ := rfl
      rw [hto]; exact h1)
    (fun A hA B hB => by
      obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
      obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
      have habs := abs_deltaInt_le (by decide : (0 : Int) < 1) (by omega : (1 : Int) ≤ q) hmin hAc.1 hBc.1
      rw [Int.one_mul, Int.one_mul, Int.one_mul]
      by_cases hkAB : k ≤ A.length + B.length
      · rw [ite_eq_left hkAB, one_pow_int, Int.mul_one] at habs
        let s := A.length + B.length
        have hM_nn : 0 ≤ M := by omega
        have hB_nn : 0 ≤ (2 : Int) ^ s * q ^ (s - k) := Int.mul_nonneg (pow_nonneg_int (by decide) s) (pow_nonneg_int (by omega) _)
        have h1 : (M * deltaInt 1 q badB A B) * (M * deltaInt 1 q badB A B) ≤
            (M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k))) := by
          have hl : (M * deltaInt 1 q badB A B) * (M * deltaInt 1 q badB A B) =
              (M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) * (M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by
            calc (M * deltaInt 1 q badB A B) * (M * deltaInt 1 q badB A B)
                = (M * M) * (deltaInt 1 q badB A B * deltaInt 1 q badB A B) := by ac_rfl
              _ = (M * M) * ((Int.natAbs (deltaInt 1 q badB A B) : Int) * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by rw [sq_eq_natAbs_sq (deltaInt 1 q badB A B)]
              _ = (M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) * (M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by ac_rfl
          rw [hl]
          exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left habs hM_nn) (Int.mul_le_mul_of_nonneg_left habs hM_nn)
            (Int.mul_nonneg hM_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hM_nn hB_nn)
        have h2s_pos : 0 < (2 : Int) ^ s := pow_pos_int (by decide) s
        suffices hmul2s :
            (2 : Int) ^ s * ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k)))) ≤
            (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) by
          exact Int.le_trans h1 (Int.le_of_mul_le_mul_left hmul2s h2s_pos)
        rw [← Int.pow_add, show A.length + B.length = s from rfl, two_mul_pow_eq]
        have hq_le : q ^ s ≤ (2 * (q - 1)) ^ s := pow_le_pow_left_int (by omega) (by omega) s
        have h8s : (2 : Int) ^ s * ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k)))) =
            (M * M * (8 : Int) ^ s) * q ^ (2 * (s - k)) := by
          have hq2' : q ^ (s - k) * q ^ (s - k) = q ^ (2 * (s - k)) := by
            rw [← Int.pow_add, show (s - k) + (s - k) = 2 * (s - k) by omega]
          calc (2 : Int) ^ s * ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k))))
              = (M * M * ((2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s)) * (q ^ (s - k) * q ^ (s - k)) := by ac_rfl
            _ = (M * M * (8 : Int) ^ s) * q ^ (2 * (s - k)) := by rw [two_cube_pow_eq, hq2']
        rw [h8s]
        have hexp_s : s = 2 * (s - k) + (2 * k - s) := by omega
        have hq_split : q ^ s = q ^ (2 * k - s) * q ^ (2 * (s - k)) := by
          conv => lhs; rw [hexp_s]; rw [Int.pow_add, Int.mul_comm]
        have hq2_le : q * q ≤ q ^ (2 * k - s) := by
          have h1' : q ^ 2 ≤ q ^ (2 * k - s) := pow_le_pow_right_int (by omega) (by omega)
          have h2' : q ^ 2 = q * q := by simp [Int.pow_succ]
          omega
        have hM8_le : M * (8 : Int) ^ t ≤ q := by
          unfold universalDenom at hq; dsimp only [M]
          have : (maxDeltaDegree t k Δ₂ : Int) * (8 : Int) ^ t = (8 : Int) ^ t * (maxDeltaDegree t k Δ₂ : Int) := Int.mul_comm _ _
          omega
        have hM8_sq : M * M * (8 : Int) ^ s ≤ q * q := by
          have h8sle : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * t) := pow_le_pow_right_int (by decide) (by omega)
          have h82t : (8 : Int) ^ (2 * t) = (8 : Int) ^ t * (8 : Int) ^ t := by
            rw [← Int.pow_add, show t + t = 2 * t by omega]
          calc M * M * (8 : Int) ^ s
              ≤ M * M * (8 : Int) ^ (2 * t) := Int.mul_le_mul_of_nonneg_left h8sle (Int.mul_nonneg hM_nn hM_nn)
            _ = (M * (8 : Int) ^ t) * (M * (8 : Int) ^ t) := by rw [h82t]; ac_rfl
            _ ≤ q * q := Int.mul_le_mul hM8_le hM8_le (Int.mul_nonneg hM_nn (pow_nonneg_int (by decide) t)) (by omega)
        have hfin : (M * M * (8 : Int) ^ s) * q ^ (2 * (s - k)) ≤ q ^ s := by
          rw [hq_split]; exact Int.mul_le_mul_of_nonneg_right (by omega) (pow_nonneg_int (by omega) _)
        omega
      · rw [ite_eq_right hkAB] at habs
        have hze : deltaInt 1 q badB A B = 0 := by omega
        rw [hze, Int.mul_zero, Int.zero_mul]
        exact Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _))).1
  rw [Int.one_mul, Int.one_mul] at hdom
  have h1s : sumList (allSubsetsUpTo N t) (fun A => (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) =
      sumList (allSubsetsUpTo N t) (fun A => (q - 1) ^ A.length * (U A * U A)) :=
    sumList_congr (fun A _ => by rw [one_pow_int, Int.one_mul])
  dsimp only [U] at h1s hdom; rw [h1s]; omega

/-- **MASTER SUB-KRAWTCHOUK LOCALIZING PSD THEOREM (`bounded_codegree_loc_psd_of_ge`)**:
    For EVERY `t ≥ 2`, EVERY `k ≥ t + 2`, EVERY `k`-uniform hypergraph `H` with pair-codegree `≤ Δ₂`,
    EVERY `N : Nat`, EVERY strictly increasing `k`-subset `P ⊆ [0, N)`, and EVERY `q ≥ universalLocDenom t k Δ₂`:
      `0 ≤ quadLocalizing k t N P (bernoulliMoment t 1 q badB) v` for ALL `v : List Nat → Int`! -/
theorem bounded_codegree_loc_psd_of_ge {k Δ₂ N t : Nat} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (ht : 2 ≤ t) (hkt : t + 2 ≤ k)
    {P : List Nat} (hPsi : LasserreLocalizingExact.StrictInc P) (hPlen : P.length = k)
    (hPlt : ∀ u ∈ P, u < N)
    {q : Int} (hq : universalLocDenom t k Δ₂ ≤ q) (v : List Nat → Int) :
    0 ≤ LasserreLocalizingExact.quadLocalizing k t N P (bernoulliMoment t 1 q badB) v := by
  let r := t - 1
  have hr_succ : r + 1 = t := by omega
  have hM_pos : 1 ≤ maxDeltaDegree t k Δ₂ := Nat.one_le_pow t _ (by omega)
  let M : Int := (maxDeltaDegree t k Δ₂ : Int)
  have hM1 : 1 ≤ M := Int.ofNat_le.mpr hM_pos
  have hM_nn : 0 ≤ M := by omega
  have h8t_pos : 1 ≤ (8 : Int) ^ t := pow_le_pow_right_int (by decide : (1 : Int) ≤ 8) (Nat.zero_le t)
  have hq_ge_k : (k : Int) ≤ q := by
    unfold universalLocDenom at hq
    have hnn : 0 ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * (8 : Int) ^ t * (maxDeltaDegree t k Δ₂ : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg _)) (by omega)) (Int.natCast_nonneg _)
    omega
  have hq2 : 2 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have hk1_pos : 0 < (k : Int) - 1 := by omega
  have hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → k ≤ S.length := by
    intro S hSp hS
    obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge S hSp).mp hS
    have hle := nodup_length_le_of_subset E S (H.edge_nodup E hEdge) hEsub
    have hEk := H.edge_len E hEdge; omega
  -- Key parameter dominance: `(k + 1) * k^2 * M * 8^t ≤ q`!
  have hq_big : ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * M * (8 : Int) ^ t ≤ q := by
    unfold universalLocDenom at hq; dsimp only [M]
    have hre : ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * (maxDeltaDegree t k Δ₂ : Int) * (8 : Int) ^ t =
        ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * (8 : Int) ^ t * (maxDeltaDegree t k Δ₂ : Int) := by ac_rfl
    omega
  -- Split `quadLocalizing (bernoulliMoment) = quadLocalizing (muBern) - quadLocalizing (err)`!
  let err : List Nat → Int := fun S => if badB S then LasserreLocalizingExact.muBern 1 q t S else 0
  have hloc_split :
      LasserreLocalizingExact.quadLocalizing k t N P (bernoulliMoment t 1 q badB) v =
      LasserreLocalizingExact.quadLocalizing k t N P (LasserreLocalizingExact.muBern 1 q t) v -
      LasserreLocalizingExact.quadLocalizing k t N P err v := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    rw [← sumList_sub]; apply sumList_congr; intro I _
    rw [← sumList_sub]; apply sumList_congr; intro J _
    rw [← Int.mul_sub]; congr 1
    have hsub_u : sumList P (fun u => bernoulliMoment t 1 q badB (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) =
        sumList P (fun u => LasserreLocalizingExact.muBern 1 q t (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) -
        sumList P (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) := by
      rw [← sumList_sub]; apply sumList_congr; intro u _
      rw [bernoulliMoment_one_eq]; dsimp only [err]
      cases badB (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u]) <;> simp
    rw [bernoulliMoment_one_eq, hsub_u]; dsimp only [err]
    cases badB (LasserreLocalizingExact.setUnion I J) <;> simp <;> grind
  -- Express `quadLocalizing k t N P err v` in the Order-`r` (`r = t - 1`) Möbius basis `U`!
  let U := mobiusU N r 1 q v
  let diagSum := sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))
  have herr_eq : LasserreLocalizingExact.quadLocalizing k t N P err v =
      ((k : Int) - 1) * (q ^ 2 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B))) -
      sumList P (fun u => sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaShiftInt u q badB A B))) := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    have hperm1 := sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N r) (allSubsetsUpTo_nodup N r)
      (mem_rowsUpTo_iff_mem_allSubsetsUpTo N r)
      (fun I => sumList (LasserreLocalizingExact.rowsUpTo N r) (fun J =>
        v I * v J * (((k : Int) - 1) * err (LasserreLocalizingExact.setUnion I J) -
          sumList P (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))))
    rw [hperm1]
    have hinner : ∀ I ∈ allSubsetsUpTo N r,
        sumList (LasserreLocalizingExact.rowsUpTo N r) (fun J =>
          v I * v J * (((k : Int) - 1) * err (LasserreLocalizingExact.setUnion I J) -
            sumList P (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))) =
        sumList (allSubsetsUpTo N r) (fun J =>
          ((k : Int) - 1) * (q ^ 2 * (v I * v J * (if badB (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * r - (unionSorted I J).length) else 0))) -
          sumList P (fun u => v I * v J * (if badB (insertSorted u (unionSorted I J)) then q ^ (2 * (r + 1) - (insertSorted u (unionSorted I J)).length) else 0))) := by
      intro I hI
      rw [sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N r) (allSubsetsUpTo_nodup N r)
        (mem_rowsUpTo_iff_mem_allSubsetsUpTo N r)]
      apply sumList_congr; intro J hJ
      obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
      obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
      rw [setUnion_eq_unionSorted hIc.1 hJc.1, Int.mul_sub, ← sumList_mul_left]
      congr 1
      · dsimp only [err]; unfold LasserreLocalizingExact.muBern
        cases badB (unionSorted I J)
        · simp
        · simp only [↓reduceIte, one_pow_int, Int.one_mul]
          have hUI := length_union_add_inter hIc.1 hJc.1
          have hexp : 2 * t - (unionSorted I J).length = 2 + (2 * r - (unionSorted I J).length) := by omega
          rw [hexp, Int.pow_add]; ac_rfl
      · apply sumList_congr; intro u _
        rw [setUnion_singleton_eq_insertSorted (unionSorted_pairwise hIc.1 hJc.1) u]
        dsimp only [err]; unfold LasserreLocalizingExact.muBern
        rw [hr_succ]; cases badB (insertSorted u (unionSorted I J))
        · simp
        · simp only [↓reduceIte, one_pow_int, Int.one_mul]
    rw [sumList_congr hinner, sumList_congr (fun I _ => sumList_sub _ _ _), sumList_sub]
    congr 1
    · rw [sumList_congr (fun I _ => sumList_mul_left _ _ _), sumList_mul_left,
          sumList_congr (fun I _ => sumList_mul_left _ _ _), sumList_mul_left,
          quad_bad_eq_sum_deltaInt N r hq_pos badB v]
    · rw [sumList_congr (fun I _ => sumList_swap _ P _), sumList_swap]
      apply sumList_congr; intro u _
      exact quad_bad_shift_eq_sum_deltaShiftInt N r u hq_pos badB v
  -- Bound 1: `(k + 1) * (k - 1)^2 * |∑ U_A U_B Δ(A, B)| ≤ diagSum`!
  have hMainDom : ((k + 1 : Nat) : Int) * (((k : Int) - 1) * ((k : Int) - 1)) *
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B)) ≤ diagSum := by
    have hC_pos : 0 < ((k + 1 : Nat) : Int) * (((k : Int) - 1) * ((k : Int) - 1)) :=
      Int.mul_pos (by omega) (Int.mul_pos hk1_pos hk1_pos)
    have hM0_le : maxDeltaDegree r k Δ₂ ≤ maxDeltaDegree t k Δ₂ := by
      unfold maxDeltaDegree
      have hbase : r + r * r * (Δ₂ * k) + 1 ≤ t + t * t * (Δ₂ * k) + 1 := by
        have hrr : r * r ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
        have hrm : r * r * (Δ₂ * k) ≤ t * t * (Δ₂ * k) := Nat.mul_le_mul_right _ hrr
        omega
      exact Nat.le_trans (Nat.pow_le_pow_left hbase r) (Nat.pow_le_pow_right (by omega) (by omega))
    have hd := (symmetric_amgm_dom (N := N) (r := r) (q := q) (S := 1)
      (C := ((k + 1 : Nat) : Int) * (((k : Int) - 1) * ((k : Int) - 1))) (M := M)
      hq2 (by decide) hC_pos hM1 (deltaInt 1 q badB) U
      (fun A hA B hB => deltaInt_symm 1 q badB (mem_allSubsetsUpTo.mp hA).1.1 (mem_allSubsetsUpTo.mp hB).1.1)
      (fun A hA => by
        have h1 := deltaInt_row_support_le (p := 1) (q := q) H (by omega : r + 2 ≤ k) hA
        have hto : Int.toNat M = maxDeltaDegree t k Δ₂ := rfl
        rw [hto]; exact Nat.le_trans h1 hM0_le)
      (fun A hA B hB => by
        obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
        have habs := abs_deltaInt_le (by decide : (0 : Int) < 1) (by omega : (1 : Int) ≤ q) hmin hAc.1 hBc.1
        rw [Int.one_mul, Int.one_mul]
        let C := ((k + 1 : Nat) : Int) * (((k : Int) - 1) * ((k : Int) - 1))
        have hCM_nn : 0 ≤ C * M := Int.mul_nonneg (by omega) hM_nn
        by_cases hkAB : k ≤ A.length + B.length
        · rw [ite_eq_left hkAB, one_pow_int, Int.mul_one] at habs
          let s := A.length + B.length
          have hB_nn : 0 ≤ (2 : Int) ^ s * q ^ (s - k) := Int.mul_nonneg (pow_nonneg_int (by decide) s) (pow_nonneg_int (by omega) _)
          have h1 : (C * M * deltaInt 1 q badB A B) * (C * M * deltaInt 1 q badB A B) ≤
              (C * M * ((2 : Int) ^ s * q ^ (s - k))) * (C * M * ((2 : Int) ^ s * q ^ (s - k))) := by
            have hl : (C * M * deltaInt 1 q badB A B) * (C * M * deltaInt 1 q badB A B) =
                (C * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) * (C * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by
              calc (C * M * deltaInt 1 q badB A B) * (C * M * deltaInt 1 q badB A B)
                  = (C * M * (C * M)) * (deltaInt 1 q badB A B * deltaInt 1 q badB A B) := by ac_rfl
                _ = (C * M * (C * M)) * ((Int.natAbs (deltaInt 1 q badB A B) : Int) * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by rw [sq_eq_natAbs_sq (deltaInt 1 q badB A B)]
                _ = (C * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) * (C * M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by ac_rfl
            rw [hl]
            exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left habs hCM_nn) (Int.mul_le_mul_of_nonneg_left habs hCM_nn)
              (Int.mul_nonneg hCM_nn (Int.natCast_nonneg _)) (Int.mul_nonneg hCM_nn hB_nn)
          have h2s_pos : 0 < (2 : Int) ^ s := pow_pos_int (by decide) s
          suffices hmul2s :
              (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ (s - k))) * (C * M * ((2 : Int) ^ s * q ^ (s - k)))) ≤
              (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) by
            exact Int.le_trans h1 (Int.le_of_mul_le_mul_left hmul2s h2s_pos)
          rw [← Int.pow_add, show A.length + B.length = s from rfl, two_mul_pow_eq]
          have hq_le : q ^ s ≤ (2 * (q - 1)) ^ s := pow_le_pow_left_int (by omega) (by omega) s
          have h8s : (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ (s - k))) * (C * M * ((2 : Int) ^ s * q ^ (s - k)))) =
              (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * (s - k)) := by
            have hq2' : q ^ (s - k) * q ^ (s - k) = q ^ (2 * (s - k)) := by
              rw [← Int.pow_add, show (s - k) + (s - k) = 2 * (s - k) by omega]
            calc (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ (s - k))) * (C * M * ((2 : Int) ^ s * q ^ (s - k))))
                = (C * M * (C * M) * ((2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s)) * (q ^ (s - k) * q ^ (s - k)) := by ac_rfl
              _ = (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * (s - k)) := by rw [two_cube_pow_eq, hq2']
          rw [h8s]
          have hexp_s : s = 2 * (s - k) + (2 * k - s) := by omega
          have hq_split : q ^ s = q ^ (2 * k - s) * q ^ (2 * (s - k)) := by
            conv => lhs; rw [hexp_s]; rw [Int.pow_add, Int.mul_comm]
          have hq2_le : q * q ≤ q ^ (2 * k - s) := by
            have h1' : q ^ 2 ≤ q ^ (2 * k - s) := pow_le_pow_right_int (by omega) (by omega)
            have h2' : q ^ 2 = q * q := by simp [Int.pow_succ]
            omega
          have hC_le : C ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) := by
            dsimp only [C]
            have hkk : ((k : Int) - 1) * ((k : Int) - 1) ≤ (k : Int) * (k : Int) :=
              Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
            exact Int.mul_le_mul_of_nonneg_left hkk (by omega)
          have hCM8_le : C * M * (8 : Int) ^ t ≤ q := by
            have h1' : C * M * (8 : Int) ^ t ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * M * (8 : Int) ^ t :=
              Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hC_le hM_nn) (by omega)
            omega
          have hCM8_sq : C * M * (C * M) * (8 : Int) ^ s ≤ q * q := by
            have h8sle : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * t) := pow_le_pow_right_int (by decide) (by omega)
            have h82t : (8 : Int) ^ (2 * t) = (8 : Int) ^ t * (8 : Int) ^ t := by
              rw [← Int.pow_add, show t + t = 2 * t by omega]
            calc C * M * (C * M) * (8 : Int) ^ s
                ≤ C * M * (C * M) * (8 : Int) ^ (2 * t) := Int.mul_le_mul_of_nonneg_left h8sle (Int.mul_nonneg hCM_nn hCM_nn)
              _ = (C * M * (8 : Int) ^ t) * (C * M * (8 : Int) ^ t) := by rw [h82t]; ac_rfl
              _ ≤ q * q := Int.mul_le_mul hCM8_le hCM8_le (Int.mul_nonneg hCM_nn (by omega)) (by omega)
          have hfin : (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * (s - k)) ≤ q ^ s := by
            rw [hq_split]; exact Int.mul_le_mul_of_nonneg_right (by omega) (pow_nonneg_int (by omega) _)
          omega
        · rw [ite_eq_right hkAB] at habs
          have hze : deltaInt 1 q badB A B = 0 := by omega
          rw [hze, Int.mul_zero, Int.zero_mul]
          exact Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _))).1
    rw [Int.one_mul] at hd; exact hd
  -- Bound 2: For EACH `u ∈ P`, `-((k + 1) * (k - 1) * ∑ U_A U_B Δ_u(A, B)) ≤ q^2 * diagSum`!
  have hShiftDom : ∀ u : Nat,
      -(((k + 1 : Nat) : Int) * ((k : Int) - 1) *
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaShiftInt u q badB A B))) ≤
      q ^ 2 * diagSum := by
    intro u
    have hC_pos : 0 < ((k + 1 : Nat) : Int) * ((k : Int) - 1) := Int.mul_pos (by omega) hk1_pos
    exact (symmetric_amgm_dom (N := N) (r := r) (q := q) (S := q ^ 2)
      (C := ((k + 1 : Nat) : Int) * ((k : Int) - 1)) (M := M)
      hq2 (pow_nonneg_int (by omega) 2) hC_pos hM1 (deltaShiftInt u q badB) U
      (fun A hA B hB => deltaShiftInt_symm u q badB (mem_allSubsetsUpTo.mp hA).1.1 (mem_allSubsetsUpTo.mp hB).1.1)
      (fun A hA => by
        have h1 := deltaShiftInt_row_support_le (q := q) (u := u) H ht hkt hA
        have hto : Int.toNat M = maxDeltaDegree t k Δ₂ := rfl
        rw [hto]; exact h1)
      (fun A hA B hB => by
        obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
        have habs := abs_deltaShiftInt_le (q := q) (u := u) (by omega) hmin hAc.1 hBc.1
        let C := ((k + 1 : Nat) : Int) * ((k : Int) - 1)
        have hCM_nn : 0 ≤ C * M := Int.mul_nonneg (by omega) hM_nn
        by_cases hkAB : k ≤ A.length + B.length + 1
        · rw [ite_eq_left hkAB] at habs
          let s := A.length + B.length
          let e := s + 2 - k
          have hB_nn : 0 ≤ (2 : Int) ^ s * q ^ e := Int.mul_nonneg (pow_nonneg_int (by decide) s) (pow_nonneg_int (by omega) e)
          have h1 : (C * M * deltaShiftInt u q badB A B) * (C * M * deltaShiftInt u q badB A B) ≤
              (C * M * ((2 : Int) ^ s * q ^ e)) * (C * M * ((2 : Int) ^ s * q ^ e)) := by
            have hl : (C * M * deltaShiftInt u q badB A B) * (C * M * deltaShiftInt u q badB A B) =
                (C * M * (Int.natAbs (deltaShiftInt u q badB A B) : Int)) * (C * M * (Int.natAbs (deltaShiftInt u q badB A B) : Int)) := by
              calc (C * M * deltaShiftInt u q badB A B) * (C * M * deltaShiftInt u q badB A B)
                  = (C * M * (C * M)) * (deltaShiftInt u q badB A B * deltaShiftInt u q badB A B) := by ac_rfl
                _ = (C * M * (C * M)) * ((Int.natAbs (deltaShiftInt u q badB A B) : Int) * (Int.natAbs (deltaShiftInt u q badB A B) : Int)) := by rw [sq_eq_natAbs_sq (deltaShiftInt u q badB A B)]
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
              _ = q ^ 4 * (2 * (q - 1)) ^ s := by rw [two_mul_pow_eq]
          rw [hrhs]
          have hq4s_le : q ^ (4 + s) ≤ q ^ 4 * (2 * (q - 1)) ^ s := by
            rw [Int.pow_add]
            exact Int.mul_le_mul_of_nonneg_left (pow_le_pow_left_int (by omega) (by omega) s) (pow_nonneg_int (by omega) 4)
          have h8s : (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ e)) * (C * M * ((2 : Int) ^ s * q ^ e))) =
              (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * e) := by
            have hqe : q ^ e * q ^ e = q ^ (2 * e) := by rw [← Int.pow_add, show e + e = 2 * e by omega]
            calc (2 : Int) ^ s * ((C * M * ((2 : Int) ^ s * q ^ e)) * (C * M * ((2 : Int) ^ s * q ^ e)))
                = (C * M * (C * M) * ((2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s)) * (q ^ e * q ^ e) := by ac_rfl
              _ = (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * e) := by rw [two_cube_pow_eq, hqe]
          rw [h8s]
          -- Exact exponent identity: `4 + s = 2 * e + (2 * k - s)`, with `2 * k - s ≥ 6 ≥ 2`!
          have hexp_s : 4 + s = 2 * e + (2 * k - s) := by dsimp only [e]; omega
          have hq_split : q ^ (4 + s) = q ^ (2 * k - s) * q ^ (2 * e) := by
            conv => lhs; rw [hexp_s]; rw [Int.pow_add, Int.mul_comm]
          have hq2_le : q * q ≤ q ^ (2 * k - s) := by
            have h1' : q ^ 2 ≤ q ^ (2 * k - s) := pow_le_pow_right_int (by omega) (by omega)
            have h2' : q ^ 2 = q * q := by simp [Int.pow_succ]
            omega
          have hC_le : C ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) := by
            dsimp only [C]
            have hkk : (k : Int) - 1 ≤ (k : Int) * (k : Int) := by
              have : (1 : Int) * (k : Int) ≤ (k : Int) * (k : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            exact Int.mul_le_mul_of_nonneg_left hkk (by omega)
          have hCM8_le : C * M * (8 : Int) ^ t ≤ q := by
            have h1' : C * M * (8 : Int) ^ t ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * M * (8 : Int) ^ t :=
              Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hC_le hM_nn) (by omega)
            omega
          have hCM8_sq : C * M * (C * M) * (8 : Int) ^ s ≤ q * q := by
            have h8sle : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * t) := pow_le_pow_right_int (by decide) (by omega)
            have h82t : (8 : Int) ^ (2 * t) = (8 : Int) ^ t * (8 : Int) ^ t := by
              rw [← Int.pow_add, show t + t = 2 * t by omega]
            calc C * M * (C * M) * (8 : Int) ^ s
                ≤ C * M * (C * M) * (8 : Int) ^ (2 * t) := Int.mul_le_mul_of_nonneg_left h8sle (Int.mul_nonneg hCM_nn hCM_nn)
              _ = (C * M * (8 : Int) ^ t) * (C * M * (8 : Int) ^ t) := by rw [h82t]; ac_rfl
              _ ≤ q * q := Int.mul_le_mul hCM8_le hCM8_le (Int.mul_nonneg hCM_nn (by omega)) (by omega)
          have hfin : (C * M * (C * M) * (8 : Int) ^ s) * q ^ (2 * e) ≤ q ^ (4 + s) := by
            rw [hq_split]; exact Int.mul_le_mul_of_nonneg_right (by omega) (pow_nonneg_int (by omega) _)
          omega
        · rw [ite_eq_right hkAB] at habs
          have hze : deltaShiftInt u q badB A B = 0 := by omega
          rw [hze, Int.mul_zero, Int.zero_mul]
          exact Int.mul_nonneg (Int.mul_nonneg (pow_nonneg_int (by omega) 2) (pow_nonneg_int (by omega) 2))
            (Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _)))).2
  -- Combine Bound 1 + `k` copies of Bound 2 against `(k + 1) * q^2 * diagSum`!
  have hMainScaled : ((k + 1 : Nat) : Int) * (((k : Int) - 1) * (((k : Int) - 1) * (q ^ 2 *
      sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B))))) ≤
      q ^ 2 * diagSum := by
    have h1 := Int.mul_le_mul_of_nonneg_left hMainDom (pow_nonneg_int (by omega : 0 ≤ q) 2)
    have hre : q ^ 2 * (((k + 1 : Nat) : Int) * (((k : Int) - 1) * ((k : Int) - 1)) *
        sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B))) =
        ((k + 1 : Nat) : Int) * (((k : Int) - 1) * (((k : Int) - 1) * (q ^ 2 *
          sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B))))) := by ac_rfl
    omega
  have hSumShift :
      -((k + 1 : Nat) : Int) * (((k : Int) - 1) * sumList P (fun u =>
        sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaShiftInt u q badB A B)))) ≤
      (k : Int) * (q ^ 2 * diagSum) := by
    have hrew : -((k + 1 : Nat) : Int) * (((k : Int) - 1) * sumList P (fun u =>
        sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaShiftInt u q badB A B)))) =
        sumList P (fun u => -(((k + 1 : Nat) : Int) * ((k : Int) - 1) *
          sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaShiftInt u q badB A B)))) := by
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro u _; grind
    rw [hrew]
    have hle := sumList_le (L := P) (fun u _ => hShiftDom u)
    rw [sumList_const, hPlen] at hle; exact hle
  have herr_bound :
      ((k + 1 : Nat) : Int) * (((k : Int) - 1) * LasserreLocalizingExact.quadLocalizing k t N P err v) ≤
      ((k + 1 : Nat) : Int) * (q ^ 2 * diagSum) := by
    rw [herr_eq, Int.mul_sub, Int.mul_sub]
    have hre1 : -(((k + 1 : Nat) : Int) * (((k : Int) - 1) * sumList P (fun u =>
        sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaShiftInt u q badB A B))))) =
        -((k + 1 : Nat) : Int) * (((k : Int) - 1) * sumList P (fun u =>
          sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaShiftInt u q badB A B)))) := by grind
    have hk1_rhs : ((k + 1 : Nat) : Int) * (q ^ 2 * diagSum) = q ^ 2 * diagSum + (k : Int) * (q ^ 2 * diagSum) := by
      have : ((k + 1 : Nat) : Int) = 1 + (k : Int) := by omega
      rw [this, Int.add_mul, Int.one_mul]
    omega
  have hslack := krawtchouk_shift_localizing_slack ht hkt hPsi hPlen hPlt hq_ge_k v
  have hcomb : 0 ≤ ((k + 1 : Nat) : Int) * (((k : Int) - 1) *
      LasserreLocalizingExact.quadLocalizing k t N P (bernoulliMoment t 1 q badB) v) := by
    rw [hloc_split, Int.mul_sub, Int.mul_sub]
    have hslack_mul := Int.mul_le_mul_of_nonneg_left hslack (by omega : (0 : Int) ≤ ((k + 1 : Nat) : Int))
    dsimp only [diagSum, U, r] at herr_bound
    omega
  have hfac_pos : 0 < ((k + 1 : Nat) : Int) * ((k : Int) - 1) := Int.mul_pos (by omega) hk1_pos
  have hmul_nn : ((k + 1 : Nat) : Int) * ((k : Int) - 1) * 0 ≤
      ((k + 1 : Nat) : Int) * ((k : Int) - 1) *
        LasserreLocalizingExact.quadLocalizing k t N P (bernoulliMoment t 1 q badB) v := by
    rw [Int.mul_zero, Int.mul_assoc]; exact hcomb
  exact Int.le_of_mul_le_mul_left hmul_nn hfac_pos

/-! ## Section 5. Headline Universal Sub-Krawtchouk Theorems & Concrete Corollaries -/

/-- **HEADLINE THEOREM 1 — UNIVERSAL SUB-KRAWTCHOUK HYPERGRAPH FULL-LOCALIZING BARRIER (`k ≥ t + 2`)**:
    For EVERY Lasserre order `t ≥ 2`, EVERY uniformity `k ≥ t + 2`, EVERY pair-codegree `Δ₂`,
    EVERY `N : Nat`, and EVERY `k`-uniform hypergraph `E` on `[0, N)` backed by
    `H : BoundedCodegreeHypergraph k Δ₂ badB`, there exists a non-negative integer-scaled
    pseudo-distribution `μ` satisfying FULL `FeasibleHyperLocLasserre k t N E` with density
    `1 / universalLocDenom t k Δ₂` (completely independent of `N`!). -/
theorem hypergraph_subkrawtchouk_loc_barrier {k Δ₂ t N : Nat} {badB : List Nat → Bool}
    {E : List (List Nat)}
    (H : BoundedCodegreeHypergraph k Δ₂ badB)
    (ht : 2 ≤ t) (hkt : t + 2 ≤ k)
    (hE : KrawtchoukLocalizingHypergraphs.IsUniformHypergraph k N E)
    (hE_edges : ∀ e ∈ E, H.isEdge e) :
    let q : Int := universalLocDenom t k Δ₂
    ∃ μ : List Nat → Int,
      KrawtchoukLocalizingHypergraphs.FeasibleHyperLocLasserre k t N E (q ^ (2 * t)) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * q ^ (2 * t) := by
  intro q
  have hM_nn : 0 ≤ (maxDeltaDegree t k Δ₂ : Int) := Int.natCast_nonneg _
  have h8t_nn : 0 ≤ (8 : Int) ^ t := pow_nonneg_int (by decide) t
  have hq_ge_u : universalDenom t k Δ₂ ≤ q := by
    dsimp only [q]; unfold universalDenom universalLocDenom
    have hkk : (1 : Int) ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) := by
      have hk1 : (1 : Int) ≤ (k : Int) := by omega
      have hkk0 : (1 : Int) ≤ (k : Int) * (k : Int) := Int.mul_le_mul hk1 hk1 (by decide) (by omega)
      have hkk1 : (1 : Int) ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) :=
        Int.mul_le_mul (by omega : (1 : Int) ≤ ((k + 1 : Nat) : Int)) hkk0 (by decide) (by omega)
      exact hkk1
    have hmul := Int.mul_le_mul_of_nonneg_right hkk (Int.mul_nonneg h8t_nn hM_nn)
    rw [Int.one_mul] at hmul
    have hre : ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * ((8 : Int) ^ t * (maxDeltaDegree t k Δ₂ : Int)) =
        ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * (8 : Int) ^ t * (maxDeltaDegree t k Δ₂ : Int) := by ac_rfl
    omega
  have hq2 : 2 ≤ q := Int.le_trans (universalDenom_ge_two t k Δ₂) hq_ge_u
  have hsingle : ∀ i, i < N → badB [i] = false := by
    intro i _
    cases h : badB [i] with
    | false => rfl
    | true =>
      obtain ⟨e, hedge, hsub⟩ := (H.bad_iff_exists_edge [i] (List.pairwise_singleton _ _)).mp h
      have hle := nodup_length_le_of_subset e [i] (H.edge_nodup e hedge) hsub
      have hek := H.edge_len e hedge; simp at hle; omega
  refine ⟨bernoulliMoment t 1 q badB, ⟨pow_pos_int (by omega) (2 * t), ?_, ?_, ?_, ?_⟩,
    bernoulliMoment_nonneg (by decide) (by omega) badB, ?_⟩
  · -- `norm_empty`
    have h0 : badB [] = false := by
      cases h : badB [] with
      | false => rfl
      | true =>
        obtain ⟨e, hedge, hsub⟩ := (H.bad_iff_exists_edge [] List.Pairwise.nil).mp h
        have hle := nodup_length_le_of_subset e [] (H.edge_nodup e hedge) hsub
        have hek := H.edge_len e hedge; rw [List.length_nil] at hle; omega
    simp [bernoulliMoment, h0]
  · -- `edge_zero`
    intro e he S hSsi hsub _
    have hSp := (strictInc_iff_pairwise S).mp hSsi
    have hbad : badB S = true := (H.bad_iff_exists_edge S hSp).mpr ⟨e, hE_edges e he, hsub⟩
    simp [bernoulliMoment, hbad]
  · -- `moment_psd`
    intro v
    rw [quadMoment_eq_quadLasserre]
    exact bounded_codegree_moment_psd_of_ge H hkt hq_ge_u v
  · -- `loc_psd`
    intro e he v
    obtain ⟨hesi, helen, helt⟩ := hE e he
    exact bounded_codegree_loc_psd_of_ge H ht hkt hesi helen helt (Int.le_refl q) v
  · -- objective
    rw [sumObj_LLE_eq_sumObjLasserre]
    have hobj := bernoulliMoment_sumObj N t (by omega) 1 q badB hsingle
    rw [Int.one_mul] at hobj; exact hobj

/-- **HEADLINE THEOREM 2 — UNIVERSAL SUB-KRAWTCHOUK `H_k(N)` FULL-LOCALIZING LINEAR BLINDNESS
    (ALL `t ≥ 2`, ALL `k ≥ t + 2`, ALL `N : Nat`)**:
    For EVERY Lasserre order `t ≥ 2`, EVERY progression length `k ≥ t + 2`, and EVERY `N : Nat`,
    there exists a non-negative integer-scaled pseudo-distribution `μ` satisfying FULL
    `FeasibleLocLasserre k t N (q ^ (2 * t)) μ` (Order-`t` moment PSD `M_t ⪰ 0`, exact `k`-AP
    vanishing, AND ALL Order-`(t - 1)` `k`-AP localizing matrices `M_{t-1}(g_P · μ) ⪰ 0`),
    achieving unconditional linear density **`L_t^{\mathrm{loc}+}(H_k(N)) ≥ N / universalLocDenom t k (k * (k - 1) / 2)`**! -/
theorem lasserre_loc_linear_blindness_all_k_ge_t_plus_2 (t k N : Nat) (ht : 2 ≤ t) (hkt : t + 2 ≤ k) :
    let q : Int := universalLocDenom t k (k * (k - 1) / 2)
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre k t N (q ^ (2 * t)) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * q ^ (2 * t) := by
  intro q
  let H := kapHypergraph k (by omega : 2 ≤ k)
  have hM_nn : 0 ≤ (maxDeltaDegree t k (k * (k - 1) / 2) : Int) := Int.natCast_nonneg _
  have h8t_nn : 0 ≤ (8 : Int) ^ t := pow_nonneg_int (by decide) t
  have hq_ge_u : universalDenom t k (k * (k - 1) / 2) ≤ q := by
    dsimp only [q]; unfold universalDenom universalLocDenom
    have hkk : (1 : Int) ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) := by
      have hk1 : (1 : Int) ≤ (k : Int) := by omega
      have hkk0 : (1 : Int) ≤ (k : Int) * (k : Int) := Int.mul_le_mul hk1 hk1 (by decide) (by omega)
      have hkk1 : (1 : Int) ≤ ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) :=
        Int.mul_le_mul (by omega : (1 : Int) ≤ ((k + 1 : Nat) : Int)) hkk0 (by decide) (by omega)
      exact hkk1
    have hmul := Int.mul_le_mul_of_nonneg_right hkk (Int.mul_nonneg h8t_nn hM_nn)
    rw [Int.one_mul] at hmul
    have hre : ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * ((8 : Int) ^ t * (maxDeltaDegree t k (k * (k - 1) / 2) : Int)) =
        ((k + 1 : Nat) : Int) * ((k : Int) * (k : Int)) * (8 : Int) ^ t * (maxDeltaDegree t k (k * (k - 1) / 2) : Int) := by ac_rfl
    omega
  have hq2 : 2 ≤ q := Int.le_trans (universalDenom_ge_two t k (k * (k - 1) / 2)) hq_ge_u
  have hsingle : ∀ i, i < N → hasKAPBool k [i] = false := by
    intro i _
    cases h : hasKAPBool k [i] with
    | false => rfl
    | true =>
      have hge := hasKAPBool_min_length (by omega : 2 ≤ k) (List.pairwise_singleton _ _) h
      simp at hge; omega
  refine ⟨bernoulliMoment t 1 q (hasKAPBool k), ⟨pow_pos_int (by omega) (2 * t), ?_, ?_, ?_, ?_⟩,
    bernoulliMoment_nonneg (by decide) (by omega) (hasKAPBool k), ?_⟩
  · -- `norm`
    have h0 : hasKAPBool k [] = false := rfl
    simp [bernoulliMoment, h0]
  · -- `ap_zero`
    intro S _ _ _ hkap
    have hbad : hasKAPBool k S = true := (hasKAPBool_eq_true_iff (by omega : 2 ≤ k)).mpr hkap
    simp [bernoulliMoment, hbad]
  · -- `moment_psd`
    intro v
    rw [quadMoment_eq_quadLasserre]
    exact bounded_codegree_moment_psd_of_ge H hkt hq_ge_u v
  · -- `loc_psd`
    intro a d hd hbound v
    exact bounded_codegree_loc_psd_of_ge H ht hkt (LasserreLocalizingExact.strictInc_apList hd)
      (LasserreLocalizingExact.apList_length k a d)
      (fun u hu => by
        rcases LasserreLocalizingExact.mem_apList_iff.mp hu with ⟨i, hi, rfl⟩
        have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega)
      (Int.le_refl q) v
  · -- objective
    rw [sumObj_LLE_eq_sumObjLasserre]
    have hobj := bernoulliMoment_sumObj N t (by omega) 1 q (hasKAPBool k) hsingle
    rw [Int.one_mul] at hobj; exact hobj

/-- **COROLLARY 2A (`t = 3, k = 5`)**: Degree-6 Full-Localizing SoS Linear Blindness on 5-APs
    (`k = 5 < 6 = 2t`), crossing BELOW the Krawtchouk critical boundary for EVERY `N : Nat`! -/
theorem lasserre3_H5_loc_barrier_all_N (N : Nat) :
    let q : Int := universalLocDenom 3 5 10
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 5 3 N (q ^ 6) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * q ^ 6 :=
  lasserre_loc_linear_blindness_all_k_ge_t_plus_2 3 5 N (by decide) (by decide)

/-- **COROLLARY 2B (`t = 4, k = 6`)**: Degree-8 Full-Localizing SoS Linear Blindness on 6-APs
    (`k = 6 < 8 = 2t`), two full degrees past the Krawtchouk boundary for EVERY `N : Nat`! -/
theorem lasserre4_H6_loc_barrier_all_N (N : Nat) :
    let q : Int := universalLocDenom 4 6 15
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 6 4 N (q ^ 8) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * q ^ 8 :=
  lasserre_loc_linear_blindness_all_k_ge_t_plus_2 4 6 N (by decide) (by decide)

/-- **COROLLARY 2C (`t = 5, k = 7`)**: Degree-10 Full-Localizing SoS Linear Blindness on 7-APs
    (`k = 7 < 10 = 2t`), three full degrees past the Krawtchouk boundary for EVERY `N : Nat`! -/
theorem lasserre5_H7_loc_barrier_all_N (N : Nat) :
    let q : Int := universalLocDenom 5 7 21
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 7 5 N (q ^ 10) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * q ^ 10 :=
  lasserre_loc_linear_blindness_all_k_ge_t_plus_2 5 7 N (by decide) (by decide)

/-- Explicit positive denominator verification & non-vacuity witness at `t = 3, k = 5, N = 20`. -/
theorem subkrawtchouk_universal_nonvacuity_k5_t3 :
    0 < universalLocDenom 3 5 10 ∧
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 5 3 20 ((universalLocDenom 3 5 10) ^ 6) μ ∧
      universalLocDenom 3 5 10 * LasserreLocalizingExact.sumObj 20 μ = 20 * (universalLocDenom 3 5 10) ^ 6 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨μ, hfeas, _, hobj⟩ := lasserre3_H5_loc_barrier_all_N 20
  exact ⟨μ, hfeas, hobj⟩

end SubKrawtchoukUniversalLoc
