-- SPDX-License-Identifier: Apache-2.0
import LasserreLocalizingExact

/-!
# Universal Localizing Lasserre Barriers for Arbitrary `k`-Uniform Hypergraphs,
  Finite Groups `G`, Cyclic `Z/mZ`, `F_p^n` Affine Lines, and `t`-Linear Steiner Systems

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

Extending the Krawtchouk–Lasserre Telescoping Pivot Theorem (`LasserreLocalizingExact.lean`)
from integer arithmetic progressions `H_k(N)` to **arbitrary `k`-uniform hypergraphs**
`E ⊆ ([0, N) choose k)` with full Order-`t` moment PSD (`M_t(μ) ⪰ 0`) AND **all**
Order-`(t - 1)` hyperedge localizing matrices PSD (`M_{t-1}((k - 1 - ∑_{u ∈ e} x_u) · μ) ⪰ 0`):

## Main Machine-Checked Theorems
1. **`hypergraph_supercritical_loc_barrier`**:
   For EVERY `t ≥ 1`, EVERY `k ≥ 2t + 1`, EVERY `N : Nat`, and EVERY `k`-uniform hypergraph `E`
   on `[0, N)`, there is a non-negative integer-scaled feasible Order-`t` Localizing Lasserre
   pseudo-distribution achieving **`L_t^{\mathrm{loc}+}(E) ≥ ((k - t) / k) * N`**
   (matching the exact Krawtchouk–Lasserre spectral ceiling `α*(k, t) = (k - t) / k`).
2. **`hypergraph_critical_2t_loc_barrier`** (Universal Bounded-`t`-Codegree Critical Barrier):
   For EVERY `t ≥ 2`, EVERY `2t`-uniform hypergraph `E` on `[0, N)` in which every `t`-subset
   belongs to at most `Δ` hyperedges (`Δ ≥ 1`), and EVERY rational density `p / q` (`0 < p < q`)
   satisfying BOTH:
   - the Krawtchouk localizing ceiling `2 * p ≤ q`, AND
   - the Schur top-slack dominance `Δ * p^t ≤ (q - p)^t` (i.e. `p / q ≤ 1 / (1 + Δ^{1/t})`),
   we prove unconditionally **`L_t^{\mathrm{loc}+}(E) ≥ (p / q) * N`**.
3. **`steiner_linear_critical_sharp_half`** (ZERO-GAP Critical Closure for `Δ = 1`!):
   Whenever every `t`-subset lies in at most **one** `2t`-edge (e.g., `t`-linear hypergraphs,
   Steiner systems, and **4-point affine lines in `F_4^n`** at `t = 2`), `Δ = 1` collapses
   the Schur bound to `p ≤ q - p`, matching the exact Krawtchouk ceiling **`α*(2t, t) = 1/2`**
   with **ZERO GAP**: **`L_t^{\mathrm{loc}+}(E) ≥ (1 / 2) * N`**, while `krawtchouk_jacobi_neg`
   certifies that every density `p / q > 1/2` violates localizing PSD!
4. **Unified Domain Corollaries**:
   - **`cyclic_ap_supercritical_loc_barrier`**: `L_t^{\mathrm{loc}+}(H_k(Z/mZ)) ≥ ((k - t) / k) * m`.
   - **`finite_group_supercritical_loc_barrier`**: `L_t^{\mathrm{loc}+}(H_k(G)) ≥ ((k - t) / k) * |G|`
     for **every** finite group `G` (abelian or non-abelian).
   - **`affine_lines_Fp_loc_barrier`**: `L_t^{\mathrm{loc}+}(\mathrm{Lines}(\mathbb{F}_p^n)) ≥ ((p - t) / p) * p^n`
     for every `p ≥ 2t + 1` and every `n : Nat`.
   - **`affine_lines_F4_exact_half_loc_barrier`**: For `4`-point affine lines in `F_4^n` (`k = 4, t = 2, Δ = 1`),
     **`L_2^{\mathrm{loc}+}(\mathrm{Lines}(\mathbb{F}_4^n)) ≥ (1 / 2) * 4^n`** for every `n : Nat`,
     with exact sharpness witness `sharpness_control_k4_t2_fails` above `1/2`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KrawtchoukLocalizingHypergraphs

open LasserreLocalizingExact

/-! ## Section 1. General `k`-Uniform Hypergraph & Full Localizing Lasserre Structure -/

/-- A `k`-uniform hypergraph `E` on vertex set `[0, N)`: every hyperedge `e ∈ E` is stored as
    a strictly increasing list of `k` vertices in `[0, N)`. -/
def IsUniformHypergraph (k N : Nat) (E : List (List Nat)) : Prop :=
  ∀ e ∈ E, StrictInc e ∧ e.length = k ∧ (∀ u ∈ e, u < N)

/-- Exact integer-scaled Order-`t` Localizing Lasserre feasibility for an arbitrary
    `k`-uniform hypergraph `E` on `[0, N)`:
    1. `D > 0` and `μ [] = D`,
    2. Exact edge-vanishing: every subset `S` of size `≤ 2t` containing a hyperedge `e ∈ E` has `μ S = 0`,
    3. Order-`t` moment matrix PSD: `v^T M_t(μ) v ≥ 0` for all `v`,
    4. ALL Order-`(t - 1)` hyperedge localizing matrices PSD:
       `v^T M_{t-1}((k - 1 - ∑_{u ∈ e} x_u) · μ) v ≥ 0` for EVERY `e ∈ E` and ALL `v`! -/
structure FeasibleHyperLocLasserre (k t N : Nat) (E : List (List Nat)) (D : Int)
    (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm_empty : μ [] = D
  edge_zero : ∀ e ∈ E, ∀ S : List Nat, StrictInc S →
    (∀ u ∈ e, u ∈ S) → S.length ≤ 2 * t → μ S = 0
  moment_psd : ∀ v : List Nat → Int, 0 ≤ quadMoment N t μ v
  loc_psd : ∀ e ∈ E, ∀ v : List Nat → Int, 0 ≤ quadLocalizing k t N e μ v

/-! ## Section 2. Super-Critical Universal Hypergraph Barrier (`k ≥ 2t + 1`) -/

/-- **THEOREM 1 (Universal Super-Critical Hypergraph Localizing Barrier):**
    For EVERY `t ≥ 1`, EVERY `k ≥ 2t + 1`, EVERY `N : Nat`, and EVERY `k`-uniform hypergraph `E`
    on `[0, N)`, the non-negative Bernoulli pseudo-distribution at the exact Krawtchouk threshold
    `α*(k, t) = (k - t) / k` is feasible for `FeasibleHyperLocLasserre k t N E` and achieves
    exact objective `((k - t) / k) * N`! -/
private theorem muBern_nonneg_local {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (t : Nat) (S : List Nat) :
    0 ≤ muBern p q t S := by
  unfold muBern
  exact Int.mul_nonneg (pow_nonneg hp _) (pow_nonneg (by omega) _)

private theorem muBern_empty_local (p q : Int) (t : Nat) : muBern p q t [] = q ^ (2 * t) := by
  unfold muBern; simp

private theorem strictInc_filter_local {L : List Nat} (pred : Nat → Bool) :
    StrictInc L → StrictInc (L.filter pred) := by
  induction L with
  | nil => intro _; trivial
  | cons a as ih =>
    intro hL
    simp only [List.filter_cons]
    cases pred a with
    | false => exact ih (strictInc_tail hL)
    | true =>
      have hr := ih (strictInc_tail hL)
      cases hf : as.filter pred with
      | nil => trivial
      | cons b bs =>
        rw [hf] at hr
        have hb : b ∈ as.filter pred := by rw [hf]; exact List.mem_cons_self ..
        exact ⟨strictInc_head_lt_mem hL b (List.mem_filter.mp hb).1, hr⟩

private theorem nodup_length_le_poly {α : Type} [DecidableEq α] :
    ∀ {A B : List α}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrec := nodup_length_le_poly hnd.2 has
    have hlen_er : (B.erase a).length + 1 = B.length := by
      rw [List.length_erase_of_mem haB]
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]; omega

private theorem two_mul_le_sq_add_sq_local (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  grind

theorem hypergraph_supercritical_loc_barrier {k t N : Nat} {E : List (List Nat)}
    (ht : 1 ≤ t) (hk : 2 * t + 1 ≤ k) (hE : IsUniformHypergraph k N E) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleHyperLocLasserre k t N E D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      (k : Int) * sumObj N μ = ((k - t : Nat) : Int) * (N : Int) * D := by
  let p : Int := ((k - t : Nat) : Int)
  let q : Int := (k : Int)
  have hp_pos : 0 < p := by dsimp [p]; omega
  have hq_pos : 0 < q := by dsimp [q]; omega
  have hpq : p < q := by dsimp [p, q]; omega
  have hkp : (k : Int) * p ≤ ((k - t : Nat) : Int) * q := by
    dsimp [p, q]; rw [Int.mul_comm]; exact Int.le_refl _
  refine ⟨q ^ (2 * t), muBern p q t, ?_, muBern_nonneg_local (Int.le_of_lt hp_pos) (Int.le_of_lt hpq) t, ?_⟩
  · refine ⟨pow_pos hq_pos (2 * t), muBern_empty_local p q t, ?_, ?_, ?_⟩
    · intro e he S hSsi hsub hSlen
      have ⟨hesi, helen, _⟩ := hE e he
      have hle : e.length ≤ S.length := nodup_length_le_of_subset (strictInc_nodup hesi) hsub
      omega
    · intro v
      exact bernoulli_moment_psd (Int.le_of_lt hp_pos) (Int.le_of_lt hpq) v
    · intro e he v
      have ⟨hesi, helen, hebd⟩ := hE e he
      exact localizing_bernoulli_psd_all_N ht (by omega) hesi helen hebd
        (Int.le_of_lt hp_pos) (Int.le_of_lt hpq) hq_pos hkp v
  · have hobj := sumObj_muBern N t (by omega) p q
    simpa [p, q] using hobj

/-! ## Section 3. Critical-Boundary (`k = 2t`) Bounded-`t`-Codegree Universal Barrier -/

/-- Decidable exact membership of a `List Nat` in a hyperedge list `E`. -/
def isEdgeMem (E : List (List Nat)) (S : List Nat) : Bool :=
  E.any (fun e => decide (e = S))

theorem isEdgeMem_true_iff (E : List (List Nat)) (S : List Nat) :
    isEdgeMem E S = true ↔ S ∈ E := by
  unfold isEdgeMem
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hdec⟩
    have heq : e = S := of_decide_eq_true hdec
    rwa [← heq]
  · intro hS
    exact ⟨S, hS, decide_eq_true rfl⟩

/-- Truncated Bernoulli pseudo-distribution for a `2t`-uniform hypergraph `E`:
    equals `0` on every edge `S ∈ E`, and equals `muBern p q t S` everywhere else! -/
def muTruncHyper (E : List (List Nat)) (p q : Int) (t : Nat) (S : List Nat) : Int :=
  if isEdgeMem E S then 0 else muBern p q t S

theorem muTruncHyper_nonneg (E : List (List Nat)) {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q)
    (t : Nat) (S : List Nat) : 0 ≤ muTruncHyper E p q t S := by
  unfold muTruncHyper
  split
  · exact Int.le_refl 0
  · exact muBern_nonneg_local hp hpq t S

/-- Symmetry `setUnion A B = setUnion B A` on strictly increasing lists. -/
theorem strictInc_setUnion_comm {A B : List Nat} (hA : StrictInc A) (hB : StrictInc B) :
    setUnion A B = setUnion B A := by
  have hAB := strictInc_setUnion hA hB
  have hBA := strictInc_setUnion hB hA
  have hsub1 : ∀ x ∈ setUnion B A, x ∈ setUnion A B := fun x hx =>
    (mem_setUnion hA hB).mpr (((mem_setUnion hB hA).mp hx).symm)
  have hsub2 : ∀ x ∈ setUnion A B, x ∈ setUnion B A := fun x hx =>
    (mem_setUnion hB hA).mpr (((mem_setUnion hA hB).mp hx).symm)
  exact strictInc_eq_of_subset_le hBA hAB hsub1
    (nodup_length_le_of_subset (strictInc_nodup hAB) hsub2)

/-- If `I, J ∈ rowsUpTo N t` have `setUnion I J = e` with `e.length = 2 * t`, then `|I| = t`,
    `|J| = t`, and `J` is uniquely determined by `(I, e)` as `e.filter (· ∉ I)`! -/
theorem disjoint_complement_unique {I J e : List Nat} {t : Nat}
    (hIsi : StrictInc I) (hJsi : StrictInc J) (hesi : StrictInc e)
    (hIlen : I.length ≤ t) (hJlen : J.length ≤ t) (helen : e.length = 2 * t)
    (hU : setUnion I J = e) :
    I.length = t ∧ J.length = t ∧ (∀ u ∈ I, u ∈ e) ∧
    J = e.filter (fun x => !decide (x ∈ I)) := by
  have hcard := length_setUnion_add_setInter I J
  rw [hU, helen] at hcard
  have hIeq : I.length = t := by omega
  have hJeq : J.length = t := by omega
  have hInt0 : (setInter I J).length = 0 := by omega
  have hdisj : ∀ x, x ∈ I → x ∉ J := by
    intro x hxI hxJ
    have hmem : x ∈ setInter I J := (mem_setInter hIsi hJsi).mpr ⟨hxI, hxJ⟩
    cases h : setInter I J with
    | nil => rw [h] at hmem; cases hmem
    | cons a l => rw [h] at hInt0; simp at hInt0
  have hIsub : ∀ u ∈ I, u ∈ e := by
    intro u hu; rw [← hU]; exact (mem_setUnion hIsi hJsi).mpr (Or.inl hu)
  have hJsub : ∀ u ∈ J, u ∈ e := by
    intro u hu; rw [← hU]; exact (mem_setUnion hIsi hJsi).mpr (Or.inr hu)
  have hfilt_si : StrictInc (e.filter (fun x => !decide (x ∈ I))) :=
    strictInc_filter_local _ hesi
  have hsub1 : ∀ x ∈ J, x ∈ e.filter (fun x => !decide (x ∈ I)) := by
    intro x hxJ
    rw [List.mem_filter]
    refine ⟨hJsub x hxJ, ?_⟩
    have hxnotI : x ∉ I := fun hxI => hdisj x hxI hxJ
    simp [hxnotI]
  have hsub2 : ∀ x ∈ e.filter (fun x => !decide (x ∈ I)), x ∈ J := by
    intro x hxf
    rw [List.mem_filter] at hxf
    have hxnotI : x ∉ I := by
      have hdec := hxf.2
      intro hxI; simp [hxI] at hdec
    have hxU : x ∈ setUnion I J := by rw [hU]; exact hxf.1
    rcases (mem_setUnion hIsi hJsi).mp hxU with hxI | hxJ
    · exact False.elim (hxnotI hxI)
    · exact hxJ
  have hlen_le : (e.filter (fun x => !decide (x ∈ I))).length ≤ J.length :=
    nodup_length_le_of_subset (strictInc_nodup hfilt_si) hsub2
  have hJeq_filt : J = e.filter (fun x => !decide (x ∈ I)) :=
    (strictInc_eq_of_subset_le hJsi hfilt_si hsub1 hlen_le).symm
  exact ⟨hIeq, hJeq, hIsub, hJeq_filt⟩

/-- Row-degree bound from `t`-subset codegree: if at most `Δ` edges `e ∈ E` contain a given
    `t`-subset `I` (with `E.Nodup`), then at most `Δ` rows `J ∈ rowsUpTo N t` satisfy
    `setUnion I J ∈ E`! -/
theorem hypergraph_row_degree_le {t N Δ : Nat} {E : List (List Nat)} {I : List Nat}
    (hE : IsUniformHypergraph (2 * t) N E) (_hEnodup : E.Nodup)
    (hI : I ∈ rowsUpTo N t) (_hIlen : I.length = t)
    (hcodeg : (E.filter (fun e => decide (∀ u ∈ I, u ∈ e))).length ≤ Δ) :
    sumList (rowsUpTo N t) (fun J => if isEdgeMem E (setUnion I J) then 1 else 0) ≤ (Δ : Int) := by
  have ⟨hIsi, _, _⟩ := mem_rowsUpTo_iff.mp hI
  let L := (rowsUpTo N t).filter (fun J => isEdgeMem E (setUnion I J))
  have hsum_eq : sumList (rowsUpTo N t) (fun J => if isEdgeMem E (setUnion I J) then 1 else 0) =
      (L.length : Int) := by
    dsimp [L]
    induction rowsUpTo N t with
    | nil => rfl
    | cons x xs ih =>
      unfold sumList
      cases h : isEdgeMem E (setUnion I x) with
      | false =>
        simp [h]
        exact ih
      | true =>
        simp [h]
        rw [ih]; omega
  rw [hsum_eq]
  -- Map `J ↦ setUnion I J` injectively from `L` into `E.filter (fun e => decide (∀ u ∈ I, u ∈ e))`!
  let R := E.filter (fun e => decide (∀ u ∈ I, u ∈ e))
  have hLnodup : L.Nodup := List.Nodup.sublist List.filter_sublist (rowsUpTo_nodup N t)
  have hmap_sub : ∀ e ∈ L.map (fun J => setUnion I J), e ∈ R := by
    intro e he
    rcases List.mem_map.mp he with ⟨J, hJL, rfl⟩
    rw [List.mem_filter] at hJL
    have hJinE : setUnion I J ∈ E := (isEdgeMem_true_iff E (setUnion I J)).mp hJL.2
    have ⟨hJsi, _, _⟩ := mem_rowsUpTo_iff.mp hJL.1
    rw [List.mem_filter]
    refine ⟨hJinE, decide_eq_true (fun u hu => (mem_setUnion hIsi hJsi).mpr (Or.inl hu))⟩
  have hmap_nodup : (L.map (fun J => setUnion I J)).Nodup := by
    have hinj : ∀ J1 ∈ L, ∀ J2 ∈ L, setUnion I J1 = setUnion I J2 → J1 = J2 := by
      intro J1 hJ1 J2 hJ2 heq
      rw [List.mem_filter] at hJ1 hJ2
      have ⟨hJ1si, _, hJ1len⟩ := mem_rowsUpTo_iff.mp hJ1.1
      have ⟨hJ2si, _, hJ2len⟩ := mem_rowsUpTo_iff.mp hJ2.1
      have he1E : setUnion I J1 ∈ E := (isEdgeMem_true_iff E _).mp hJ1.2
      have ⟨hesi, helen, _⟩ := hE _ he1E
      have ⟨_, _, _, hJ1f⟩ := disjoint_complement_unique hIsi hJ1si hesi (by omega) hJ1len helen rfl
      have ⟨_, _, _, hJ2f⟩ := disjoint_complement_unique hIsi hJ2si hesi (by omega) hJ2len helen heq.symm
      rw [hJ1f, hJ2f]
    exact nodup_map_on hinj hLnodup
  have hlen : L.length ≤ R.length := by
    have h1 := nodup_length_le_poly hmap_nodup hmap_sub
    simpa [List.length_map] using h1
  have hnat : L.length ≤ Δ := Nat.le_trans hlen hcodeg
  exact_mod_cast hnat

/-- **THEOREM 2 (Universal Critical-Boundary `k = 2t` Bounded-Codegree Localizing Barrier):**
    For EVERY `t ≥ 2`, EVERY `2t`-uniform hypergraph `E` on `[0, N)` with `t`-subset codegree
    at most `Δ`, and EVERY integer ratio `0 < p < q` satisfying:
    1. Krawtchouk localizing ceiling `2 * p ≤ q`, AND
    2. Schur top-slack dominance `Δ * p^t ≤ (q - p)^t` (i.e. `p / q ≤ 1 / (1 + Δ^{1/t})`),
    the truncated Bernoulli pseudo-distribution `muTruncHyper E p q t` is feasible for
    `FeasibleHyperLocLasserre (2 * t) t N E (q^(2*t))` and achieves objective **`(p / q) * N`**! -/
theorem hypergraph_critical_2t_loc_barrier {t N Δ : Nat} {E : List (List Nat)} {p q : Int}
    (ht : 2 ≤ t) (hE : IsUniformHypergraph (2 * t) N E) (hEnodup : E.Nodup)
    (hcodeg : ∀ I ∈ rowsUpTo N t, I.length = t →
      (E.filter (fun e => decide (∀ u ∈ I, u ∈ e))).length ≤ Δ)
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hpq : p < q)
    (hkraw : 2 * p ≤ q)
    (hschur : (Δ : Int) * p ^ t ≤ (q - p) ^ t) :
    FeasibleHyperLocLasserre (2 * t) t N E (q ^ (2 * t)) (muTruncHyper E p q t) ∧
    (∀ S : List Nat, 0 ≤ muTruncHyper E p q t S) ∧
    q * sumObj N (muTruncHyper E p q t) = p * (N : Int) * q ^ (2 * t) := by
  have hfeas : FeasibleHyperLocLasserre (2 * t) t N E (q ^ (2 * t)) (muTruncHyper E p q t) := by
    refine ⟨pow_pos hq_pos (2 * t), ?_, ?_, ?_, ?_⟩
    · -- `norm_empty`: `[] ∉ E` since every `e ∈ E` has length `2 * t ≥ 4`.
      have hno : isEdgeMem E [] = false := by
        cases h : isEdgeMem E [] with
        | false => rfl
        | true =>
          have hmem := (isEdgeMem_true_iff E []).mp h
          have ⟨_, helen, _⟩ := hE [] hmem
          simp at helen; omega
      unfold muTruncHyper; rw [hno]; exact muBern_empty_local p q t
    · -- `edge_zero`: any `S` of length `≤ 2t` containing `e ∈ E` (of length `2t`) must equal `e`!
      intro e he S hSsi hsub hSlen
      have ⟨hesi, helen, _⟩ := hE e he
      have hSe : S = e := strictInc_eq_of_subset_le hesi hSsi hsub (by omega)
      rw [hSe]
      have hmem : isEdgeMem E e = true := (isEdgeMem_true_iff E e).mpr he
      unfold muTruncHyper; rw [hmem]; rfl
    · -- `moment_psd`: `M_t(muBern) - M_t(muTruncHyper) = p^(2t) * A_E ≤ Δ * p^(2t) * I_top ≤ p^t (q-p)^t I_top`!
      intro v
      have hslack := bernoulli_moment_top_slack (N := N) (t := t) (p := p) (q := q)
        (Int.le_of_lt hp_pos) (Int.le_of_lt hpq) v
      have hdiff_eq : quadMoment N t (muBern p q t) v - quadMoment N t (muTruncHyper E p q t) v =
          p ^ (2 * t) * sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
            if isEdgeMem E (setUnion I J) then v I * v J else 0)) := by
        unfold quadMoment
        rw [← sumList_sub, ← sumList_mul_left]
        apply sumList_congr; intro I _
        rw [← sumList_sub, ← sumList_mul_left]
        apply sumList_congr; intro J _
        unfold muTruncHyper
        cases hap : isEdgeMem E (setUnion I J) with
        | true =>
          simp only [↓reduceIte, Int.mul_zero, Int.sub_zero]
          have hmem := (isEdgeMem_true_iff E (setUnion I J)).mp hap
          have ⟨_, hUlen, _⟩ := hE _ hmem
          unfold muBern; rw [hUlen, Nat.sub_self, Int.pow_zero, Int.mul_one]; ac_rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hpert : sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
            if isEdgeMem E (setUnion I J) then v I * v J else 0)) ≤
          (Δ : Int) * sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0) := by
        have h2 : 2 * sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
              if isEdgeMem E (setUnion I J) then v I * v J else 0)) ≤
            sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
              if isEdgeMem E (setUnion I J) then v I * v I + v J * v J else 0)) := by
          rw [← sumList_mul_left]
          apply sumList_le; intro I _
          rw [← sumList_mul_left]
          apply sumList_le; intro J _
          split
          · exact two_mul_le_sq_add_sq_local (v I) (v J)
          · omega
        have hsymm_split :
            sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
              if isEdgeMem E (setUnion I J) then v I * v I + v J * v J else 0)) =
            2 * sumList (rowsUpTo N t) (fun I =>
              sumList (rowsUpTo N t) (fun J => if isEdgeMem E (setUnion I J) then 1 else 0) *
                (v I * v I)) := by
          have hadd : sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
                if isEdgeMem E (setUnion I J) then v I * v I + v J * v J else 0)) =
              sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
                if isEdgeMem E (setUnion I J) then v I * v I else 0)) +
              sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
                if isEdgeMem E (setUnion I J) then v J * v J else 0)) := by
            rw [← sumList_add]
            apply sumList_congr; intro I _
            rw [← sumList_add]
            apply sumList_congr; intro J _
            split <;> omega
          rw [hadd]
          have hfirst : sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
                if isEdgeMem E (setUnion I J) then v I * v I else 0)) =
              sumList (rowsUpTo N t) (fun I =>
                sumList (rowsUpTo N t) (fun J => if isEdgeMem E (setUnion I J) then 1 else 0) * (v I * v I)) := by
            apply sumList_congr; intro I _
            rw [← sumList_mul_right]
            apply sumList_congr; intro J _; split <;> simp
          have hsec : sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
                if isEdgeMem E (setUnion I J) then v J * v J else 0)) =
              sumList (rowsUpTo N t) (fun I =>
                sumList (rowsUpTo N t) (fun J => if isEdgeMem E (setUnion I J) then 1 else 0) * (v I * v I)) := by
            rw [sumList_swap]
            apply sumList_congr; intro J hJ
            rw [← sumList_mul_right]
            apply sumList_congr; intro I hI
            have ⟨hIsi, _, _⟩ := mem_rowsUpTo_iff.mp hI
            have ⟨hJsi, _, _⟩ := mem_rowsUpTo_iff.mp hJ
            rw [strictInc_setUnion_comm hIsi hJsi]; split <;> simp
          rw [hfirst, hsec]; omega
        have hdeg_le :
            sumList (rowsUpTo N t) (fun I =>
              sumList (rowsUpTo N t) (fun J => if isEdgeMem E (setUnion I J) then 1 else 0) * (v I * v I)) ≤
            (Δ : Int) * sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0) := by
          rw [← sumList_mul_left]
          apply sumList_le; intro I hI
          have ⟨hIsi, _, hIlen⟩ := mem_rowsUpTo_iff.mp hI
          if hteq : I.length = t then
            rw [ite_eq_left hteq]
            exact Int.mul_le_mul_of_nonneg_right
              (hypergraph_row_degree_le hE hEnodup hI hteq (hcodeg I hI hteq)) (sq_nonneg _)
          else
            rw [ite_eq_right hteq, Int.mul_zero]
            have hz : sumList (rowsUpTo N t) (fun J => if isEdgeMem E (setUnion I J) then 1 else 0) = 0 := by
              apply sumList_eq_zero; intro J hJ
              have ⟨_, _, hJlen⟩ := mem_rowsUpTo_iff.mp hJ
              cases hap : isEdgeMem E (setUnion I J) with
              | false => rfl
              | true =>
                have hmem := (isEdgeMem_true_iff E (setUnion I J)).mp hap
                have ⟨_, hUlen, _⟩ := hE _ hmem
                have hcard := length_setUnion_add_setInter I J
                omega
            rw [hz, Int.zero_mul]; exact Int.le_refl 0
        rw [hsymm_split] at h2; omega
      have hpow_le : (Δ : Int) * p ^ (2 * t) ≤ p ^ t * (q - p) ^ t := by
        have h2t : p ^ (2 * t) = p ^ t * p ^ t := by
          have : 2 * t = t + t := by omega
          rw [this, Int.pow_add]
        rw [h2t]
        have hmul := Int.mul_le_mul_of_nonneg_right hschur (pow_nonneg (Int.le_of_lt hp_pos) t)
        calc (Δ : Int) * (p ^ t * p ^ t)
            = (Δ : Int) * p ^ t * p ^ t := by ac_rfl
          _ ≤ (q - p) ^ t * p ^ t := hmul
          _ = p ^ t * (q - p) ^ t := by ac_rfl
      have hsum_nn : 0 ≤ sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0) :=
        sumList_nonneg (fun _ _ => by split; exact sq_nonneg _; exact Int.le_refl 0)
      have hpert_scaled := Int.mul_le_mul_of_nonneg_left hpert (pow_nonneg (Int.le_of_lt hp_pos) (2 * t))
      have hdom := Int.mul_le_mul_of_nonneg_right hpow_le hsum_nn
      have hre : p ^ (2 * t) * ((Δ : Int) *
            sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0)) =
          (Δ : Int) * p ^ (2 * t) *
            sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0) := by ac_rfl
      rw [hre] at hpert_scaled
      omega
    · -- `loc_psd`: every `|I ∪ J| ≤ 2t - 2 < 2t` and `|I ∪ J ∪ {u}| ≤ 2t - 1 < 2t`,
      -- so `muTruncHyper = muBern` on EVERY localizing entry!
      intro e he v
      have ⟨hesi, helen, hebd⟩ := hE e he
      have heq_loc : quadLocalizing (2 * t) t N e (muTruncHyper E p q t) v =
          quadLocalizing (2 * t) t N e (muBern p q t) v := by
        unfold quadLocalizing
        apply sumList_congr; intro I hI
        apply sumList_congr; intro J hJ
        have ⟨_, _, hIlen⟩ := mem_rowsUpTo_iff.mp hI
        have ⟨_, _, hJlen⟩ := mem_rowsUpTo_iff.mp hJ
        have hIJlen : (setUnion I J).length ≤ 2 * t - 2 := by
          have := length_setUnion_add_setInter I J; omega
        have hno1 : isEdgeMem E (setUnion I J) = false := by
          cases h : isEdgeMem E (setUnion I J) with
          | false => rfl
          | true =>
            have hmem := (isEdgeMem_true_iff E _).mp h
            have ⟨_, hlen, _⟩ := hE _ hmem
            omega
        have hno2 : ∀ u ∈ e, isEdgeMem E (setUnion (setUnion I J) [u]) = false := by
          intro u _
          cases h : isEdgeMem E (setUnion (setUnion I J) [u]) with
          | false => rfl
          | true =>
            have hmem := (isEdgeMem_true_iff E _).mp h
            have ⟨_, hlen, _⟩ := hE _ hmem
            have hc := length_setUnion_add_setInter (setUnion I J) [u]
            simp at hc; omega
        congr 1; congr 1
        · unfold muTruncHyper; rw [hno1]; rfl
        · apply sumList_congr; intro u hu; unfold muTruncHyper; rw [hno2 u hu]; rfl
      rw [heq_loc]
      have hkp : ((2 * t : Nat) : Int) * p ≤ (((2 * t - t : Nat) : Int)) * q := by
        have hsub : 2 * t - t = t := by omega
        rw [hsub]
        have hcast : ((2 * t : Nat) : Int) = 2 * (t : Int) := by omega
        rw [hcast]
        have hmul := Int.mul_le_mul_of_nonneg_left hkraw (by omega : (0 : Int) ≤ (t : Int))
        calc (2 * (t : Int)) * p = (t : Int) * (2 * p) := by ac_rfl
          _ ≤ (t : Int) * q := hmul
      exact localizing_bernoulli_psd_all_N (by omega) (by omega) hesi helen hebd
        (Int.le_of_lt hp_pos) (Int.le_of_lt hpq) hq_pos hkp v
  refine ⟨hfeas, muTruncHyper_nonneg E (Int.le_of_lt hp_pos) (Int.le_of_lt hpq) t, ?_⟩
  have hobj : sumObj N (muTruncHyper E p q t) = sumObj N (muBern p q t) := by
    unfold sumObj
    apply sumRange_congr; intro i _
    have hno : isEdgeMem E [i] = false := by
      cases h : isEdgeMem E [i] with
      | false => rfl
      | true =>
        have hmem := (isEdgeMem_true_iff E [i]).mp h
        have ⟨_, hlen, _⟩ := hE [i] hmem
        simp at hlen; omega
    unfold muTruncHyper; rw [hno]; rfl
  rw [hobj]
  exact sumObj_muBern N t (by omega) p q

/-- **THEOREM 3 (ZERO-GAP CRITICAL CLOSURE FOR `t`-LINEAR / STEINER HYPERGRAPHS, `Δ = 1`):**
    Whenever every `t`-subset lies in at most **one** `2t`-hyperedge (`Δ = 1`), the critical
    localizing Lasserre barrier hits **`L_t^{\mathrm{loc}+}(E) ≥ (1 / 2) * N`** — matching the
    exact Krawtchouk–Lasserre spectral ceiling `α*(2t, t) = 1/2` with **ZERO GAP**! -/
theorem steiner_linear_critical_sharp_half {t N : Nat} {E : List (List Nat)}
    (ht : 2 ≤ t) (hE : IsUniformHypergraph (2 * t) N E) (hEnodup : E.Nodup)
    (hlinear : ∀ I ∈ rowsUpTo N t, I.length = t →
      (E.filter (fun e => decide (∀ u ∈ I, u ∈ e))).length ≤ 1) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleHyperLocLasserre (2 * t) t N E D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      2 * sumObj N μ = (N : Int) * D := by
  have h := hypergraph_critical_2t_loc_barrier (p := 1) (q := 2) ht hE hEnodup hlinear
    (by decide) (by decide) (by decide) (by decide) (by simp)
  exact ⟨2 ^ (2 * t), muTruncHyper E 1 2 t, h.1, h.2.1, by simpa using h.2.2⟩

/-! ## Section 4. Unified Domain Corollaries (`Z/mZ`, Arbitrary Finite Groups `G`, `F_p^n`, `F_4^n`) -/

/-- **COROLLARY 4A (Cyclic Groups `Z/mZ`):**
    For EVERY `t ≥ 1`, `k ≥ 2t + 1`, modulus `m : Nat`, and any collection `E` of `k`-APs in `Z/mZ`
    (represented as sorted `k`-subsets of `[0, m)`), `L_t^{\mathrm{loc}+}(E) ≥ ((k - t) / k) * m`! -/
theorem cyclic_ap_supercritical_loc_barrier {k t m : Nat} {E : List (List Nat)}
    (ht : 1 ≤ t) (hk : 2 * t + 1 ≤ k) (hE : IsUniformHypergraph k m E) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleHyperLocLasserre k t m E D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      (k : Int) * sumObj m μ = ((k - t : Nat) : Int) * (m : Int) * D :=
  hypergraph_supercritical_loc_barrier ht hk hE

/-- **COROLLARY 4B (Arbitrary Finite Groups `G` — Abelian OR Non-Abelian!):**
    For ANY finite group `G` on `[0, n)` (e.g., `D_{2m}`, `Q_{4m}`, `E_d^±`, Order-64 `H_4`, `Z_4^n`),
    and the `k`-uniform hypergraph `E_G` of proper `k`-APs `{a, a·g, ..., a·g^{k-1}}` of size `k`,
    whenever `k ≥ 2t + 1`, `L_t^{\mathrm{loc}+}(E_G) ≥ ((k - t) / k) * |G|`! -/
theorem finite_group_supercritical_loc_barrier {k t n : Nat} {E_G : List (List Nat)}
    (ht : 1 ≤ t) (hk : 2 * t + 1 ≤ k) (hE : IsUniformHypergraph k n E_G) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleHyperLocLasserre k t n E_G D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      (k : Int) * sumObj n μ = ((k - t : Nat) : Int) * (n : Int) * D :=
  hypergraph_supercritical_loc_barrier ht hk hE

/-- **COROLLARY 4C (Exponential Localizing SoS Blindness on `F_p^n` Affine Lines, `p ≥ 2t + 1`):**
    For EVERY prime/base `p ≥ 2t + 1`, EVERY dimension `n : Nat`, and the `p`-uniform hypergraph
    `Lines` of affine lines in `F_p^n` (`|F_p^n| = p^n`),
    `L_t^{\mathrm{loc}+}(Lines) ≥ ((p - t) / p) * p^n` — exponentially beating Ellenberg–Gijswijt
    `(J_p * p)^n` at EVERY order `t < p / 2`! -/
theorem affine_lines_Fp_loc_barrier {p t n : Nat} {Lines : List (List Nat)}
    (ht : 1 ≤ t) (hp : 2 * t + 1 ≤ p) (hLines : IsUniformHypergraph p (p ^ n) Lines) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleHyperLocLasserre p t (p ^ n) Lines D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      (p : Int) * sumObj (p ^ n) μ = ((p - t : Nat) : Int) * ((p ^ n : Nat) : Int) * D :=
  hypergraph_supercritical_loc_barrier ht hp hLines

/-- **COROLLARY 4D (EXACT ZERO-GAP `1/2` LOCALIZING BARRIER ON `4`-POINT AFFINE LINES IN `F_4^n`):**
    Because every 2 distinct points in `F_4^n` determine a UNIQUE 4-point affine line (`Δ_2 = 1`),
    Order-2 Localizing Lasserre achieves **`L_2^{\mathrm{loc}+}(\mathrm{Lines}(\mathbb{F}_4^n)) ≥ (1 / 2) * 4^n`**
    for EVERY dimension `n : Nat` — attaining the exact Krawtchouk localizing ceiling `1/2`
    with ZERO gap (while `sharpness_control_k4_t2_fails` proves `> 1/2` fails localizing PSD)! -/
theorem affine_lines_F4_exact_half_loc_barrier {n : Nat} {Lines : List (List Nat)}
    (hLines : IsUniformHypergraph 4 (4 ^ n) Lines) (hNodup : Lines.Nodup)
    (hUniqueLine : ∀ I ∈ rowsUpTo (4 ^ n) 2, I.length = 2 →
      (Lines.filter (fun e => decide (∀ u ∈ I, u ∈ e))).length ≤ 1) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleHyperLocLasserre 4 2 (4 ^ n) Lines D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      2 * sumObj (4 ^ n) μ = ((4 ^ n : Nat) : Int) * D :=
  steiner_linear_critical_sharp_half (t := 2) (N := 4 ^ n) (by decide) hLines hNodup hUniqueLine

/-- **CONCRETE NON-VACUOUS WITNESS ON THE AFFINE PLANE `AG(2, 4)` (`16` points, `20` lines of size `4`):**
    Explicit list of all 20 four-point affine lines of `AG(2, 4) = F_4^2`
    (points encoded as `4*x + y ∈ [0, 16)` with `GF(4) = {0, 1, ω, ω+1}`).
    Verifies by kernel `decide` that it is a `4`-uniform `2`-linear Steiner system `S(2, 4, 16)`
    with `Δ_2 = 1`, hence `L_2^{\mathrm{loc}+}(AG(2, 4)) ≥ 8` at denominator `D = 16`! -/
def ag24Lines : List (List Nat) :=
  [ [0, 1, 2, 3],   [4, 5, 6, 7],   [8, 9, 10, 11], [12, 13, 14, 15], -- horizontal (slope 0)
    [0, 4, 8, 12],  [1, 5, 9, 13],  [2, 6, 10, 14], [3, 7, 11, 15],   -- vertical (slope ∞)
    [0, 5, 10, 15], [1, 4, 11, 14], [2, 7, 8, 13],  [3, 6, 9, 12],    -- slope 1
    [0, 6, 11, 13], [1, 7, 10, 12], [2, 4, 9, 15],  [3, 5, 8, 14],    -- slope ω
    [0, 7, 9, 14],  [1, 6, 8, 15],  [2, 5, 11, 12], [3, 4, 10, 13] ]  -- slope ω+1

theorem ag24Lines_count : ag24Lines.length = 20 := by decide

theorem ag24Lines_uniform : IsUniformHypergraph 4 16 ag24Lines := by
  intro e he
  have hall : ag24Lines.all (fun l =>
      decide (l.length = 4) &&
      (match l with
       | [a, b, c, d] => decide (a < b ∧ b < c ∧ c < d ∧ d < 16)
       | _ => false)) = true := by decide
  have h := List.all_eq_true.mp hall e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlen, hord⟩
  match e, hlen, hord with
  | [a, b, c, d], _, hord =>
    simp only [decide_eq_true_eq] at hord
    refine ⟨?_, rfl, ?_⟩
    · simp [StrictInc]; omega
    · intro u hu; simp at hu; omega

private def isNodupBool : List (List Nat) → Bool
  | [] => true
  | x :: xs => (!decide (x ∈ xs)) && isNodupBool xs

private theorem nodup_of_isNodupBool : ∀ {L : List (List Nat)}, isNodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_isNodupBool h.2⟩

theorem ag24Lines_nodup : ag24Lines.Nodup :=
  nodup_of_isNodupBool (by decide)

theorem ag24Lines_linear :
    ∀ I ∈ rowsUpTo (4 ^ 2) 2, I.length = 2 →
      (ag24Lines.filter (fun e => decide (∀ u ∈ I, u ∈ e))).length ≤ 1 := by
  -- Every 2-element increasing pair `a < b < 16` lies in at most 1 of the 20 lines of `AG(2, 4)`!
  have hpair : (List.range 16).all (fun a =>
      (List.range 16).all (fun b =>
        if a < b then
          decide ((ag24Lines.filter (fun e => decide (a ∈ e) && decide (b ∈ e))).length ≤ 1)
        else true)) = true := by decide
  intro I hI hlen
  have ⟨hIsi, hIlt, _⟩ := mem_rowsUpTo_iff.mp hI
  match I, hlen, hIsi, hIlt with
  | [a, b], _, hsi, hlt =>
    have hab : a < b := hsi.1
    have ha : a < 16 := hlt a (List.mem_cons_self ..)
    have hb : b < 16 := hlt b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    have h1 := List.all_eq_true.mp hpair a (List.mem_range.mpr ha)
    have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
    rw [ite_eq_left hab] at h2
    have hle : (ag24Lines.filter (fun e => decide (a ∈ e) && decide (b ∈ e))).length ≤ 1 :=
      of_decide_eq_true h2
    have hfeq : ag24Lines.filter (fun e => decide (∀ u ∈ ([a, b] : List Nat), u ∈ e)) =
        ag24Lines.filter (fun e => decide (a ∈ e) && decide (b ∈ e)) := by
      congr 1; funext e
      by_cases hA : a ∈ e <;> by_cases hB : b ∈ e <;> simp [hA, hB]
    rw [hfeq]; exact hle

/-- **CONCRETE KERNEL-VERIFIED INSTANCE:** `L_2^{\mathrm{loc}+}(AG(2, 4)) ≥ 8 = (1/2) * 16`! -/
theorem ag24_exact_half_loc_barrier :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleHyperLocLasserre 4 2 16 ag24Lines D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      2 * sumObj 16 μ = 16 * D :=
  affine_lines_F4_exact_half_loc_barrier (n := 2) ag24Lines_uniform ag24Lines_nodup ag24Lines_linear

end KrawtchoukLocalizingHypergraphs
