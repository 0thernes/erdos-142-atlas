-- SPDX-License-Identifier: Apache-2.0
import LasserreLocalizingCriticalAllR

/-!
# Universal All-`k` Full-Localizing Super-Critical Diagonal Lasserre Barrier (`r = k`, All `k ≥ 3`):
# `L_k(H_k(N)) ≥ L_k^{loc+}(H_k(N)) ≥ N / (C(k) · ⌈N^{1/k}⌉) = Ω_k(N^{1 - 1/k})`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Breakthrough Beyond the Critical Diagonal `r = k - 1`
Prior to this theorem, EVERY universal all-order Lasserre barrier on `k`-AP hypergraphs stopped
at `r ≤ k - 1` (the linear blindness boundary), and even the single first super-critical point
`L_3(H_3(N))` (Degree-6 Sum-of-Squares on 3-APs) had NO asymptotic lower bound at all!

Here we break across into the **ENTIRE INFINITE SUPER-CRITICAL DIAGONAL `r = k`** (`∀ k ≥ 3, ∀ N`),
simultaneously certifying BOTH:
1. the full Order-`k` / Degree-`2k` Moment Matrix `M_k(μ) ⪰ 0`, AND
2. **ALL** Order-`(k - 1)` Hyperedge Localizing Matrices `M_{k-1}((k - 1 - ∑_{u ∈ e} x_u) · μ) ⪰ 0`
   over every `k`-AP `e ⊆ [0, N)`,
achieving the polynomial lower bound
$$L_k(H_k(N)) \;\ge\; L_k^{\mathrm{loc}+}(H_k(N)) \;\ge\; \frac{N}{\mathrm{supConst}(k) \cdot \lceil N^{1/k} \rceil} \;=\; \Omega_k\!\bigl(N^{1 - 1/k}\bigr).$$

## Proof Architecture
1. **Constructive Exact Ceiling `k`-th Root (`ceilKthRoot k N`):**
   Pure-`Nat` definition proving `1 ≤ t`, `N ≤ t^k`, and `(t - 1)^k < N` for all `k ≥ 1, N ≥ 1`.
2. **Sharp Intersection-Exponent Perturbation Bounds (`abs_deltaInt_le_inter`, `abs_deltaShiftInt_le_inter`):**
   - `|Δ(A, B)| ≤ 2^{|A|+|B|} · q^{|A ∩ B|}`, canceling `q^{2|A ∩ B|}` against `(q - 1)^{|A|+|B|}`
     to leave exact squared budget `q^{|A \ B| + |B \ A|}`!
   - `|Δ_u(A, B)| ≤ 2^{|A|+|B|} · q^{(1 if u ∉ A ∪ B else 2) + |A ∩ B|}`, yielding a free extra `q^2`
     factor whenever `u ∉ A ∪ B`!
3. **Zero-Division Asymmetric Weighted AM-GM (`asymmetric_amgm_dom`):**
   Covers all four `(D_out, D_in) ∈ {O(1), O(N)}^2` regimes simultaneously via integer weights
   `cRow, cCol ∈ {1, max N 1}` without rational arithmetic or square roots.
4. **Universal 3-Regime Super-Critical Support Classification + All-`k ≥ 3` Twin Completion (`kapTwinAllK`):**
   - Moment matrix (`v_red` zeroing `k`-AP rows): `(O(1), O(1))` unless `|B \ A| = k` or
     `(|B \ A| = k - 1 ∧ |A \ B| = 1)`; twin completion closes `k = 3` (`T_2 ≤ 3`) and `k ≥ 4` (`T_2 = 1`).
   - Localizing matrices (**Zero-Row Localizing Reduction `v_loc`**): for every `k`-AP `e` and every
     `(k - 1)`-subset `I ⊂ e`, row `I` of `M_{k-1}((k - 1 - ∑_{u ∈ e} x_u) · μ)` is IDENTICALLY ZERO!
     Zeroing `v_loc(I) = 0` on those `k` rows satisfies `bernoulli_loc_quarter_slack` directly, and
     every `deltaShiftInt u` perturbation clears WITHOUT twin completion!
5. **Headline Corollaries:**
   - `lasserre3_H3_full_loc_N23`: Degree-6 Full-Localizing `L_3^{loc+}(H_3(N)) = Ω(N^{2/3})`
   - `lasserre4_H4_full_loc_N34`: Degree-8 Full-Localizing `L_4^{loc+}(H_4(N)) = Ω(N^{3/4})`
   - `lasserre5_H5_full_loc_N45`: Degree-10 Full-Localizing `L_5^{loc+}(H_5(N)) = Ω(N^{4/5})`
   - `lasserre6_H6_full_loc_N56`: Degree-12 Full-Localizing `L_6^{loc+}(H_6(N)) = Ω(N^{5/6})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

namespace LasserreSuperCriticalAllK

open HigherOrderLasserreBarrier UniversalCriticalLasserre SubKrawtchoukUniversalLoc
  LasserreLocalizingCriticalAllR

/-! ## Section 1. Constructive Exact Ceiling `k`-th Root `⌈N^{1/k}⌉` -/

def ceilKthRootAux (k N : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | f + 1, cur => if N ≤ cur ^ k then cur else ceilKthRootAux k N f (cur + 1)

/-- Constructive exact integer ceiling `k`-th root `⌈N^{1/k}⌉` (`≥ 1`). -/
def ceilKthRoot (k N : Nat) : Nat :=
  ceilKthRootAux k N N 1

private theorem ceilKthRootAux_ge (k N : Nat) : ∀ (f cur : Nat), cur ≤ ceilKthRootAux k N f cur
  | 0, cur => Nat.le_refl cur
  | f + 1, cur => by
    unfold ceilKthRootAux
    by_cases h : N ≤ cur ^ k
    · rw [ite_eq_left h]; exact Nat.le_refl cur
    · rw [ite_eq_right h]
      exact Nat.le_trans (Nat.le_succ cur) (ceilKthRootAux_ge k N f (cur + 1))

private theorem ceilKthRootAux_spec (k N : Nat) (hk : 1 ≤ k) :
    ∀ (f cur : Nat), N ≤ (cur + f) ^ k → (1 ≤ cur → (cur - 1) ^ k < N ∨ N = 0) →
      N ≤ (ceilKthRootAux k N f cur) ^ k ∧
      (1 ≤ N → (ceilKthRootAux k N f cur - 1) ^ k < N)
  | 0, cur, hle, hlt => ⟨by simpa [ceilKthRootAux] using hle, fun hN => by
      have h1 : 1 ≤ cur := by
        cases cur with
        | zero => simp [Nat.zero_pow (by omega : 0 < k)] at hle; omega
        | succ _ => omega
      rcases hlt h1 with h | h
      · exact h
      · omega⟩
  | f + 1, cur, hle, hlt => by
    unfold ceilKthRootAux
    by_cases h : N ≤ cur ^ k
    · rw [ite_eq_left h]
      refine ⟨h, fun hN => ?_⟩
      have h1 : 1 ≤ cur := by
        cases cur with
        | zero => simp [Nat.zero_pow (by omega : 0 < k)] at h; omega
        | succ _ => omega
      rcases hlt h1 with h' | h'
      · exact h'
      · omega
    · rw [ite_eq_right h]
      apply ceilKthRootAux_spec k N hk f (cur + 1)
      · rw [show cur + 1 + f = cur + (f + 1) by omega]; exact hle
      · intro _; left; simp only [Nat.add_sub_cancel]; omega

/-- Exact specification of `ceilKthRoot k N` for all `k ≥ 1`:
    `1 ≤ t`, `N ≤ t^k`, and `(1 ≤ N → (t - 1)^k < N)`. -/
theorem ceilKthRoot_spec (k N : Nat) (hk : 1 ≤ k) :
    1 ≤ ceilKthRoot k N ∧
    N ≤ (ceilKthRoot k N) ^ k ∧
    (1 ≤ N → (ceilKthRoot k N - 1) ^ k < N) := by
  refine ⟨ceilKthRootAux_ge k N N 1, ?_⟩
  apply ceilKthRootAux_spec k N hk N 1
  · have h1 : N ≤ 1 + N := by omega
    have h2 : (1 + N) ^ 1 ≤ (1 + N) ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.pow_one] at h2; omega
  · intro _
    by_cases hN : N = 0
    · exact Or.inr hN
    · left; simp [Nat.zero_pow (by omega : 0 < k)]; omega

/-! ## Section 2. Sharp Intersection-Exponent Magnitude Bounds on `deltaInt` and `deltaShiftInt` -/

private theorem one_pow_int'' : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Int.pow_succ, one_pow_int'' n]; rfl

private theorem abs_neg1_pow : ∀ m : Nat, (Int.natAbs ((-1 : Int) ^ m) : Int) = 1
  | 0 => rfl
  | m + 1 => by rw [Int.pow_succ, Int.natAbs_mul, Int.natCast_mul, abs_neg1_pow m]; decide

private theorem two_mul_pow_eq'' (q : Int) (s : Nat) :
    (2 : Int) ^ s * (q - 1) ^ s = (2 * (q - 1)) ^ s := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ]
    calc (2 : Int) ^ n * 2 * ((q - 1) ^ n * (q - 1))
        = ((2 : Int) ^ n * (q - 1) ^ n) * (2 * (q - 1)) := by ac_rfl
      _ = (2 * (q - 1)) ^ n * (2 * (q - 1)) := by rw [ih]

private theorem two_cube_pow_eq'' (s : Nat) :
    (2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s = (8 : Int) ^ s := by
  induction s with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have h8 : (8 : Int) = 2 * 2 * 2 := by decide
    calc (2 : Int) ^ n * 2 * ((2 : Int) ^ n * 2) * ((2 : Int) ^ n * 2)
        = ((2 : Int) ^ n * (2 : Int) ^ n * (2 : Int) ^ n) * (2 * 2 * 2) := by ac_rfl
      _ = (8 : Int) ^ n * 8 := by rw [ih, h8]

private theorem sq_eq_natAbs_sq'' (x : Int) : x * x = (Int.natAbs x : Int) * (Int.natAbs x : Int) := by
  cases x with
  | ofNat n => simp
  | negSucc n => change Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat ((n + 1) * (n + 1)); rfl

/-- Exact length decomposition `|A| + |B| = |A \ B| + |B \ A| + 2 * |A ∩ B|`. -/
theorem length_add_eq_diffs_add_two_inter {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    A.length + B.length = (diffSorted A B).length + (diffSorted B A).length + 2 * (interSorted A B).length := by
  have h1 := length_inter_add_diff A B
  have h2 := length_inter_add_diff B A
  have hsym : (interSorted B A).length = (interSorted A B).length := by
    have heq : interSorted B A = interSorted A B := by
      apply eq_of_pairwise_equiv (interSorted_pairwise hB) (interSorted_pairwise hA)
      intro x; rw [mem_interSorted, mem_interSorted, and_comm]
    rw [heq]
  omega

/-- **Sharp Intersection-Exponent Bound for `deltaInt`**:
    For `1 ≤ q`: `|deltaInt 1 q badB A B| ≤ 2^{|A| + |B|} * q^{|A ∩ B|}`. -/
theorem abs_deltaInt_le_inter {q : Int} (hq : 1 ≤ q) (badB : List Nat → Bool)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    (Int.natAbs (deltaInt 1 q badB A B) : Int) ≤
      (2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length := by
  unfold deltaInt
  have h1 := sumList_abs_le (powerList A) (fun I =>
    sumList (powerList B) (fun J =>
      if badB (unionSorted I J) then
        (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
        (1 : Int) ^ (A.length + B.length - (interSorted I J).length) *
        q ^ (interSorted I J).length
      else 0))
  have h2 : sumList (powerList A) (fun I =>
      (Int.natAbs (sumList (powerList B) (fun J =>
        if badB (unionSorted I J) then
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          (1 : Int) ^ (A.length + B.length - (interSorted I J).length) *
          q ^ (interSorted I J).length
        else 0)) : Int)) ≤
      sumList (powerList A) (fun _ => (2 : Int) ^ B.length * q ^ (interSorted A B).length) := by
    apply sumList_le; intro I hI
    obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hA).mp hI
    have hb1 := sumList_abs_le (powerList B) (fun J =>
      if badB (unionSorted I J) then
        (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
        (1 : Int) ^ (A.length + B.length - (interSorted I J).length) *
        q ^ (interSorted I J).length
      else 0)
    have hb2 : sumList (powerList B) (fun J =>
        (Int.natAbs (if badB (unionSorted I J) then
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          (1 : Int) ^ (A.length + B.length - (interSorted I J).length) *
          q ^ (interSorted I J).length
        else 0) : Int)) ≤
        ((powerList B).length : Int) * q ^ (interSorted A B).length := by
      apply sumList_le_length_mul_of_le; intro J hJ
      obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hB).mp hJ
      cases badB (unionSorted I J)
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero, Int.natCast_zero]
        exact pow_nonneg_int (by omega) _
      · simp only [↓reduceIte, one_pow_int'', Int.mul_one]
        rw [Int.natAbs_mul, Int.natCast_mul, abs_neg1_pow, Int.one_mul,
            Int.natAbs_of_nonneg (pow_nonneg_int (by omega) _)]
        have hsub : ∀ x ∈ interSorted I J, x ∈ interSorted A B := fun x hx =>
          mem_interSorted.mpr ⟨hIs x (mem_interSorted.mp hx).1, hJs x (mem_interSorted.mp hx).2⟩
        have hle := nodup_length_le_of_subset _ _ (pairwise_lt_nodup (interSorted_pairwise hIp)) hsub
        exact pow_le_pow_right_int hq hle
    have hlenB : ((powerList B).length : Int) = (2 : Int) ^ B.length := by
      rw [powerList_length]; exact Int.natCast_pow 2 B.length
    rw [hlenB] at hb2; omega
  have h3 : sumList (powerList A) (fun _ => (2 : Int) ^ B.length * q ^ (interSorted A B).length) =
      (2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length := by
    rw [sumList_const, powerList_length, Int.natCast_pow, ← Int.mul_assoc]
    have h2c : ((2 : Nat) : Int) = 2 := rfl
    rw [h2c, ← Int.pow_add]
  omega

/-- **Sharp Intersection-Exponent Bound for `deltaShiftInt`**:
    For `1 ≤ q`:
    `|deltaShiftInt u q badB A B| ≤ 2^{|A| + |B|} * q^{(if u ∈ A ∪ B then 2 else 1) + |A ∩ B|}`!
    When `u ∉ A ∪ B`, every term gains a FREE extra factor of `1/q` (`1/q^2` squared)! -/
theorem abs_deltaShiftInt_le_inter {q : Int} (hq : 1 ≤ q) (u : Nat) (badB : List Nat → Bool)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    (Int.natAbs (deltaShiftInt u q badB A B) : Int) ≤
      (2 : Int) ^ (A.length + B.length) *
        q ^ ((if decide (u ∈ unionSorted A B) then 2 else 1) + (interSorted A B).length) := by
  let E := (if decide (u ∈ unionSorted A B) then 2 else 1) + (interSorted A B).length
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
      sumList (powerList A) (fun _ => (2 : Int) ^ B.length * q ^ E) := by
    apply sumList_le; intro I hI
    obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hA).mp hI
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
        ((powerList B).length : Int) * q ^ E := by
      apply sumList_le_length_mul_of_le; intro J hJ
      obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hB).mp hJ
      cases badB (insertSorted u (unionSorted I J))
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero, Int.natCast_zero]
        exact pow_nonneg_int (by omega) _
      · simp only [↓reduceIte]
        rw [Int.natAbs_mul, Int.natCast_mul, abs_neg1_pow, Int.one_mul,
            Int.natAbs_of_nonneg (pow_nonneg_int (by omega) _)]
        have hsub : ∀ x ∈ interSorted I J, x ∈ interSorted A B := fun x hx =>
          mem_interSorted.mpr ⟨hIs x (mem_interSorted.mp hx).1, hJs x (mem_interSorted.mp hx).2⟩
        have hle_inter := nodup_length_le_of_subset _ _ (pairwise_lt_nodup (interSorted_pairwise hIp)) hsub
        have hUI := length_union_add_inter hIp hJp
        have hexp_le : 2 + I.length + J.length - (insertSorted u (unionSorted I J)).length ≤ E := by
          dsimp only [E]
          by_cases huAB : u ∈ unionSorted A B
          · rw [decide_eq_true huAB, ite_eq_left rfl]
            have hge : (unionSorted I J).length ≤ (insertSorted u (unionSorted I J)).length :=
              nodup_length_le_of_subset _ _ (pairwise_lt_nodup (unionSorted_pairwise hIp hJp))
                (fun x hx => (mem_insertSorted u x _).mpr (Or.inr hx))
            omega
          · rw [decide_eq_false huAB, ite_eq_right Bool.false_ne_true]
            have huNotIJ : u ∉ unionSorted I J := fun h =>
              huAB ((mem_unionSorted A B u).mpr
                (((mem_unionSorted I J u).mp h).elim (fun hi => Or.inl (hIs u hi)) (fun hj => Or.inr (hJs u hj))))
            have hins := HigherOrderLasserreBarrier.insertSorted_length_of_not_mem huNotIJ
            omega
        exact pow_le_pow_right_int hq hexp_le
    have hlenB : ((powerList B).length : Int) = (2 : Int) ^ B.length := by
      rw [powerList_length]; exact Int.natCast_pow 2 B.length
    rw [hlenB] at hb2; omega
  have h3 : sumList (powerList A) (fun _ => (2 : Int) ^ B.length * q ^ E) =
      (2 : Int) ^ (A.length + B.length) * q ^ E := by
    rw [sumList_const, powerList_length, Int.natCast_pow, ← Int.mul_assoc]
    have h2c : ((2 : Nat) : Int) = 2 := rfl
    rw [h2c, ← Int.pow_add]
  rw [h3] at h2; dsimp only [E] at h2; exact Int.le_trans h1 h2

/-! ## Section 3. Zero-Division Asymmetric Weighted AM-GM (`asymmetric_amgm_dom`) -/

/-- **Asymmetric Weighted AM-GM Domination Theorem (`asymmetric_amgm_dom`)**:
    Handles BOTH `O(1)` and `O(N)` row/column degrees in ONE zero-division pure-integer proof!
    With `cRow A B = if isRowN A B then 1 else N1` and `cCol A B = if isColN A B then 1 else N1`,
    any matrix `D` with `≤ M` light neighbors and `≤ N1 * M` heavy neighbors satisfying
      `(2 * C * N1 * M * D A B)^2 ≤ cRow A B * cCol A B * S^2 * (q - 1)^{|A| + |B|}`
    satisfies `|C * ∑ U A U B D A B| ≤ S * ∑ (q - 1)^|A| U A^2`! -/
theorem asymmetric_amgm_dom {N r : Nat} {q S C M N1 : Int}
    (hq2 : 2 ≤ q) (hS : 0 ≤ S) (_hC : 0 < C) (hM : 1 ≤ M) (hN1 : 1 ≤ N1)
    (D : List Nat → List Nat → Int) (U : List Nat → Int)
    (isRowN isColN : List Nat → List Nat → Bool)
    (hRowLight : ∀ A ∈ allSubsetsUpTo N r,
      (((allSubsetsUpTo N r).filter (fun B => decide (D A B ≠ 0) && !(isRowN A B))).length : Int) ≤ M)
    (hRowHeavy : ∀ A ∈ allSubsetsUpTo N r,
      (((allSubsetsUpTo N r).filter (fun B => decide (D A B ≠ 0) && isRowN A B)).length : Int) ≤ N1 * M)
    (hColLight : ∀ B ∈ allSubsetsUpTo N r,
      (((allSubsetsUpTo N r).filter (fun A => decide (D A B ≠ 0) && !(isColN A B))).length : Int) ≤ M)
    (hColHeavy : ∀ B ∈ allSubsetsUpTo N r,
      (((allSubsetsUpTo N r).filter (fun A => decide (D A B ≠ 0) && isColN A B)).length : Int) ≤ N1 * M)
    (hsq : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r, D A B ≠ 0 →
      (2 * C * N1 * M * D A B) * (2 * C * N1 * M * D A B) ≤
      ((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
      (S * S) * ((q - 1) ^ A.length * (q - 1) ^ B.length)) :
    C * sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B)) ≤
    S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A)) ∧
    -(C * sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B))) ≤
    S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A)) := by
  let cRow : List Nat → List Nat → Int := fun A B => if isRowN A B then 1 else N1
  let cCol : List Nat → List Nat → Int := fun A B => if isColN A B then 1 else N1
  have hmain : ∀ sgn : Int, (sgn = 1 ∨ sgn = -1) →
      sgn * (C * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B))) ≤
      S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A)) := by
    intro sgn hsgn
    have hpair : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
        4 * N1 * M * (sgn * (C * (U A * U B * D A B))) ≤
        (if decide (D A B ≠ 0) then
          cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) +
          cCol A B * (S * (q - 1) ^ B.length * (U B * U B))
        else 0) := by
      intro A hA B hB
      by_cases hze : D A B = 0
      · rw [decide_eq_false (fun h => h hze), ite_eq_right Bool.false_ne_true, hze]
        simp only [Int.mul_zero]; exact Int.le_refl 0
      · rw [decide_eq_true hze, ite_eq_left rfl]
        have ha_nn : 0 ≤ cRow A B * S * (q - 1) ^ A.length :=
          Int.mul_nonneg (Int.mul_nonneg (by dsimp only [cRow]; split <;> omega) hS) (pow_nonneg_int (by omega) _)
        have hb_nn : 0 ≤ cCol A B * S * (q - 1) ^ B.length :=
          Int.mul_nonneg (Int.mul_nonneg (by dsimp only [cCol]; split <;> omega) hS) (pow_nonneg_int (by omega) _)
        have hsqAB : (2 * C * N1 * M * D A B) * (2 * C * N1 * M * D A B) ≤
            (cRow A B * S * (q - 1) ^ A.length) * (cCol A B * S * (q - 1) ^ B.length) := by
          have h0 := hsq A hA B hB hze
          have hre : (cRow A B * cCol A B) * (S * S) * ((q - 1) ^ A.length * (q - 1) ^ B.length) =
              (cRow A B * S * (q - 1) ^ A.length) * (cCol A B * S * (q - 1) ^ B.length) := by ac_rfl
          dsimp only [cRow, cCol] at hre ⊢; omega
        have hd := quad_dom_abs ha_nn hb_nn hsqAB (U A) (U B)
        have hre1 : cRow A B * S * (q - 1) ^ A.length * (U A * U A) =
            cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) := by ac_rfl
        have hre2 : cCol A B * S * (q - 1) ^ B.length * (U B * U B) =
            cCol A B * (S * (q - 1) ^ B.length * (U B * U B)) := by ac_rfl
        rw [hre1, hre2] at hd
        rcases hsgn with rfl | rfl
        · have heq : 4 * N1 * M * (1 * (C * (U A * U B * D A B))) =
              2 * (U A * U B * (2 * C * N1 * M * D A B)) := by grind
          rw [heq]; exact hd.2
        · have heq : 4 * N1 * M * (-1 * (C * (U A * U B * D A B))) =
              -(2 * (U A * U B * (2 * C * N1 * M * D A B))) := by grind
          have hd1 := hd.1; rw [heq]; omega
    have hsum1 :
        4 * N1 * M * (sgn * (C * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B)))) ≤
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if decide (D A B ≠ 0) then cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) else 0)) +
        sumList (allSubsetsUpTo N r) (fun B =>
          sumList (allSubsetsUpTo N r) (fun A =>
            if decide (D A B ≠ 0) then cCol A B * (S * (q - 1) ^ B.length * (U B * U B)) else 0)) := by
      have hrew : 4 * N1 * M * (sgn * (C * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B)))) =
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B => 4 * N1 * M * (sgn * (C * (U A * U B * D A B))))) := by
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left]
        apply sumList_congr; intro A _
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left]
      have hle := sumList_le (L := allSubsetsUpTo N r) (fun A hA =>
        sumList_le (L := allSubsetsUpTo N r) (fun B hB => hpair A hA B hB))
      have hsplit : sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if decide (D A B ≠ 0) then
              cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) +
              cCol A B * (S * (q - 1) ^ B.length * (U B * U B))
            else 0)) =
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if decide (D A B ≠ 0) then cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) else 0)) +
          sumList (allSubsetsUpTo N r) (fun B =>
            sumList (allSubsetsUpTo N r) (fun A =>
              if decide (D A B ≠ 0) then cCol A B * (S * (q - 1) ^ B.length * (U B * U B)) else 0)) := by
        have h1 : ∀ A ∈ allSubsetsUpTo N r,
            sumList (allSubsetsUpTo N r) (fun B =>
              if decide (D A B ≠ 0) then
                cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) +
                cCol A B * (S * (q - 1) ^ B.length * (U B * U B))
              else 0) =
            sumList (allSubsetsUpTo N r) (fun B =>
              if decide (D A B ≠ 0) then cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) else 0) +
            sumList (allSubsetsUpTo N r) (fun B =>
              if decide (D A B ≠ 0) then cCol A B * (S * (q - 1) ^ B.length * (U B * U B)) else 0) := by
          intro A _; rw [← sumList_add]; apply sumList_congr; intro B _; cases decide (D A B ≠ 0) <;> simp
        rw [sumList_congr h1, sumList_add]
        congr 1; exact sumList_swap _ _ _
      rw [hrew, ← hsplit]; exact hle
    -- Helper: sum of `c` weight over a list is `≤ 2 * N1 * M`!
    have hweight_sum : ∀ (L : List (List Nat)) (p1 p2 : List Nat → Bool),
        sumList L (fun x => if p1 x then (if p2 x then (1 : Int) else N1) else 0) =
        ((L.filter (fun x => p1 x && p2 x)).length : Int) +
        ((L.filter (fun x => p1 x && !(p2 x))).length : Int) * N1 := by
      intro L p1 p2; induction L with
      | nil => simp [sumList]
      | cons x xs ih =>
        simp only [sumList, List.filter_cons, ih]
        cases p1 x <;> cases p2 x <;> simp <;> grind
    have hR_le : sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if decide (D A B ≠ 0) then cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) else 0)) ≤
        (2 * N1 * M) * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))) := by
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_le; intro A hA
      have hterm_nn : 0 ≤ S * (q - 1) ^ A.length * (U A * U A) :=
        Int.mul_nonneg (Int.mul_nonneg hS (pow_nonneg_int (by omega) _)) (sq_nonneg _)
      have hfact : sumList (allSubsetsUpTo N r) (fun B =>
          if decide (D A B ≠ 0) then cRow A B * (S * (q - 1) ^ A.length * (U A * U A)) else 0) =
          sumList (allSubsetsUpTo N r) (fun B => if decide (D A B ≠ 0) then cRow A B else 0) *
            (S * (q - 1) ^ A.length * (U A * U A)) := by
        rw [← sumList_mul_right]; apply sumList_congr; intro B _
        cases decide (D A B ≠ 0) <;> simp
      rw [hfact]
      have hw : sumList (allSubsetsUpTo N r) (fun B => if decide (D A B ≠ 0) then cRow A B else 0) ≤ 2 * N1 * M := by
        dsimp only [cRow]; rw [hweight_sum]
        have h1 := hRowHeavy A hA
        have h2 := Int.mul_le_mul_of_nonneg_right (hRowLight A hA) (by omega : 0 ≤ N1)
        have hre : M * N1 = N1 * M := Int.mul_comm M N1
        have h2NM : N1 * M + N1 * M = 2 * N1 * M := by grind
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right hw hterm_nn
      have hre : 2 * N1 * M * (S * ((q - 1) ^ A.length * (U A * U A))) =
          2 * N1 * M * (S * (q - 1) ^ A.length * (U A * U A)) := by ac_rfl
      omega
    have hC_le : sumList (allSubsetsUpTo N r) (fun B =>
        sumList (allSubsetsUpTo N r) (fun A =>
          if decide (D A B ≠ 0) then cCol A B * (S * (q - 1) ^ B.length * (U B * U B)) else 0)) ≤
        (2 * N1 * M) * (S * sumList (allSubsetsUpTo N r) (fun B => (q - 1) ^ B.length * (U B * U B))) := by
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_le; intro B hB
      have hterm_nn : 0 ≤ S * (q - 1) ^ B.length * (U B * U B) :=
        Int.mul_nonneg (Int.mul_nonneg hS (pow_nonneg_int (by omega) _)) (sq_nonneg _)
      have hfact : sumList (allSubsetsUpTo N r) (fun A =>
          if decide (D A B ≠ 0) then cCol A B * (S * (q - 1) ^ B.length * (U B * U B)) else 0) =
          sumList (allSubsetsUpTo N r) (fun A => if decide (D A B ≠ 0) then cCol A B else 0) *
            (S * (q - 1) ^ B.length * (U B * U B)) := by
        rw [← sumList_mul_right]; apply sumList_congr; intro A _
        cases decide (D A B ≠ 0) <;> simp
      rw [hfact]
      have hw : sumList (allSubsetsUpTo N r) (fun A => if decide (D A B ≠ 0) then cCol A B else 0) ≤ 2 * N1 * M := by
        dsimp only [cCol]; rw [hweight_sum]
        have h1 := hColHeavy B hB
        have h2 := Int.mul_le_mul_of_nonneg_right (hColLight B hB) (by omega : 0 ≤ N1)
        have hre : M * N1 = N1 * M := Int.mul_comm M N1
        have h2NM : N1 * M + N1 * M = 2 * N1 * M := by grind
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right hw hterm_nn
      have hre : 2 * N1 * M * (S * ((q - 1) ^ B.length * (U B * U B))) =
          2 * N1 * M * (S * (q - 1) ^ B.length * (U B * U B)) := by ac_rfl
      omega
    have h4NM_pos : 0 < 4 * N1 * M := Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)
    have hcomb : 4 * N1 * M * (sgn * (C * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B)))) ≤
        4 * N1 * M * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))) := by
      have hre : (2 * N1 * M) * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))) +
          (2 * N1 * M) * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))) =
          4 * N1 * M * (S * sumList (allSubsetsUpTo N r) (fun A => (q - 1) ^ A.length * (U A * U A))) := by grind
      omega
    exact Int.le_of_mul_le_mul_left hcomb h4NM_pos
  have hpos := hmain 1 (Or.inl rfl)
  have hneg := hmain (-1) (Or.inr rfl)
  rw [Int.one_mul] at hpos
  have hne : -1 * (C * sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B))) =
      -(C * sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * D A B))) := by omega
  rw [hne] at hneg
  exact ⟨hpos, hneg⟩

/-! ## Section 4. All-`k ≥ 3` Twin Completion (`T_2 ≤ 3`) & Super-Critical Support Classification -/

/-- Explicit 3-candidate twin completion list for `k = 3`: given `u < v`, every 2-element
    sorted list `J = [j0, j1]` such that both `insertSorted u J` and `insertSorted v J`
    are 3-APs lies in `kapTwin3 u v`! -/
def kapTwin3 (u v : Nat) : List (List Nat) :=
  if u < v then
    (if (u + 2 * v) % 3 = 0 ∧ u < 4 * v then [[(u + 2 * v) / 3, (4 * v - u) / 3]] else []) ++
    (if (2 * u + v) % 3 = 0 then [[(2 * u + v) / 3, (u + 2 * v) / 3]] else []) ++
    (if (4 * u - v) % 3 = 0 ∧ v ≤ 4 * u then [[(4 * u - v) / 3, (2 * u + v) / 3]] else [])
  else []

/-- Unified twin completion list for ALL `k ≥ 3`: `kapTwin3` at `k = 3`, `kapTwinThrough (k - 1)` for `k ≥ 4`. -/
def kapTwinAllK (k u v : Nat) : List (List Nat) :=
  if k = 3 then kapTwin3 u v else kapTwinThrough (k - 1) u v

private theorem kapTwin3_len (u v : Nat) : (kapTwin3 u v).length ≤ 3 := by
  unfold kapTwin3
  split
  · repeat (first | rw [List.length_append] | split | simp | omega)
  · simp

private theorem kapTwin3_elem_len (u v : Nat) : ∀ J ∈ kapTwin3 u v, J.length ≤ 2 := by
  unfold kapTwin3
  split
  · intro J hJ
    simp only [List.mem_append] at hJ
    rcases hJ with (h1 | h2) | h3
    · split at h1 <;> simp at h1; subst h1; simp
    · split at h2 <;> simp at h2; subst h2; simp
    · split at h3 <;> simp at h3; subst h3; simp
  · intro _ h; cases h

/-- Exact 3-AP linear relation on a sorted triple `[x, y, z]`. -/
private theorem hasKAP3_sorted_triple {x y z : Nat} (hxy : x < y) (hyz : y < z)
    (hbad : hasKAPBool 3 [x, y, z] = true) : x + z = 2 * y := by
  obtain ⟨a, d, hd, hall⟩ := (hasKAPBool_eq_true_iff (by decide : 2 ≤ 3)).mp hbad
  have h0 := hall 0 (by decide)
  have h1 := hall 1 (by decide)
  have h2 := hall 2 (by decide)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
  omega

/-- Exact completeness of `kapTwin3`: every sorted pair `J` with `u ∉ J, v ∉ J` forming 3-APs
    with both `u` and `v` (`u < v`) belongs to `kapTwin3 u v`! -/
private theorem kapTwin3_complete {u v : Nat} {J : List Nat} (huv : u < v)
    (hJp : J.Pairwise (· < ·)) (hJlen : J.length = 2) (huJ : u ∉ J) (hvJ : v ∉ J)
    (hbadU : hasKAPBool 3 (insertSorted u J) = true)
    (hbadV : hasKAPBool 3 (insertSorted v J) = true) :
    J ∈ kapTwin3 u v := by
  cases hJe : J with
  | nil => rw [hJe] at hJlen; simp at hJlen
  | cons j0 rest =>
    cases rest with
    | nil => rw [hJe] at hJlen; simp at hJlen
    | cons j1 tl =>
      cases tl with
      | cons _ _ => rw [hJe] at hJlen; simp at hJlen
      | nil =>
        rw [hJe] at hJp huJ hvJ hbadU hbadV
        have hj01 : j0 < j1 := (List.pairwise_cons.mp hJp).1 j1 (List.mem_cons_self ..)
        have hu0 : u ≠ j0 := fun h => huJ (h ▸ List.mem_cons_self ..)
        have hu1 : u ≠ j1 := fun h => huJ (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hv0 : v ≠ j0 := fun h => hvJ (h ▸ List.mem_cons_self ..)
        have hv1 : v ≠ j1 := fun h => hvJ (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hrel : ∀ w, w ≠ j0 → w ≠ j1 → hasKAPBool 3 (insertSorted w [j0, j1]) = true →
            (w < j0 ∧ w + j1 = 2 * j0) ∨ (j0 < w ∧ w < j1 ∧ j0 + j1 = 2 * w) ∨ (j1 < w ∧ j0 + w = 2 * j1) := by
          intro w hw0 hw1 hbw
          by_cases h1 : w < j0
          · have hins : insertSorted w [j0, j1] = [w, j0, j1] := by simp [insertSorted, h1]
            rw [hins] at hbw
            exact Or.inl ⟨h1, hasKAP3_sorted_triple h1 hj01 hbw⟩
          · by_cases h2 : w < j1
            · have hins : insertSorted w [j0, j1] = [j0, w, j1] := by simp [insertSorted, h1, hw0, h2]
              rw [hins] at hbw
              exact Or.inr (Or.inl ⟨by omega, h2, hasKAP3_sorted_triple (by omega) h2 hbw⟩)
            · have hins : insertSorted w [j0, j1] = [j0, j1, w] := by simp [insertSorted, h1, hw0, h2, hw1]
              rw [hins] at hbw
              exact Or.inr (Or.inr ⟨by omega, hasKAP3_sorted_triple hj01 (by omega) hbw⟩)
        have hru := hrel u hu0 hu1 hbadU
        have hrv := hrel v hv0 hv1 hbadV
        unfold kapTwin3; rw [ite_eq_left huv]
        simp only [List.mem_append]
        rcases hru with ⟨hu_lt, hu_eq⟩ | ⟨hu_gt, hu_lt, hu_eq⟩ | ⟨hu_gt, hu_eq⟩ <;>
          rcases hrv with ⟨hv_lt, hv_eq⟩ | ⟨hv_gt, hv_lt, hv_eq⟩ | ⟨hv_gt, hv_eq⟩
        · omega
        · -- Case 1: `3 j0 = u + 2 v`, `3 j1 = 4 v - u`
          left; left
          have hcond : (u + 2 * v) % 3 = 0 ∧ u < 4 * v := ⟨by omega, by omega⟩
          rw [ite_eq_left hcond, List.mem_singleton]
          congr 1; omega; congr 1; omega
        · -- Case 2: `3 j0 = 2 u + v`, `3 j1 = u + 2 v`
          left; right
          have hcond : (2 * u + v) % 3 = 0 := by omega
          rw [ite_eq_left hcond, List.mem_singleton]
          congr 1; omega; congr 1; omega
        · omega
        · omega
        · -- Case 3: `3 j0 = 4 u - v`, `3 j1 = 2 u + v`
          right
          have hcond : (4 * u - v) % 3 = 0 ∧ v ≤ 4 * u := ⟨by omega, by omega⟩
          rw [ite_eq_left hcond, List.mem_singleton]
          congr 1; omega; congr 1; omega
        · omega
        · omega
        · omega

theorem kapTwinAllK_complete {k u v : Nat} (hk : 3 ≤ k) {J : List Nat} (huv : u < v)
    (hJp : J.Pairwise (· < ·)) (hJlen : J.length = k - 1) (huJ : u ∉ J) (hvJ : v ∉ J)
    (hbadU : hasKAPBool k (insertSorted u J) = true)
    (hbadV : hasKAPBool k (insertSorted v J) = true) :
    J ∈ kapTwinAllK k u v := by
  unfold kapTwinAllK
  by_cases hk3 : k = 3
  · subst hk3; rw [ite_eq_left rfl]; exact kapTwin3_complete huv hJp hJlen huJ hvJ hbadU hbadV
  · rw [ite_eq_right hk3]
    have h4 : 3 ≤ k - 1 := by omega
    have hkeq : (k - 1) + 1 = k := by omega
    let Hc := kapCriticalHypergraph (k - 1) h4
    have hbu : hasKAPBool ((k - 1) + 1) (insertSorted u J) = true := by rw [hkeq]; exact hbadU
    have hbv : hasKAPBool ((k - 1) + 1) (insertSorted v J) = true := by rw [hkeq]; exact hbadV
    exact Hc.twinsThrough_complete u v J huv hJp hJlen huJ hvJ hbu hbv

/-- One-step super-critical pool expansion combining pair-codegree edges (`Δ₂ = k(k-1)/2`)
    and all-`k` twin completions (`T₂ ≤ 3`). -/
def supExpand (k : Nat) (hk : 3 ≤ k) (P : List Nat) : List Nat :=
  let H := kapHypergraph k (by omega)
  sortDedup (P ++ P.flatMap (fun u =>
    (P.filter (fun v => decide (u < v))).flatMap (fun v =>
      (H.edgesThrough u v).flatten ++ (kapTwinAllK k u v).flatten)))

def supPool2 (k : Nat) (hk : 3 ≤ k) (A : List Nat) : List Nat :=
  supExpand k hk (supExpand k hk A)

def supPoolBound1 (k : Nat) : Nat :=
  let d2 := k * (k - 1) / 2
  (k + 1) + (k + 1) * (k + 1) * (d2 * k + 3 * k)

def supPoolBound2 (k : Nat) : Nat :=
  let d2 := k * (k - 1) / 2
  let m1 := supPoolBound1 k
  m1 + m1 * m1 * (d2 * k + 3 * k)

/-- Universal `N`-independent degree constant `supMaxDeg k` dominating BOTH `neighborPool`,
    `neighborPool (insertSorted z A)`, AND 2-step `supPool2 k hk A` at size `≤ k`! -/
def supMaxDeg (k : Nat) : Nat :=
  (supPoolBound2 k + 1) ^ k

private theorem supExpand_length_le (k : Nat) (hk : 3 ≤ k) (P : List Nat) :
    (supExpand k hk P).length ≤ P.length + P.length * P.length * (k * (k - 1) / 2 * k + 3 * k) := by
  let H := kapHypergraph k (by omega)
  unfold supExpand; dsimp only
  have h1 := sortDedup_length_le (P ++ P.flatMap (fun u =>
    (P.filter (fun v => decide (u < v))).flatMap (fun v =>
      (H.edgesThrough u v).flatten ++ (kapTwinAllK k u v).flatten)))
  rw [List.length_append] at h1
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ L, (f x).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
    intro α β L f B hB; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hB x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy)); omega
  have hflatten : ∀ (LL : List (List Nat)) (B : Nat),
      (∀ E ∈ LL, E.length ≤ B) → LL.flatten.length ≤ LL.length * B := by
    intro LL B hB; induction LL with
    | nil => simp
    | cons E Es ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hE := hB E (List.mem_cons_self ..)
      have hEs := ih (fun X hX => hB X (List.mem_cons_of_mem E hX)); omega
  have htw_len : ∀ u v, (kapTwinAllK k u v).length ≤ 3 := by
    intro u v; unfold kapTwinAllK
    split
    · exact kapTwin3_len u v
    · unfold kapTwinThrough; split <;> simp
  have htw_elem : ∀ u v J, J ∈ kapTwinAllK k u v → J.length ≤ k := by
    intro u v J hJ; unfold kapTwinAllK at hJ
    split at hJ
    · have := kapTwin3_elem_len u v J hJ; omega
    · unfold kapTwinThrough at hJ; split at hJ
      · simp only [List.mem_singleton] at hJ; subst hJ; simp
      · cases hJ
  have houter := hflat P (fun u =>
      (P.filter (fun v => decide (u < v))).flatMap (fun v =>
        (H.edgesThrough u v).flatten ++ (kapTwinAllK k u v).flatten))
      (P.length * (k * (k - 1) / 2 * k + 3 * k)) (fun u _ => by
    have hinner := hflat (P.filter (fun v => decide (u < v)))
      (fun v => (H.edgesThrough u v).flatten ++ (kapTwinAllK k u v).flatten)
      (k * (k - 1) / 2 * k + 3 * k) (fun v hv => by
        have huv : u < v := of_decide_eq_true (List.mem_filter.mp hv).2
        rw [List.length_append]
        have he := Nat.le_trans (hflatten (H.edgesThrough u v) k (H.edgesThrough_elem_len u v huv))
          (Nat.mul_le_mul_right k (H.edgesThrough_len u v huv))
        have ht := Nat.le_trans (hflatten (kapTwinAllK k u v) k (htw_elem u v))
          (Nat.mul_le_mul_right k (htw_len u v))
        omega)
    exact Nat.le_trans hinner (Nat.mul_le_mul_right _ (List.length_filter_le _ _)))
  have hassoc : P.length * (P.length * (k * (k - 1) / 2 * k + 3 * k)) =
      P.length * P.length * (k * (k - 1) / 2 * k + 3 * k) := by rw [Nat.mul_assoc]
  rw [hassoc] at houter; dsimp only [H] at h1 houter; omega

private theorem supPool2_length_le (k : Nat) (hk : 3 ≤ k) {A : List Nat} (hAlen : A.length ≤ k) :
    (supPool2 k hk A).length ≤ supPoolBound2 k := by
  have hm1 : (supExpand k hk A).length ≤ supPoolBound1 k := by
    have h0 := supExpand_length_le k hk A
    have hsq : A.length * A.length ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hm := Nat.mul_le_mul_right (k * (k - 1) / 2 * k + 3 * k) hsq
    unfold supPoolBound1; dsimp only; omega
  have h2 := supExpand_length_le k hk (supExpand k hk A)
  have hsq2 : (supExpand k hk A).length * (supExpand k hk A).length ≤ supPoolBound1 k * supPoolBound1 k :=
    Nat.mul_le_mul hm1 hm1
  have hm2 := Nat.mul_le_mul_right (k * (k - 1) / 2 * k + 3 * k) hsq2
  unfold supPool2 supPoolBound2; dsimp only; omega

private theorem mem_supExpand_self (k : Nat) (hk : 3 ≤ k) {P : List Nat} {x : Nat} (hx : x ∈ P) :
    x ∈ supExpand k hk P := by
  unfold supExpand; rw [mem_sortDedup, List.mem_append]; exact Or.inl hx

private theorem mem_supExpand_of_edge (k : Nat) (hk : 3 ≤ k) {P E : List Nat} {u v y : Nat}
    (hne : u ≠ v) (huP : u ∈ P) (hvP : v ∈ P)
    (hEdge : (kapHypergraph k (by omega)).isEdge E) (huE : u ∈ E) (hvE : v ∈ E) (hyE : y ∈ E) :
    y ∈ supExpand k hk P := by
  unfold supExpand; rw [mem_sortDedup, List.mem_append]; right
  by_cases hlt : u < v
  · rw [List.mem_flatMap]; refine ⟨u, huP, ?_⟩
    rw [List.mem_flatMap]; refine ⟨v, List.mem_filter.mpr ⟨hvP, decide_eq_true hlt⟩, ?_⟩
    rw [List.mem_append]; left; rw [List.mem_flatten]
    exact ⟨E, (kapHypergraph k (by omega)).edgesThrough_complete u v E hlt hEdge huE hvE, hyE⟩
  · have hgt : v < u := by omega
    rw [List.mem_flatMap]; refine ⟨v, hvP, ?_⟩
    rw [List.mem_flatMap]; refine ⟨u, List.mem_filter.mpr ⟨huP, decide_eq_true hgt⟩, ?_⟩
    rw [List.mem_append]; left; rw [List.mem_flatten]
    exact ⟨E, (kapHypergraph k (by omega)).edgesThrough_complete v u E hgt hEdge hvE huE, hyE⟩

private theorem mem_supExpand_of_twin (k : Nat) (hk : 3 ≤ k) {P J : List Nat} {u v y : Nat}
    (hne : u ≠ v) (huP : u ∈ P) (hvP : v ∈ P)
    (hJp : J.Pairwise (· < ·)) (hJlen : J.length = k - 1) (huJ : u ∉ J) (hvJ : v ∉ J)
    (hbadU : hasKAPBool k (insertSorted u J) = true)
    (hbadV : hasKAPBool k (insertSorted v J) = true) (hyJ : y ∈ J) :
    y ∈ supExpand k hk P := by
  unfold supExpand; rw [mem_sortDedup, List.mem_append]; right
  by_cases hlt : u < v
  · rw [List.mem_flatMap]; refine ⟨u, huP, ?_⟩
    rw [List.mem_flatMap]; refine ⟨v, List.mem_filter.mpr ⟨hvP, decide_eq_true hlt⟩, ?_⟩
    rw [List.mem_append]; right; rw [List.mem_flatten]
    exact ⟨J, kapTwinAllK_complete hk hlt hJp hJlen huJ hvJ hbadU hbadV, hyJ⟩
  · have hgt : v < u := by omega
    rw [List.mem_flatMap]; refine ⟨v, hvP, ?_⟩
    rw [List.mem_flatMap]; refine ⟨u, List.mem_filter.mpr ⟨huP, decide_eq_true hgt⟩, ?_⟩
    rw [List.mem_append]; right; rw [List.mem_flatten]
    exact ⟨J, kapTwinAllK_complete hk hgt hJp hJlen hvJ huJ hbadV hbadU, hyJ⟩

/-- Helper: extract a `k`-AP `E ⊆ A ∪ B` hitting `y ∈ B \ A` from `deltaInt 1 q (hasKAPBool k) A B ≠ 0`. -/
private theorem exists_edge_hitting_diff_of_deltaInt_ne_zero {k : Nat} (hk : 3 ≤ k) {q : Int}
    {A B : List Nat} (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hnz : deltaInt 1 q (hasKAPBool k) A B ≠ 0) {y : Nat} (hyB : y ∈ B) (hyA : y ∉ A) :
    ∃ E, (kapHypergraph k (by omega)).isEdge E ∧ y ∈ E ∧ ∀ x ∈ E, x ∈ unionSorted A B := by
  let H := kapHypergraph k (by omega)
  apply Classical.byContradiction; intro hno
  apply hnz
  apply deltaInt_eq_zero_of_unhit 1 q (hasKAPBool k) hAp hBp hyB hyA
  intro I hI J' hJ'
  obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAp).mp hI
  obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff (hBp.erase y)).mp hJ'
  have hU1p : (unionSorted I (insertSorted y J')).Pairwise (· < ·) :=
    unionSorted_pairwise hIp (insertSorted_pairwise hJ'p)
  have hU2p : (unionSorted I J').Pairwise (· < ·) := unionSorted_pairwise hIp hJ'p
  cases h1 : hasKAPBool k (unionSorted I (insertSorted y J')) <;>
    cases h2 : hasKAPBool k (unionSorted I J')
  · rfl
  · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU2p).mp h2
    have h1' : hasKAPBool k (unionSorted I (insertSorted y J')) = true := by
      rw [H.bad_iff_exists_edge _ hU1p]
      refine ⟨E, hEdge, fun x hx => ?_⟩
      rcases (mem_unionSorted I J' x).mp (hEsub x hx) with hI' | hJ''
      · exact (mem_unionSorted _ _ x).mpr (Or.inl hI')
      · exact (mem_unionSorted _ _ x).mpr (Or.inr ((mem_insertSorted y x J').mpr (Or.inr hJ'')))
    rw [h1'] at h1; cases h1
  · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU1p).mp h1
    have hyE : y ∈ E := by
      apply Classical.byContradiction; intro hny
      have h2' : hasKAPBool k (unionSorted I J') = true := by
        rw [H.bad_iff_exists_edge _ hU2p]
        refine ⟨E, hEdge, fun x hx => ?_⟩
        rcases (mem_unionSorted _ _ x).mp (hEsub x hx) with hI' | hJ''
        · exact (mem_unionSorted _ _ x).mpr (Or.inl hI')
        · rcases (mem_insertSorted y x J').mp hJ'' with rfl | hJ'''
          · exact False.elim (hny hx)
          · exact (mem_unionSorted _ _ x).mpr (Or.inr hJ''')
      rw [h2'] at h2; cases h2
    have hEsubAB : ∀ x ∈ E, x ∈ unionSorted A B := fun x hx =>
      ((mem_unionSorted _ _ x).mp (hEsub x hx)).elim
        (fun hI' => (mem_unionSorted A B x).mpr (Or.inl (hIs x hI')))
        (fun hJ'' => ((mem_insertSorted y x J').mp hJ'').elim
          (fun he => (mem_unionSorted A B x).mpr (Or.inr (he ▸ hyB)))
          (fun hJ''' => (mem_unionSorted A B x).mpr (Or.inr (List.mem_of_mem_erase (hJ's x hJ''')))))
    exact False.elim (hno ⟨E, hEdge, hyE, hEsubAB⟩)
  · rfl

/-- Helper: extract a `k`-AP `E ⊆ A ∪ B ∪ {u}` hitting `y ∈ B \ (A ∪ {u})` from `deltaShiftInt ≠ 0`. -/
private theorem exists_edge_hitting_diff_of_deltaShiftInt_ne_zero {k u : Nat} (hk : 3 ≤ k) {q : Int}
    {A B : List Nat} (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hnz : deltaShiftInt u q (hasKAPBool k) A B ≠ 0) {y : Nat} (hyB : y ∈ B) (hyA : y ∉ A) (hyu : y ≠ u) :
    ∃ E, (kapHypergraph k (by omega)).isEdge E ∧ y ∈ E ∧ ∀ x ∈ E, x ∈ insertSorted u (unionSorted A B) := by
  let H := kapHypergraph k (by omega)
  apply Classical.byContradiction; intro hno
  apply hnz
  apply deltaShiftInt_eq_zero_of_unhit u q (hasKAPBool k) hAp hBp hyB hyA hyu
  intro I hI J' hJ'
  obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAp).mp hI
  obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff (hBp.erase y)).mp hJ'
  have hU1p : (insertSorted u (unionSorted I (insertSorted y J'))).Pairwise (· < ·) :=
    insertSorted_pairwise (unionSorted_pairwise hIp (insertSorted_pairwise hJ'p))
  have hU2p : (insertSorted u (unionSorted I J')).Pairwise (· < ·) :=
    insertSorted_pairwise (unionSorted_pairwise hIp hJ'p)
  cases h1 : hasKAPBool k (insertSorted u (unionSorted I (insertSorted y J'))) <;>
    cases h2 : hasKAPBool k (insertSorted u (unionSorted I J'))
  · rfl
  · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU2p).mp h2
    have h1' : hasKAPBool k (insertSorted u (unionSorted I (insertSorted y J'))) = true := by
      rw [H.bad_iff_exists_edge _ hU1p]
      refine ⟨E, hEdge, fun x hx => ?_⟩
      have hm := hEsub x hx
      simp only [mem_insertSorted, mem_unionSorted] at hm ⊢; grind
    rw [h1'] at h1; cases h1
  · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU1p).mp h1
    have hyE : y ∈ E := by
      apply Classical.byContradiction; intro hny
      have h2' : hasKAPBool k (insertSorted u (unionSorted I J')) = true := by
        rw [H.bad_iff_exists_edge _ hU2p]
        refine ⟨E, hEdge, fun x hx => ?_⟩
        have hm := hEsub x hx
        simp only [mem_insertSorted, mem_unionSorted] at hm ⊢
        rcases hm with rfl | hI' | rfl | hJ''
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hI')
        · exact False.elim (hny hx)
        · exact Or.inr (Or.inr hJ'')
      rw [h2'] at h2; cases h2
    have hEsubAB : ∀ x ∈ E, x ∈ insertSorted u (unionSorted A B) := fun x hx => by
      have hm := hEsub x hx
      simp only [mem_insertSorted, mem_unionSorted] at hm ⊢
      rcases hm with rfl | hI' | rfl | hJ''
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hIs x hI'))
      · exact Or.inr (Or.inr hyB)
      · exact Or.inr (Or.inr (List.mem_of_mem_erase (hJ's x hJ'')))
    exact False.elim (hno ⟨E, hEdge, hyE, hEsubAB⟩)
  · rfl

private theorem filter_len_add {α : Type} (L : List α) (f : α → Bool) :
    (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a as ih => cases hfa : f a <;> simp [List.filter, hfa] <;> omega

/-- Helper: if `E` is a `k`-AP contained in `A ∪ B` and `|E ∩ A| = 1`, then `E ∩ (B \ A)` has size `k - 1`. -/
private theorem edge_inter_len_ge {k : Nat} (hk : 3 ≤ k) {A B E : List Nat}
    (hEdge : (kapHypergraph k (by omega)).isEdge E)
    (hEsub : ∀ x ∈ E, x ∈ unionSorted A B) :
    k ≤ (E.filter (fun x => decide (x ∈ A))).length + (diffSorted B A).length := by
  let H := kapHypergraph k (by omega)
  have hpart := filter_len_add E (fun x => decide (x ∈ A))
  have hnotA_sub : ∀ x ∈ E.filter (fun x => !(decide (x ∈ A))), x ∈ diffSorted B A := by
    intro x hx; obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
    have hnotA : x ∉ A := of_decide_eq_false ((Bool.not_eq_true' _).mp hxn)
    rcases (mem_unionSorted A B x).mp (hEsub x hxE) with hxA | hxB
    · exact False.elim (hnotA hxA)
    · exact mem_diffSorted.mpr ⟨hxB, hnotA⟩
  have hle := nodup_length_le_of_subset _ _ ((H.edge_nodup E hEdge).filter _) hnotA_sub
  have hElen := H.edge_len E hEdge
  omega

/-- **UNIVERSAL 3-REGIME SUPER-CRITICAL SUPPORT THEOREM FOR `deltaInt` (`deltaInt_supercritical_support`)**:
    For EVERY `k ≥ 3`, EVERY `k`-AP-free `A, B ∈ allSubsetsUpTo N k` with `deltaInt 1 q (hasKAPBool k) A B ≠ 0`:
    1. `1 ≤ |A \ B| ∧ 1 ≤ |B \ A|` (active pairs strictly cross between `A` and `B`).
    2. **Light regime (`¬(|B \ A| = k ∨ (|B \ A| = k - 1 ∧ |A \ B| = 1))`):**
       EVERY `y ∈ B` lies in `supPool2 k hk A` (at most `supMaxDeg k` choices, independent of `N`!).
    3. **Heavy regime (always):**
       There exists a SINGLE vertex `z < N` such that EVERY `y ∈ B` lies in
       `neighborPool (kapHypergraph k _) (insertSorted z A)` (at most `N * supMaxDeg k` choices!). -/
theorem deltaInt_supercritical_support {k N : Nat} (hk : 3 ≤ k) {q : Int}
    {A B : List Nat} (hA : A ∈ allSubsetsUpTo N k) (hB : B ∈ allSubsetsUpTo N k)
    (hAfree : hasKAPBool k A = false) (hBfree : hasKAPBool k B = false)
    (hnz : deltaInt 1 q (hasKAPBool k) A B ≠ 0) :
    (1 ≤ (diffSorted A B).length ∧ 1 ≤ (diffSorted B A).length) ∧
    (¬((diffSorted B A).length = k ∨ ((diffSorted B A).length = k - 1 ∧ (diffSorted A B).length = 1)) →
      ∀ y ∈ B, y ∈ supPool2 k hk A) ∧
    (∃ z < N, ∀ y ∈ B, y ∈ neighborPool (kapHypergraph k (by omega)) (insertSorted z A)) := by
  let H := kapHypergraph k (by omega)
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  -- First prove `hasKAPBool k (unionSorted A B) = true` (else every `I ∪ J ⊆ A ∪ B` is good so `deltaInt = 0`)!
  have hUbad : hasKAPBool k (unionSorted A B) = true := by
    apply Classical.byContradiction; intro hUgood
    have hUf : hasKAPBool k (unionSorted A B) = false := Bool.eq_false_iff.mpr hUgood
    apply hnz; unfold deltaInt
    apply sumList_eq_zero; intro I hI
    apply sumList_eq_zero; intro J hJ
    obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAc.1).mp hI
    obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hBc.1).mp hJ
    cases hb : hasKAPBool k (unionSorted I J)
    · rfl
    · exfalso
      obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ (unionSorted_pairwise hIp hJp)).mp hb
      have hUt : hasKAPBool k (unionSorted A B) = true := by
        rw [H.bad_iff_exists_edge _ (unionSorted_pairwise hAc.1 hBc.1)]
        refine ⟨E, hEdge, fun x hx => ?_⟩
        exact ((mem_unionSorted I J x).mp (hEsub x hx)).elim
          (fun hi => (mem_unionSorted A B x).mpr (Or.inl (hIs x hi)))
          (fun hj => (mem_unionSorted A B x).mpr (Or.inr (hJs x hj)))
      rw [hUt] at hUf; cases hUf
  -- Part 1: Both `A \ B` and `B \ A` are nonempty since `A` and `B` are `k`-AP-free!
  have hdiff_pos : 1 ≤ (diffSorted A B).length ∧ 1 ≤ (diffSorted B A).length := by
    obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ (unionSorted_pairwise hAc.1 hBc.1)).mp hUbad
    constructor
    · cases hd : diffSorted A B with
      | cons _ _ => simp
      | nil =>
        exfalso
        have hAsubB : ∀ x ∈ A, x ∈ B := fun x hx => by
          apply Classical.byContradiction; intro hnx
          have hm : x ∈ diffSorted A B := mem_diffSorted.mpr ⟨hx, hnx⟩
          rw [hd] at hm; cases hm
        have hBbad : hasKAPBool k B = true :=
          (H.bad_iff_exists_edge B hBc.1).mpr ⟨E, hEdge, fun x hx =>
            ((mem_unionSorted A B x).mp (hEsub x hx)).elim (hAsubB x) id⟩
        rw [hBbad] at hBfree; cases hBfree
    · cases hd : diffSorted B A with
      | cons _ _ => simp
      | nil =>
        exfalso
        have hBsubA : ∀ x ∈ B, x ∈ A := fun x hx => by
          apply Classical.byContradiction; intro hnx
          have hm : x ∈ diffSorted B A := mem_diffSorted.mpr ⟨hx, hnx⟩
          rw [hd] at hm; cases hm
        have hAbad : hasKAPBool k A = true :=
          (H.bad_iff_exists_edge A hAc.1).mpr ⟨E, hEdge, fun x hx =>
            ((mem_unionSorted A B x).mp (hEsub x hx)).elim id (hBsubA x)⟩
        rw [hAbad] at hAfree; cases hAfree
  -- Helper: any edge `E ⊆ A ∪ B` with `|E ∩ A| ≥ 2` has `E ⊆ supExpand k hk A` and `E ⊆ neighborPool H A`.
  have hEdge_in_pool : ∀ E, H.isEdge E → (∀ x ∈ E, x ∈ unionSorted A B) →
      2 ≤ (E.filter (fun x => decide (x ∈ A))).length →
      ∀ y ∈ E, y ∈ neighborPool H A ∧ y ∈ supExpand k hk A := by
    intro E hEdge _ h2 y hyE
    obtain ⟨v1, v2, hv12, hv1m, hv2m⟩ := exists_two_lt_of_nodup ((H.edge_nodup E hEdge).filter _) h2
    obtain ⟨hv1E, hv1A⟩ := List.mem_filter.mp hv1m
    obtain ⟨hv2E, hv2A⟩ := List.mem_filter.mp hv2m
    have hEin := H.edgesThrough_complete v1 v2 E hv12 hEdge hv1E hv2E
    constructor
    · unfold neighborPool; rw [mem_sortDedup, List.mem_append]; right
      rw [List.mem_flatMap]; refine ⟨v1, of_decide_eq_true hv1A, ?_⟩
      rw [List.mem_flatMap]; refine ⟨v2, List.mem_filter.mpr ⟨of_decide_eq_true hv2A, decide_eq_true hv12⟩, ?_⟩
      rw [List.mem_flatten]; exact ⟨E, hEin, hyE⟩
    · exact mem_supExpand_of_edge k hk (by omega) (of_decide_eq_true hv1A) (of_decide_eq_true hv2A) hEdge hv1E hv2E hyE
  -- Part 2: Light regime → `B ⊆ supPool2 k hk A`!
  have hLight : ¬((diffSorted B A).length = k ∨ ((diffSorted B A).length = k - 1 ∧ (diffSorted A B).length = 1)) →
      ∀ y ∈ B, y ∈ supPool2 k hk A := by
    intro hnotHeavy
    have hb_le : (diffSorted B A).length ≤ k := by
      have := length_inter_add_diff B A; omega
    by_cases hbm2 : (diffSorted B A).length ≤ k - 2
    · -- Regime I: `|B \ A| ≤ k - 2` ⇒ every `E ⊆ A ∪ B` has `|E ∩ A| ≥ 2` ⇒ `B ⊆ supExpand A ⊆ supPool2 A`!
      intro y hyB
      by_cases hyA : y ∈ A
      · exact mem_supExpand_self k hk (mem_supExpand_self k hk hyA)
      · obtain ⟨E, hEdge, hyE, hEsub⟩ := exists_edge_hitting_diff_of_deltaInt_ne_zero hk hAc.1 hBc.1 hnz hyB hyA
        have h2 := edge_inter_len_ge hk hEdge hEsub
        exact mem_supExpand_self k hk ((hEdge_in_pool E hEdge hEsub (by omega) y hyE).2)
    · -- Regime II: `|B \ A| = k - 1` and `|A \ B| ≥ 2`!
      have hb_eq : (diffSorted B A).length = k - 1 := by omega
      have ha_ge2 : 2 ≤ (diffSorted A B).length := by omega
      -- Either every `y ∈ B \ A` is hit by an edge with `|E ∩ A| ≥ 2`, OR some edge `E1` has `E1 ∩ A = {a1}` and `B \ A ⊂ E1`!
      by_cases hex1 : ∃ E1 a1, H.isEdge E1 ∧ a1 ∈ A ∧ (∀ x ∈ E1, x ∈ unionSorted A B) ∧
          (∀ x ∈ diffSorted B A, x ∈ E1) ∧ (∀ x ∈ E1, x ∈ A → x = a1)
      · rcases hex1 with ⟨E1, a1, hE1, ha1A, hE1sub, hBA_in_E1, hE1_uniqA⟩
        -- Pick a vertex `a2 ∈ A \ B` distinct from `a1` (exists since `|A \ B| ≥ 2`)!
        obtain ⟨u1, u2, hu12, hu1m, hu2m⟩ := exists_two_lt_of_nodup (pairwise_lt_nodup (diffSorted_pairwise hAc.1)) ha_ge2
        have ⟨a2, ha2_diff, ha2_ne⟩ : ∃ a2, a2 ∈ diffSorted A B ∧ a2 ≠ a1 := by
          by_cases h : u1 = a1
          · exact ⟨u2, hu2m, by omega⟩
          · exact ⟨u1, hu1m, h⟩
        obtain ⟨ha2A, ha2notB⟩ := mem_diffSorted.mp ha2_diff
        -- By symmetry of `deltaInt`, `a2 ∈ A \ B` lies in some `k`-AP `E2 ⊆ A ∪ B`!
        have hnz_sym : deltaInt 1 q (hasKAPBool k) B A ≠ 0 := by
          rw [deltaInt_symm 1 q (hasKAPBool k) hBc.1 hAc.1]; exact hnz
        obtain ⟨E2, hE2, ha2E2, hE2subBA⟩ :=
          exists_edge_hitting_diff_of_deltaInt_ne_zero hk hBc.1 hAc.1 hnz_sym ha2A ha2notB
        have hE2sub : ∀ x ∈ E2, x ∈ unionSorted A B := fun x hx =>
          (mem_unionSorted A B x).mpr (((mem_unionSorted B A x).mp (hE2subBA x hx)).symm)
        -- Split on `|E2 ∩ A| ≥ 2` vs `|E2 ∩ A| = 1`!
        by_cases hE2_2 : 2 ≤ (E2.filter (fun x => decide (x ∈ A))).length
        · -- `E2 ⊆ supExpand A`, and since `A` is `k`-AP-free, `E2` hits some `z ∈ B \ A ⊂ E1`!
          have hexZ : ∃ z ∈ E2, z ∉ A := by
            apply Classical.byContradiction; intro hall
            have hAbad : hasKAPBool k A = true :=
              (H.bad_iff_exists_edge A hAc.1).mpr ⟨E2, hE2, fun x hx =>
                Classical.byContradiction (fun hnx => hall ⟨x, hx, hnx⟩)⟩
            rw [hAbad] at hAfree; cases hAfree
          obtain ⟨z, hzE2, hznotA⟩ := hexZ
          have hzB : z ∈ B := ((mem_unionSorted A B z).mp (hE2sub z hzE2)).elim (fun h => absurd h hznotA) id
          have hz_in_P1 : z ∈ supExpand k hk A := (hEdge_in_pool E2 hE2 hE2sub hE2_2 z hzE2).2
          have ha1_in_P1 : a1 ∈ supExpand k hk A := mem_supExpand_self k hk ha1A
          have hz_in_E1 : z ∈ E1 := hBA_in_E1 z (mem_diffSorted.mpr ⟨hzB, hznotA⟩)
          have ha1_in_E1 : a1 ∈ E1 := by
            apply Classical.byContradiction; intro hna1
            have hE1B : ∀ x ∈ E1, x ∈ B := fun x hx =>
              ((mem_unionSorted A B x).mp (hE1sub x hx)).elim (fun hA' => absurd (hE1_uniqA x hx hA' ▸ hx) hna1) id
            have hBbad : hasKAPBool k B = true := (H.bad_iff_exists_edge B hBc.1).mpr ⟨E1, hE1, hE1B⟩
            rw [hBbad] at hBfree; cases hBfree
          have hza1 : z ≠ a1 := fun h => hznotA (h ▸ ha1A)
          intro y hyB
          by_cases hyA : y ∈ A
          · exact mem_supExpand_self k hk (mem_supExpand_self k hk hyA)
          · exact mem_supExpand_of_edge k hk hza1 hz_in_P1 ha1_in_P1 hE1 hz_in_E1 ha1_in_E1
              (hBA_in_E1 y (mem_diffSorted.mpr ⟨hyB, hyA⟩))
        · -- `|E2 ∩ A| = 1`: then `E1 = {a1} ∪ (B \ A)` and `E2 = {a2} ∪ (B \ A)` → TWIN COMPLETION of `(a1, a2)`!
          let J := diffSorted B A
          have hJp : J.Pairwise (· < ·) := diffSorted_pairwise hBc.1
          have ha1notJ : a1 ∉ J := fun h => (mem_diffSorted.mp h).2 ha1A
          have ha2notJ : a2 ∉ J := fun h => (mem_diffSorted.mp h).2 ha2A
          have hE1_in_ins : ∀ x ∈ E1, x ∈ insertSorted a1 J := fun x hx => by
            rcases (mem_unionSorted A B x).mp (hE1sub x hx) with hxA | hxB
            · exact (mem_insertSorted a1 x J).mpr (Or.inl (hE1_uniqA x hx hxA))
            · by_cases hxA' : x ∈ A
              · exact (mem_insertSorted a1 x J).mpr (Or.inl (hE1_uniqA x hx hxA'))
              · exact (mem_insertSorted a1 x J).mpr (Or.inr (mem_diffSorted.mpr ⟨hxB, hxA'⟩))
          have hE2_uniqA : ∀ x ∈ E2, x ∈ A → x = a2 := by
            intro x hxE2 hxA
            apply Classical.byContradiction; intro hne
            have hsub2 : ∀ w ∈ [x, a2], w ∈ E2.filter (fun z => decide (z ∈ A)) := fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact List.mem_filter.mpr ⟨hxE2, decide_eq_true hxA⟩
              · rcases List.mem_cons.mp hw' with rfl | hw''
                · exact List.mem_filter.mpr ⟨ha2E2, decide_eq_true ha2A⟩
                · cases hw''
            have hnd2 : ([x, a2] : List Nat).Nodup :=
              List.nodup_cons.mpr ⟨by simp [hne], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
            have hle := nodup_length_le_of_subset [x, a2] _ hnd2 hsub2
            simp at hle; omega
          have hE2_in_ins : ∀ x ∈ E2, x ∈ insertSorted a2 J := fun x hx => by
            rcases (mem_unionSorted A B x).mp (hE2sub x hx) with hxA | hxB
            · exact (mem_insertSorted a2 x J).mpr (Or.inl (hE2_uniqA x hx hxA))
            · by_cases hxA' : x ∈ A
              · exact (mem_insertSorted a2 x J).mpr (Or.inl (hE2_uniqA x hx hxA'))
              · exact (mem_insertSorted a2 x J).mpr (Or.inr (mem_diffSorted.mpr ⟨hxB, hxA'⟩))
          have hbad1 : hasKAPBool k (insertSorted a1 J) = true :=
            (H.bad_iff_exists_edge _ (insertSorted_pairwise hJp)).mpr ⟨E1, hE1, hE1_in_ins⟩
          have hbad2 : hasKAPBool k (insertSorted a2 J) = true :=
            (H.bad_iff_exists_edge _ (insertSorted_pairwise hJp)).mpr ⟨E2, hE2, hE2_in_ins⟩
          intro y hyB
          by_cases hyA : y ∈ A
          · exact mem_supExpand_self k hk (mem_supExpand_self k hk hyA)
          · exact mem_supExpand_self k hk (mem_supExpand_of_twin k hk ha2_ne.symm ha1A ha2A hJp hb_eq
              ha1notJ ha2notJ hbad1 hbad2 (mem_diffSorted.mpr ⟨hyB, hyA⟩))
      · -- Every edge `E ⊆ A ∪ B` hitting `y ∈ B \ A` has `|E ∩ A| ≥ 2`!
        intro y hyB
        by_cases hyA : y ∈ A
        · exact mem_supExpand_self k hk (mem_supExpand_self k hk hyA)
        · obtain ⟨E, hEdge, hyE, hEsub⟩ := exists_edge_hitting_diff_of_deltaInt_ne_zero hk hAc.1 hBc.1 hnz hyB hyA
          have h2 : 2 ≤ (E.filter (fun x => decide (x ∈ A))).length := by
            have hge := edge_inter_len_ge hk hEdge hEsub
            by_cases h1 : 2 ≤ (E.filter (fun x => decide (x ∈ A))).length
            · exact h1
            · exfalso
              have heq1 : (E.filter (fun x => decide (x ∈ A))).length = 1 := by omega
              cases hf : E.filter (fun x => decide (x ∈ A)) with
              | nil => rw [hf] at heq1; simp at heq1
              | cons a1 tl =>
                cases tl with
                | cons _ _ => rw [hf] at heq1; simp at heq1
                | nil =>
                  have ha1m : a1 ∈ E.filter (fun x => decide (x ∈ A)) := hf ▸ List.mem_cons_self ..
                  have ha1A : a1 ∈ A := of_decide_eq_true (List.mem_filter.mp ha1m).2
                  have huniq : ∀ x ∈ E, x ∈ A → x = a1 := fun x hxE hxA => by
                    have hm : x ∈ E.filter (fun x => decide (x ∈ A)) := List.mem_filter.mpr ⟨hxE, decide_eq_true hxA⟩
                    rw [hf, List.mem_singleton] at hm; exact hm
                  -- Since `|E \ A| = k - 1 = |B \ A|` and `E \ A ⊆ B \ A`, we get `B \ A ⊆ E`!
                  have hEnotA_len : (E.filter (fun x => !(decide (x ∈ A)))).length = k - 1 := by
                    have hp := filter_len_add E (fun x => decide (x ∈ A))
                    have hEl := H.edge_len E hEdge; omega
                  have hEnotA_sub : ∀ x ∈ E.filter (fun x => !(decide (x ∈ A))), x ∈ diffSorted B A := by
                    intro x hx; obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
                    have hnotA : x ∉ A := of_decide_eq_false ((Bool.not_eq_true' _).mp hxn)
                    exact mem_diffSorted.mpr ⟨((mem_unionSorted A B x).mp (hEsub x hxE)).elim (fun h => absurd h hnotA) id, hnotA⟩
                  have hBA_sub : ∀ x ∈ diffSorted B A, x ∈ E := fun x hx => by
                    apply Classical.byContradiction; intro hnx
                    have hnx' : x ∉ E.filter (fun z => !(decide (z ∈ A))) := fun h => hnx (List.mem_filter.mp h).1
                    have hnd : (x :: E.filter (fun z => !(decide (z ∈ A)))).Nodup :=
                      List.nodup_cons.mpr ⟨hnx', (H.edge_nodup E hEdge).filter _⟩
                    have hle := nodup_length_le_of_subset _ (diffSorted B A) hnd
                      (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hx) (hEnotA_sub w))
                    simp only [List.length_cons] at hle; omega
                  exact hex1 ⟨E, a1, hEdge, ha1A, hEsub, hBA_sub, huniq⟩
          exact mem_supExpand_self k hk ((hEdge_in_pool E hEdge hEsub h2 y hyE).2)
  -- Part 3: Universal 1-vertex linear pinning (`∃ z < N, B ⊆ neighborPool H (insertSorted z A)`)!
  have hHeavy : ∃ z < N, ∀ y ∈ B, y ∈ neighborPool H (insertSorted z A) := by
    have hpool_mono : ∀ z y, y ∈ neighborPool H A → y ∈ neighborPool H (insertSorted z A) := by
      intro z y hy
      unfold neighborPool at hy ⊢; rw [mem_sortDedup, List.mem_append] at hy ⊢
      rcases hy with hyA | hyE
      · exact Or.inl ((mem_insertSorted z y A).mpr (Or.inr hyA))
      · right
        rcases List.mem_flatMap.mp hyE with ⟨v1, hv1A, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨v2, hv2f, h2⟩
        obtain ⟨hv2A, hv12⟩ := List.mem_filter.mp hv2f
        rw [List.mem_flatMap]; refine ⟨v1, (mem_insertSorted z v1 A).mpr (Or.inr hv1A), ?_⟩
        rw [List.mem_flatMap]; refine ⟨v2, List.mem_filter.mpr ⟨(mem_insertSorted z v2 A).mpr (Or.inr hv2A), hv12⟩, h2⟩
    have hEdge_in_z : ∀ z E a, H.isEdge E → a ∈ A → z ∈ E → a ∈ E → z ≠ a →
        ∀ y ∈ E, y ∈ neighborPool H (insertSorted z A) := by
      intro z E a hEdge haA hzE haE hza y hyE
      have haAz : a ∈ insertSorted z A := (mem_insertSorted z a A).mpr (Or.inr haA)
      have hzAz : z ∈ insertSorted z A := (mem_insertSorted z z A).mpr (Or.inl rfl)
      unfold neighborPool; rw [mem_sortDedup, List.mem_append]; right
      by_cases hlt : z < a
      · rw [List.mem_flatMap]; refine ⟨z, hzAz, ?_⟩
        rw [List.mem_flatMap]; refine ⟨a, List.mem_filter.mpr ⟨haAz, decide_eq_true hlt⟩, ?_⟩
        rw [List.mem_flatten]; exact ⟨E, H.edgesThrough_complete z a E hlt hEdge hzE haE, hyE⟩
      · have hgt : a < z := by omega
        rw [List.mem_flatMap]; refine ⟨a, haAz, ?_⟩
        rw [List.mem_flatMap]; refine ⟨z, List.mem_filter.mpr ⟨hzAz, decide_eq_true hgt⟩, ?_⟩
        rw [List.mem_flatten]; exact ⟨E, H.edgesThrough_complete a z E hgt hEdge haE hzE, hyE⟩
    -- Pick any `y_any ∈ B \ A` (exists by `hdiff_pos.2`!) to ensure `0 < N` if all edges have `|E ∩ A| ≥ 2`.
    have hexB : ∃ y0 ∈ B, y0 ∉ A := by
      cases hd : diffSorted B A with
      | nil => rw [hd] at hdiff_pos; simp at hdiff_pos
      | cons y0 _ =>
        have hm := mem_diffSorted.mp (hd ▸ List.mem_cons_self ..)
        exact ⟨y0, hm.1, hm.2⟩
    obtain ⟨y_any, hy_anyB, _⟩ := hexB
    by_cases hexE1 : ∃ E1 a1, H.isEdge E1 ∧ a1 ∈ A ∧ a1 ∈ E1 ∧ (∀ x ∈ E1, x ∈ unionSorted A B) ∧
        (E1.filter (fun x => decide (x ∈ A))).length = 1
    · rcases hexE1 with ⟨E1, a1, hE1, ha1A, ha1E1, hE1sub, hE1_len1⟩
      -- `E1 \ A` has size `k - 1` and is contained in `B \ A` (size `≤ k`)!
      let E1B := E1.filter (fun x => !(decide (x ∈ A)))
      have hE1B_len : E1B.length = k - 1 := by
        have hp := filter_len_add E1 (fun x => decide (x ∈ A))
        have hEl := H.edge_len E1 hE1; dsimp only [E1B]; omega
      have hE1B_sub : ∀ x ∈ E1B, x ∈ B ∧ x ∉ A := fun x hx => by
        obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
        have hnotA : x ∉ A := of_decide_eq_false ((Bool.not_eq_true' _).mp hxn)
        exact ⟨((mem_unionSorted A B x).mp (hE1sub x hxE)).elim (fun h => absurd h hnotA) id, hnotA⟩
      -- Check if there exists ANY `y0 ∈ B \ A` NOT in `E1`!
      by_cases hexOut : ∃ y0 ∈ B, y0 ∉ A ∧ y0 ∉ E1
      · rcases hexOut with ⟨y0, hy0B, hy0notA, hy0notE1⟩
        -- Because `|B \ A| ≤ k` and `|E1B| = k - 1`, `y0` is the UNIQUE element of `(B \ A) \ E1`!
        have hBA_cover : ∀ y ∈ B, y ∉ A → y = y0 ∨ y ∈ E1 := by
          intro y hyB hynotA
          by_cases hy0 : y = y0
          · exact Or.inl hy0
          · right; apply Classical.byContradiction; intro hnyE1
            have hny' : y ∉ E1B := fun h => hnyE1 (List.mem_filter.mp h).1
            have hny0' : y0 ∉ E1B := fun h => hy0notE1 (List.mem_filter.mp h).1
            have hnd : (y :: y0 :: E1B).Nodup :=
              List.nodup_cons.mpr ⟨by simp [hy0, hny'], List.nodup_cons.mpr ⟨hny0', (H.edge_nodup E1 hE1).filter _⟩⟩
            have hle := nodup_length_le_of_subset (y :: y0 :: E1B) B hnd (fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw1
              · exact hyB
              · rcases List.mem_cons.mp hw1 with rfl | hw2
                · exact hy0B
                · exact (hE1B_sub w hw2).1)
            simp only [List.length_cons] at hle; omega
        -- `y0 ∈ B \ A` lies in a `k`-AP `E2 ⊆ A ∪ B`!
        obtain ⟨E2, hE2, hy0E2, hE2sub⟩ := exists_edge_hitting_diff_of_deltaInt_ne_zero hk hAc.1 hBc.1 hnz hy0B hy0notA
        by_cases hE2_2 : 2 ≤ (E2.filter (fun x => decide (x ∈ A))).length
        · -- Pick any `z ∈ E1B` (`k - 1 ≥ 2`): `E1 ⊆ neighborPool (insertSorted z A)` and `y0 ∈ neighborPool A`!
          cases hE1Be : E1B with
          | nil => rw [hE1Be] at hE1B_len; simp at hE1B_len; omega
          | cons z _ =>
            have hzm : z ∈ E1B := hE1Be ▸ List.mem_cons_self ..
            obtain ⟨hzB, hznotA⟩ := hE1B_sub z hzm
            refine ⟨z, hBc.2 z hzB, fun y hyB => ?_⟩
            by_cases hyA : y ∈ A
            · unfold neighborPool; rw [mem_sortDedup, List.mem_append]
              exact Or.inl ((mem_insertSorted z y A).mpr (Or.inr hyA))
            · rcases hBA_cover y hyB hyA with rfl | hyE1
              · exact hpool_mono z y ((hEdge_in_pool E2 hE2 hE2sub hE2_2 y hy0E2).1)
              · exact hEdge_in_z z E1 a1 hE1 ha1A (List.mem_filter.mp hzm).1 ha1E1 (fun h => hznotA (h ▸ ha1A)) y hyE1
        · -- `|E2 ∩ A| = 1`, so `|E2 \ A| = k - 1`, and `E2 \ A ⊆ B` (`|B| ≤ k`), so `E2 \ A` intersects `E1B` (`|E1B| = k - 1`) in some `z`!
          have hE2A_pos : 1 ≤ (E2.filter (fun x => decide (x ∈ A))).length := by
            cases hf : E2.filter (fun x => decide (x ∈ A)) with
            | cons _ _ => simp
            | nil =>
              exfalso
              have hE2B : ∀ x ∈ E2, x ∈ B := fun x hx =>
                ((mem_unionSorted A B x).mp (hE2sub x hx)).elim (fun hA' => by
                  have hm : x ∈ E2.filter (fun x => decide (x ∈ A)) := List.mem_filter.mpr ⟨hx, decide_eq_true hA'⟩
                  rw [hf] at hm; cases hm) id
              have hBbad : hasKAPBool k B = true := (H.bad_iff_exists_edge B hBc.1).mpr ⟨E2, hE2, hE2B⟩
              rw [hBbad] at hBfree; cases hBfree
          have hE2A_eq1 : (E2.filter (fun x => decide (x ∈ A))).length = 1 := by omega
          cases hf2 : E2.filter (fun x => decide (x ∈ A)) with
          | nil => rw [hf2] at hE2A_eq1; simp at hE2A_eq1
          | cons a2 _ =>
            have ha2m : a2 ∈ E2.filter (fun x => decide (x ∈ A)) := hf2 ▸ List.mem_cons_self ..
            have ha2E2 : a2 ∈ E2 := (List.mem_filter.mp ha2m).1
            have ha2A : a2 ∈ A := of_decide_eq_true (List.mem_filter.mp ha2m).2
            let E2B := E2.filter (fun x => !(decide (x ∈ A)))
            have hE2B_len : E2B.length = k - 1 := by
              have hp := filter_len_add E2 (fun x => decide (x ∈ A))
              have hEl := H.edge_len E2 hE2; dsimp only [E2B]; omega
            have hE2B_sub : ∀ x ∈ E2B, x ∈ B := fun x hx => by
              obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
              have hnotA : x ∉ A := of_decide_eq_false ((Bool.not_eq_true' _).mp hxn)
              exact ((mem_unionSorted A B x).mp (hE2sub x hxE)).elim (fun h => absurd h hnotA) id
            -- Pigeonhole: `E1B` (`k - 1`) and `E2B` (`k - 1`) inside `B` (`≤ k`, `k ≥ 3`) share a point `z`!
            have hexZ : ∃ z ∈ E1B, z ∈ E2B := by
              apply Classical.byContradiction; intro hdisj
              have hnd : (E1B ++ E2B).Nodup :=
                List.nodup_append.mpr ⟨(H.edge_nodup E1 hE1).filter _, (H.edge_nodup E2 hE2).filter _,
                  fun x hx y hy hxy => hdisj ⟨x, hx, hxy ▸ hy⟩⟩
              have hle := nodup_length_le_of_subset (E1B ++ E2B) B hnd (fun w hw =>
                (List.mem_append.mp hw).elim (fun h => (hE1B_sub w h).1) (hE2B_sub w))
              rw [List.length_append] at hle; omega
            obtain ⟨z, hzE1B, hzE2B⟩ := hexZ
            obtain ⟨hzB, hznotA⟩ := hE1B_sub z hzE1B
            refine ⟨z, hBc.2 z hzB, fun y hyB => ?_⟩
            by_cases hyA : y ∈ A
            · unfold neighborPool; rw [mem_sortDedup, List.mem_append]
              exact Or.inl ((mem_insertSorted z y A).mpr (Or.inr hyA))
            · rcases hBA_cover y hyB hyA with rfl | hyE1
              · exact hEdge_in_z z E2 a2 hE2 ha2A (List.mem_filter.mp hzE2B).1 ha2E2 (fun h => hznotA (h ▸ ha2A)) y hy0E2
              · exact hEdge_in_z z E1 a1 hE1 ha1A (List.mem_filter.mp hzE1B).1 ha1E1 (fun h => hznotA (h ▸ ha1A)) y hyE1
      · -- Every `y ∈ B \ A` already lies in `E1`: pick any `z ∈ E1B`!
        cases hE1Be : E1B with
        | nil => rw [hE1Be] at hE1B_len; simp at hE1B_len; omega
        | cons z _ =>
          have hzm : z ∈ E1B := hE1Be ▸ List.mem_cons_self ..
          obtain ⟨hzB, hznotA⟩ := hE1B_sub z hzm
          refine ⟨z, hBc.2 z hzB, fun y hyB => ?_⟩
          by_cases hyA : y ∈ A
          · unfold neighborPool; rw [mem_sortDedup, List.mem_append]
            exact Or.inl ((mem_insertSorted z y A).mpr (Or.inr hyA))
          · have hyE1 : y ∈ E1 := Classical.byContradiction (fun hny => hexOut ⟨y, hyB, hyA, hny⟩)
            exact hEdge_in_z z E1 a1 hE1 ha1A (List.mem_filter.mp hzm).1 ha1E1 (fun h => hznotA (h ▸ ha1A)) y hyE1
    · -- No edge `E ⊆ A ∪ B` has `|E ∩ A| = 1`, so EVERY edge hitting `y ∈ B \ A` has `|E ∩ A| ≥ 2`!
      refine ⟨y_any, hBc.2 y_any hy_anyB, fun y hyB => ?_⟩
      by_cases hyA : y ∈ A
      · unfold neighborPool; rw [mem_sortDedup, List.mem_append]
        exact Or.inl ((mem_insertSorted y_any y A).mpr (Or.inr hyA))
      · obtain ⟨E, hEdge, hyE, hEsub⟩ := exists_edge_hitting_diff_of_deltaInt_ne_zero hk hAc.1 hBc.1 hnz hyB hyA
        have hEA_pos : 1 ≤ (E.filter (fun x => decide (x ∈ A))).length := by
          cases hf : E.filter (fun x => decide (x ∈ A)) with
          | cons _ _ => simp
          | nil =>
            exfalso
            have hEB : ∀ x ∈ E, x ∈ B := fun x hx =>
              ((mem_unionSorted A B x).mp (hEsub x hx)).elim (fun hA' => by
                have hm : x ∈ E.filter (fun x => decide (x ∈ A)) := List.mem_filter.mpr ⟨hx, decide_eq_true hA'⟩
                rw [hf] at hm; cases hm) id
            have hBbad : hasKAPBool k B = true := (H.bad_iff_exists_edge B hBc.1).mpr ⟨E, hEdge, hEB⟩
            rw [hBbad] at hBfree; cases hBfree
        have h2 : 2 ≤ (E.filter (fun x => decide (x ∈ A))).length := by
          apply Classical.byContradiction; intro hlt
          have heq1 : (E.filter (fun x => decide (x ∈ A))).length = 1 := by omega
          cases hf : E.filter (fun x => decide (x ∈ A)) with
          | nil => rw [hf] at heq1; simp at heq1
          | cons a1 _ =>
            have ha1m : a1 ∈ E.filter (fun x => decide (x ∈ A)) := hf ▸ List.mem_cons_self ..
            exact hexE1 ⟨E, a1, hEdge, of_decide_eq_true (List.mem_filter.mp ha1m).2,
              (List.mem_filter.mp ha1m).1, hEsub, heq1⟩
        exact hpool_mono y_any y ((hEdge_in_pool E hEdge hEsub h2 y hyE).1)
  exact ⟨hdiff_pos, hLight, hHeavy⟩

/-- **UNIVERSAL SHIFTED SUPER-CRITICAL SUPPORT THEOREM FOR `deltaShiftInt` (`deltaShiftInt_supercritical_support`)**:
    For EVERY `k ≥ 3`, `u < N`, `A, B ∈ allSubsetsUpTo N (k - 1)` with `deltaShiftInt u q (hasKAPBool k) A B ≠ 0`:
    1. If `u ∈ unionSorted A B`, then `1 ≤ |A \ B| ∧ 1 ≤ |B \ A|`.
    2. **Light regime (`|B \ (A ∪ {u})| ≤ k - 2`):** EVERY `y ∈ B` lies in `neighborPool H (insertSorted u A)`!
    3. **Heavy regime (always):** There exists `z < N` such that EVERY `y ∈ B` lies in
       `neighborPool H (insertSorted z (insertSorted u A))`! (ZERO twin completion needed!) -/
theorem deltaShiftInt_supercritical_support {k N u : Nat} (hk : 3 ≤ k) (hu : u < N) {q : Int}
    {A B : List Nat} (hA : A ∈ allSubsetsUpTo N (k - 1)) (hB : B ∈ allSubsetsUpTo N (k - 1))
    (hnz : deltaShiftInt u q (hasKAPBool k) A B ≠ 0) :
    (u ∈ unionSorted A B → 1 ≤ (diffSorted A B).length ∧ 1 ≤ (diffSorted B A).length) ∧
    ((diffSorted B (insertSorted u A)).length ≤ k - 2 →
      ∀ y ∈ B, y ∈ neighborPool (kapHypergraph k (by omega)) (insertSorted u A)) ∧
    (∃ z < N, ∀ y ∈ B, y ∈ neighborPool (kapHypergraph k (by omega)) (insertSorted z (insertSorted u A))) := by
  let H := kapHypergraph k (by omega)
  let Au := insertSorted u A
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  have hAup : Au.Pairwise (· < ·) := insertSorted_pairwise hAc.1
  have hUbad : hasKAPBool k (insertSorted u (unionSorted A B)) = true := by
    apply Classical.byContradiction; intro hUgood
    have hUf : hasKAPBool k (insertSorted u (unionSorted A B)) = false := Bool.eq_false_iff.mpr hUgood
    apply hnz; unfold deltaShiftInt
    apply sumList_eq_zero; intro I hI
    apply sumList_eq_zero; intro J hJ
    obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAc.1).mp hI
    obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hBc.1).mp hJ
    cases hb : hasKAPBool k (insertSorted u (unionSorted I J))
    · rfl
    · exfalso
      obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ (insertSorted_pairwise (unionSorted_pairwise hIp hJp))).mp hb
      have hUt : hasKAPBool k (insertSorted u (unionSorted A B)) = true := by
        rw [H.bad_iff_exists_edge _ (insertSorted_pairwise (unionSorted_pairwise hAc.1 hBc.1))]
        refine ⟨E, hEdge, fun x hx => ?_⟩
        have hm := hEsub x hx
        simp only [mem_insertSorted, mem_unionSorted] at hm ⊢
        rcases hm with rfl | hI' | hJ'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (hIs x hI'))
        · exact Or.inr (Or.inr (hJs x hJ'))
      rw [hUt] at hUf; cases hUf
  -- Part 1: If `u ∈ A ∪ B`, then `insertSorted u (A ∪ B) = A ∪ B`, so both `A \ B` and `B \ A` are nonempty (`|A|, |B| ≤ k - 1 < k`)!
  have hPart1 : u ∈ unionSorted A B → 1 ≤ (diffSorted A B).length ∧ 1 ≤ (diffSorted B A).length := by
    intro huAB
    obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ (insertSorted_pairwise (unionSorted_pairwise hAc.1 hBc.1))).mp hUbad
    have hEsubAB : ∀ x ∈ E, x ∈ unionSorted A B := fun x hx =>
      ((mem_insertSorted u x _).mp (hEsub x hx)).elim (fun h => h ▸ huAB) id
    constructor
    · cases hd : diffSorted A B with
      | cons _ _ => simp
      | nil =>
        exfalso
        have hAsubB : ∀ x ∈ A, x ∈ B := fun x hx =>
          Classical.byContradiction (fun hnx => by have hm : x ∈ diffSorted A B := mem_diffSorted.mpr ⟨hx, hnx⟩; rw [hd] at hm; cases hm)
        have hle := nodup_length_le_of_subset E B (H.edge_nodup E hEdge) (fun x hx =>
          ((mem_unionSorted A B x).mp (hEsubAB x hx)).elim (hAsubB x) id)
        have hEl := H.edge_len E hEdge; omega
    · cases hd : diffSorted B A with
      | cons _ _ => simp
      | nil =>
        exfalso
        have hBsubA : ∀ x ∈ B, x ∈ A := fun x hx =>
          Classical.byContradiction (fun hnx => by have hm : x ∈ diffSorted B A := mem_diffSorted.mpr ⟨hx, hnx⟩; rw [hd] at hm; cases hm)
        have hle := nodup_length_le_of_subset E A (H.edge_nodup E hEdge) (fun x hx =>
          ((mem_unionSorted A B x).mp (hEsubAB x hx)).elim id (hBsubA x))
        have hEl := H.edge_len E hEdge; omega
  -- Helper: any edge `E ⊆ Au ∪ B` with `|E ∩ Au| ≥ 2` has `E ⊆ neighborPool H Au`!
  have hEdge_in_Au : ∀ E, H.isEdge E → 2 ≤ (E.filter (fun x => decide (x ∈ Au))).length →
      ∀ y ∈ E, y ∈ neighborPool H Au := by
    intro E hEdge h2 y hyE
    obtain ⟨v1, v2, hv12, hv1m, hv2m⟩ := exists_two_lt_of_nodup ((H.edge_nodup E hEdge).filter _) h2
    obtain ⟨hv1E, hv1Au⟩ := List.mem_filter.mp hv1m
    obtain ⟨hv2E, hv2Au⟩ := List.mem_filter.mp hv2m
    unfold neighborPool; rw [mem_sortDedup, List.mem_append]; right
    rw [List.mem_flatMap]; refine ⟨v1, of_decide_eq_true hv1Au, ?_⟩
    rw [List.mem_flatMap]; refine ⟨v2, List.mem_filter.mpr ⟨of_decide_eq_true hv2Au, decide_eq_true hv12⟩, ?_⟩
    rw [List.mem_flatten]; exact ⟨E, H.edgesThrough_complete v1 v2 E hv12 hEdge hv1E hv2E, hyE⟩
  -- Part 2: `|B \ Au| ≤ k - 2` ⇒ `B ⊆ neighborPool H Au`!
  have hPart2 : (diffSorted B Au).length ≤ k - 2 → ∀ y ∈ B, y ∈ neighborPool H Au := by
    intro hle y hyB
    by_cases hyAu : y ∈ Au
    · unfold neighborPool; rw [mem_sortDedup, List.mem_append]; exact Or.inl hyAu
    · have hyA : y ∉ A := fun h => hyAu ((mem_insertSorted u y A).mpr (Or.inr h))
      have hyu : y ≠ u := fun h => hyAu ((mem_insertSorted u y A).mpr (Or.inl h))
      obtain ⟨E, hEdge, hyE, hEsub⟩ := exists_edge_hitting_diff_of_deltaShiftInt_ne_zero hk hAc.1 hBc.1 hnz hyB hyA hyu
      have hEsub2 : ∀ x ∈ E, x ∈ unionSorted Au B := fun x hx => by
        have hm := hEsub x hx; simp only [mem_insertSorted, mem_unionSorted] at hm ⊢
        rcases hm with hxu | hA' | hB'
        · exact Or.inl ((mem_insertSorted u x A).mpr (Or.inl hxu))
        · exact Or.inl ((mem_insertSorted u x A).mpr (Or.inr hA'))
        · exact Or.inr hB'
      have h2 := edge_inter_len_ge hk hEdge hEsub2
      exact hEdge_in_Au E hEdge (by omega) y hyE
  -- Part 3: Always `∃ z < N, B ⊆ neighborPool H (insertSorted z Au)`!
  have hPart3 : ∃ z < N, ∀ y ∈ B, y ∈ neighborPool H (insertSorted z Au) := by
    have hpool_mono : ∀ z y, y ∈ neighborPool H Au → y ∈ neighborPool H (insertSorted z Au) := by
      intro z y hy
      unfold neighborPool at hy ⊢; rw [mem_sortDedup, List.mem_append] at hy ⊢
      rcases hy with hyAu | hyE
      · exact Or.inl ((mem_insertSorted z y Au).mpr (Or.inr hyAu))
      · right
        rcases List.mem_flatMap.mp hyE with ⟨v1, hv1, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨v2, hv2f, h2⟩
        obtain ⟨hv2, hv12⟩ := List.mem_filter.mp hv2f
        rw [List.mem_flatMap]; refine ⟨v1, (mem_insertSorted z v1 Au).mpr (Or.inr hv1), ?_⟩
        rw [List.mem_flatMap]; refine ⟨v2, List.mem_filter.mpr ⟨(mem_insertSorted z v2 Au).mpr (Or.inr hv2), hv12⟩, h2⟩
    by_cases hle : (diffSorted B Au).length ≤ k - 2
    · exact ⟨u, hu, fun y hy => hpool_mono u y (hPart2 hle y hy)⟩
    · -- `|B \ Au| = k - 1`, forcing `|B| = k - 1` and `B ∩ Au = ∅`!
      have hBle : (diffSorted B Au).length ≤ B.length := by have := length_inter_add_diff B Au; omega
      have hBeq : B.length = k - 1 := by omega
      have hBAu_eq : (diffSorted B Au).length = k - 1 := by omega
      have hdisj : ∀ x ∈ B, x ∉ Au := fun x hxB hxAu => by
        have hlen := length_inter_add_diff B Au
        have hpos : 1 ≤ (interSorted B Au).length :=
          List.length_pos_of_mem (mem_interSorted.mpr ⟨hxB, hxAu⟩)
        omega
      -- Pick any `z ∈ B` (`k - 1 ≥ 2`): either `E` hitting `z` has `|E ∩ Au| ≥ 2` or `E = {a} ∪ B`!
      cases hBe : B with
      | nil => rw [hBe] at hBeq; simp at hBeq; omega
      | cons z _ =>
        have hzB : z ∈ B := hBe ▸ List.mem_cons_self ..
        have hznotAu : z ∉ Au := hdisj z hzB
        have hzA : z ∉ A := fun h => hznotAu ((mem_insertSorted u z A).mpr (Or.inr h))
        have hzu : z ≠ u := fun h => hznotAu ((mem_insertSorted u z A).mpr (Or.inl h))
        refine ⟨z, hBc.2 z hzB, fun y hyB => ?_⟩
        have hyB' : y ∈ B := hBe ▸ hyB
        have hynotAu : y ∉ Au := hdisj y hyB'
        have hyA : y ∉ A := fun h => hynotAu ((mem_insertSorted u y A).mpr (Or.inr h))
        have hyu : y ≠ u := fun h => hynotAu ((mem_insertSorted u y A).mpr (Or.inl h))
        obtain ⟨E, hEdge, hyE, hEsub⟩ := exists_edge_hitting_diff_of_deltaShiftInt_ne_zero hk hAc.1 hBc.1 hnz hyB' hyA hyu
        have hEsub2 : ∀ x ∈ E, x ∈ unionSorted Au B := fun x hx => by
          have hm := hEsub x hx; simp only [mem_insertSorted, mem_unionSorted] at hm ⊢
          rcases hm with hxu | hA' | hB'
          · exact Or.inl ((mem_insertSorted u x A).mpr (Or.inl hxu))
          · exact Or.inl ((mem_insertSorted u x A).mpr (Or.inr hA'))
          · exact Or.inr hB'
        by_cases h2 : 2 ≤ (E.filter (fun x => decide (x ∈ Au))).length
        · exact hpool_mono z y (hEdge_in_Au E hEdge h2 y hyE)
        · have hge := edge_inter_len_ge hk hEdge hEsub2
          have heq1 : (E.filter (fun x => decide (x ∈ Au))).length = 1 := by omega
          cases hf : E.filter (fun x => decide (x ∈ Au)) with
          | nil => rw [hf] at heq1; simp at heq1
          | cons a _ =>
            have ham : a ∈ E.filter (fun x => decide (x ∈ Au)) := hf ▸ List.mem_cons_self ..
            have haE : a ∈ E := (List.mem_filter.mp ham).1
            have haAu : a ∈ Au := of_decide_eq_true (List.mem_filter.mp ham).2
            -- Since `|E \ Au| = k - 1 = |B|` and `E \ Au ⊆ B`, we have `B ⊆ E`, hence `z ∈ E`!
            have hEnotAu_len : (E.filter (fun x => !(decide (x ∈ Au)))).length = k - 1 := by
              have hp := filter_len_add E (fun x => decide (x ∈ Au))
              have hEl := H.edge_len E hEdge; omega
            have hEnotAu_sub : ∀ x ∈ E.filter (fun x => !(decide (x ∈ Au))), x ∈ B := fun x hx => by
              obtain ⟨hxE, hxn⟩ := List.mem_filter.mp hx
              have hnotAu : x ∉ Au := of_decide_eq_false ((Bool.not_eq_true' _).mp hxn)
              exact ((mem_unionSorted Au B x).mp (hEsub2 x hxE)).elim (fun h => absurd h hnotAu) id
            have hzE : z ∈ E := by
              apply Classical.byContradiction; intro hnzE
              have hnz' : z ∉ E.filter (fun x => !(decide (x ∈ Au))) := fun h => hnzE (List.mem_filter.mp h).1
              have hnd : (z :: E.filter (fun x => !(decide (x ∈ Au)))).Nodup :=
                List.nodup_cons.mpr ⟨hnz', (H.edge_nodup E hEdge).filter _⟩
              have hle' := nodup_length_le_of_subset _ B hnd
                (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hzB) (hEnotAu_sub w))
              simp only [List.length_cons] at hle'; omega
            have hza : z ≠ a := fun h => hznotAu (h ▸ haAu)
            have haAuz : a ∈ insertSorted z Au := (mem_insertSorted z a Au).mpr (Or.inr haAu)
            have hzAuz : z ∈ insertSorted z Au := (mem_insertSorted z z Au).mpr (Or.inl rfl)
            unfold neighborPool; rw [mem_sortDedup, List.mem_append]; right
            by_cases hlt : z < a
            · rw [List.mem_flatMap]; refine ⟨z, hzAuz, ?_⟩
              rw [List.mem_flatMap]; refine ⟨a, List.mem_filter.mpr ⟨haAuz, decide_eq_true hlt⟩, ?_⟩
              rw [List.mem_flatten]; exact ⟨E, H.edgesThrough_complete z a E hlt hEdge hzE haE, hyE⟩
            · have hgt : a < z := by omega
              rw [List.mem_flatMap]; refine ⟨a, haAuz, ?_⟩
              rw [List.mem_flatMap]; refine ⟨z, List.mem_filter.mpr ⟨hzAuz, decide_eq_true hgt⟩, ?_⟩
              rw [List.mem_flatten]; exact ⟨E, H.edgesThrough_complete a z E hgt hEdge haE hzE, hyE⟩
  exact ⟨hPart1, hPart2, hPart3⟩

/-! ## Section 5. Row-Count Bounds & Super-Critical Denominator `supDenom k N` -/

/-- Universal `N`-independent constant factor `supConst k`. -/
def supConst (k : Nat) : Int :=
  16 * (k : Int) * (supMaxDeg k : Int) * (8 : Int) ^ k + 4 * (k : Int) * (2 * (k : Int) + 1) + 2

/-- Super-critical denominator `supDenom k N = supConst k * ⌈N^{1/k}⌉ = Θ_k(N^{1/k})`. -/
def supDenom (k N : Nat) : Int :=
  supConst k * (ceilKthRoot k N : Int)

private theorem supMaxDeg_pos (k : Nat) : 1 ≤ supMaxDeg k :=
  Nat.one_le_pow k _ (by omega)

theorem supConst_ge_base (k : Nat) :
    16 * (k : Int) * (supMaxDeg k : Int) * (8 : Int) ^ k ≤ supConst k ∧
    4 * (k : Int) * (2 * (k : Int) + 1) ≤ supConst k ∧
    2 ≤ supConst k := by
  have h1 : 0 ≤ 16 * (k : Int) * (supMaxDeg k : Int) * (8 : Int) ^ k :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
      (pow_nonneg_int (by decide) _)
  have h2 : 0 ≤ 4 * (k : Int) * (2 * (k : Int) + 1) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (by omega)
  unfold supConst; omega

theorem supDenom_ge_supConst (k N : Nat) (hk : 1 ≤ k) :
    supConst k ≤ supDenom k N := by
  have ht := (ceilKthRoot_spec k N hk).1
  have hsc := (supConst_ge_base k).2.2
  have h1 : supConst k * 1 ≤ supConst k * (ceilKthRoot k N : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ht) (by omega)
  rw [Int.mul_one] at h1; exact h1

/-- Key scaling bound: `(max N 1) * (supConst k)^k ≤ (supDenom k N)^k` for all `k ≥ 1, N : Nat`! -/
theorem supDenom_pow_ge_N (k N : Nat) (hk : 1 ≤ k) :
    ((max N 1 : Nat) : Int) * (supConst k) ^ k ≤ (supDenom k N) ^ k := by
  have hspec := ceilKthRoot_spec k N hk
  have hNle : max N 1 ≤ (ceilKthRoot k N) ^ k := by
    have h1 : 1 ≤ (ceilKthRoot k N) ^ k := Nat.one_le_pow k _ hspec.1
    omega
  have hpow_mul : ∀ (a b : Int) (m : Nat), (a * b) ^ m = a ^ m * b ^ m := by
    intro a b m; induction m with
    | zero => simp
    | succ r ih => rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]; ac_rfl
  unfold supDenom
  rw [hpow_mul, Int.mul_comm ((supConst k) ^ k)]
  have hleI : ((max N 1 : Nat) : Int) ≤ (ceilKthRoot k N : Int) ^ k := by
    have h1 := Int.ofNat_le.mpr hNle
    rw [Int.natCast_pow] at h1; exact h1
  exact Int.mul_le_mul_of_nonneg_right hleI (pow_nonneg_int (by have := (supConst_ge_base k).2.2; omega) k)

/-- Count bound for subsets of `supPool2 k hk A` of size `≤ r` (`r ≤ k`). -/
private theorem count_subset_supPool2_le {k N r : Nat} (hk : 3 ≤ k) (hrk : r ≤ k)
    {A : List Nat} (hAlen : A.length ≤ k) (P : List Nat → Bool)
    (hsub : ∀ B ∈ allSubsetsUpTo N r, P B = true → ∀ y ∈ B, y ∈ supPool2 k hk A) :
    ((allSubsetsUpTo N r).filter P).length ≤ supMaxDeg k := by
  let pool := supPool2 k hk A
  have hpool_p : pool.Pairwise (· < ·) := sortDedup_pairwise _
  let cands := subsetsUpToFrom r pool
  have hmem : ∀ B ∈ (allSubsetsUpTo N r).filter P, B ∈ cands := by
    intro B hB; obtain ⟨hBm, hBp⟩ := List.mem_filter.mp hB
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hBm
    rw [mem_subsetsUpToFrom hpool_p]
    exact ⟨hBc.1, hBlen, hsub B hBm hBp⟩
  have hle1 := nodup_length_le_of_subset _ cands ((allSubsetsUpTo_nodup N r).filter _) hmem
  have hle2 := subsetsUpToFrom_length_le r pool
  have hplen := supPool2_length_le k hk hAlen
  have hpow1 : (pool.length + 1) ^ r ≤ (supPoolBound2 k + 1) ^ r := Nat.pow_le_pow_left (by dsimp only [pool]; omega) r
  have hpow2 : (supPoolBound2 k + 1) ^ r ≤ (supPoolBound2 k + 1) ^ k := Nat.pow_le_pow_right (by omega) hrk
  exact Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans hpow1 hpow2))

/-- Count bound for subsets of `neighborPool H S` of size `≤ r` (`r ≤ k`, `|S| ≤ k + 1`). -/
private theorem count_subset_neighborPool_le {k N r : Nat} (hk : 3 ≤ k) (hrk : r ≤ k)
    {S : List Nat} (hSlen : S.length ≤ k + 1) (P : List Nat → Bool)
    (hsub : ∀ B ∈ allSubsetsUpTo N r, P B = true → ∀ y ∈ B, y ∈ neighborPool (kapHypergraph k (by omega)) S) :
    ((allSubsetsUpTo N r).filter P).length ≤ supMaxDeg k := by
  let H := kapHypergraph k (by omega)
  let pool := neighborPool H S
  have hpool_p : pool.Pairwise (· < ·) := sortDedup_pairwise _
  let cands := subsetsUpToFrom r pool
  have hmem : ∀ B ∈ (allSubsetsUpTo N r).filter P, B ∈ cands := by
    intro B hB; obtain ⟨hBm, hBp⟩ := List.mem_filter.mp hB
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hBm
    rw [mem_subsetsUpToFrom hpool_p]
    exact ⟨hBc.1, hBlen, hsub B hBm hBp⟩
  have hle1 := nodup_length_le_of_subset _ cands ((allSubsetsUpTo_nodup N r).filter _) hmem
  have hle2 := subsetsUpToFrom_length_le r pool
  have hplen : pool.length ≤ supPoolBound2 k := by
    have h0 := neighborPool_length_le H S
    have hsq : S.length * S.length ≤ (k + 1) * (k + 1) := Nat.mul_le_mul hSlen hSlen
    have hm1 : S.length * S.length * (k * (k - 1) / 2 * k) ≤ (k + 1) * (k + 1) * (k * (k - 1) / 2 * k + 3 * k) :=
      Nat.mul_le_mul hsq (Nat.le_add_right _ _)
    have h1 : pool.length ≤ supPoolBound1 k := by
      dsimp only [pool, H, kapHypergraph] at h0 ⊢; unfold supPoolBound1; dsimp only; omega
    unfold supPoolBound2; dsimp only; omega
  have hpow1 : (pool.length + 1) ^ r ≤ (supPoolBound2 k + 1) ^ r := Nat.pow_le_pow_left (by omega) r
  have hpow2 : (supPoolBound2 k + 1) ^ r ≤ (supPoolBound2 k + 1) ^ k := Nat.pow_le_pow_right (by omega) hrk
  exact Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans hpow1 hpow2))

/-- Count bound for subsets `B` pinned inside `neighborPool H (insertSorted z S)` for SOME `z < N`
    (`|S| ≤ k`): at most `N * supMaxDeg k ≤ max N 1 * supMaxDeg k`! -/
private theorem count_exists_z_neighborPool_le {k N r : Nat} (hk : 3 ≤ k) (hrk : r ≤ k)
    {S : List Nat} (hSlen : S.length ≤ k) (P : List Nat → Bool)
    (hsub : ∀ B ∈ allSubsetsUpTo N r, P B = true →
      ∃ z < N, ∀ y ∈ B, y ∈ neighborPool (kapHypergraph k (by omega)) (insertSorted z S)) :
    ((allSubsetsUpTo N r).filter P).length ≤ max N 1 * supMaxDeg k := by
  let H := kapHypergraph k (by omega)
  let bigCands := (rangeList N).flatMap (fun z => subsetsUpToFrom r (neighborPool H (insertSorted z S)))
  have hmem : ∀ B ∈ (allSubsetsUpTo N r).filter P, B ∈ bigCands := by
    intro B hB; obtain ⟨hBm, hBp⟩ := List.mem_filter.mp hB
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hBm
    obtain ⟨z, hzN, hzsub⟩ := hsub B hBm hBp
    rw [List.mem_flatMap]
    refine ⟨z, List.mem_range.mpr hzN, ?_⟩
    have hnp : (neighborPool H (insertSorted z S)).Pairwise (· < ·) := sortDedup_pairwise _
    rw [mem_subsetsUpToFrom hnp]
    exact ⟨hBc.1, hBlen, hzsub⟩
  have hle1 := nodup_length_le_of_subset _ bigCands ((allSubsetsUpTo_nodup N r).filter _) hmem
  have hflat : ∀ (L : List Nat) (f : Nat → List (List Nat)) (B : Nat),
      (∀ z ∈ L, (f z).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
    intro L f B hB; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hB x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy)); omega
  have hlen_z : ∀ z ∈ rangeList N, (subsetsUpToFrom r (neighborPool H (insertSorted z S))).length ≤ supMaxDeg k := by
    intro z _
    have hins_le : (insertSorted z S).length ≤ k + 1 := by
      have hins : ∀ (x : Nat) (L : List Nat), (insertSorted x L).length ≤ L.length + 1 := by
        intro x L; induction L with
        | nil => exact Nat.le_refl 1
        | cons a as ih =>
          unfold insertSorted; by_cases h1 : x < a
          · rw [ite_eq_left h1]; simp
          · by_cases h2 : x = a
            · rw [ite_eq_right h1, ite_eq_left h2]; simp
            · rw [ite_eq_right h1, ite_eq_right h2]; simp; omega
      have := hins z S; omega
    have hle2 := subsetsUpToFrom_length_le r (neighborPool H (insertSorted z S))
    have hplen : (neighborPool H (insertSorted z S)).length ≤ supPoolBound2 k := by
      have h0 := neighborPool_length_le H (insertSorted z S)
      have hsq : (insertSorted z S).length * (insertSorted z S).length ≤ (k + 1) * (k + 1) :=
        Nat.mul_le_mul hins_le hins_le
      have hm1 : (insertSorted z S).length * (insertSorted z S).length * (k * (k - 1) / 2 * k) ≤
          (k + 1) * (k + 1) * (k * (k - 1) / 2 * k + 3 * k) :=
        Nat.mul_le_mul hsq (Nat.le_add_right _ _)
      have h1 : (neighborPool H (insertSorted z S)).length ≤ supPoolBound1 k := by
        unfold supPoolBound1; dsimp only; omega
      unfold supPoolBound2; dsimp only; omega
    have hpow1 : ((neighborPool H (insertSorted z S)).length + 1) ^ r ≤ (supPoolBound2 k + 1) ^ r :=
      Nat.pow_le_pow_left (by omega) r
    have hpow2 : (supPoolBound2 k + 1) ^ r ≤ (supPoolBound2 k + 1) ^ k :=
      Nat.pow_le_pow_right (by omega) hrk
    exact Nat.le_trans hle2 (Nat.le_trans hpow1 hpow2)
  have hle2 := hflat (rangeList N) _ (supMaxDeg k) hlen_z
  have hrange : (rangeList N).length = N := List.length_range
  have hmax : N * supMaxDeg k ≤ max N 1 * supMaxDeg k := Nat.mul_le_mul_right _ (Nat.le_max_left N 1)
  rw [hrange] at hle2
  exact Nat.le_trans hle1 (Nat.le_trans hle2 hmax)

/-- Unified algebraic power clearance helper used by BOTH Moment PSD and Localizing PSD!
    Given `2 * C * M * 8^k ≤ supConst k`, `a + b = E + 2c`, and `a + b ≤ 2k`, verifies
      `(2 * C * N1 * M * (2^{a+b} * q^c))^2 ≤ cRow * cCol * (q - 1)^{a + b}`
    in all 3 cases `(0 heavy ⇒ E ≥ 2; 1 heavy ⇒ E ≥ k; 2 heavy ⇒ E ≥ 2k)`! -/
private theorem sup_power_clearance {k N : Nat} (hk : 3 ≤ k) {C : Int}
    (hC_pos : 0 < C) (hCM8 : 2 * C * (supMaxDeg k : Int) * (8 : Int) ^ k ≤ supConst k)
    {a b c E : Nat} (hs_le : a + b ≤ 2 * k) (hE_eq : a + b = E + 2 * c)
    (bRow bCol : Bool)
    (hE_cond : (bRow = false ∧ bCol = false → 2 ≤ E) ∧
               ((bRow = true ∧ bCol = false) ∨ (bRow = false ∧ bCol = true) → k ≤ E) ∧
               (bRow = true ∧ bCol = true → 2 * k ≤ E)) :
    let q := supDenom k N
    let M : Int := (supMaxDeg k : Int)
    let N1 : Int := ((max N 1 : Nat) : Int)
    (2 * C * N1 * M * ((2 : Int) ^ (a + b) * q ^ c)) *
    (2 * C * N1 * M * ((2 : Int) ^ (a + b) * q ^ c)) ≤
    ((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) *
    ((q - 1) ^ a * (q - 1) ^ b) := by
  intro q M N1
  let s := a + b
  have hsc2 : 2 ≤ supConst k := (supConst_ge_base k).2.2
  have hq_ge_sc : supConst k ≤ q := supDenom_ge_supConst k N (by omega)
  have hq2 : 2 ≤ q := by omega
  have hN1_pos : 1 ≤ N1 := by dsimp only [N1]; omega
  have hM_nn : 0 ≤ M := Int.natCast_nonneg _
  have h2s_pos : 0 < (2 : Int) ^ s := pow_pos_int (by decide) s
  suffices hmul2s :
      (2 : Int) ^ s * ((2 * C * N1 * M * ((2 : Int) ^ s * q ^ c)) * (2 * C * N1 * M * ((2 : Int) ^ s * q ^ c))) ≤
      (2 : Int) ^ s * (((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * ((q - 1) ^ a * (q - 1) ^ b)) by
    exact Int.le_of_mul_le_mul_left hmul2s h2s_pos
  have hrhs : (2 : Int) ^ s * (((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * ((q - 1) ^ a * (q - 1) ^ b)) =
      ((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * (2 * (q - 1)) ^ s := by
    rw [← Int.pow_add, show a + b = s from rfl]
    calc (2 : Int) ^ s * (((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * (q - 1) ^ s)
        = ((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * ((2 : Int) ^ s * (q - 1) ^ s) := by ac_rfl
      _ = ((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * (2 * (q - 1)) ^ s := by rw [two_mul_pow_eq'']
  rw [hrhs]
  have hq_le : q ^ s ≤ (2 * (q - 1)) ^ s := pow_le_pow_left_int (by omega) (by omega) s
  have hcc_nn : 0 ≤ (if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1) :=
    Int.mul_nonneg (by split <;> omega) (by split <;> omega)
  have hq_rhs : ((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * q ^ s ≤
      ((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * (2 * (q - 1)) ^ s :=
    Int.mul_le_mul_of_nonneg_left hq_le hcc_nn
  have hlhs : (2 : Int) ^ s * ((2 * C * N1 * M * ((2 : Int) ^ s * q ^ c)) * (2 * C * N1 * M * ((2 : Int) ^ s * q ^ c))) =
      ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * (N1 * N1) * q ^ (2 * c) := by
    have hqc : q ^ c * q ^ c = q ^ (2 * c) := by rw [← Int.pow_add, show c + c = 2 * c by omega]
    calc (2 : Int) ^ s * ((2 * C * N1 * M * ((2 : Int) ^ s * q ^ c)) * (2 * C * N1 * M * ((2 : Int) ^ s * q ^ c)))
        = ((2 * C * M) * (2 * C * M) * ((2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s)) * (N1 * N1) * (q ^ c * q ^ c) := by ac_rfl
      _ = ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * (N1 * N1) * q ^ (2 * c) := by rw [two_cube_pow_eq'', hqc]
  rw [hlhs]
  have hqs_split : q ^ s = q ^ E * q ^ (2 * c) := by dsimp only [s]; rw [← Int.pow_add, hE_eq]
  have hCM_sq : (2 * C * M) * (2 * C * M) * (8 : Int) ^ s ≤ supConst k * supConst k := by
    have h8sle : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * k) := pow_le_pow_right_int (by decide) hs_le
    have h82k : (8 : Int) ^ (2 * k) = (8 : Int) ^ k * (8 : Int) ^ k := by
      rw [← Int.pow_add, show k + k = 2 * k by omega]
    have hCM_nn : 0 ≤ 2 * C * M := Int.mul_nonneg (by omega) hM_nn
    calc (2 * C * M) * (2 * C * M) * (8 : Int) ^ s
        ≤ (2 * C * M) * (2 * C * M) * (8 : Int) ^ (2 * k) := Int.mul_le_mul_of_nonneg_left h8sle (Int.mul_nonneg hCM_nn hCM_nn)
      _ = (2 * C * M * (8 : Int) ^ k) * (2 * C * M * (8 : Int) ^ k) := by rw [h82k]; ac_rfl
      _ ≤ supConst k * supConst k := Int.mul_le_mul hCM8 hCM8 (Int.mul_nonneg hCM_nn (pow_nonneg_int (by decide) k)) (by omega)
  have hsc_sq_le_k : supConst k * supConst k ≤ (supConst k) ^ k := by
    have h1 : (supConst k) ^ 2 ≤ (supConst k) ^ k := pow_le_pow_right_int (by omega) (by omega)
    have h2 : (supConst k) ^ 2 = supConst k * supConst k := by simp [Int.pow_succ]
    omega
  have hqpowN := supDenom_pow_ge_N k N (by omega)
  have hmain_cmp : ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * (N1 * N1) ≤
      ((if bRow then (1 : Int) else N1) * (if bCol then (1 : Int) else N1)) * q ^ E := by
    cases bRow <;> cases bCol
    · -- `(false, false)`: `2 ≤ E`, `N1 * N1` cancels on both sides!
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hE2 := hE_cond.1 ⟨rfl, rfl⟩
      have hq2_le : supConst k * supConst k ≤ q ^ E := by
        have h1 : q ^ 2 ≤ q ^ E := pow_le_pow_right_int (by omega) hE2
        have h2 : q ^ 2 = q * q := by simp [Int.pow_succ]
        have h3 : supConst k * supConst k ≤ q * q := Int.mul_le_mul hq_ge_sc hq_ge_sc (by omega) (by omega)
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right (Int.le_trans hCM_sq hq2_le) (Int.mul_nonneg (by omega) (by omega) : 0 ≤ N1 * N1)
      have hre : q ^ E * (N1 * N1) = N1 * N1 * q ^ E := Int.mul_comm _ _
      omega
    · -- `(false, true)`: `k ≤ E`, one `N1` cancels!
      simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
      have hEk := hE_cond.2.1 (Or.inr ⟨rfl, rfl⟩)
      have hqk_le : q ^ k ≤ q ^ E := pow_le_pow_right_int (by omega) hEk
      have h1 : ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * N1 ≤ q ^ k := by
        have ha : ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * N1 ≤ (supConst k) ^ k * N1 :=
          Int.mul_le_mul_of_nonneg_right (Int.le_trans hCM_sq hsc_sq_le_k) (by omega)
        have hcomm : (supConst k) ^ k * N1 = N1 * (supConst k) ^ k := Int.mul_comm _ _
        dsimp only [q, N1] at ha hcomm hqpowN ⊢; omega
      have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h1 hqk_le) (by omega : 0 ≤ N1)
      have hre : N1 * (((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * N1) =
          ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * (N1 * N1) := by ac_rfl
      omega
    · -- `(true, false)`: symmetric to `(false, true)`!
      simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      have hEk := hE_cond.2.1 (Or.inl ⟨rfl, rfl⟩)
      have hqk_le : q ^ k ≤ q ^ E := pow_le_pow_right_int (by omega) hEk
      have h1 : ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * N1 ≤ q ^ k := by
        have ha : ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * N1 ≤ (supConst k) ^ k * N1 :=
          Int.mul_le_mul_of_nonneg_right (Int.le_trans hCM_sq hsc_sq_le_k) (by omega)
        have hcomm : (supConst k) ^ k * N1 = N1 * (supConst k) ^ k := Int.mul_comm _ _
        dsimp only [q, N1] at ha hcomm hqpowN ⊢; omega
      have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h1 hqk_le) (by omega : 0 ≤ N1)
      have hre : N1 * (((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * N1) =
          ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * (N1 * N1) := by ac_rfl
      omega
    · -- `(true, true)`: `2k ≤ E`!
      simp only [↓reduceIte, Int.one_mul]
      have hE2k := hE_cond.2.2 ⟨rfl, rfl⟩
      have hq2k_le : q ^ (2 * k) ≤ q ^ E := pow_le_pow_right_int (by omega) hE2k
      have hq2k_eq : q ^ (2 * k) = q ^ k * q ^ k := by rw [← Int.pow_add, show k + k = 2 * k by omega]
      have h1 : (N1 * (supConst k) ^ k) * (N1 * (supConst k) ^ k) ≤ q ^ k * q ^ k :=
        Int.mul_le_mul hqpowN hqpowN (Int.mul_nonneg (by omega) (pow_nonneg_int (by omega) k))
          (pow_nonneg_int (by omega) k)
      have hsc_ge1 : 1 ≤ (supConst k) ^ k := by simpa using pow_le_pow_right_int (by omega : (1 : Int) ≤ supConst k) (Nat.zero_le k)
      have hsc_le_sq : supConst k * supConst k ≤ (supConst k) ^ k * (supConst k) ^ k :=
        Int.le_trans hsc_sq_le_k (by
          have := Int.mul_le_mul_of_nonneg_left hsc_ge1 (pow_nonneg_int (by omega : 0 ≤ supConst k) k)
          rw [Int.mul_one] at this; exact this)
      have h2 : ((2 * C * M) * (2 * C * M) * (8 : Int) ^ s) * (N1 * N1) ≤
          (N1 * (supConst k) ^ k) * (N1 * (supConst k) ^ k) := by
        have hm := Int.mul_le_mul_of_nonneg_right (Int.le_trans hCM_sq hsc_le_sq) (Int.mul_nonneg (by omega) (by omega) : 0 ≤ N1 * N1)
        have hre : (supConst k) ^ k * (supConst k) ^ k * (N1 * N1) =
            (N1 * (supConst k) ^ k) * (N1 * (supConst k) ^ k) := by ac_rfl
        omega
      omega
  have hfin := Int.mul_le_mul_of_nonneg_right hmain_cmp (pow_nonneg_int (by omega : 0 ≤ q) (2 * c))
  rw [hqs_split, ← Int.mul_assoc] at hq_rhs
  exact Int.le_trans hfin hq_rhs

/-! ## Section 6. Order-`k` Moment PSD (`supercritical_moment_psd`) via Zero-Row Reduction -/

/-- **ORDER-`k` SUPER-CRITICAL MOMENT PSD (`supercritical_moment_psd`)**:
    For EVERY `k ≥ 3` and EVERY `N : Nat`, at `q = supDenom k N`:
      `0 ≤ quadLasserre N k (bernoulliMoment k 1 q (hasKAPBool k)) v` for ALL `v`! -/
theorem supercritical_moment_psd {k N : Nat} (hk : 3 ≤ k) (v : List Nat → Int) :
    0 ≤ quadLasserre N k (bernoulliMoment k 1 (supDenom k N) (hasKAPBool k)) v := by
  let q := supDenom k N
  have hsc2 : 2 ≤ supConst k := (supConst_ge_base k).2.2
  have hq_ge_sc : supConst k ≤ q := supDenom_ge_supConst k N (by omega)
  have hq2 : 2 ≤ q := by omega
  let H := kapHypergraph k (by omega)
  -- Step 1: Zero-Row Reduction `v' I = if hasKAPBool k I then 0 else v I` leaves `quadLasserre` unchanged!
  let v' : List Nat → Int := fun I => if hasKAPBool k I then 0 else v I
  have hred : quadLasserre N k (bernoulliMoment k 1 q (hasKAPBool k)) v =
      quadLasserre N k (bernoulliMoment k 1 q (hasKAPBool k)) v' := by
    unfold quadLasserre
    apply sumList_congr; intro I hI
    apply sumList_congr; intro J hJ
    obtain ⟨hIc, _⟩ := mem_allSubsetsUpTo.mp hI
    obtain ⟨hJc, _⟩ := mem_allSubsetsUpTo.mp hJ
    dsimp only [v']
    cases hIb : hasKAPBool k I
    · cases hJb : hasKAPBool k J
      · rfl
      · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge J hJc.1).mp hJb
        have hU : hasKAPBool k (unionSorted I J) = true :=
          (H.bad_iff_exists_edge _ (unionSorted_pairwise hIc.1 hJc.1)).mpr
            ⟨E, hEdge, fun x hx => (mem_unionSorted I J x).mpr (Or.inr (hEsub x hx))⟩
        simp [bernoulliMoment, hU]
    · obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge I hIc.1).mp hIb
      have hU : hasKAPBool k (unionSorted I J) = true :=
        (H.bad_iff_exists_edge _ (unionSorted_pairwise hIc.1 hJc.1)).mpr
          ⟨E, hEdge, fun x hx => (mem_unionSorted I J x).mpr (Or.inl (hEsub x hx))⟩
      simp [bernoulliMoment, hU]
  rw [hred, quad_bernoulli_mobius_decomp (p := 1) N k (by omega : 0 < q) (hasKAPBool k) v']
  let U := mobiusU N k 1 q v'
  -- Key property of `v'`: `U A = 0` whenever `hasKAPBool k A = true` (by `mobiusU_top_eq`)!
  have hU_zero_bad : ∀ A ∈ allSubsetsUpTo N k, hasKAPBool k A = true → U A = 0 := by
    intro A hA hAbad
    obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
    have hge := hasKAPBool_min_length (by omega : 2 ≤ k) hAc.1 hAbad
    dsimp only [U]
    rw [mobiusU_top_eq N k 1 q v' hA (by omega)]
    dsimp only [v']; simp [hAbad]
  -- Mask `deltaInt` to active (`k`-AP-free) pairs `(A, B)`!
  let D : List Nat → List Nat → Int := fun A B =>
    if hasKAPBool k A || hasKAPBool k B then 0 else deltaInt 1 q (hasKAPBool k) A B
  have hsum_eq : sumList (allSubsetsUpTo N k) (fun A => sumList (allSubsetsUpTo N k) (fun B => U A * U B * deltaInt 1 q (hasKAPBool k) A B)) =
      sumList (allSubsetsUpTo N k) (fun A => sumList (allSubsetsUpTo N k) (fun B => U A * U B * D A B)) := by
    apply sumList_congr; intro A hA
    apply sumList_congr; intro B hB
    dsimp only [D]
    cases hAb : hasKAPBool k A
    · cases hBb : hasKAPBool k B
      · rfl
      · rw [hU_zero_bad B hB hBb]; simp
    · rw [hU_zero_bad A hA hAb]; simp
  rw [hsum_eq]
  have h1s : sumList (allSubsetsUpTo N k) (fun A => (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) =
      sumList (allSubsetsUpTo N k) (fun A => (q - 1) ^ A.length * (U A * U A)) :=
    sumList_congr (fun A _ => by rw [one_pow_int'', Int.one_mul])
  dsimp only [U] at h1s ⊢; rw [h1s]
  -- Apply `asymmetric_amgm_dom` with `isRowN A B = (|B \ A| = k ∨ (|B \ A| = k - 1 ∧ |A \ B| = 1))`!
  let isRowN : List Nat → List Nat → Bool := fun A B =>
    decide ((diffSorted B A).length = k ∨ ((diffSorted B A).length = k - 1 ∧ (diffSorted A B).length = 1))
  let isColN : List Nat → List Nat → Bool := fun A B => isRowN B A
  let M : Int := (supMaxDeg k : Int)
  let N1 : Int := ((max N 1 : Nat) : Int)
  have hM1 : 1 ≤ M := Int.ofNat_le.mpr (supMaxDeg_pos k)
  have hN1 : 1 ≤ N1 := by dsimp only [N1]; omega
  have hCM8 : 2 * (1 : Int) * M * (8 : Int) ^ k ≤ supConst k := by
    have hbase := (supConst_ge_base k).1
    have hle : 2 * (1 : Int) ≤ 16 * (k : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (by omega : 0 ≤ M) (pow_nonneg_int (by decide : (0 : Int) ≤ 8) k))
    have h1 : 2 * (1 : Int) * (M * (8 : Int) ^ k) = 2 * 1 * M * (8 : Int) ^ k := by ac_rfl
    have h2 : 16 * (k : Int) * (M * (8 : Int) ^ k) = 16 * (k : Int) * M * (8 : Int) ^ k := by ac_rfl
    dsimp only [M] at h1 h2 hmul ⊢; omega
  have hD_active : ∀ A B, D A B ≠ 0 → hasKAPBool k A = false ∧ hasKAPBool k B = false ∧ deltaInt 1 q (hasKAPBool k) A B ≠ 0 := by
    intro A B hnz; dsimp only [D] at hnz
    cases hAb : hasKAPBool k A <;> cases hBb : hasKAPBool k B
    · simp only [hAb, hBb, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hnz; exact ⟨rfl, rfl, hnz⟩
    · simp [hAb, hBb] at hnz
    · simp [hAb, hBb] at hnz
    · simp [hAb, hBb] at hnz
  have hdom := (asymmetric_amgm_dom (N := N) (r := k) (q := q) (S := 1) (C := 1) (M := M) (N1 := N1)
    hq2 (by decide) (by decide) hM1 hN1 D U isRowN isColN
    (fun A hA => Int.ofNat_le.mpr (count_subset_supPool2_le hk (Nat.le_refl k) (mem_allSubsetsUpTo.mp hA).2 _ (fun B hB hPt => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, isRowN] at hPt
      obtain ⟨hAf, hBf, hnz⟩ := hD_active A B hPt.1
      exact (deltaInt_supercritical_support hk hA hB hAf hBf hnz).2.1 hPt.2)))
    (fun A hA => by
      have hc := count_exists_z_neighborPool_le hk (Nat.le_refl k) (mem_allSubsetsUpTo.mp hA).2
        (fun B => decide (D A B ≠ 0) && isRowN A B) (fun B hB hPt => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hPt
          obtain ⟨hAf, hBf, hnz⟩ := hD_active A B hPt.1
          exact (deltaInt_supercritical_support hk hA hB hAf hBf hnz).2.2)
      have h1 := Int.ofNat_le.mpr hc; rw [Int.natCast_mul] at h1; exact h1)
    (fun B hB => Int.ofNat_le.mpr (count_subset_supPool2_le hk (Nat.le_refl k) (mem_allSubsetsUpTo.mp hB).2 _ (fun A hA hPt => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, isColN, isRowN] at hPt
      obtain ⟨hAf, hBf, hnz⟩ := hD_active A B hPt.1
      have hnz' : deltaInt 1 q (hasKAPBool k) B A ≠ 0 := by
        rw [deltaInt_symm 1 q (hasKAPBool k) (mem_allSubsetsUpTo.mp hB).1.1 (mem_allSubsetsUpTo.mp hA).1.1]; exact hnz
      exact (deltaInt_supercritical_support hk hB hA hBf hAf hnz').2.1 hPt.2)))
    (fun B hB => by
      have hc := count_exists_z_neighborPool_le hk (Nat.le_refl k) (mem_allSubsetsUpTo.mp hB).2
        (fun A => decide (D A B ≠ 0) && isColN A B) (fun A hA hPt => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hPt
          obtain ⟨hAf, hBf, hnz⟩ := hD_active A B hPt.1
          have hnz' : deltaInt 1 q (hasKAPBool k) B A ≠ 0 := by
            rw [deltaInt_symm 1 q (hasKAPBool k) (mem_allSubsetsUpTo.mp hB).1.1 (mem_allSubsetsUpTo.mp hA).1.1]; exact hnz
          exact (deltaInt_supercritical_support hk hB hA hBf hAf hnz').2.2)
      have h1 := Int.ofNat_le.mpr hc; rw [Int.natCast_mul] at h1; exact h1)
    (fun A hA B hB hnz => by
      obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
      obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
      obtain ⟨hAf, hBf, hnzD⟩ := hD_active A B hnz
      have hDeq : D A B = deltaInt 1 q (hasKAPBool k) A B := by dsimp only [D]; simp [hAf, hBf]
      have hsup := (deltaInt_supercritical_support hk hA hB hAf hBf hnzD).1
      have habs := abs_deltaInt_le_inter (by omega : (1 : Int) ≤ q) (hasKAPBool k) hAc.1 hBc.1
      have h1 : (2 * 1 * N1 * M * D A B) * (2 * 1 * N1 * M * D A B) ≤
          (2 * 1 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length)) *
          (2 * 1 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length)) := by
        rw [hDeq]
        have hKnn : 0 ≤ 2 * (1 : Int) * N1 * M := Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)
        have hl : (2 * 1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B) * (2 * 1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B) =
            (2 * 1 * N1 * M * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) *
            (2 * 1 * N1 * M * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) := by
          calc (2 * 1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B) * (2 * 1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B)
              = ((2 * 1 * N1 * M) * (2 * 1 * N1 * M)) * (deltaInt 1 q (hasKAPBool k) A B * deltaInt 1 q (hasKAPBool k) A B) := by ac_rfl
            _ = ((2 * 1 * N1 * M) * (2 * 1 * N1 * M)) * ((Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int) * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) := by
                rw [sq_eq_natAbs_sq'' (deltaInt 1 q (hasKAPBool k) A B)]
            _ = (2 * 1 * N1 * M * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) * (2 * 1 * N1 * M * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) := by ac_rfl
        rw [hl]
        have hBnn : 0 ≤ (2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length :=
          Int.mul_nonneg (pow_nonneg_int (by decide) _) (pow_nonneg_int (by omega) _)
        exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left habs hKnn) (Int.mul_le_mul_of_nonneg_left habs hKnn)
          (Int.mul_nonneg hKnn (Int.natCast_nonneg _)) (Int.mul_nonneg hKnn hBnn)
      have hclr := sup_power_clearance (N := N) hk (by decide : (0 : Int) < 1) hCM8
        (a := A.length) (b := B.length) (c := (interSorted A B).length)
        (E := (diffSorted A B).length + (diffSorted B A).length)
        (by omega) (length_add_eq_diffs_add_two_inter hAc.1 hBc.1) (isRowN A B) (isColN A B)
        ⟨fun _ => by omega,
         fun h1 => by
           rcases h1 with ⟨hr, _⟩ | ⟨_, hc⟩
           · have := of_decide_eq_true hr; omega
           · have := of_decide_eq_true hc; omega,
         fun ⟨hr, hc⟩ => by
           have h1' := of_decide_eq_true hr; have h2' := of_decide_eq_true hc; omega⟩
      have hS1 : ((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) * ((1 : Int) * 1) *
          ((q - 1) ^ A.length * (q - 1) ^ B.length) =
          ((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
          ((q - 1) ^ A.length * (q - 1) ^ B.length) := by simp only [Int.mul_one]
      rw [hS1]; exact Int.le_trans h1 hclr)).1
  rw [Int.one_mul, Int.one_mul] at hdom
  dsimp only [U, q] at hdom ⊢; omega

/-! ## Section 7. Order-`(k - 1)` Localizing PSD via Zero-Row Localizing Reduction -/

/-- **ZERO-ROW LOCALIZING REDUCTION LEMMA (`loc_zero_row_of_subset_edge`)**:
    For EVERY `k ≥ 3`, EVERY `k`-AP `e`, EVERY `(k - 1)`-subset `I ⊂ e`, and EVERY `J ∈ R_{k-1}`:
    the `(I, J)` entry of the localizing matrix `M_{k-1}((k - 1 - ∑_{u ∈ e} x_u) · bernoulliMoment k 1 q (hasKAPBool k))`
    is **IDENTICALLY ZERO**! -/
theorem loc_zero_row_of_subset_edge {k : Nat} (hk : 3 ≤ k) (q : Int)
    {e : List Nat} (heSi : LasserreLocalizingExact.StrictInc e) (heLen : e.length = k)
    (heBad : hasKAPBool k e = true)
    {I J : List Nat} (hIp : I.Pairwise (· < ·)) (hJp : J.Pairwise (· < ·))
    (hIlen : I.length = k - 1) (hIsub : ∀ x ∈ I, x ∈ e) :
    let μ := bernoulliMoment k 1 q (hasKAPBool k)
    ((k : Int) - 1) * μ (LasserreLocalizingExact.setUnion I J) -
      sumList e (fun u => μ (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) = 0 := by
  intro μ
  let H := kapHypergraph k (by omega)
  have hep : e.Pairwise (· < ·) := (strictInc_iff_pairwise e).mp heSi
  have heNd : e.Nodup := pairwise_lt_nodup hep
  obtain ⟨E0, hE0, hE0sub⟩ := (H.bad_iff_exists_edge e hep).mp heBad
  -- Extract the unique missing element `w ∈ e \ I`!
  let miss := e.filter (fun u => !(decide (u ∈ I)))
  have hIin_e : (e.filter (fun u => decide (u ∈ I))).length = k - 1 := by
    have hperm : (e.filter (fun u => decide (u ∈ I))).Perm I :=
      (List.perm_ext_iff_of_nodup (heNd.filter _) (pairwise_lt_nodup hIp)).mpr fun x => by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hIsub x h, h⟩⟩
    rw [hperm.length_eq, hIlen]
  have hmiss_len : miss.length = 1 := by
    have hp := filter_len_add e (fun u => decide (u ∈ I))
    dsimp only [miss]; omega
  cases hm : miss with
  | nil => rw [hm] at hmiss_len; simp at hmiss_len
  | cons w tl =>
    cases tl with
    | cons _ _ => rw [hm] at hmiss_len; simp at hmiss_len
    | nil =>
      have hwm : w ∈ miss := hm ▸ List.mem_cons_self ..
      obtain ⟨hwe, hwnotI'⟩ := List.mem_filter.mp hwm
      have hwnotI : w ∉ I := of_decide_eq_false ((Bool.not_eq_true' _).mp hwnotI')
      have he_eq : ∀ u ∈ e, u = w ∨ u ∈ I := fun u hue => by
        by_cases huI : u ∈ I
        · exact Or.inr huI
        · left
          have hum : u ∈ miss := List.mem_filter.mpr ⟨hue, by simp [huI]⟩
          rw [hm, List.mem_singleton] at hum; exact hum
      have hUI_eq : LasserreLocalizingExact.setUnion I J = unionSorted I J := setUnion_eq_unionSorted hIp hJp
      have hUIp : (unionSorted I J).Pairwise (· < ·) := unionSorted_pairwise hIp hJp
      -- For `u = w`: `e ⊆ insertSorted w (unionSorted I J)`, so `μ(I ∪ J ∪ {w}) = 0`!
      have hmu_w : μ (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [w]) = 0 := by
        rw [hUI_eq, setUnion_singleton_eq_insertSorted hUIp w]
        have hbad : hasKAPBool k (insertSorted w (unionSorted I J)) = true := by
          rw [H.bad_iff_exists_edge _ (insertSorted_pairwise hUIp)]
          refine ⟨E0, hE0, fun x hx => ?_⟩
          rcases he_eq x (hE0sub x hx) with hxw | hxI
          · exact (mem_insertSorted w x _).mpr (Or.inl hxw)
          · exact (mem_insertSorted w x _).mpr (Or.inr ((mem_unionSorted I J x).mpr (Or.inl hxI)))
        simp [μ, bernoulliMoment, hbad]
      -- For every `u ∈ e` with `u ≠ w`: `u ∈ I ⊆ I ∪ J`, so `setUnion (I ∪ J) [u] = I ∪ J`!
      have hmu_u : ∀ u ∈ e,
          μ (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u]) =
          if u = w then 0 else μ (LasserreLocalizingExact.setUnion I J) := by
        intro u hue
        by_cases huw : u = w
        · subst huw; rw [ite_eq_left rfl]; exact hmu_w
        · rw [ite_eq_right huw]
          have huI : u ∈ I := (he_eq u hue).elim (fun h => absurd h huw) id
          rw [hUI_eq, setUnion_singleton_eq_insertSorted hUIp u]
          have heqU : insertSorted u (unionSorted I J) = unionSorted I J := by
            apply eq_of_pairwise_equiv (insertSorted_pairwise hUIp) hUIp
            intro x; rw [mem_insertSorted]
            exact ⟨fun h => h.elim (fun he => he ▸ (mem_unionSorted I J u).mpr (Or.inl huI)) id, Or.inr⟩
          rw [heqU]
      rw [sumList_congr hmu_u]
      -- Evaluate `sumList e (fun u => if u = w then 0 else c) = (k - 1) * c`!
      have hsum_er : ∀ (L : List Nat) (c : Int), L.Nodup → w ∈ L →
          sumList L (fun u => if u = w then (0 : Int) else c) = (((L.length - 1 : Nat) : Int)) * c := by
        intro L c hnd hwL
        have h1 := sumList_erase_eq hnd hwL (fun u => if u = w then (0 : Int) else c)
        rw [ite_eq_left rfl, Int.sub_zero] at h1
        have hc : sumList (L.erase w) (fun u => if u = w then (0 : Int) else c) = sumList (L.erase w) (fun _ => c) :=
          sumList_congr (fun u hu => by
            have hne : u ≠ w := fun h => List.Nodup.not_mem_erase hnd (h ▸ hu)
            rw [ite_eq_right hne])
        rw [← h1, hc, sumList_const, List.length_erase_of_mem hwL]
      rw [hsum_er e (μ (LasserreLocalizingExact.setUnion I J)) heNd hwe, heLen]
      have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
      rw [hk1]; omega

/-- **ORDER-`(k - 1)` SUPER-CRITICAL LOCALIZING PSD (`supercritical_loc_psd`)**:
    For EVERY `k ≥ 3`, EVERY `N : Nat`, EVERY `k`-AP `e ⊆ [0, N)`, at `q = supDenom k N`:
      `0 ≤ quadLocalizing k k N e (bernoulliMoment k 1 q (hasKAPBool k)) v` for ALL `v`! -/
theorem supercritical_loc_psd {k N : Nat} (hk : 3 ≤ k)
    {e : List Nat} (heSi : LasserreLocalizingExact.StrictInc e) (heLen : e.length = k)
    (heLt : ∀ u ∈ e, u < N) (heBad : hasKAPBool k e = true) (v : List Nat → Int) :
    0 ≤ LasserreLocalizingExact.quadLocalizing k k N e
      (bernoulliMoment k 1 (supDenom k N) (hasKAPBool k)) v := by
  let q := supDenom k N
  let m := k - 1
  have hm_succ : m + 1 = k := by omega
  have hsc_b := supConst_ge_base k
  have hq_ge_sc : supConst k ≤ q := supDenom_ge_supConst k N (by omega)
  have hq2 : 2 ≤ q := by omega
  let μ := bernoulliMoment k 1 q (hasKAPBool k)
  -- Step 1: Zero-Row Localizing Reduction `v_loc I = 0` on all `(k - 1)`-subsets `I ⊂ e`!
  let isKill : List Nat → Bool := fun I => decide (I.length = m ∧ I.all (fun x => decide (x ∈ e)))
  let v_loc : List Nat → Int := fun I => if isKill I then 0 else v I
  have hred : LasserreLocalizingExact.quadLocalizing k k N e μ v =
      LasserreLocalizingExact.quadLocalizing k k N e μ v_loc := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    apply sumList_congr; intro I hI
    apply sumList_congr; intro J hJ
    obtain ⟨hIsi, _, _⟩ := LasserreLocalizingExact.mem_rowsUpTo_iff.mp hI
    obtain ⟨hJsi, _, _⟩ := LasserreLocalizingExact.mem_rowsUpTo_iff.mp hJ
    have hIp := (strictInc_iff_pairwise I).mp hIsi
    have hJp := (strictInc_iff_pairwise J).mp hJsi
    dsimp only [v_loc]
    by_cases hIk : isKill I = true
    · rw [ite_eq_left hIk, Int.zero_mul, Int.zero_mul]
      obtain ⟨hIl, hIa⟩ := of_decide_eq_true hIk
      have hz := loc_zero_row_of_subset_edge hk q heSi heLen heBad hIp hJp hIl
        (fun x hx => of_decide_eq_true (List.all_eq_true.mp hIa x hx))
      dsimp only [μ]; rw [hz, Int.mul_zero]
    · by_cases hJk : isKill J = true
      · rw [ite_eq_right hIk, ite_eq_left hJk, Int.mul_zero, Int.zero_mul]
        obtain ⟨hJl, hJa⟩ := of_decide_eq_true hJk
        have hz := loc_zero_row_of_subset_edge hk q heSi heLen heBad hJp hIp hJl
          (fun x hx => of_decide_eq_true (List.all_eq_true.mp hJa x hx))
        have hsymU : LasserreLocalizingExact.setUnion I J = LasserreLocalizingExact.setUnion J I := by
          rw [setUnion_eq_unionSorted hIp hJp, setUnion_eq_unionSorted hJp hIp]
          apply eq_of_pairwise_equiv (unionSorted_pairwise hIp hJp) (unionSorted_pairwise hJp hIp)
          intro x; rw [mem_unionSorted, mem_unionSorted, or_comm]
        dsimp only [μ]; rw [hsymU, hz, Int.mul_zero]
      · rw [ite_eq_right hIk, ite_eq_right hJk]
  rw [hred]
  -- Step 2: Split `bernoulliMoment = muBern - err` and expand `err` in Order-`m` Möbius basis `U`!
  let err : List Nat → Int := fun S => if hasKAPBool k S then LasserreLocalizingExact.muBern 1 q k S else 0
  have hloc_split :
      LasserreLocalizingExact.quadLocalizing k k N e μ v_loc =
      LasserreLocalizingExact.quadLocalizing k k N e (LasserreLocalizingExact.muBern 1 q k) v_loc -
      LasserreLocalizingExact.quadLocalizing k k N e err v_loc := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    rw [← sumList_sub]; apply sumList_congr; intro I _
    rw [← sumList_sub]; apply sumList_congr; intro J _
    rw [← Int.mul_sub]; congr 1
    have hsub_u : sumList e (fun u => μ (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) =
        sumList e (fun u => LasserreLocalizingExact.muBern 1 q k (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) -
        sumList e (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) := by
      rw [← sumList_sub]; apply sumList_congr; intro u _
      dsimp only [μ, err]; rw [bernoulliMoment_one_eq]
      cases hasKAPBool k (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u]) <;> simp
    dsimp only [μ, err]; rw [bernoulliMoment_one_eq, hsub_u]
    cases hasKAPBool k (LasserreLocalizingExact.setUnion I J) <;> simp <;> grind
  let U := mobiusU N m 1 q v_loc
  let diagSum := sumList (allSubsetsUpTo N m) (fun A => (q - 1) ^ A.length * (U A * U A))
  have herr_eq : LasserreLocalizingExact.quadLocalizing k k N e err v_loc =
      ((k : Int) - 1) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (hasKAPBool k) A B))) -
      sumList e (fun u => sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q (hasKAPBool k) A B))) := by
    unfold LasserreLocalizingExact.quadLocalizing
    simp only [sumList_LLE_eq]
    rw [sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N m) (allSubsetsUpTo_nodup N m)
        (mem_rowsUpTo_iff_mem_allSubsetsUpTo N m)]
    have hinner : ∀ I ∈ allSubsetsUpTo N m,
        sumList (LasserreLocalizingExact.rowsUpTo N m) (fun J =>
          v_loc I * v_loc J * (((k : Int) - 1) * err (LasserreLocalizingExact.setUnion I J) -
            sumList e (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])))) =
        sumList (allSubsetsUpTo N m) (fun J =>
          ((k : Int) - 1) * (q ^ 2 * (v_loc I * v_loc J * (if hasKAPBool k (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) -
          sumList e (fun u => v_loc I * v_loc J * (if hasKAPBool k (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0))) := by
      intro I hI
      rw [sumList_nodup_perm (LasserreLocalizingExact.rowsUpTo_nodup N m) (allSubsetsUpTo_nodup N m)
          (mem_rowsUpTo_iff_mem_allSubsetsUpTo N m)]
      obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
      apply sumList_congr; intro J hJ
      obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
      have hlenUI : (unionSorted I J).length ≤ 2 * m := by have := unionSorted_length_le hIc.1 hJc.1; omega
      have herr1 : err (LasserreLocalizingExact.setUnion I J) =
          q ^ 2 * (if hasKAPBool k (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0) := by
        rw [setUnion_eq_unionSorted hIc.1 hJc.1]; dsimp only [err]
        cases hasKAPBool k (unionSorted I J)
        · simp
        · unfold LasserreLocalizingExact.muBern
          simp only [↓reduceIte, one_pow_int'', Int.one_mul, ← Int.pow_add]; congr 1; omega
      have herr2 : sumList e (fun u => err (LasserreLocalizingExact.setUnion (LasserreLocalizingExact.setUnion I J) [u])) =
          sumList e (fun u => if hasKAPBool k (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0) := by
        apply sumList_congr; intro u _
        rw [setUnion_eq_unionSorted hIc.1 hJc.1, setUnion_singleton_eq_insertSorted (unionSorted_pairwise hIc.1 hJc.1) u]
        dsimp only [err]
        cases hasKAPBool k (insertSorted u (unionSorted I J))
        · rfl
        · unfold LasserreLocalizingExact.muBern; rw [one_pow_int'', Int.one_mul, hm_succ]
      rw [herr1, herr2, Int.mul_sub, ← sumList_mul_left]; congr 1; ac_rfl
    rw [sumList_congr hinner]
    have hsplit_sub : sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
        ((k : Int) - 1) * (q ^ 2 * (v_loc I * v_loc J * (if hasKAPBool k (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) -
        sumList e (fun u => v_loc I * v_loc J * (if hasKAPBool k (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0)))) =
        ((k : Int) - 1) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
          v_loc I * v_loc J * (if hasKAPBool k (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0)))) -
        sumList e (fun u => sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
          v_loc I * v_loc J * (if hasKAPBool k (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0)))) := by
      have h1 : ∀ I ∈ allSubsetsUpTo N m,
          sumList (allSubsetsUpTo N m) (fun J =>
            ((k : Int) - 1) * (q ^ 2 * (v_loc I * v_loc J * (if hasKAPBool k (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) -
            sumList e (fun u => v_loc I * v_loc J * (if hasKAPBool k (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0))) =
          ((k : Int) - 1) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun J =>
            v_loc I * v_loc J * (if hasKAPBool k (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) -
          sumList e (fun u => sumList (allSubsetsUpTo N m) (fun J =>
            v_loc I * v_loc J * (if hasKAPBool k (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0))) := by
        intro I _; rw [sumList_sub, ← sumList_mul_left, ← sumList_mul_left, sumList_swap]
      rw [sumList_congr h1, sumList_sub, ← sumList_mul_left, ← sumList_mul_left, sumList_swap]
    rw [hsplit_sub]
    have hD1 : sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
        v_loc I * v_loc J * (if hasKAPBool k (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) =
        sumList (allSubsetsUpTo N m) (fun A => sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (hasKAPBool k) A B)) := by
      have hd_raw := quad_bernoulli_mobius_decomp (p := 1) N m (by omega : 0 < q) (hasKAPBool k) v_loc
      have hd_pure := quad_bernoulli_mobius_decomp (p := 1) N m (by omega : 0 < q) (fun _ => false) v_loc
      have hdel0 : sumList (allSubsetsUpTo N m) (fun A => sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (fun _ => false) A B)) = 0 := by
        apply sumList_eq_zero; intro A _; apply sumList_eq_zero; intro B _
        have : deltaInt 1 q (fun _ => false) A B = 0 := by
          unfold deltaInt; apply sumList_eq_zero; intro _ _; apply sumList_eq_zero; intro _ _; rfl
        rw [this, Int.mul_zero]
      have hdiff : quadLasserre N m (bernoulliMoment m 1 q (fun _ => false)) v_loc - quadLasserre N m (bernoulliMoment m 1 q (hasKAPBool k)) v_loc =
          sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
            v_loc I * v_loc J * (if hasKAPBool k (unionSorted I J) then (1 : Int) ^ (unionSorted I J).length * q ^ (2 * m - (unionSorted I J).length) else 0))) := by
        unfold quadLasserre bernoulliMoment
        rw [← sumList_sub]; apply sumList_congr; intro I _
        rw [← sumList_sub]; apply sumList_congr; intro J _
        cases hasKAPBool k (unionSorted I J) <;> simp
      dsimp only [U] at hdel0 ⊢; omega
    have hD2 : sumList e (fun u => sumList (allSubsetsUpTo N m) (fun I => sumList (allSubsetsUpTo N m) (fun J =>
        v_loc I * v_loc J * (if hasKAPBool k (insertSorted u (unionSorted I J)) then q ^ (2 * (m + 1) - (insertSorted u (unionSorted I J)).length) else 0)))) =
        sumList e (fun u => sumList (allSubsetsUpTo N m) (fun A => sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q (hasKAPBool k) A B))) :=
      sumList_congr (fun u _ => quad_bad_shift_eq_sum_deltaShiftInt N m u (by omega : 0 < q) (hasKAPBool k) v_loc)
    rw [hD1, hD2]
  -- Step 3: Quarter-slack via `bernoulli_loc_quarter_slack` (`U A = 0` for `|A ∩ e| ≥ k - 1` by `mobiusU_top_eq`)!
  have hq_sl : (4 * (k - 1) * (2 * (k - 1) + 1) : Int) ≤ q := by
    have h1 : (4 * (k - 1) * (2 * (k - 1) + 1) : Int) ≤ 4 * (k : Int) * (2 * (k : Int) + 1) := by
      have : (k : Int) - 1 ≤ (k : Int) := by omega
      have hmul := Int.mul_le_mul (by omega : 4 * ((k : Int) - 1) ≤ 4 * (k : Int))
        (by omega : 2 * ((k : Int) - 1) + 1 ≤ 2 * (k : Int) + 1) (by omega) (by omega)
      exact hmul
    omega
  have hslack := bernoulli_loc_quarter_slack (k := k) (t := k) (N := N) (by omega) (by omega)
    heSi heLen heLt hq_sl v_loc (fun A hA hfilt => by
      obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
      have hep := (strictInc_iff_pairwise e).mp heSi
      have hleA := nodup_length_le_of_subset (e.filter (fun u => decide (u ∈ A))) A
        ((pairwise_lt_nodup hep).filter _) (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2)
      have hAeq : A.length = m := by dsimp only [m]; omega
      have hAsub_e : ∀ x ∈ A, x ∈ e := fun x hxA => by
        apply Classical.byContradiction; intro hxe
        have hnx : x ∉ e.filter (fun u => decide (u ∈ A)) := fun h => hxe (List.mem_filter.mp h).1
        have hnd : (x :: e.filter (fun u => decide (u ∈ A))).Nodup :=
          List.nodup_cons.mpr ⟨hnx, (pairwise_lt_nodup hep).filter _⟩
        have hle2 := nodup_length_le_of_subset _ A hnd
          (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hxA) (fun h => of_decide_eq_true (List.mem_filter.mp h).2))
        simp only [List.length_cons] at hle2; omega
      rw [mobiusU_top_eq N m 1 q v_loc hA hAeq]
      dsimp only [v_loc, isKill]
      have hk_true : decide (A.length = m ∧ A.all (fun x => decide (x ∈ e))) = true :=
        decide_eq_true ⟨hAeq, List.all_eq_true.mpr (fun x hx => decide_eq_true (hAsub_e x hx))⟩
      simp only [hk_true, ↓reduceIte])
  -- Step 4: Bound 1 (`8 * (k - 1) * ∑ U A U B Δ(A, B) ≤ diagSum`) via `asymmetric_amgm_dom`!
  let M : Int := (supMaxDeg k : Int)
  let N1 : Int := ((max N 1 : Nat) : Int)
  have hM1 : 1 ≤ M := Int.ofNat_le.mpr (supMaxDeg_pos k)
  have hN1 : 1 ≤ N1 := by dsimp only [N1]; omega
  have hmem_k : ∀ A ∈ allSubsetsUpTo N m, A ∈ allSubsetsUpTo N k := fun A hA => by
    obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
    exact mem_allSubsetsUpTo.mpr ⟨hAc, by omega⟩
  have hfree_m : ∀ A ∈ allSubsetsUpTo N m, hasKAPBool k A = false := fun A hA => by
    obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
    cases hb : hasKAPBool k A
    · rfl
    · exfalso; have := hasKAPBool_min_length (by omega : 2 ≤ k) hAc.1 hb; omega
  have hMainDom :
      (8 * ((k : Int) - 1)) * sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (hasKAPBool k) A B)) ≤ diagSum := by
    let C1 : Int := 8 * ((k : Int) - 1)
    have hCM8 : 2 * C1 * M * (8 : Int) ^ k ≤ supConst k := by
      have hle : 2 * C1 ≤ 16 * (k : Int) := by dsimp only [C1]; omega
      have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (by omega : 0 ≤ M) (pow_nonneg_int (by decide : (0 : Int) ≤ 8) k))
      have h1 : 2 * C1 * (M * (8 : Int) ^ k) = 2 * C1 * M * (8 : Int) ^ k := by ac_rfl
      have h2 : 16 * (k : Int) * (M * (8 : Int) ^ k) = 16 * (k : Int) * M * (8 : Int) ^ k := by ac_rfl
      have := hsc_b.1; dsimp only [M] at h1 h2 hmul ⊢; omega
    let isRowN : List Nat → List Nat → Bool := fun A B =>
      decide ((diffSorted B A).length = k - 1 ∧ (diffSorted A B).length = 1)
    let isColN : List Nat → List Nat → Bool := fun A B => isRowN B A
    have hdom := (asymmetric_amgm_dom (N := N) (r := m) (q := q) (S := 1) (C := C1) (M := M) (N1 := N1)
      hq2 (by decide) (by dsimp only [C1]; omega) hM1 hN1 (deltaInt 1 q (hasKAPBool k)) U isRowN isColN
      (fun A hA => Int.ofNat_le.mpr (count_subset_supPool2_le (r := m) (A := A) hk (by omega) (by have := (mem_allSubsetsUpTo.mp hA).2; omega) _ (fun B hB hPt => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, isRowN] at hPt
        have hBlen := (mem_allSubsetsUpTo.mp hB).2
        have hdiff_le : (diffSorted B A).length ≤ k - 1 := by have := length_inter_add_diff B A; omega
        exact (deltaInt_supercritical_support hk (hmem_k A hA) (hmem_k B hB) (hfree_m A hA) (hfree_m B hB) hPt.1).2.1
          (by intro h; rcases h with hk' | hk'; omega; exact hPt.2 hk'))))
      (fun A hA => by
        have hc := count_exists_z_neighborPool_le (r := m) (S := A) hk (by omega) (by have := (mem_allSubsetsUpTo.mp hA).2; omega)
          (fun B => decide (deltaInt 1 q (hasKAPBool k) A B ≠ 0) && isRowN A B) (fun B hB hPt => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hPt
            exact (deltaInt_supercritical_support hk (hmem_k A hA) (hmem_k B hB) (hfree_m A hA) (hfree_m B hB) hPt.1).2.2)
        have h1 := Int.ofNat_le.mpr hc; rw [Int.natCast_mul] at h1; exact h1)
      (fun B hB => Int.ofNat_le.mpr (count_subset_supPool2_le (r := m) (A := B) hk (by omega) (by have := (mem_allSubsetsUpTo.mp hB).2; omega) _ (fun A hA hPt => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, isColN, isRowN] at hPt
        have hAlen := (mem_allSubsetsUpTo.mp hA).2
        have hdiff_le : (diffSorted A B).length ≤ k - 1 := by have := length_inter_add_diff A B; omega
        have hnz' : deltaInt 1 q (hasKAPBool k) B A ≠ 0 := by
          rw [deltaInt_symm 1 q (hasKAPBool k) (mem_allSubsetsUpTo.mp hB).1.1 (mem_allSubsetsUpTo.mp hA).1.1]; exact hPt.1
        exact (deltaInt_supercritical_support hk (hmem_k B hB) (hmem_k A hA) (hfree_m B hB) (hfree_m A hA) hnz').2.1
          (by intro h; rcases h with hk' | hk'; omega; exact hPt.2 hk'))))
      (fun B hB => by
        have hc := count_exists_z_neighborPool_le (r := m) (S := B) hk (by omega) (by have := (mem_allSubsetsUpTo.mp hB).2; omega)
          (fun A => decide (deltaInt 1 q (hasKAPBool k) A B ≠ 0) && isColN A B) (fun A hA hPt => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hPt
            have hnz' : deltaInt 1 q (hasKAPBool k) B A ≠ 0 := by
              rw [deltaInt_symm 1 q (hasKAPBool k) (mem_allSubsetsUpTo.mp hB).1.1 (mem_allSubsetsUpTo.mp hA).1.1]; exact hPt.1
            exact (deltaInt_supercritical_support hk (hmem_k B hB) (hmem_k A hA) (hfree_m B hB) (hfree_m A hA) hnz').2.2)
        have h1 := Int.ofNat_le.mpr hc; rw [Int.natCast_mul] at h1; exact h1)
      (fun A hA B hB hnz => by
        obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
        have hsup := (deltaInt_supercritical_support hk (hmem_k A hA) (hmem_k B hB) (hfree_m A hA) (hfree_m B hB) hnz).1
        have habs := abs_deltaInt_le_inter (by omega : (1 : Int) ≤ q) (hasKAPBool k) hAc.1 hBc.1
        have hKnn : 0 ≤ 2 * C1 * N1 * M := Int.mul_nonneg (Int.mul_nonneg (by dsimp only [C1]; omega) (by omega)) (by omega)
        have h1 : (2 * C1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B) * (2 * C1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B) ≤
            (2 * C1 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length)) *
            (2 * C1 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length)) := by
          have hl : (2 * C1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B) * (2 * C1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B) =
              (2 * C1 * N1 * M * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) *
              (2 * C1 * N1 * M * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) := by
            calc (2 * C1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B) * (2 * C1 * N1 * M * deltaInt 1 q (hasKAPBool k) A B)
                = ((2 * C1 * N1 * M) * (2 * C1 * N1 * M)) * (deltaInt 1 q (hasKAPBool k) A B * deltaInt 1 q (hasKAPBool k) A B) := by ac_rfl
              _ = ((2 * C1 * N1 * M) * (2 * C1 * N1 * M)) * ((Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int) * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) := by
                  rw [sq_eq_natAbs_sq'' (deltaInt 1 q (hasKAPBool k) A B)]
              _ = (2 * C1 * N1 * M * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) * (2 * C1 * N1 * M * (Int.natAbs (deltaInt 1 q (hasKAPBool k) A B) : Int)) := by ac_rfl
          rw [hl]
          have hBnn : 0 ≤ (2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length :=
            Int.mul_nonneg (pow_nonneg_int (by decide) _) (pow_nonneg_int (by omega) _)
          exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left habs hKnn) (Int.mul_le_mul_of_nonneg_left habs hKnn)
            (Int.mul_nonneg hKnn (Int.natCast_nonneg _)) (Int.mul_nonneg hKnn hBnn)
        have hclr := sup_power_clearance (N := N) hk (by dsimp only [C1]; omega) hCM8
          (a := A.length) (b := B.length) (c := (interSorted A B).length)
          (E := (diffSorted A B).length + (diffSorted B A).length)
          (by omega) (length_add_eq_diffs_add_two_inter hAc.1 hBc.1) (isRowN A B) (isColN A B)
          ⟨fun _ => by omega,
           fun h1 => by
             rcases h1 with ⟨hr, _⟩ | ⟨_, hc⟩
             · have := of_decide_eq_true hr; omega
             · have := of_decide_eq_true hc; omega,
           fun ⟨hr, hc⟩ => by
             have h1' := of_decide_eq_true hr; have h2' := of_decide_eq_true hc; omega⟩
        have hS1 : ((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) * ((1 : Int) * 1) *
            ((q - 1) ^ A.length * (q - 1) ^ B.length) =
            ((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
            ((q - 1) ^ A.length * (q - 1) ^ B.length) := by simp only [Int.mul_one]
        rw [hS1]; exact Int.le_trans h1 hclr)).1
    rw [Int.one_mul] at hdom; exact hdom
  -- Step 5: Bound 2 (for every `u ∈ e`, `- 8 * k * ∑ U A U B Δ_u(A, B) ≤ q^2 * diagSum`)!
  have hShiftDom : ∀ u ∈ e,
      -(8 * (k : Int) * sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q (hasKAPBool k) A B))) ≤
      q ^ 2 * diagSum := by
    intro u hue
    have huN : u < N := heLt u hue
    let C2 : Int := 8 * (k : Int)
    have hCM8 : 2 * C2 * M * (8 : Int) ^ k ≤ supConst k := by
      have h1 : 2 * C2 * M * (8 : Int) ^ k = 16 * (k : Int) * M * (8 : Int) ^ k := by dsimp only [C2]; grind
      rw [h1]; exact hsc_b.1
    let isRowN : List Nat → List Nat → Bool := fun A B => decide (k - 1 ≤ (diffSorted B (insertSorted u A)).length)
    let isColN : List Nat → List Nat → Bool := fun A B => isRowN B A
    have hins_len : ∀ A : List Nat, A.length ≤ m → (insertSorted u A).length ≤ k := by
      intro A hAl
      have hins : ∀ (x : Nat) (L : List Nat), (insertSorted x L).length ≤ L.length + 1 := by
        intro x L; induction L with
        | nil => exact Nat.le_refl 1
        | cons a as ih =>
          unfold insertSorted; by_cases h1 : x < a
          · rw [ite_eq_left h1]; simp
          · by_cases h2 : x = a
            · rw [ite_eq_right h1, ite_eq_left h2]; simp
            · rw [ite_eq_right h1, ite_eq_right h2]; simp; omega
      have := hins u A; omega
    exact (asymmetric_amgm_dom (N := N) (r := m) (q := q) (S := q ^ 2) (C := C2) (M := M) (N1 := N1)
      hq2 (pow_nonneg_int (by omega) 2) (by dsimp only [C2]; omega) hM1 hN1 (deltaShiftInt u q (hasKAPBool k)) U isRowN isColN
      (fun A hA => Int.ofNat_le.mpr (count_subset_neighborPool_le (r := m) (S := insertSorted u A) hk (by omega)
        (by have := hins_len A (mem_allSubsetsUpTo.mp hA).2; omega) _ (fun B hB hPt => by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, isRowN] at hPt
          exact (deltaShiftInt_supercritical_support hk huN hA hB hPt.1).2.1 (by omega))))
      (fun A hA => by
        have hc := count_exists_z_neighborPool_le (r := m) (S := insertSorted u A) hk (by omega) (hins_len A (mem_allSubsetsUpTo.mp hA).2)
          (fun B => decide (deltaShiftInt u q (hasKAPBool k) A B ≠ 0) && isRowN A B) (fun B hB hPt => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hPt
            exact (deltaShiftInt_supercritical_support hk huN hA hB hPt.1).2.2)
        have h1 := Int.ofNat_le.mpr hc; rw [Int.natCast_mul] at h1; exact h1)
      (fun B hB => Int.ofNat_le.mpr (count_subset_neighborPool_le (r := m) (S := insertSorted u B) hk (by omega)
        (by have := hins_len B (mem_allSubsetsUpTo.mp hB).2; omega) _ (fun A hA hPt => by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, isColN, isRowN] at hPt
          have hnz' : deltaShiftInt u q (hasKAPBool k) B A ≠ 0 := by
            rw [deltaShiftInt_symm u q (hasKAPBool k) (mem_allSubsetsUpTo.mp hB).1.1 (mem_allSubsetsUpTo.mp hA).1.1]; exact hPt.1
          exact (deltaShiftInt_supercritical_support hk huN hB hA hnz').2.1 (by omega))))
      (fun B hB => by
        have hc := count_exists_z_neighborPool_le (r := m) (S := insertSorted u B) hk (by omega) (hins_len B (mem_allSubsetsUpTo.mp hB).2)
          (fun A => decide (deltaShiftInt u q (hasKAPBool k) A B ≠ 0) && isColN A B) (fun A hA hPt => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hPt
            have hnz' : deltaShiftInt u q (hasKAPBool k) B A ≠ 0 := by
              rw [deltaShiftInt_symm u q (hasKAPBool k) (mem_allSubsetsUpTo.mp hB).1.1 (mem_allSubsetsUpTo.mp hA).1.1]; exact hPt.1
            exact (deltaShiftInt_supercritical_support hk huN hB hA hnz').2.2)
        have h1 := Int.ofNat_le.mpr hc; rw [Int.natCast_mul] at h1; exact h1)
      (fun A hA B hB hnz => by
        obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
        have hsup := (deltaShiftInt_supercritical_support hk huN hA hB hnz).1
        have habs := abs_deltaShiftInt_le_inter (by omega : (1 : Int) ≤ q) u (hasKAPBool k) hAc.1 hBc.1
        have hKnn : 0 ≤ 2 * C2 * N1 * M := Int.mul_nonneg (Int.mul_nonneg (by dsimp only [C2]; omega) (by omega)) (by omega)
        let bonus : Nat := if decide (u ∈ unionSorted A B) then 2 else 1
        have h1 : (2 * C2 * N1 * M * deltaShiftInt u q (hasKAPBool k) A B) * (2 * C2 * N1 * M * deltaShiftInt u q (hasKAPBool k) A B) ≤
            (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (bonus + (interSorted A B).length))) *
            (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (bonus + (interSorted A B).length))) := by
          have hl : (2 * C2 * N1 * M * deltaShiftInt u q (hasKAPBool k) A B) * (2 * C2 * N1 * M * deltaShiftInt u q (hasKAPBool k) A B) =
              (2 * C2 * N1 * M * (Int.natAbs (deltaShiftInt u q (hasKAPBool k) A B) : Int)) *
              (2 * C2 * N1 * M * (Int.natAbs (deltaShiftInt u q (hasKAPBool k) A B) : Int)) := by
            calc (2 * C2 * N1 * M * deltaShiftInt u q (hasKAPBool k) A B) * (2 * C2 * N1 * M * deltaShiftInt u q (hasKAPBool k) A B)
                = ((2 * C2 * N1 * M) * (2 * C2 * N1 * M)) * (deltaShiftInt u q (hasKAPBool k) A B * deltaShiftInt u q (hasKAPBool k) A B) := by ac_rfl
              _ = ((2 * C2 * N1 * M) * (2 * C2 * N1 * M)) * ((Int.natAbs (deltaShiftInt u q (hasKAPBool k) A B) : Int) * (Int.natAbs (deltaShiftInt u q (hasKAPBool k) A B) : Int)) := by
                  rw [sq_eq_natAbs_sq'' (deltaShiftInt u q (hasKAPBool k) A B)]
              _ = (2 * C2 * N1 * M * (Int.natAbs (deltaShiftInt u q (hasKAPBool k) A B) : Int)) * (2 * C2 * N1 * M * (Int.natAbs (deltaShiftInt u q (hasKAPBool k) A B) : Int)) := by ac_rfl
          rw [hl]
          have hBnn : 0 ≤ (2 : Int) ^ (A.length + B.length) * q ^ (bonus + (interSorted A B).length) :=
            Int.mul_nonneg (pow_nonneg_int (by decide) _) (pow_nonneg_int (by omega) _)
          exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left habs hKnn) (Int.mul_le_mul_of_nonneg_left habs hKnn)
            (Int.mul_nonneg hKnn (Int.natCast_nonneg _)) (Int.mul_nonneg hKnn hBnn)
        -- Split Case B (`u ∈ A ∪ B`, `bonus = 2`, cancels `q^4`) vs Case A (`u ∉ A ∪ B`, `bonus = 1`, gains EXTRA `q^2`)!
        by_cases huAB : u ∈ unionSorted A B
        · -- Case B: `u ∈ A ∪ B`, `bonus = 2`, `q^2` cancels on both sides!
          have hbon : bonus = 2 := by dsimp only [bonus]; rw [decide_eq_true huAB]; rfl
          have hpos := hsup huAB
          have hdiffB_le : (diffSorted B (insertSorted u A)).length ≤ (diffSorted B A).length :=
            nodup_length_le_of_subset _ _ (pairwise_lt_nodup (diffSorted_pairwise hBc.1)) (fun x hx => by
              obtain ⟨hxB, hxnotAu⟩ := mem_diffSorted.mp hx
              exact mem_diffSorted.mpr ⟨hxB, fun hxA => hxnotAu ((mem_insertSorted u x A).mpr (Or.inr hxA))⟩)
          have hdiffA_le : (diffSorted A (insertSorted u B)).length ≤ (diffSorted A B).length :=
            nodup_length_le_of_subset _ _ (pairwise_lt_nodup (diffSorted_pairwise hAc.1)) (fun x hx => by
              obtain ⟨hxA, hxnotBu⟩ := mem_diffSorted.mp hx
              exact mem_diffSorted.mpr ⟨hxA, fun hxB => hxnotBu ((mem_insertSorted u x B).mpr (Or.inr hxB))⟩)
          -- Note: if `isRowN A B = true`, then `u ∉ B`, so `u ∈ A`, hence `u ∈ A \ B`, forcing `|A \ (B ∪ {u})| ≤ k - 2`, so `isColN A B = false`!
          have hnotBoth : ¬(isRowN A B = true ∧ isColN A B = true) := by
            rintro ⟨hr, hc⟩
            have hrb : k - 1 ≤ (diffSorted B (insertSorted u A)).length := of_decide_eq_true hr
            have hcb : k - 1 ≤ (diffSorted A (insertSorted u B)).length := of_decide_eq_true hc
            rcases (mem_unionSorted A B u).mp huAB with huA | huB
            · have hunotA : u ∉ diffSorted A (insertSorted u B) := fun h =>
                (mem_diffSorted.mp h).2 ((mem_insertSorted u u B).mpr (Or.inl rfl))
              have hnd : (u :: diffSorted A (insertSorted u B)).Nodup :=
                List.nodup_cons.mpr ⟨hunotA, pairwise_lt_nodup (diffSorted_pairwise hAc.1)⟩
              have hle := nodup_length_le_of_subset _ A hnd (fun w hw =>
                (List.mem_cons.mp hw).elim (fun h => h ▸ huA) (fun h => (mem_diffSorted.mp h).1))
              simp only [List.length_cons] at hle; omega
            · have hunotB : u ∉ diffSorted B (insertSorted u A) := fun h =>
                (mem_diffSorted.mp h).2 ((mem_insertSorted u u A).mpr (Or.inl rfl))
              have hnd : (u :: diffSorted B (insertSorted u A)).Nodup :=
                List.nodup_cons.mpr ⟨hunotB, pairwise_lt_nodup (diffSorted_pairwise hBc.1)⟩
              have hle := nodup_length_le_of_subset _ B hnd (fun w hw =>
                (List.mem_cons.mp hw).elim (fun h => h ▸ huB) (fun h => (mem_diffSorted.mp h).1))
              simp only [List.length_cons] at hle; omega
          have hclr := sup_power_clearance (N := N) hk (by dsimp only [C2]; omega) hCM8
            (a := A.length) (b := B.length) (c := (interSorted A B).length)
            (E := (diffSorted A B).length + (diffSorted B A).length)
            (by omega) (length_add_eq_diffs_add_two_inter hAc.1 hBc.1) (isRowN A B) (isColN A B)
            ⟨fun _ => by omega,
             fun h1' => by
               rcases h1' with ⟨hr, _⟩ | ⟨_, hc⟩
               · have := of_decide_eq_true hr; omega
               · have := of_decide_eq_true hc; omega,
             fun hboth => False.elim (hnotBoth hboth)⟩
          have hmul_q4 := Int.mul_le_mul_of_nonneg_left hclr (pow_nonneg_int (by omega : 0 ≤ q) 4)
          have hL_eq : (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (bonus + (interSorted A B).length))) *
              (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (bonus + (interSorted A B).length))) =
              q ^ 4 * ((2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length)) *
                (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length))) := by
            rw [hbon, Int.pow_add q]
            have hq4 : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← Int.pow_add]
            calc (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * (q ^ 2 * q ^ (interSorted A B).length))) *
                 (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * (q ^ 2 * q ^ (interSorted A B).length)))
                = (q ^ 2 * q ^ 2) * ((2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length)) *
                   (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length))) := by ac_rfl
              _ = _ := by rw [hq4]
          have hR_eq : q ^ 4 * (((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) * ((q - 1) ^ A.length * (q - 1) ^ B.length)) =
              ((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) * (q ^ 2 * q ^ 2) * ((q - 1) ^ A.length * (q - 1) ^ B.length) := by
            have hq4 : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← Int.pow_add]
            rw [hq4]; ac_rfl
          rw [hL_eq] at h1; rw [← hR_eq]; exact Int.le_trans h1 hmul_q4
        · -- Case A: `u ∉ A ∪ B`, `bonus = 1`, gains FREE extra `q^2` (`E_eff = 2 + a' + b'`)!
          have hbon : bonus = 1 := by dsimp only [bonus]; rw [decide_eq_false huAB]; rfl
          have hdiffB_le : (diffSorted B (insertSorted u A)).length ≤ (diffSorted B A).length :=
            nodup_length_le_of_subset _ _ (pairwise_lt_nodup (diffSorted_pairwise hBc.1)) (fun x hx => by
              obtain ⟨hxB, hxnotAu⟩ := mem_diffSorted.mp hx
              exact mem_diffSorted.mpr ⟨hxB, fun hxA => hxnotAu ((mem_insertSorted u x A).mpr (Or.inr hxA))⟩)
          have hdiffA_le : (diffSorted A (insertSorted u B)).length ≤ (diffSorted A B).length :=
            nodup_length_le_of_subset _ _ (pairwise_lt_nodup (diffSorted_pairwise hAc.1)) (fun x hx => by
              obtain ⟨hxA, hxnotBu⟩ := mem_diffSorted.mp hx
              exact mem_diffSorted.mpr ⟨hxA, fun hxB => hxnotBu ((mem_insertSorted u x B).mpr (Or.inr hxB))⟩)
          -- Apply `sup_power_clearance` with `a' = A.length + 1`, `b' = B.length + 1`, `E' = 2 + |A\B| + |B\A|`!
          -- Even cleaner: compare directly against `q^2 * (q^2 * (q - 1)^(|A|+|B|))` using `(q - 1)^(|A|+1) ≤ q * (q - 1)^|A|`!
          have hclr := sup_power_clearance (N := N) hk (by dsimp only [C2]; omega) hCM8
            (a := A.length + 1) (b := B.length + 1) (c := (interSorted A B).length)
            (E := (diffSorted A B).length + (diffSorted B A).length + 2)
            (by omega) (by have := length_add_eq_diffs_add_two_inter hAc.1 hBc.1; omega) (isRowN A B) (isColN A B)
            ⟨fun _ => by omega,
             fun h1' => by
               rcases h1' with ⟨hr, _⟩ | ⟨_, hc⟩
               · have := of_decide_eq_true hr; omega
               · have := of_decide_eq_true hc; omega,
             fun ⟨hr, hc⟩ => by
               have h1' := of_decide_eq_true hr; have h2' := of_decide_eq_true hc; omega⟩
          -- Multiply `hclr` by `q^2` and use `2^{a+b} ≤ 2^{a+b+2}` and `(q - 1) ≤ q`!
          have hmul_q2 := Int.mul_le_mul_of_nonneg_left hclr (pow_nonneg_int (by omega : 0 ≤ q) 2)
          have hL_le : (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (bonus + (interSorted A B).length))) *
              (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (bonus + (interSorted A B).length))) ≤
              q ^ 2 * ((2 * C2 * N1 * M * ((2 : Int) ^ (A.length + 1 + (B.length + 1)) * q ^ (interSorted A B).length)) *
                (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + 1 + (B.length + 1)) * q ^ (interSorted A B).length))) := by
            rw [hbon, Int.pow_add q, Int.pow_one]
            have h2le : (2 : Int) ^ (A.length + B.length) ≤ (2 : Int) ^ (A.length + 1 + (B.length + 1)) :=
              pow_le_pow_right_int (by decide) (by omega)
            have hL1 : (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * (q * q ^ (interSorted A B).length))) *
                (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * (q * q ^ (interSorted A B).length))) =
                q ^ 2 * ((2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length)) *
                  (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length))) := by
              have hq2' : q * q = q ^ 2 := by simp [Int.pow_succ]
              calc (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * (q * q ^ (interSorted A B).length))) *
                   (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * (q * q ^ (interSorted A B).length)))
                  = (q * q) * ((2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length)) *
                     (2 * C2 * N1 * M * ((2 : Int) ^ (A.length + B.length) * q ^ (interSorted A B).length))) := by ac_rfl
                _ = _ := by rw [hq2']
            rw [hL1]
            apply Int.mul_le_mul_of_nonneg_left _ (pow_nonneg_int (by omega) 2)
            have hfac := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right h2le (pow_nonneg_int (by omega : 0 ≤ q) (interSorted A B).length)) hKnn
            have hnn := Int.mul_nonneg hKnn (Int.mul_nonneg (pow_nonneg_int (by decide : (0 : Int) ≤ 2) (A.length + B.length)) (pow_nonneg_int (by omega : 0 ≤ q) (interSorted A B).length))
            exact Int.mul_le_mul hfac hfac hnn (Int.le_trans hnn hfac)
          have hR_le : q ^ 2 * (((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
              ((q - 1) ^ (A.length + 1) * (q - 1) ^ (B.length + 1))) ≤
              ((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
              (q ^ 2 * q ^ 2) * ((q - 1) ^ A.length * (q - 1) ^ B.length) := by
            rw [Int.pow_succ (q - 1) A.length, Int.pow_succ (q - 1) B.length]
            have hqm1 : (q - 1) * (q - 1) ≤ q ^ 2 := by
              have h1' : (q - 1) * (q - 1) ≤ q * q := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
              have hq2' : q ^ 2 = q * q := by simp [Int.pow_succ]
              omega
            have hL2 : q ^ 2 * (((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
                (((q - 1) ^ A.length * (q - 1)) * ((q - 1) ^ B.length * (q - 1)))) =
                ((q - 1) * (q - 1)) * (q ^ 2 * (((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
                  ((q - 1) ^ A.length * (q - 1) ^ B.length))) := by ac_rfl
            have hR2 : ((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
                (q ^ 2 * q ^ 2) * ((q - 1) ^ A.length * (q - 1) ^ B.length) =
                q ^ 2 * (q ^ 2 * (((if isRowN A B then (1 : Int) else N1) * (if isColN A B then (1 : Int) else N1)) *
                  ((q - 1) ^ A.length * (q - 1) ^ B.length))) := by ac_rfl
            rw [hL2, hR2]
            exact Int.mul_le_mul_of_nonneg_right hqm1
              (Int.mul_nonneg (pow_nonneg_int (by omega) 2)
                (Int.mul_nonneg (Int.mul_nonneg (by split <;> omega) (by split <;> omega))
                  (Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _))))
          exact Int.le_trans h1 (Int.le_trans hL_le (Int.le_trans hmul_q2 hR_le)))).2
  -- Step 6: Combine `4 * quad_muBern ≥ q^2 * diagSum` with `8 * err ≤ 2 * q^2 * diagSum`!
  have hMainScaled : 8 * (((k : Int) - 1) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A =>
      sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (hasKAPBool k) A B)))) ≤ q ^ 2 * diagSum := by
    have h1 := Int.mul_le_mul_of_nonneg_left hMainDom (pow_nonneg_int (by omega : 0 ≤ q) 2)
    have hre : q ^ 2 * (8 * ((k : Int) - 1) * sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (hasKAPBool k) A B))) =
        8 * (((k : Int) - 1) * (q ^ 2 * sumList (allSubsetsUpTo N m) (fun A =>
          sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaInt 1 q (hasKAPBool k) A B)))) := by ac_rfl
    omega
  have hSumShift : -(8 * sumList e (fun u => sumList (allSubsetsUpTo N m) (fun A =>
      sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q (hasKAPBool k) A B)))) ≤ q ^ 2 * diagSum := by
    have hk_pos : (0 : Int) < (k : Int) := by omega
    have hmul : (k : Int) * (-(8 * sumList e (fun u => sumList (allSubsetsUpTo N m) (fun A =>
        sumList (allSubsetsUpTo N m) (fun B => U A * U B * deltaShiftInt u q (hasKAPBool k) A B))))) ≤
        (k : Int) * (q ^ 2 * diagSum) := by
      have hneg_mul : ∀ (c : Int) (L : List Nat) (f : Nat → Int),
          c * (-(8 * sumList L f)) = sumList L (fun x => -(8 * c * f x)) := by
        intro c L f; induction L with
        | nil => simp [sumList]
        | cons x xs ih => simp only [sumList]; rw [← ih]; grind
      rw [hneg_mul (k : Int) e _]
      have hle := sumList_le (L := e) (fun u hu => hShiftDom u hu)
      rw [sumList_const, heLen] at hle; exact hle
    exact Int.le_of_mul_le_mul_left hmul hk_pos
  have herr_le : 8 * LasserreLocalizingExact.quadLocalizing k k N e err v_loc ≤ 2 * (q ^ 2 * diagSum) := by
    rw [herr_eq, Int.mul_sub]; omega
  have h8nn : 0 ≤ 8 * LasserreLocalizingExact.quadLocalizing k k N e μ v_loc := by
    rw [hloc_split, Int.mul_sub]
    dsimp only [diagSum, U, m, q] at herr_le hslack ⊢; omega
  omega

/-! ## Section 8. Headline Super-Critical All-`k` Full-Localizing Theorems & Corollaries -/

/-- **HEADLINE THEOREM (`lasserre_supercritical_full_loc_all_k`, Universal Super-Critical `r = k`, ALL `k ≥ 3`, ALL `N`)**:
    For **EVERY** `k ≥ 3` and **EVERY** `N : Nat`, letting `q = supConst k * ceilKthRoot k N`
    (`q = Θ_k(N^{1/k})` with `N ≤ (ceilKthRoot k N)^k` and `(1 ≤ N → (ceilKthRoot k N - 1)^k < N)`),
    there exists a non-negative integer-scaled degree-`2k` pseudo-distribution `μ` satisfying FULL
    `FeasibleLocLasserre k k N (q ^ (2 * k)) μ` (Order-`k` moment PSD `M_k(μ) ⪰ 0`, exact `k`-AP
    vanishing, AND ALL Order-`(k - 1)` `k`-AP localizing matrices `M_{k-1}((k - 1 - ∑_{u ∈ e} x_u) · μ) ⪰ 0`),
    achieving:
    $$L_k(H_k(N)) \;\ge\; L_k^{\mathrm{loc}+}(H_k(N)) \;\ge\; \frac{N}{\mathrm{supConst}(k) \cdot \lceil N^{1/k} \rceil} \;=\; \Omega_k\!\bigl(N^{1 - 1/k}\bigr)!$$ -/
theorem lasserre_supercritical_full_loc_all_k (k N : Nat) (hk : 3 ≤ k) :
    let q : Int := supDenom k N
    let D : Int := q ^ (2 * k)
    (1 ≤ ceilKthRoot k N ∧ N ≤ (ceilKthRoot k N) ^ k ∧ (1 ≤ N → (ceilKthRoot k N - 1) ^ k < N)) ∧
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre k k N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D := by
  intro q D
  have hroot := ceilKthRoot_spec k N (by omega)
  have hsc2 : 2 ≤ supConst k := (supConst_ge_base k).2.2
  have hq_ge : supConst k ≤ q := supDenom_ge_supConst k N (by omega)
  have hq2 : 2 ≤ q := by omega
  have hsingle : ∀ i, i < N → hasKAPBool k [i] = false := by
    intro i _
    cases h : hasKAPBool k [i] with
    | false => rfl
    | true =>
      have hge := hasKAPBool_min_length (by omega : 2 ≤ k) (List.pairwise_singleton _ _) h
      simp at hge; omega
  refine ⟨hroot, bernoulliMoment k 1 q (hasKAPBool k), ⟨pow_pos_int (by omega) (2 * k), ?_, ?_, ?_, ?_⟩,
    bernoulliMoment_nonneg (by decide) (by omega) (hasKAPBool k), ?_⟩
  · -- `norm`
    have h0 : hasKAPBool k [] = false := rfl
    simp [bernoulliMoment, h0, D]
  · -- `ap_zero`
    intro S _ _ _ hkap
    have hbad : hasKAPBool k S = true := (hasKAPBool_eq_true_iff (by omega : 2 ≤ k)).mpr hkap
    simp [bernoulliMoment, hbad]
  · -- `moment_psd`
    intro v
    rw [quadMoment_eq_quadLasserre]
    exact supercritical_moment_psd hk v
  · -- `loc_psd`
    intro a d hd hbound v
    have heSi := LasserreLocalizingExact.strictInc_apList (k := k) (a := a) hd
    have heLen := LasserreLocalizingExact.apList_length k a d
    have heLt : ∀ u ∈ LasserreLocalizingExact.apList k a d, u < N := fun u hu => by
      rcases LasserreLocalizingExact.mem_apList_iff.mp hu with ⟨i, hi, rfl⟩
      have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have heBad : hasKAPBool k (LasserreLocalizingExact.apList k a d) = true := by
      rw [hasKAPBool_eq_true_iff (by omega : 2 ≤ k)]
      exact ⟨a, d, hd, fun i hi => LasserreLocalizingExact.mem_apList_iff.mpr ⟨i, hi, rfl⟩⟩
    exact supercritical_loc_psd hk heSi heLen heLt heBad v
  · -- objective
    rw [sumObj_LLE_eq_sumObjLasserre]
    have hobj := bernoulliMoment_sumObj N k (by omega) 1 q (hasKAPBool k) hsingle
    rw [Int.one_mul] at hobj; exact hobj

/-- **Corollary 1 (World-First Degree-6 Full-Localizing `L_3^{loc+}(H_3(N)) = Ω(N^{2/3})`)**. -/
theorem lasserre3_H3_full_loc_N23 (N : Nat) :
    let q : Int := supDenom 3 N
    let D : Int := q ^ 6
    (1 ≤ ceilKthRoot 3 N ∧ N ≤ (ceilKthRoot 3 N) ^ 3 ∧ (1 ≤ N → (ceilKthRoot 3 N - 1) ^ 3 < N)) ∧
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 3 3 N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D :=
  lasserre_supercritical_full_loc_all_k 3 N (by decide)

/-- **Corollary 2 (World-First Degree-8 Full-Localizing `L_4^{loc+}(H_4(N)) = Ω(N^{3/4})`)**. -/
theorem lasserre4_H4_full_loc_N34 (N : Nat) :
    let q : Int := supDenom 4 N
    let D : Int := q ^ 8
    (1 ≤ ceilKthRoot 4 N ∧ N ≤ (ceilKthRoot 4 N) ^ 4 ∧ (1 ≤ N → (ceilKthRoot 4 N - 1) ^ 4 < N)) ∧
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 4 4 N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D :=
  lasserre_supercritical_full_loc_all_k 4 N (by decide)

/-- **Corollary 3 (World-First Degree-10 Full-Localizing `L_5^{loc+}(H_5(N)) = Ω(N^{4/5})`)**. -/
theorem lasserre5_H5_full_loc_N45 (N : Nat) :
    let q : Int := supDenom 5 N
    let D : Int := q ^ 10
    (1 ≤ ceilKthRoot 5 N ∧ N ≤ (ceilKthRoot 5 N) ^ 5 ∧ (1 ≤ N → (ceilKthRoot 5 N - 1) ^ 5 < N)) ∧
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 5 5 N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D :=
  lasserre_supercritical_full_loc_all_k 5 N (by decide)

/-- **Corollary 4 (World-First Degree-12 Full-Localizing `L_6^{loc+}(H_6(N)) = Ω(N^{5/6})`)**. -/
theorem lasserre6_H6_full_loc_N56 (N : Nat) :
    let q : Int := supDenom 6 N
    let D : Int := q ^ 12
    (1 ≤ ceilKthRoot 6 N ∧ N ≤ (ceilKthRoot 6 N) ^ 6 ∧ (1 ≤ N → (ceilKthRoot 6 N - 1) ^ 6 < N)) ∧
    ∃ μ : List Nat → Int,
      LasserreLocalizingExact.FeasibleLocLasserre 6 6 N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * LasserreLocalizingExact.sumObj N μ = (N : Int) * D :=
  lasserre_supercritical_full_loc_all_k 6 N (by decide)

end LasserreSuperCriticalAllK
