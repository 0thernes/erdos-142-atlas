-- SPDX-License-Identifier: Apache-2.0
import Lasserre3H4Final

/-!
# Sub-Boundary Full Localizing Order-3 Lasserre (Degree-6 SoS) Barrier Below `k = 2t`:
  `L_3^{loc+}(H_4(N)) ≥ N / 17` for ALL `N : Nat`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

Resolves the Order-3 / Degree-6 half of Open Problem `TL26F2` (Paper 12), crossing **two full
steps below** the universal Krawtchouk–Lasserre boundary `k = 2t` (`t = 3`, `k = 4 < 6 = 2t`)
with BOTH:
  1. the full Order-3 moment matrix `M_3(μ) ⪰ 0` (`Lasserre3H4Final`), AND
  2. **all** Order-2 hyperedge localizing matrices `M_2((3 - x_a - x_b - x_c - x_d) · μ) ⪰ 0`
     over every 4-AP `{a, b, c, d} ⊆ [0, N)`,
with **zero density loss** (`N / 17`) relative to the unlocalized `L_3^+(H_4(N)) ≥ N / 17` barrier.

## Proof Architecture (Exact `mulX` Lifting + Universal Centered Gershgorin)
1. **Exact `mulX` Lifting (`quadLoc2H4_eq_quadL3_diff`):**
   `quadLoc2H4 N a b c d μ v = 3 · quadL3(trunc2 v) - ∑_{x ∈ e} quadL3(mulX x v)`.
2. **Exact Centered Coordinate Lift (`W3_mulX_eq`):**
   `17 · W3 N (mulX x v) I = Zx x (W3 N (trunc2 v)) I`, identical on `{I₀, I₀ ∪ {x}}` (`x ∉ I₀`)
   and zero on all triples not containing `x`.
3. **Exact Factor-17 Bernoulli Cancellation (`bernDiff_ge_slack`):**
   Leaves universal positive diagonal slack `(2040, 39168, 67456, 313344, 974848, 1636352)`.
4. **Universal `N`-Independent Perturbation Domination (`deltaPart_Zx_le`):**
   Reuses `rowSum_22_le_48`, `rowSum_23_le_1520`, `rowSum_32_le_800`, and (since every pair of
   triples in `supp(Zx x W)` shares `x`, so `|I ∪ J| ≤ 5` and `c6Count` never triggers!)
   `rowSum_33_ov2_le_10800 + rowSum_33_ov1_le_6144 = 16944`, plus exact `(1, 3)` row/column bounds
   `48` and `16`. Every stratum clears with `1.69×`–`10.14×` universal margin for ALL `N : Nat`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3LocH4

open Lasserre3H4 hiding ite_eq_left ite_eq_right

/-! ## Section 1. Order-2 Localizing Model `FeasibleL3LocH4` & Soundness -/

/-- Sum over all canonical degree-`≤ 2` rows `I ∈ R_2(N)` embedded in `Row3`. -/
def sumRows2 (N : Nat) (f : Row3 → Int) : Int :=
  f .empty + sumRange N (fun i => f (.one i)) + sumPairs N (fun a b => f (.two a b))

/-- Exact Order-2 localizing moment on a 4-AP `e = {a, b, c, d}`:
    `ν_e(U) = 3 μ(U) - μ(U ∪ {a}) - μ(U ∪ {b}) - μ(U ∪ {c}) - μ(U ∪ {d})`. -/
def locMoment4 (a b c d : Nat) (μ : List Nat → Int) (U : List Nat) : Int :=
  3 * μ U - μ (insSorted a U) - μ (insSorted b U) - μ (insSorted c U) - μ (insSorted d U)

/-- Exact Order-2 localizing quadratic form `vᵀ M_2((3 - x_a - x_b - x_c - x_d) · μ) v`
    over all canonical degree-`≤ 2` rows `I, J ∈ R_2(N)`. -/
def quadLoc2H4 (N a b c d : Nat) (μ : List Nat → Int) (v : Row3 → Int) : Int :=
  sumRows2 N (fun I => sumRows2 N (fun J => v I * v J * locMoment4 a b c d μ (unionRow3 I J)))

/-- Exact integer-scaled **Full Localizing** Order-3 Lasserre (Degree-6 SoS) feasibility on `H_4(N)`:
    requires BOTH `FeasibleL3H4 N D μ` (`M_3(μ) ⪰ 0`) AND EVERY Order-2 4-AP localizing matrix
    `M_2((3 - x_a - x_b - x_c - x_d) · μ) ⪰ 0`. -/
structure FeasibleL3LocH4 (N : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  base    : FeasibleL3H4 N D μ
  loc_psd : ∀ a b c d : Nat, a < b → b < c → c < d → d < N → is4AP4 a b c d = true →
    ∀ v : Row3 → Int, 0 ≤ quadLoc2H4 N a b c d μ v

private theorem sumRows2_congr {N : Nat} {f g : Row3 → Int}
    (h : ∀ I : Row3, I.valid N → I.card ≤ 2 → f I = g I) :
    sumRows2 N f = sumRows2 N g := by
  unfold sumRows2
  rw [h .empty trivial (by simp [Row3.card]),
      sumRange_congr (fun i hi => h (.one i) hi (by simp [Row3.card])),
      sumPairs_congr (fun a b hab hb => h (.two a b) ⟨hab, hb⟩ (by simp [Row3.card]))]

private theorem sumRows2_add_fn (N : Nat) (f g : Row3 → Int) :
    sumRows2 N (fun I => f I + g I) = sumRows2 N f + sumRows2 N g := by
  unfold sumRows2; rw [sumRange_add_fn, sumPairs_add_fn]; dsimp only; omega

private theorem sumRows2_sub_fn (N : Nat) (f g : Row3 → Int) :
    sumRows2 N (fun I => f I - g I) = sumRows2 N f - sumRows2 N g := by
  unfold sumRows2; rw [sumRange_sub_fn, sumPairs_sub_fn]; dsimp only; omega

private theorem sumRows2_mul_left (N : Nat) (c : Int) (f : Row3 → Int) :
    sumRows2 N (fun I => c * f I) = c * sumRows2 N f := by
  unfold sumRows2; rw [sumRange_mul_left, sumPairs_mul_left, Int.mul_add, Int.mul_add]

private theorem sumRows2_mul_right (N : Nat) (f : Row3 → Int) (c : Int) :
    sumRows2 N (fun I => f I * c) = sumRows2 N f * c := by
  unfold sumRows2; rw [sumRange_mul_right, sumPairs_mul_right, Int.add_mul, Int.add_mul]

private theorem sumRows2_mul_sumRows2 (N : Nat) (f g : Row3 → Int) :
    sumRows2 N (fun I => sumRows2 N (fun J => f I * g J)) = sumRows2 N f * sumRows2 N g := by
  have h1 : ∀ I, I.valid N → I.card ≤ 2 →
      sumRows2 N (fun J => f I * g J) = f I * sumRows2 N g :=
    fun I _ _ => sumRows2_mul_left N (f I) g
  rw [sumRows2_congr h1, sumRows2_mul_right]

private theorem b2i_and (x y : Bool) :
    (if (x && y) = true then (1 : Int) else 0) =
      (if x = true then 1 else 0) * (if y = true then 1 else 0) := by
  cases x <;> cases y <;> rfl

/-- **Soundness of `FeasibleL3LocH4`:** Every genuine 4-AP-free subset `A ⊆ [0, N)` induces a
    feasible `FeasibleL3LocH4 N 1 (muIndicator A)` point whose objective equals `|A|`. -/
theorem indicator_feasibleL3LocH4 (N : Nat) (A : Nat → Bool)
    (h4free : ∀ a d : Nat, 0 < d →
      ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true ∧ A (a + 3 * d) = true)) :
    FeasibleL3LocH4 N 1 (muIndicator A) where
  base := indicator_feasibleL3H4 N A h4free
  loc_psd := by
    intro a b c d hab hbc hcd _ hap v
    simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at hap
    have hno : ¬ (A a = true ∧ A b = true ∧ A c = true ∧ A d = true) := by
      intro h4
      have hs : 0 < b - a := by omega
      have hb' : a + (b - a) = b := by omega
      have hc' : a + 2 * (b - a) = c := by omega
      have hd' : a + 3 * (b - a) = d := by omega
      have h1 : A (a + (b - a)) = true := by rw [hb']; exact h4.2.1
      have h2 : A (a + 2 * (b - a)) = true := by rw [hc']; exact h4.2.2.1
      have h3 : A (a + 3 * (b - a)) = true := by rw [hd']; exact h4.2.2.2
      exact h4free a (b - a) hs ⟨h4.1, h1, h2, h3⟩
    let coeff : Int := 3 - (if A a = true then 1 else 0) - (if A b = true then 1 else 0)
      - (if A c = true then 1 else 0) - (if A d = true then 1 else 0)
    have hcoeff : 0 ≤ coeff := by
      dsimp only [coeff]
      by_cases ha : A a = true <;> by_cases hb : A b = true <;>
      by_cases hc : A c = true <;> by_cases hd : A d = true
      · exact False.elim (hno ⟨ha, hb, hc, hd⟩)
      all_goals simp [ha, hb, hc, hd]
    have hloc : ∀ U : List Nat, locMoment4 a b c d (muIndicator A) U = coeff * muIndicator A U := by
      intro U
      unfold locMoment4 muIndicator
      rw [allIn_insSorted A a U, allIn_insSorted A b U, allIn_insSorted A c U, allIn_insSorted A d U,
          b2i_and, b2i_and, b2i_and, b2i_and]
      dsimp only [coeff]
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    let S : Int := sumRows2 N (fun I => (if allIn A I.toList = true then 1 else 0) * v I)
    have hfact : quadLoc2H4 N a b c d (muIndicator A) v = coeff * (S * S) := by
      unfold quadLoc2H4
      dsimp only [S]
      rw [← sumRows2_mul_sumRows2, ← sumRows2_mul_left]
      apply sumRows2_congr; intro I _ _
      rw [← sumRows2_mul_left]
      apply sumRows2_congr; intro J _ _
      rw [hloc (unionRow3 I J)]
      unfold muIndicator unionRow3
      rw [allIn_unionSorted, b2i_and]; ac_rfl
    rw [hfact]
    exact Int.mul_nonneg hcoeff (sq_nonneg S)

/-! ## Section 2. Exact `mulX` Lifting & `17 · W3(mulX x v) = Zx x (W3 v₂)` -/

/-- Canonical sorted pair row `{x, y}` (`x ≠ y`). -/
def pairRow (x y : Nat) : Row3 :=
  if x < y then .two x y else .two y x

/-- Canonical sorted triple row `{x, i, j}` (`i < j`, `x ≠ i`, `x ≠ j`). -/
def tripleRow (x i j : Nat) : Row3 :=
  if x < i then .three x i j
  else if x < j then .three i x j
  else .three i j x

/-- Canonical insertion of vertex `x` into a degree-`≤ 2` row `K`, yielding a `Row3`. -/
def insRow3 (x : Nat) : Row3 → Row3
  | .empty => .one x
  | .one i => if x = i then .one x else pairRow x i
  | .two i j => if x = i ∨ x = j then .two i j else tripleRow x i j
  | .three i j k => .three i j k

/-- Truncation of `v : Row3 → Int` to degree `≤ 2`. -/
def trunc2 (v : Row3 → Int) : Row3 → Int
  | .three _ _ _ => 0
  | R => v R

/-- Exact degree-`≤ 3` lift `x_x · P(x)` of a degree-`≤ 2` polynomial `P(x)` (`v`). -/
def mulX (x : Nat) (v : Row3 → Int) : Row3 → Int
  | .empty => 0
  | .one i => if i = x then v .empty + v (.one x) else 0
  | .two i j =>
      if i = x then v (.one j) + v (.two x j)
      else if j = x then v (.one i) + v (.two i x)
      else 0
  | .three i j k =>
      if i = x then v (.two j k)
      else if j = x then v (.two i k)
      else if k = x then v (.two i j)
      else 0

private theorem sumRange_single_val {N k : Nat} (hk : k < N) (val : Int) :
    sumRange N (fun i => if i = k then val else 0) = val :=
  sumRange_single hk (fun _ => val)

private theorem sumRange_split_one {N x : Nat} (hx : x < N) (f : Nat → Int) :
    sumRange N f = f x + sumRange N (fun i => if i = x then 0 else f i) := by
  have hpt : ∀ i, i < N → f i = (if i = x then f x else 0) + (if i = x then 0 else f i) := by
    intro i _; by_cases h : i = x
    · subst h; simp
    · simp [h]
  rw [sumRange_congr hpt, sumRange_add_fn, sumRange_single_val hx]

private theorem sumPairs_split_one {N x : Nat} (hx : x < N) (g : Nat → Nat → Int) :
    sumPairs N g =
      sumRange N (fun i => if i = x then 0 else if x < i then g x i else g i x)
      + sumPairs N (fun i j => if i = x ∨ j = x then 0 else g i j) := by
  have hpt : ∀ i j, i < j → j < N →
      g i j = (if i = x then g x j else 0) + (if j = x then g i x else 0)
              + (if i = x ∨ j = x then 0 else g i j) := by
    intro i j hij _
    by_cases hi : i = x
    · subst hi; simp [show j ≠ i by omega]
    · by_cases hj : j = x
      · subst hj; simp [hi]
      · simp [hi, hj]
  rw [sumPairs_congr hpt, sumPairs_add_fn, sumPairs_add_fn]
  have h1 : sumPairs N (fun i j => if i = x then g x j else 0) =
      sumRange N (fun j => if x < j then g x j else 0) := by
    unfold sumPairs
    apply sumRange_congr; intro j _
    by_cases hxj : x < j
    · rw [ite_eq_left hxj, sumRange_single_val hxj]
    · rw [ite_eq_right hxj]; exact sumRange_eq_zero (fun i hi => ite_eq_right (by omega))
  have h2 : sumPairs N (fun i j => if j = x then g i x else 0) =
      sumRange N (fun i => if i < x then g i x else 0) := by
    unfold sumPairs
    have hc : ∀ j, j < N → sumRange j (fun i => if j = x then g i x else 0) =
        if j = x then sumRange x (fun i => g i x) else 0 := by
      intro j _
      by_cases hjx : j = x
      · subst hjx; rw [ite_eq_left rfl]; exact sumRange_congr (fun _ _ => ite_eq_left rfl)
      · rw [ite_eq_right hjx]; exact sumRange_eq_zero (fun _ _ => ite_eq_right hjx)
    rw [sumRange_congr hc, sumRange_single_val hx, ← sumRange_lt_eq (Nat.le_of_lt hx)]
  rw [h1, h2, ← sumRange_add_fn]
  congr 1
  apply sumRange_congr; intro i _
  by_cases hix : i = x
  · subst hix; simp
  · by_cases hxi : x < i
    · have hni : ¬ i < x := by omega
      simp [hix, hxi, hni]
    · have hlt : i < x := by omega
      simp [hix, hxi, hlt]

private theorem sumTriples_fix_x {N x : Nat} (hx : x < N) (f : Nat → Nat → Nat → Int) :
    sumTriples N (fun i j k =>
      if i = x then f x j k else if j = x then f i x k else if k = x then f i j x else 0) =
    sumPairs N (fun i j => if i = x ∨ j = x then 0 else
      if x < i then f x i j else if x < j then f i x j else f i j x) := by
  have hsplit : ∀ i j k, i < j → j < k → k < N →
      (if i = x then f x j k else if j = x then f i x k else if k = x then f i j x else 0) =
      (if i = x then f x j k else 0) + (if j = x then f i x k else 0) + (if k = x then f i j x else 0) := by
    intro i j k hij hjk _
    by_cases hi : i = x
    · subst hi; simp [show j ≠ i by omega, show k ≠ i by omega]
    · by_cases hj : j = x
      · subst hj; simp [hi, show k ≠ j by omega]
      · by_cases hk : k = x
        · subst hk; simp [hi, hj]
        · simp [hi, hj, hk]
  rw [sumTriples_congr hsplit, sumTriples_add_fn, sumTriples_add_fn]
  have t1 : sumTriples N (fun i j k => if i = x then f x j k else 0) =
      sumPairs N (fun j k => if x < j then f x j k else 0) := by
    unfold sumTriples sumPairs
    apply sumRange_congr; intro k _
    apply sumRange_congr; intro j _
    dsimp only
    by_cases hxj : x < j
    · rw [ite_eq_left hxj, sumRange_single_val hxj]
    · rw [ite_eq_right hxj]; exact sumRange_eq_zero (fun i hi => ite_eq_right (by omega))
  have t2 : sumTriples N (fun i j k => if j = x then f i x k else 0) =
      sumPairs N (fun i k => if i < x ∧ x < k then f i x k else 0) := by
    unfold sumTriples sumPairs
    apply sumRange_congr; intro k _
    have hc : ∀ j, j < k → sumRange j (fun i => if j = x then f i x k else 0) =
        if j = x then sumRange x (fun i => f i x k) else 0 := by
      intro j _
      by_cases hjx : j = x
      · subst hjx; rw [ite_eq_left rfl]; exact sumRange_congr (fun _ _ => ite_eq_left rfl)
      · rw [ite_eq_right hjx]; exact sumRange_eq_zero (fun _ _ => ite_eq_right hjx)
    rw [sumRange_congr hc]
    by_cases hxk : x < k
    · rw [sumRange_single_val hxk, ← sumRange_lt_eq (b := x) (N := k) (by omega)]
      apply sumRange_congr; intro i _
      by_cases hix : i < x <;> simp [hix, hxk]
    · rw [sumRange_eq_zero (fun j hj => ite_eq_right (by omega))]
      symm; exact sumRange_eq_zero (fun i _ => by simp [hxk])
  have t3 : sumTriples N (fun i j k => if k = x then f i j x else 0) =
      sumPairs N (fun i j => if j < x then f i j x else 0) := by
    unfold sumTriples sumPairs
    have hc : ∀ k, k < N → sumRange k (fun j => sumRange j (fun i => if k = x then f i j x else 0)) =
        if k = x then sumRange x (fun j => sumRange j (fun i => f i j x)) else 0 := by
      intro k _
      by_cases hkx : k = x
      · subst hkx; rw [ite_eq_left rfl]
        exact sumRange_congr (fun j _ => sumRange_congr (fun i _ => ite_eq_left rfl))
      · rw [ite_eq_right hkx]
        exact sumRange_eq_zero (fun j _ => sumRange_eq_zero (fun i _ => ite_eq_right hkx))
    rw [sumRange_congr hc, sumRange_single_val hx, ← sumRange_lt_eq (Nat.le_of_lt hx)]
    apply sumRange_congr; intro j _
    by_cases hjx : j < x
    · rw [ite_eq_left hjx]; exact sumRange_congr (fun _ _ => (ite_eq_left hjx).symm)
    · rw [ite_eq_right hjx]; symm; exact sumRange_eq_zero (fun _ _ => ite_eq_right hjx)
  rw [t1, t2, t3, ← sumPairs_add_fn, ← sumPairs_add_fn]
  apply sumPairs_congr; intro i j hij _
  by_cases hmem : i = x ∨ j = x
  · rw [ite_eq_left hmem]
    rcases hmem with rfl | rfl
    · have h1 : ¬ i < i := Nat.lt_irrefl i
      have h2 : ¬ j < i := by omega
      simp [h1, h2]
    · have h1 : ¬ j < i := by omega
      have h2 : ¬ j < j := Nat.lt_irrefl j
      simp [h1, h2]
  · rw [ite_eq_right hmem]
    have hni : i ≠ x := fun h => hmem (Or.inl h)
    have hnj : j ≠ x := fun h => hmem (Or.inr h)
    by_cases h1 : x < i
    · have h2 : ¬ (i < x ∧ x < j) := by omega
      have h3 : ¬ j < x := by omega
      simp [h1, h2, h3]
    · by_cases h2 : x < j
      · have h2' : i < x ∧ x < j := ⟨by omega, h2⟩
        have h3 : ¬ j < x := by omega
        simp [h1, h2, h2', h3]
      · have h2' : ¬ (i < x ∧ x < j) := by omega
        have h3 : j < x := by omega
        simp [h1, h2, h3]

private theorem sumTriples_fix_x_pair {N x : Nat} (hx : x < N) (g : Nat → Nat → Int) :
    sumTriples N (fun i j k => if i = x then g j k else if j = x then g i k else if k = x then g i j else 0) =
    sumPairs N (fun i j => if i = x ∨ j = x then 0 else g i j) := by
  let F : Nat → Nat → Nat → Int := fun i j k =>
    if i = x then g j k else if j = x then g i k else g i j
  have hc : ∀ i j k, i < j → j < k → k < N →
      (if i = x then g j k else if j = x then g i k else if k = x then g i j else 0) =
      (if i = x then F x j k else if j = x then F i x k else if k = x then F i j x else 0) := by
    intro i j k hij hjk _
    dsimp only [F]
    by_cases hi : i = x
    · subst hi; simp
    · by_cases hj : j = x
      · subst hj; simp [hi]
      · by_cases hk : k = x <;> simp [hi, hj, hk]
  rw [sumTriples_congr hc, sumTriples_fix_x hx F]
  apply sumPairs_congr; intro i j _ _
  by_cases hm : i = x ∨ j = x
  · simp [hm]
  · have hni : i ≠ x := fun e => hm (Or.inl e)
    have hnj : j ≠ x := fun e => hm (Or.inr e)
    rw [ite_eq_right hm, ite_eq_right hm]
    dsimp only [F]
    by_cases h1 : x < i
    · simp [h1]
    · by_cases h2 : x < j
      · simp [h1, h2, hni]
      · simp [h1, h2, hni, hnj]

/-- **Master `mulX` Reindexing Lemma:**
    For EVERY `x < N`, `v : Row3 → Int`, and `f : Row3 → Int`:
    `∑_{R ∈ Row3} mulX x v R · f R = ∑_{K ∈ Row2} v K · f (insRow3 x K)`. -/
theorem sumRows3_mulX {N x : Nat} (hx : x < N) (v f : Row3 → Int) :
    sumRows3 N (fun R => mulX x v R * f R) =
    sumRows2 N (fun K => v K * f (insRow3 x K)) := by
  unfold sumRows3 sumRows2
  simp only [mulX, Int.zero_mul, Int.zero_add]
  have h1 : sumRange N (fun i => (if i = x then v .empty + v (.one x) else 0) * f (.one i)) =
      (v .empty + v (.one x)) * f (.one x) := by
    have hc : ∀ i, i < N →
        (if i = x then v .empty + v (.one x) else 0) * f (.one i) =
        if i = x then (v .empty + v (.one x)) * f (.one x) else 0 := by
      intro i _; by_cases h : i = x
      · subst h; simp
      · simp [h]
    rw [sumRange_congr hc, sumRange_single_val hx]
  have h2 : sumPairs N (fun i j =>
        (if i = x then v (.one j) + v (.two x j)
         else if j = x then v (.one i) + v (.two i x) else 0) * f (.two i j)) =
      sumRange N (fun i => if i = x then 0 else
        (v (.one i) + v (pairRow x i)) * f (pairRow x i)) := by
    rw [sumPairs_split_one hx]
    have hrest : sumPairs N (fun i j => if i = x ∨ j = x then 0 else
        (if i = x then v (.one j) + v (.two x j)
         else if j = x then v (.one i) + v (.two i x) else 0) * f (.two i j)) = 0 := by
      apply sumPairs_eq_zero; intro i j _ _
      by_cases h : i = x ∨ j = x
      · rw [ite_eq_left h]
      · have h1' : i ≠ x := fun e => h (Or.inl e)
        have h2' : j ≠ x := fun e => h (Or.inr e)
        simp [h1', h2']
    rw [hrest, Int.add_zero]
    apply sumRange_congr; intro i _
    by_cases hix : i = x
    · simp [hix]
    · rw [ite_eq_right hix, ite_eq_right hix]
      by_cases hxi : x < i <;> simp [pairRow, hxi, hix]
  have h3 : sumTriples N (fun i j k =>
        (if i = x then v (.two j k)
         else if j = x then v (.two i k)
         else if k = x then v (.two i j) else 0) * f (.three i j k)) =
      sumPairs N (fun i j => if i = x ∨ j = x then 0 else v (.two i j) * f (tripleRow x i j)) := by
    let g : Nat → Nat → Int := fun i j => v (.two i j) * f (tripleRow x i j)
    have hc : ∀ i j k, i < j → j < k → k < N →
        (if i = x then v (.two j k)
         else if j = x then v (.two i k)
         else if k = x then v (.two i j) else 0) * f (.three i j k) =
        if i = x then g j k else if j = x then g i k else if k = x then g i j else 0 := by
      intro i j k hij hjk _
      dsimp only [g]
      by_cases hi : i = x
      · subst hi; simp [tripleRow, hij]
      · by_cases hj : j = x
        · subst hj; simp [hi, tripleRow, show ¬ j < i by omega, hjk]
        · by_cases hk : k = x
          · subst hk; simp [hi, hj, tripleRow, show ¬ k < i by omega, show ¬ k < j by omega]
          · simp [hi, hj, hk]
    rw [sumTriples_congr hc, sumTriples_fix_x_pair hx g]
  rw [h1, h2, h3,
      sumRange_split_one hx (fun i => v (.one i) * f (insRow3 x (.one i))),
      sumPairs_split_one hx (fun i j => v (.two i j) * f (insRow3 x (.two i j)))]
  have hsing_x : v (.one x) * f (insRow3 x (.one x)) = v (.one x) * f (.one x) := by simp [insRow3]
  have hsing_off : sumRange N (fun i => if i = x then 0 else v (.one i) * f (insRow3 x (.one i))) =
      sumRange N (fun i => if i = x then 0 else v (.one i) * f (pairRow x i)) := by
    apply sumRange_congr; intro i _
    by_cases hix : i = x
    · simp [hix]
    · have hne : x ≠ i := Ne.symm hix
      simp [insRow3, hix, hne]
  have hpair_x : sumRange N (fun i => if i = x then 0 else
        if x < i then v (.two x i) * f (insRow3 x (.two x i))
        else v (.two i x) * f (insRow3 x (.two i x))) =
      sumRange N (fun i => if i = x then 0 else v (pairRow x i) * f (pairRow x i)) := by
    apply sumRange_congr; intro i _
    by_cases hix : i = x
    · simp [hix]
    · by_cases hxi : x < i <;> simp [insRow3, pairRow, hix, hxi]
  have hpair_off : sumPairs N (fun i j => if i = x ∨ j = x then 0 else v (.two i j) * f (insRow3 x (.two i j))) =
      sumPairs N (fun i j => if i = x ∨ j = x then 0 else v (.two i j) * f (tripleRow x i j)) := by
    apply sumPairs_congr; intro i j _ _
    by_cases hm : i = x ∨ j = x
    · simp [hm]
    · have hne : ¬ (x = i ∨ x = j) := fun e => hm (by rcases e with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
      simp [insRow3, hm, hne]
  rw [hsing_x, hsing_off, hpair_x, hpair_off]
  have hadd : sumRange N (fun i => if i = x then 0 else (v (.one i) + v (pairRow x i)) * f (pairRow x i)) =
      sumRange N (fun i => if i = x then 0 else v (.one i) * f (pairRow x i))
      + sumRange N (fun i => if i = x then 0 else v (pairRow x i) * f (pairRow x i)) := by
    rw [← sumRange_add_fn]
    apply sumRange_congr; intro i _
    by_cases hix : i = x
    · simp [hix]
    · simp only [hix, ↓reduceIte, Int.add_mul]
  rw [hadd, Int.add_mul]
  dsimp only [insRow3]
  omega

private theorem insRow3_toList {N x : Nat} {K : Row3} (hK : K.valid N) (hKc : K.card ≤ 2) :
    (insRow3 x K).toList = insSorted x K.toList := by
  cases K with
  | empty => rfl
  | one i =>
    simp only [insRow3, Row3.toList, insSorted]
    by_cases h1 : x < i
    · have hne : x ≠ i := by omega
      simp [h1, hne, pairRow]
    · by_cases h2 : x = i
      · subst h2; simp [h1]
      · have hbeq : (x == i) = false := beq_false_of_ne h2
        simp [h1, h2, hbeq, pairRow]
  | two i j =>
    obtain ⟨hij, _⟩ := hK
    simp only [insRow3, Row3.toList, insSorted]
    by_cases h1 : x < i
    · have hne : ¬ (x = i ∨ x = j) := by omega
      simp [h1, hne, tripleRow]
    · by_cases h2 : x = i
      · subst h2; simp [h1]
      · have hbi : (x == i) = false := beq_false_of_ne h2
        by_cases h3 : x < j
        · have hnj : x ≠ j := by omega
          simp [h1, h2, hbi, h3, hnj, tripleRow]
        · by_cases h4 : x = j
          · subst h4; simp [h1, h2, hbi, h3]
          · have hbj : (x == j) = false := beq_false_of_ne h4
            simp [h1, h2, hbi, h3, h4, hbj, tripleRow]
  | three _ _ _ => simp [Row3.card] at hKc

private theorem insRow3_valid {N x : Nat} (hx : x < N) {K : Row3} (hK : K.valid N) (hKc : K.card ≤ 2) :
    (insRow3 x K).valid N := by
  cases K with
  | empty => exact hx
  | one i =>
    simp only [insRow3]
    by_cases h1 : x = i
    · rw [ite_eq_left h1]; exact hx
    · rw [ite_eq_right h1]; unfold pairRow
      by_cases hlt : x < i
      · rw [ite_eq_left hlt]; exact ⟨hlt, hK⟩
      · rw [ite_eq_right hlt]; exact ⟨by omega, hx⟩
  | two i j =>
    obtain ⟨hij, hj⟩ := hK
    simp only [insRow3]
    by_cases hm : x = i ∨ x = j
    · rw [ite_eq_left hm]; exact ⟨hij, hj⟩
    · rw [ite_eq_right hm]; unfold tripleRow
      by_cases h1 : x < i
      · rw [ite_eq_left h1]; exact ⟨h1, hij, hj⟩
      · by_cases h2 : x < j
        · rw [ite_eq_right h1, ite_eq_left h2]; exact ⟨by omega, h2, hj⟩
        · rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨hij, by omega, hx⟩
  | three _ _ _ => simp [Row3.card] at hKc

private theorem unionRow3_insRow3 {N x : Nat} (hx : x < N) {K L : Row3}
    (hK : K.valid N) (hL : L.valid N) (hKc : K.card ≤ 2) (hLc : L.card ≤ 2) :
    unionRow3 (insRow3 x K) (insRow3 x L) = insSorted x (unionRow3 K L) := by
  apply strictlySorted_ext
    (strictlySorted_unionSorted (strictlySorted_row3_toList (insRow3_valid hx hL hLc)))
    (strictlySorted_insSorted x (strictlySorted_unionSorted (strictlySorted_row3_toList hL)))
  intro z
  rw [memNat_unionSorted, insRow3_toList hK hKc, insRow3_toList hL hLc,
      memNat_insSorted, memNat_insSorted, memNat_insSorted, memNat_unionSorted]
  cases z == x <;> cases memNat z K.toList <;> cases memNat z L.toList <;> rfl

/-- Exact `quadL3` identity for `trunc2 v`. -/
theorem quadL3_trunc2_eq (N : Nat) (μ : List Nat → Int) (v : Row3 → Int) :
    quadL3 N μ (trunc2 v) =
    sumRows2 N (fun I => sumRows2 N (fun J => v I * v J * μ (unionRow3 I J))) := by
  have hin : ∀ I, I.valid N → I.card ≤ 2 →
      sumRows3 N (fun J => trunc2 v I * trunc2 v J * μ (unionRow3 I J)) =
      sumRows2 N (fun J => v I * v J * μ (unionRow3 I J)) := by
    intro I _ hIc
    have hvi : trunc2 v I = v I := by cases I <;> simp [Row3.card] at hIc ⊢ <;> rfl
    unfold sumRows3 sumRows2
    have ht : sumTriples N (fun a b c => trunc2 v I * trunc2 v (.three a b c) * μ (unionRow3 I (.three a b c))) = 0 :=
      sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp [trunc2])
    rw [ht, Int.add_zero, hvi]; rfl
  have htOuter : sumTriples N (fun a b c =>
      sumRows3 N (fun J => trunc2 v (.three a b c) * trunc2 v J * μ (unionRow3 (.three a b c) J))) = 0 :=
    sumTriples_eq_zero (fun _ _ _ _ _ _ => by
      simp only [trunc2, Int.zero_mul]
      unfold sumRows3
      rw [sumRange_eq_zero (fun _ _ => rfl), sumPairs_eq_zero (fun _ _ _ _ => rfl),
          sumTriples_eq_zero (fun _ _ _ _ _ _ => rfl)]; rfl)
  change (sumRows3 N (fun J => trunc2 v .empty * trunc2 v J * μ (unionRow3 .empty J))
    + sumRange N (fun i => sumRows3 N (fun J => trunc2 v (.one i) * trunc2 v J * μ (unionRow3 (.one i) J)))
    + sumPairs N (fun a b => sumRows3 N (fun J => trunc2 v (.two a b) * trunc2 v J * μ (unionRow3 (.two a b) J)))
    + sumTriples N (fun a b c => sumRows3 N (fun J => trunc2 v (.three a b c) * trunc2 v J * μ (unionRow3 (.three a b c) J)))) = _
  rw [htOuter, Int.add_zero, hin .empty trivial (by simp [Row3.card]),
      sumRange_congr (fun i hi => hin (.one i) hi (by simp [Row3.card])),
      sumPairs_congr (fun a b hab hb => hin (.two a b) ⟨hab, hb⟩ (by simp [Row3.card]))]; rfl

/-- Exact `quadL3` identity for `mulX x v` (`x < N`). -/
theorem quadL3_mulX_eq {N x : Nat} (hx : x < N) (μ : List Nat → Int) (v : Row3 → Int) :
    quadL3 N μ (mulX x v) =
    sumRows2 N (fun K => sumRows2 N (fun L => v K * v L * μ (insSorted x (unionRow3 K L)))) := by
  unfold quadL3
  have h1 : ∀ I, I.valid N →
      sumRows3 N (fun J => mulX x v I * mulX x v J * μ (unionRow3 I J)) =
      mulX x v I * sumRows3 N (fun J => mulX x v J * μ (unionRow3 I J)) := by
    intro I _
    rw [← sumRows3_mul_left]
    apply sumRows3_congr; intro J _; ac_rfl
  rw [sumRows3_congr h1, sumRows3_mulX hx]
  apply sumRows2_congr; intro K hK hKc
  rw [sumRows3_mulX hx, ← sumRows2_mul_left]
  apply sumRows2_congr; intro L hL hLc
  rw [unionRow3_insRow3 hx hK hL hKc hLc]; ac_rfl

/-- **Exact 5-Term `quadL3` Decomposition of the Order-2 Localizing Quadratic Form!** -/
theorem quadLoc2H4_eq_quadL3_diff {N a b c d : Nat}
    (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (μ : List Nat → Int) (v : Row3 → Int) :
    quadLoc2H4 N a b c d μ v =
      3 * quadL3 N μ (trunc2 v)
      - quadL3 N μ (mulX a v) - quadL3 N μ (mulX b v)
      - quadL3 N μ (mulX c v) - quadL3 N μ (mulX d v) := by
  rw [quadL3_trunc2_eq, quadL3_mulX_eq ha, quadL3_mulX_eq hb, quadL3_mulX_eq hc, quadL3_mulX_eq hd]
  unfold quadLoc2H4
  rw [← sumRows2_mul_left, ← sumRows2_sub_fn, ← sumRows2_sub_fn, ← sumRows2_sub_fn, ← sumRows2_sub_fn]
  apply sumRows2_congr; intro K _ _
  rw [← sumRows2_mul_left, ← sumRows2_sub_fn, ← sumRows2_sub_fn, ← sumRows2_sub_fn, ← sumRows2_sub_fn]
  apply sumRows2_congr; intro L _ _
  unfold locMoment4
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have e3 : v K * v L * (3 * μ (unionRow3 K L)) = 3 * (v K * v L * μ (unionRow3 K L)) := by ac_rfl
  rw [e3]

/-- Exact centered coordinate lift `Zx x W I = 17 · W3 N (mulX x v) I` for `W = W3 N (trunc2 v)`. -/
def Zx (x : Nat) (W : Row3 → Int) : Row3 → Int
  | .empty => W .empty + 16 * W (.one x)
  | .one i => if i = x then W .empty + 16 * W (.one x) else W (.one i) + 16 * W (pairRow x i)
  | .two i j =>
      if i = x then W (.one j) + 16 * W (.two x j)
      else if j = x then W (.one i) + 16 * W (.two i x)
      else W (.two i j)
  | .three i j k =>
      if i = x then W (.two j k)
      else if j = x then W (.two i k)
      else if k = x then W (.two i j)
      else 0

private theorem W3_trunc2_eq_sumRows2 (N : Nat) (v : Row3 → Int) (I : Row3) :
    W3 N (trunc2 v) I = sumRows2 N (fun K => if I.sub K then pow17 (3 - K.card) * v K else 0) := by
  unfold W3 sumRows3 sumRows2
  have ht : sumTriples N (fun a b c =>
      if I.sub (.three a b c) then pow17 (3 - (Row3.three a b c).card) * trunc2 v (.three a b c) else 0) = 0 :=
    sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp [trunc2])
  rw [ht, Int.add_zero]; rfl

private theorem W3_trunc2_three_eq_zero {N a b c : Nat} (hab : a < b) (hbc : b < c) (v : Row3 → Int) :
    W3 N (trunc2 v) (.three a b c) = 0 := by
  rw [W3_trunc2_eq_sumRows2]
  unfold sumRows2
  have h1 : sumRange N (fun i =>
      if (Row3.three a b c).sub (.one i) then pow17 (3 - (Row3.one i).card) * v (.one i) else 0) = 0 := by
    apply sumRange_eq_zero; intro i _
    have hf : (Row3.three a b c).sub (.one i) = false := by
      simp only [Row3.sub, Row3.mem, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    rw [hf]; rfl
  have h2 : sumPairs N (fun p q =>
      if (Row3.three a b c).sub (.two p q) then pow17 (3 - (Row3.two p q).card) * v (.two p q) else 0) = 0 := by
    apply sumPairs_eq_zero; intro p q _ _
    have hf : (Row3.three a b c).sub (.two p q) = false := by
      simp only [Row3.sub, Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    rw [hf]; rfl
  rw [h1, h2]; rfl

private theorem insRow3_mem {N x z : Nat} {K : Row3} (hK : K.valid N) (hKc : K.card ≤ 2) :
    (insRow3 x K).mem z = ((z == x) || K.mem z) := by
  rw [← memNat_row3_toList, insRow3_toList hK hKc, memNat_insSorted, memNat_row3_toList]

private theorem insRow3_card {N x : Nat} {K : Row3} (hK : K.valid N) (hKc : K.card ≤ 2) :
    (insRow3 x K).card = if K.mem x then K.card else K.card + 1 := by
  cases K with
  | empty => rfl
  | one i =>
    simp only [insRow3, Row3.mem]
    by_cases h : x = i
    · subst h; simp
    · have hb : (x == i) = false := beq_false_of_ne h
      simp only [h, hb, ↓reduceIte, Bool.false_eq_true, pairRow]
      by_cases hlt : x < i <;> simp [hlt, Row3.card]
  | two i j =>
    simp only [insRow3, Row3.mem]
    by_cases h : x = i ∨ x = j
    · have hb : (x == i || x == j) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; exact h
      simp [h, hb]
    · have hb : (x == i || x == j) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      simp only [h, hb, ↓reduceIte, Bool.false_eq_true, tripleRow]
      by_cases h1 : x < i
      · simp [h1, Row3.card]
      · by_cases h2 : x < j <;> simp [h1, h2, Row3.card]
  | three _ _ _ => simp [Row3.card] at hKc

private theorem pow17_mul_insRow3 {N x : Nat} {K : Row3} (hK : K.valid N) (hKc : K.card ≤ 2) :
    17 * pow17 (3 - (insRow3 x K).card) =
      pow17 (3 - K.card) + 16 * (if K.mem x then pow17 (3 - K.card) else 0) := by
  rw [insRow3_card hK hKc]
  cases hm : K.mem x with
  | true =>
    simp only [↓reduceIte]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero]
    cases K with
    | empty => decide
    | one _ => simp [Row3.card, pow17]
    | two _ _ => simp [Row3.card, pow17]
    | three _ _ _ => simp [Row3.card] at hKc

/-- **Exact Centered Coordinate Lift Identity (`17 · W3(mulX x v) = Zx x (W3 (trunc2 v))`):**
    Holds identically for EVERY `x < N`, EVERY `v : Row3 → Int`, and EVERY valid `I : Row3`! -/
theorem W3_mulX_eq {N x : Nat} (hx : x < N) (v : Row3 → Int) (I : Row3) (hI : I.valid N) :
    17 * W3 N (mulX x v) I = Zx x (W3 N (trunc2 v)) I := by
  have hW : W3 N (mulX x v) I =
      sumRows2 N (fun K => v K * (if I.sub (insRow3 x K) then pow17 (3 - (insRow3 x K).card) else 0)) := by
    unfold W3
    have hcomm : ∀ R, R.valid N →
        (if I.sub R then pow17 (3 - R.card) * mulX x v R else 0) =
        mulX x v R * (if I.sub R then pow17 (3 - R.card) else 0) := by
      intro R _; split <;> simp [Int.mul_comm]
    rw [sumRows3_congr hcomm, sumRows3_mulX hx]
  rw [hW, ← sumRows2_mul_left]
  cases I with
  | empty =>
    simp only [Zx, W3_trunc2_eq_sumRows2, ← sumRows2_mul_left, ← sumRows2_add_fn]
    apply sumRows2_congr; intro K hK hKc
    simp only [Row3.sub, ↓reduceIte]
    have hp := pow17_mul_insRow3 (x := x) hK hKc
    have h1 : 17 * (v K * pow17 (3 - (insRow3 x K).card)) = v K * (17 * pow17 (3 - (insRow3 x K).card)) := by ac_rfl
    rw [h1, hp, Int.mul_add]
    by_cases hm : K.mem x = true <;> simp [hm] <;> ac_rfl
  | one i =>
    simp only [Zx]
    by_cases hix : i = x
    · subst hix
      rw [ite_eq_left rfl]
      simp only [W3_trunc2_eq_sumRows2, ← sumRows2_mul_left, ← sumRows2_add_fn]
      apply sumRows2_congr; intro K hK hKc
      have hs : (Row3.one i).sub (insRow3 i K) = true := by
        simp only [Row3.sub, insRow3_mem hK hKc, beq_self_eq_true, Bool.true_or]
      rw [hs]; simp only [Row3.sub, ↓reduceIte]
      have hp := pow17_mul_insRow3 (x := i) hK hKc
      have h1 : 17 * (v K * pow17 (3 - (insRow3 i K).card)) = v K * (17 * pow17 (3 - (insRow3 i K).card)) := by ac_rfl
      rw [h1, hp, Int.mul_add]
      by_cases hm : K.mem i = true <;> simp [hm] <;> ac_rfl
    · rw [ite_eq_right hix]
      simp only [W3_trunc2_eq_sumRows2, ← sumRows2_mul_left, ← sumRows2_add_fn]
      apply sumRows2_congr; intro K hK hKc
      have hne : (i == x) = false := beq_false_of_ne hix
      have hs : (Row3.one i).sub (insRow3 x K) = K.mem i := by
        simp only [Row3.sub, insRow3_mem hK hKc, hne, Bool.false_or]
      have hpr : (pairRow x i).sub K = (K.mem x && K.mem i) := by
        unfold pairRow; split <;> simp [Row3.sub, Bool.and_comm]
      rw [hs, hpr]
      have hp := pow17_mul_insRow3 (x := x) hK hKc
      cases hi : K.mem i with
      | false => simp [Row3.sub, hi]
      | true =>
        simp only [Row3.sub, hi, Bool.and_true, ↓reduceIte]
        have h1 : 17 * (v K * pow17 (3 - (insRow3 x K).card)) = v K * (17 * pow17 (3 - (insRow3 x K).card)) := by ac_rfl
        rw [h1, hp, Int.mul_add]
        by_cases hxK : K.mem x = true <;> simp [hxK] <;> ac_rfl
  | two i j =>
    obtain ⟨hij, _⟩ := hI
    simp only [Zx]
    by_cases hix : i = x
    · subst hix
      rw [ite_eq_left rfl]
      simp only [W3_trunc2_eq_sumRows2, ← sumRows2_mul_left, ← sumRows2_add_fn]
      apply sumRows2_congr; intro K hK hKc
      have hne : (j == i) = false := beq_false_of_ne (by omega)
      have hs : (Row3.two i j).sub (insRow3 i K) = K.mem j := by
        simp only [Row3.sub, insRow3_mem hK hKc, beq_self_eq_true, Bool.true_or, Bool.true_and, hne, Bool.false_or]
      rw [hs]
      have hp := pow17_mul_insRow3 (x := i) hK hKc
      cases hj : K.mem j with
      | false => simp [Row3.sub, hj]
      | true =>
        simp only [Row3.sub, hj, Bool.and_true, ↓reduceIte]
        have h1 : 17 * (v K * pow17 (3 - (insRow3 i K).card)) = v K * (17 * pow17 (3 - (insRow3 i K).card)) := by ac_rfl
        rw [h1, hp, Int.mul_add]
        by_cases hiK : K.mem i = true <;> simp [hiK] <;> ac_rfl
    · rw [ite_eq_right hix]
      by_cases hjx : j = x
      · subst hjx
        rw [ite_eq_left rfl]
        simp only [W3_trunc2_eq_sumRows2, ← sumRows2_mul_left, ← sumRows2_add_fn]
        apply sumRows2_congr; intro K hK hKc
        have hne : (i == j) = false := beq_false_of_ne (by omega)
        have hs : (Row3.two i j).sub (insRow3 j K) = K.mem i := by
          simp only [Row3.sub, insRow3_mem hK hKc, beq_self_eq_true, Bool.true_or, Bool.and_true, hne, Bool.false_or]
        rw [hs]
        have hp := pow17_mul_insRow3 (x := j) hK hKc
        cases hi : K.mem i with
        | false => simp [Row3.sub, hi]
        | true =>
          simp only [Row3.sub, hi, Bool.true_and, ↓reduceIte]
          have h1 : 17 * (v K * pow17 (3 - (insRow3 j K).card)) = v K * (17 * pow17 (3 - (insRow3 j K).card)) := by ac_rfl
          rw [h1, hp, Int.mul_add]
          by_cases hjK : K.mem j = true <;> simp [hjK] <;> ac_rfl
      · rw [ite_eq_right hjx]
        simp only [W3_trunc2_eq_sumRows2]
        apply sumRows2_congr; intro K hK hKc
        have hbi : (i == x) = false := beq_false_of_ne hix
        have hbj : (j == x) = false := beq_false_of_ne hjx
        have hs : (Row3.two i j).sub (insRow3 x K) = (Row3.two i j).sub K := by
          simp only [Row3.sub, insRow3_mem hK hKc, hbi, hbj, Bool.false_or]
        rw [hs]
        by_cases hsub : (Row3.two i j).sub K = true
        · rw [ite_eq_left hsub, ite_eq_left hsub]
          -- Since `i < j` and `{i, j} ⊆ K` with `|K| ≤ 2`, `K = .two i j` so `K.mem x = false`!
          have hxK : K.mem x = false := by
            cases K with
            | empty => simp [Row3.sub, Row3.mem] at hsub
            | one p => simp only [Row3.sub, Row3.mem, Bool.and_eq_true, beq_iff_eq] at hsub; omega
            | two p q =>
              simp only [Row3.sub, Row3.mem, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsub
              simp only [Row3.mem, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              obtain ⟨hpq, _⟩ := hK; omega
            | three _ _ _ => simp [Row3.card] at hKc
          have hp := pow17_mul_insRow3 (x := x) hK hKc
          rw [hxK] at hp; simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero] at hp
          have h1 : 17 * (v K * pow17 (3 - (insRow3 x K).card)) = v K * (17 * pow17 (3 - (insRow3 x K).card)) := by ac_rfl
          rw [h1, hp, Int.mul_comm]
        · rw [ite_eq_right hsub, ite_eq_right hsub, Int.mul_zero, Int.mul_zero]
  | three i j k =>
    obtain ⟨hij, hjk, _⟩ := hI
    simp only [Zx]
    -- Helper: for a valid triple `a < b < c` and `x ∈ {a, b, c}` with complementary pair `p < q`,
    -- `(.three a b c).sub (insRow3 x K) ↔ (.two p q).sub K` (and then `K = .two p q`, `K.mem x = false`)!
    have htriple_sub : ∀ p q : Nat, p < q → x ≠ p → x ≠ q →
        (∀ z, (Row3.three i j k).mem z = ((z == x) || (Row3.two p q).mem z)) →
        sumRows2 N (fun K => 17 * (v K * if (Row3.three i j k).sub (insRow3 x K) then pow17 (3 - (insRow3 x K).card) else 0)) =
        W3 N (trunc2 v) (.two p q) := by
      intro p q hpq hxp hxq hmem
      rw [W3_trunc2_eq_sumRows2]
      apply sumRows2_congr; intro K hK hKc
      have hs : (Row3.three i j k).sub (insRow3 x K) = (Row3.two p q).sub K := by
        have hmx : ∀ w, (Row3.three i j k).mem w = true → w = x ∨ w = p ∨ w = q := by
          intro w hw; rw [hmem w] at hw
          simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at hw; omega
        have hi' := hmx i (by simp [Row3.mem])
        have hj' := hmx j (by simp [Row3.mem])
        have hk' := hmx k (by simp [Row3.mem])
        have hbp : (p == x) = false := beq_false_of_ne hxp.symm
        have hbq : (q == x) = false := beq_false_of_ne hxq.symm
        have hm3 : ∀ u, (insRow3 x K).mem u = ((u == x) || K.mem u) := fun u => insRow3_mem hK hKc
        simp only [Row3.sub, hm3]
        -- Since `{i, j, k} = {x, p, q}` and `x, p, q` are distinct:
        rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl
        all_goals try omega
        · simp [hbp, hbq]
        · simp [hbp, hbq, Bool.and_comm]
        · simp [hbp, hbq, Bool.and_comm]
      rw [hs]
      by_cases hsub : (Row3.two p q).sub K = true
      · rw [ite_eq_left hsub, ite_eq_left hsub]
        have hxK : K.mem x = false := by
          cases K with
          | empty => simp [Row3.sub, Row3.mem] at hsub
          | one r => simp only [Row3.sub, Row3.mem, Bool.and_eq_true, beq_iff_eq] at hsub; omega
          | two r s =>
            simp only [Row3.sub, Row3.mem, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsub
            simp only [Row3.mem, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            obtain ⟨hrs, _⟩ := hK; omega
          | three _ _ _ => simp [Row3.card] at hKc
        have hp := pow17_mul_insRow3 (x := x) hK hKc
        rw [hxK] at hp; simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero] at hp
        have h1 : 17 * (v K * pow17 (3 - (insRow3 x K).card)) = v K * (17 * pow17 (3 - (insRow3 x K).card)) := by ac_rfl
        rw [h1, hp, Int.mul_comm]
      · rw [ite_eq_right hsub, ite_eq_right hsub, Int.mul_zero, Int.mul_zero]
    by_cases hix : i = x
    · subst hix; rw [ite_eq_left rfl]
      exact htriple_sub j k hjk (by omega) (by omega) (fun z => by simp [Row3.mem, Bool.or_assoc])
    · rw [ite_eq_right hix]
      by_cases hjx : j = x
      · subst hjx; rw [ite_eq_left rfl]
        exact htriple_sub i k (by omega) (by omega) (by omega)
          (fun z => by simp only [Row3.mem]; cases z == i <;> cases z == j <;> cases z == k <;> rfl)
      · rw [ite_eq_right hjx]
        by_cases hkx : k = x
        · subst hkx; rw [ite_eq_left rfl]
          exact htriple_sub i j hij (by omega) (by omega)
            (fun z => by simp only [Row3.mem]; cases z == i <;> cases z == j <;> cases z == k <;> rfl)
        · rw [ite_eq_right hkx]
          -- `x ∉ {i, j, k}`: impossible for `{i, j, k} ⊆ K ∪ {x}` since `|K| ≤ 2`!
          have hz : ∀ K, K.valid N → K.card ≤ 2 →
              17 * (v K * if (Row3.three i j k).sub (insRow3 x K) then pow17 (3 - (insRow3 x K).card) else 0) = 0 := by
            intro K hK hKc
            have hbi : (i == x) = false := beq_false_of_ne hix
            have hbj : (j == x) = false := beq_false_of_ne hjx
            have hbk : (k == x) = false := beq_false_of_ne hkx
            have hf : (Row3.three i j k).sub (insRow3 x K) = false := by
              simp only [Row3.sub, insRow3_mem hK hKc, hbi, hbj, hbk, Bool.false_or]
              cases K with
              | empty => rfl
              | one p => simp only [Row3.mem, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
              | two p q => simp only [Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
              | three _ _ _ => simp [Row3.card] at hKc
            rw [hf]; simp
          rw [sumRows2_congr hz]
          unfold sumRows2
          rw [sumRange_eq_zero (fun _ _ => rfl), sumPairs_eq_zero (fun _ _ _ _ => rfl)]; rfl

/-! ## Section 3. Exact Factor-17 Bernoulli Cancellation & 6-Stratum Diagonal Slack -/

/-- Exact Bernoulli diagonal energy `∑_{I ∈ Row3} bernDiag I I · Z(I)^2`. -/
def sumBern3 (N : Nat) (Z : Row3 → Int) : Int :=
  8 * (Z .empty * Z .empty)
  + 128 * sumRange N (fun i => Z (.one i) * Z (.one i))
  + 2048 * sumPairs N (fun i j => Z (.two i j) * Z (.two i j))
  + 32768 * sumTriples N (fun i j k => Z (.three i j k) * Z (.three i j k))

/-- Exact perturbation quadratic form `∑_{I, J ∈ Row3} Z(I) Z(J) deltaW N I J`. -/
def sumDelta3 (N : Nat) (Z : Row3 → Int) : Int :=
  sumRows3 N (fun I => sumRows3 N (fun J => Z I * Z J * deltaW N I J))

private theorem quadL3_muL3H4_split (N : Nat) (v : Row3 → Int) :
    quadL3 N (muL3H4 N) v = sumBern3 N (W3 N v) + sumDelta3 N (W3 N v) := by
  rw [quadL3_muL3H4_eq_centered]
  have hsplit : sumRows3 N (fun I => sumRows3 N (fun J =>
        W3 N v I * W3 N v J * (bernDiag I J + deltaW N I J))) =
      sumRows3 N (fun I => sumRows3 N (fun J => W3 N v I * W3 N v J * bernDiag I J))
      + sumDelta3 N (W3 N v) := by
    unfold sumDelta3
    rw [← sumRows3_add_fn]
    apply sumRows3_congr; intro I _
    rw [← sumRows3_add_fn]
    apply sumRows3_congr; intro J _
    exact Int.mul_add _ _ _
  rw [hsplit]
  congr 1
  -- Evaluate the diagonal `bernDiag` double sum:
  have hdiag : ∀ I, I.valid N →
      sumRows3 N (fun J => W3 N v I * W3 N v J * bernDiag I J) =
      bernDiag I I * (W3 N v I * W3 N v I) := by
    intro I hI
    have hpt : ∀ J, J.valid N →
        W3 N v I * W3 N v J * bernDiag I J =
        if J = I then bernDiag I I * (W3 N v I * W3 N v I) else 0 := by
      intro J _
      by_cases hJI : J = I
      · subst hJI; rw [ite_eq_left rfl]; exact Int.mul_comm _ _
      · rw [ite_eq_right hJI]; unfold bernDiag; rw [ite_eq_right (Ne.symm hJI), Int.mul_zero]
    rw [sumRows3_congr hpt]
    cases I with
    | empty =>
      unfold sumRows3; dsimp only
      rw [ite_eq_left rfl,
          sumRange_eq_zero (fun _ _ => ite_eq_right Row3.noConfusion),
          sumPairs_eq_zero (fun _ _ _ _ => ite_eq_right Row3.noConfusion),
          sumTriples_eq_zero (fun _ _ _ _ _ _ => ite_eq_right Row3.noConfusion)]; omega
    | one i =>
      unfold sumRows3; dsimp only
      rw [ite_eq_right Row3.noConfusion,
          sumPairs_eq_zero (fun _ _ _ _ => ite_eq_right Row3.noConfusion),
          sumTriples_eq_zero (fun _ _ _ _ _ _ => ite_eq_right Row3.noConfusion)]
      have hc : ∀ j, j < N →
          (if Row3.one j = Row3.one i then bernDiag (.one i) (.one i) * (W3 N v (.one i) * W3 N v (.one i)) else 0) =
          if j = i then bernDiag (.one i) (.one i) * (W3 N v (.one i) * W3 N v (.one i)) else 0 := by
        intro j _; by_cases h : j = i
        · subst h; simp
        · simp [h]
      rw [sumRange_congr hc, sumRange_single_val hI]; omega
    | two a b =>
      obtain ⟨hab, hb⟩ := hI
      unfold sumRows3; dsimp only
      rw [ite_eq_right Row3.noConfusion,
          sumRange_eq_zero (fun _ _ => ite_eq_right Row3.noConfusion),
          sumTriples_eq_zero (fun _ _ _ _ _ _ => ite_eq_right Row3.noConfusion)]
      have hc : ∀ p q, p < q → q < N →
          (if Row3.two p q = Row3.two a b then bernDiag (.two a b) (.two a b) * (W3 N v (.two a b) * W3 N v (.two a b)) else 0) =
          if p = a ∧ q = b then bernDiag (.two a b) (.two a b) * (W3 N v (.two a b) * W3 N v (.two a b)) else 0 := by
        intro p q _ _; by_cases h : p = a ∧ q = b
        · rw [h.1, h.2]; simp
        · have hne : Row3.two p q ≠ Row3.two a b := fun e => h (by cases e; exact ⟨rfl, rfl⟩)
          simp [h, hne]
      rw [sumPairs_congr hc, sumPairs_single hab hb]; omega
    | three a b c =>
      obtain ⟨hab, hbc, hc⟩ := hI
      unfold sumRows3; dsimp only
      rw [ite_eq_right Row3.noConfusion,
          sumRange_eq_zero (fun _ _ => ite_eq_right Row3.noConfusion),
          sumPairs_eq_zero (fun _ _ _ _ => ite_eq_right Row3.noConfusion)]
      have hcg : ∀ p q r, p < q → q < r → r < N →
          (if Row3.three p q r = Row3.three a b c then bernDiag (.three a b c) (.three a b c) * (W3 N v (.three a b c) * W3 N v (.three a b c)) else 0) =
          if p = a ∧ q = b ∧ r = c then bernDiag (.three a b c) (.three a b c) * (W3 N v (.three a b c) * W3 N v (.three a b c)) else 0 := by
        intro p q r _ _ _; by_cases h : p = a ∧ q = b ∧ r = c
        · rw [h.1, h.2.1, h.2.2]; simp
        · have hne : Row3.three p q r ≠ Row3.three a b c := fun e => h (by cases e; exact ⟨rfl, rfl, rfl⟩)
          simp [h, hne]
      rw [sumTriples_congr hcg, sumTriples_single hab hbc hc]; omega
  rw [sumRows3_congr hdiag]
  unfold sumRows3 sumBern3
  simp only [bernDiag, ↓reduceIte, sumRange_mul_left, sumPairs_mul_left, sumTriples_mul_left]

private theorem sumBern3_scale (N : Nat) (c : Int) (Z : Row3 → Int) :
    sumBern3 N (fun I => c * Z I) = (c * c) * sumBern3 N Z := by
  unfold sumBern3
  have hsq : ∀ x : Int, (c * x) * (c * x) = (c * c) * (x * x) := fun _ => by ac_rfl
  simp only [hsq, sumRange_mul_left, sumPairs_mul_left, sumTriples_mul_left]
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  have e1 : 8 * (c * c * (Z .empty * Z .empty)) = c * c * (8 * (Z .empty * Z .empty)) := by ac_rfl
  have e2 : 128 * (c * c * sumRange N (fun i => Z (.one i) * Z (.one i))) =
      c * c * (128 * sumRange N (fun i => Z (.one i) * Z (.one i))) := by ac_rfl
  have e3 : 2048 * (c * c * sumPairs N (fun i j => Z (.two i j) * Z (.two i j))) =
      c * c * (2048 * sumPairs N (fun i j => Z (.two i j) * Z (.two i j))) := by ac_rfl
  have e4 : 32768 * (c * c * sumTriples N (fun i j k => Z (.three i j k) * Z (.three i j k))) =
      c * c * (32768 * sumTriples N (fun i j k => Z (.three i j k) * Z (.three i j k))) := by ac_rfl
  rw [e1, e2, e3, e4]

private theorem sumDelta3_scale (N : Nat) (c : Int) (Z : Row3 → Int) :
    sumDelta3 N (fun I => c * Z I) = (c * c) * sumDelta3 N Z := by
  unfold sumDelta3
  rw [← sumRows3_mul_left]
  apply sumRows3_congr; intro I _
  rw [← sumRows3_mul_left]
  apply sumRows3_congr; intro J _; dsimp only; ac_rfl

private theorem sumBern3_congr {N : Nat} {Z1 Z2 : Row3 → Int}
    (h : ∀ I : Row3, I.valid N → Z1 I = Z2 I) :
    sumBern3 N Z1 = sumBern3 N Z2 := by
  unfold sumBern3
  rw [h .empty trivial,
      sumRange_congr (fun i hi => by rw [h (.one i) hi]),
      sumPairs_congr (fun i j hij hj => by rw [h (.two i j) ⟨hij, hj⟩]),
      sumTriples_congr (fun i j k hij hjk hk => by rw [h (.three i j k) ⟨hij, hjk, hk⟩])]

private theorem sumDelta3_congr {N : Nat} {Z1 Z2 : Row3 → Int}
    (h : ∀ I : Row3, I.valid N → Z1 I = Z2 I) :
    sumDelta3 N Z1 = sumDelta3 N Z2 := by
  unfold sumDelta3
  apply sumRows3_congr; intro I hI
  apply sumRows3_congr; intro J hJ
  rw [h I hI, h J hJ]

/-- **Exact Factor-17 Pairing Identity for `sumBern3 N (Zx x W)`:**
    Every `{I₀, I₀ ∪ {x}}` (`|I₀| ≤ 2`, `x ∉ I₀`) carries the exact same value of `Zx x W`,
    so `bernDiag I₀ + bernDiag (I₀ ∪ {x}) = 17 · bernDiag I₀`! -/
theorem sumBern3_Zx_eq {N x : Nat} (hx : x < N) (W : Row3 → Int) :
    sumBern3 N (Zx x W) =
      17 * (8 * ((W .empty + 16 * W (.one x)) * (W .empty + 16 * W (.one x)))
            + 128 * sumRange N (fun i => if i = x then 0 else
                  (W (.one i) + 16 * W (pairRow x i)) * (W (.one i) + 16 * W (pairRow x i)))
            + 2048 * sumPairs N (fun i j => if i = x ∨ j = x then 0 else
                  W (.two i j) * W (.two i j))) := by
  unfold sumBern3
  -- Split `sumRange`, `sumPairs`, and `sumTriples` at `x`!
  have h1 : sumRange N (fun i => Zx x W (.one i) * Zx x W (.one i)) =
      (W .empty + 16 * W (.one x)) * (W .empty + 16 * W (.one x))
      + sumRange N (fun i => if i = x then 0 else
          (W (.one i) + 16 * W (pairRow x i)) * (W (.one i) + 16 * W (pairRow x i))) := by
    rw [sumRange_split_one hx]
    simp only [Zx, ↓reduceIte]
    congr 1
    apply sumRange_congr; intro i _
    by_cases hix : i = x
    · simp [hix]
    · simp [hix]
  have h2 : sumPairs N (fun i j => Zx x W (.two i j) * Zx x W (.two i j)) =
      sumRange N (fun i => if i = x then 0 else
          (W (.one i) + 16 * W (pairRow x i)) * (W (.one i) + 16 * W (pairRow x i)))
      + sumPairs N (fun i j => if i = x ∨ j = x then 0 else W (.two i j) * W (.two i j)) := by
    rw [sumPairs_split_one hx]
    congr 1
    · apply sumRange_congr; intro i _
      by_cases hix : i = x
      · simp [hix]
      · by_cases hxi : x < i
        · simp [Zx, pairRow, hix, hxi]
        · simp [Zx, pairRow, hix, hxi]
    · apply sumPairs_congr; intro i j _ _
      by_cases hm : i = x ∨ j = x
      · simp [hm]
      · have hni : i ≠ x := fun e => hm (Or.inl e)
        have hnj : j ≠ x := fun e => hm (Or.inr e)
        simp [Zx, hni, hnj]
  have h3 : sumTriples N (fun i j k => Zx x W (.three i j k) * Zx x W (.three i j k)) =
      sumPairs N (fun i j => if i = x ∨ j = x then 0 else W (.two i j) * W (.two i j)) := by
    have hc : ∀ i j k, i < j → j < k → k < N →
        Zx x W (.three i j k) * Zx x W (.three i j k) =
        if i = x then W (.two j k) * W (.two j k)
        else if j = x then W (.two i k) * W (.two i k)
        else if k = x then W (.two i j) * W (.two i j) else 0 := by
      intro i j k _ _ _
      simp only [Zx]
      by_cases hi : i = x
      · simp [hi]
      · by_cases hj : j = x
        · simp [hi, hj]
        · by_cases hk : k = x <;> simp [hi, hj, hk]
    rw [sumTriples_congr hc, sumTriples_fix_x_pair hx (fun p q => W (.two p q) * W (.two p q))]
  rw [h1, h2, h3]
  simp only [Zx]
  omega

/-- Elementary Cauchy–Schwarz bounds for `(u + 16 v)^2`. -/
private theorem sq_add16_le_9_288 (u v : Int) :
    (u + 16 * v) * (u + 16 * v) ≤ 9 * (u * u) + 288 * (v * v) := by
  have h := sq_nonneg (2 * u - 4 * v)
  have e1 : (u + 16 * v) * (u + 16 * v) = u * u + 32 * (u * v) + 256 * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : u * (16 * v) = 16 * (u * v) := by ac_rfl
    have a2 : 16 * v * u = 16 * (u * v) := by ac_rfl
    have a3 : 16 * v * (16 * v) = (16 * 16) * (v * v) := by ac_rfl
    rw [a1, a2, a3]; omega
  have e2 : (2 * u - 4 * v) * (2 * u - 4 * v) = 4 * (u * u) - 16 * (u * v) + 16 * (v * v) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * u * (2 * u) = (2 * 2) * (u * u) := by ac_rfl
    have a2 : 2 * u * (4 * v) = (2 * 4) * (u * v) := by ac_rfl
    have a3 : 4 * v * (2 * u) = (4 * 2) * (u * v) := by ac_rfl
    have a4 : 4 * v * (4 * v) = (4 * 4) * (v * v) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  omega

private theorem sq_add16_le_5_320 (u v : Int) :
    (u + 16 * v) * (u + 16 * v) ≤ 5 * (u * u) + 320 * (v * v) := by
  have h := sq_nonneg (2 * u - 8 * v)
  have e1 : (u + 16 * v) * (u + 16 * v) = u * u + 32 * (u * v) + 256 * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : u * (16 * v) = 16 * (u * v) := by ac_rfl
    have a2 : 16 * v * u = 16 * (u * v) := by ac_rfl
    have a3 : 16 * v * (16 * v) = (16 * 16) * (v * v) := by ac_rfl
    rw [a1, a2, a3]; omega
  have e2 : (2 * u - 8 * v) * (2 * u - 8 * v) = 4 * (u * u) - 32 * (u * v) + 64 * (v * v) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * u * (2 * u) = (2 * 2) * (u * u) := by ac_rfl
    have a2 : 2 * u * (8 * v) = (2 * 8) * (u * v) := by ac_rfl
    have a3 : 8 * v * (2 * u) = (8 * 2) * (u * v) := by ac_rfl
    have a4 : 8 * v * (8 * v) = (8 * 8) * (v * v) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  omega

private theorem sq_add16_le_17_272 (u v : Int) :
    (u + 16 * v) * (u + 16 * v) ≤ 17 * (u * u) + 272 * (v * v) := by
  have h := sq_nonneg (4 * u - 4 * v)
  have e1 : (u + 16 * v) * (u + 16 * v) = u * u + 32 * (u * v) + 256 * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : u * (16 * v) = 16 * (u * v) := by ac_rfl
    have a2 : 16 * v * u = 16 * (u * v) := by ac_rfl
    have a3 : 16 * v * (16 * v) = (16 * 16) * (v * v) := by ac_rfl
    rw [a1, a2, a3]; omega
  have e2 : (4 * u - 4 * v) * (4 * u - 4 * v) = 16 * (u * u) - 32 * (u * v) + 16 * (v * v) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 4 * u * (4 * u) = (4 * 4) * (u * u) := by ac_rfl
    have a2 : 4 * u * (4 * v) = (4 * 4) * (u * v) := by ac_rfl
    have a3 : 4 * v * (4 * u) = (4 * 4) * (u * v) := by ac_rfl
    have a4 : 4 * v * (4 * v) = (4 * 4) * (v * v) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  omega

/-- The 6 vertex/pair strata of `W = W3 N (trunc2 v)` relative to `e = {a, b, c, d}`. -/
private def S0 (W : Row3 → Int) : Int := W .empty * W .empty

private def S1_in (a b c d : Nat) (W : Row3 → Int) : Int :=
  W (.one a) * W (.one a) + W (.one b) * W (.one b) + W (.one c) * W (.one c) + W (.one d) * W (.one d)

private def S1_out (N a b c d : Nat) (W : Row3 → Int) : Int :=
  sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (.one u) * W (.one u))

private def S2_in (a b c d : Nat) (W : Row3 → Int) : Int :=
  W (.two a b) * W (.two a b) + W (.two a c) * W (.two a c) + W (.two a d) * W (.two a d)
  + W (.two b c) * W (.two b c) + W (.two b d) * W (.two b d) + W (.two c d) * W (.two c d)

private def S2_mix (N a b c d : Nat) (W : Row3 → Int) : Int :=
  sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else
    W (pairRow a u) * W (pairRow a u) + W (pairRow b u) * W (pairRow b u)
    + W (pairRow c u) * W (pairRow c u) + W (pairRow d u) * W (pairRow d u))

private def S2_out (N a b c d : Nat) (W : Row3 → Int) : Int :=
  sumPairs N (fun u w =>
    if (u = a ∨ u = b ∨ u = c ∨ u = d) ∨ (w = a ∨ w = b ∨ w = c ∨ w = d) then 0
    else W (.two u w) * W (.two u w))

private theorem sumRange_split_four {N a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) (f : Nat → Int) :
    sumRange N f = f a + f b + f c + f d +
      sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else f u) := by
  have ha : a < N := by omega
  have hb : b < N := by omega
  have hc : c < N := by omega
  have hpt : ∀ u, u < N →
      f u = (if u = a then f a else 0) + (if u = b then f b else 0)
            + (if u = c then f c else 0) + (if u = d then f d else 0)
            + (if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else f u) := by
    intro u _
    by_cases h1 : u = a
    · subst h1; simp [show u ≠ b by omega, show u ≠ c by omega, show u ≠ d by omega]
    · by_cases h2 : u = b
      · subst h2; simp [h1, show u ≠ c by omega, show u ≠ d by omega]
      · by_cases h3 : u = c
        · subst h3; simp [h1, h2, show u ≠ d by omega]
        · by_cases h4 : u = d
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]
  rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_single_val ha, sumRange_single_val hb, sumRange_single_val hc, sumRange_single_val hd]

private theorem sumPairs_split_four {N a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) (W : Row3 → Int) :
    sumPairs N (fun i j => W (.two i j) * W (.two i j)) =
      S2_in a b c d W + S2_mix N a b c d W + S2_out N a b c d W := by
  have ha : a < N := by omega
  have hb : b < N := by omega
  have hc : c < N := by omega
  let sq := fun R => W R * W R
  -- Iterated 1-vertex peel via `sumPairs_split_one` (`a`, then `b`, then `c`, then `d`):
  rw [sumPairs_split_one ha]
  have peel_a : sumRange N (fun i => if i = a then 0 else if a < i then sq (.two a i) else sq (.two i a)) =
      sq (.two a b) + sq (.two a c) + sq (.two a d)
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow a u)) := by
    rw [sumRange_split_four hab hbc hcd hd]
    simp only [↓reduceIte, show b ≠ a by omega, show c ≠ a by omega, show d ≠ a by omega,
               hab, show a < c by omega, show a < d by omega, Int.zero_add]
    congr 1; apply sumRange_congr; intro u _
    by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
    · simp [hu]
    · have hna : u ≠ a := fun e => hu (Or.inl e)
      by_cases hlt : a < u <;> simp [hna, hlt, pairRow]
  have rest_a : sumPairs N (fun i j => if i = a ∨ j = a then 0 else sq (.two i j)) =
      sq (.two b c) + sq (.two b d)
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow b u))
      + sumPairs N (fun i j => if i = a ∨ j = a ∨ i = b ∨ j = b then 0 else sq (.two i j)) := by
    rw [sumPairs_split_one hb]
    have h1 : sumRange N (fun i => if i = b then 0 else
          if b < i then (if b = a ∨ i = a then 0 else sq (.two b i))
          else (if i = a ∨ b = a then 0 else sq (.two i b))) =
        sq (.two b c) + sq (.two b d)
        + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow b u)) := by
      rw [sumRange_split_four hab hbc hcd hd]
      simp only [↓reduceIte, show a ≠ b by omega, show b ≠ a by omega, show c ≠ a by omega, show c ≠ b by omega,
                 show d ≠ a by omega, show d ≠ b by omega, show ¬ b < a by omega, hbc, show b < d by omega,
                 false_or, or_false, Int.zero_add, Int.add_zero]
      congr 1; apply sumRange_congr; intro u _
      by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
      · simp [hu]
      · have hna : u ≠ a := fun e => hu (Or.inl e)
        have hnb : u ≠ b := fun e => hu (Or.inr (Or.inl e))
        by_cases hlt : b < u <;> simp [hna, hnb, hlt, pairRow]
    have h2 : sumPairs N (fun i j => if i = b ∨ j = b then 0 else if i = a ∨ j = a then 0 else sq (.two i j)) =
        sumPairs N (fun i j => if i = a ∨ j = a ∨ i = b ∨ j = b then 0 else sq (.two i j)) := by
      apply sumPairs_congr; intro i j _ _
      by_cases h1' : i = a ∨ j = a <;> by_cases h2' : i = b ∨ j = b <;> simp [h1', h2']
    rw [h1, h2]
  have rest_ab : sumPairs N (fun i j => if i = a ∨ j = a ∨ i = b ∨ j = b then 0 else sq (.two i j)) =
      sq (.two c d)
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow c u))
      + sumPairs N (fun i j => if i = a ∨ j = a ∨ i = b ∨ j = b ∨ i = c ∨ j = c then 0 else sq (.two i j)) := by
    rw [sumPairs_split_one hc]
    have h1 : sumRange N (fun i => if i = c then 0 else
          if c < i then (if c = a ∨ i = a ∨ c = b ∨ i = b then 0 else sq (.two c i))
          else (if i = a ∨ c = a ∨ i = b ∨ c = b then 0 else sq (.two i c))) =
        sq (.two c d)
        + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow c u)) := by
      rw [sumRange_split_four hab hbc hcd hd]
      simp only [↓reduceIte, show a ≠ b by omega, show b ≠ a by omega, show a ≠ c by omega, show b ≠ c by omega,
                 show c ≠ a by omega, show c ≠ b by omega, show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega,
                 show ¬ c < a by omega, show ¬ c < b by omega, hcd,
                 or_true, false_or, or_false, Int.zero_add, Int.add_zero]
      congr 1; apply sumRange_congr; intro u _
      by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
      · simp [hu]
      · have hna : u ≠ a := fun e => hu (Or.inl e)
        have hnb : u ≠ b := fun e => hu (Or.inr (Or.inl e))
        have hnc : u ≠ c := fun e => hu (Or.inr (Or.inr (Or.inl e)))
        by_cases hlt : c < u <;> simp [hna, hnb, hnc, hlt, pairRow]
    have h2 : sumPairs N (fun i j => if i = c ∨ j = c then 0 else if i = a ∨ j = a ∨ i = b ∨ j = b then 0 else sq (.two i j)) =
        sumPairs N (fun i j => if i = a ∨ j = a ∨ i = b ∨ j = b ∨ i = c ∨ j = c then 0 else sq (.two i j)) := by
      apply sumPairs_congr; intro i j _ _
      by_cases h1' : i = a ∨ j = a ∨ i = b ∨ j = b <;> by_cases h2' : i = c ∨ j = c <;> simp [h1', h2']
    rw [h1, h2]
  have rest_abc : sumPairs N (fun i j => if i = a ∨ j = a ∨ i = b ∨ j = b ∨ i = c ∨ j = c then 0 else sq (.two i j)) =
      sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow d u))
      + S2_out N a b c d W := by
    rw [sumPairs_split_one hd]
    have h1 : sumRange N (fun i => if i = d then 0 else
          if d < i then (if d = a ∨ i = a ∨ d = b ∨ i = b ∨ d = c ∨ i = c then 0 else sq (.two d i))
          else (if i = a ∨ d = a ∨ i = b ∨ d = b ∨ i = c ∨ d = c then 0 else sq (.two i d))) =
        sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow d u)) := by
      apply sumRange_congr; intro u _
      by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
      · rcases hu with rfl | rfl | rfl | rfl
        · simp [show u ≠ d by omega, show ¬ d < u by omega]
        · simp [show u ≠ d by omega, show ¬ d < u by omega]
        · simp [show u ≠ d by omega, show ¬ d < u by omega]
        · simp
      · have hna : u ≠ a := fun e => hu (Or.inl e)
        have hnb : u ≠ b := fun e => hu (Or.inr (Or.inl e))
        have hnc : u ≠ c := fun e => hu (Or.inr (Or.inr (Or.inl e)))
        have hnd : u ≠ d := fun e => hu (Or.inr (Or.inr (Or.inr e)))
        by_cases hlt : d < u <;> simp [hna, hnb, hnc, hnd, show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega, hlt, pairRow]
    have h2 : sumPairs N (fun i j => if i = d ∨ j = d then 0 else if i = a ∨ j = a ∨ i = b ∨ j = b ∨ i = c ∨ j = c then 0 else sq (.two i j)) =
        S2_out N a b c d W := by
      unfold S2_out; apply sumPairs_congr; intro i j _ _
      by_cases h1' : i = a ∨ i = b ∨ i = c ∨ i = d <;> by_cases h2' : j = a ∨ j = b ∨ j = c ∨ j = d
      · rcases h1' with rfl | rfl | rfl | rfl <;> simp
      · rcases h1' with rfl | rfl | rfl | rfl <;> simp
      · rcases h2' with rfl | rfl | rfl | rfl <;> simp
      · have hia : i ≠ a := fun e => h1' (Or.inl e)
        have hib : i ≠ b := fun e => h1' (Or.inr (Or.inl e))
        have hic : i ≠ c := fun e => h1' (Or.inr (Or.inr (Or.inl e)))
        have hid : i ≠ d := fun e => h1' (Or.inr (Or.inr (Or.inr e)))
        have hja : j ≠ a := fun e => h2' (Or.inl e)
        have hjb : j ≠ b := fun e => h2' (Or.inr (Or.inl e))
        have hjc : j ≠ c := fun e => h2' (Or.inr (Or.inr (Or.inl e)))
        have hjd : j ≠ d := fun e => h2' (Or.inr (Or.inr (Or.inr e)))
        simp [hia, hib, hic, hid, hja, hjb, hjc, hjd, sq]
    rw [h1, h2]
  have hmix_sum :
      sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow a u))
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow b u))
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow c u))
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else sq (pairRow d u)) =
      S2_mix N a b c d W := by
    unfold S2_mix
    rw [← sumRange_add_fn, ← sumRange_add_fn, ← sumRange_add_fn]
    apply sumRange_congr; intro u _; by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d <;> simp [hu, sq]
  rw [peel_a, rest_a, rest_ab, rest_abc]
  unfold S2_in; dsimp only [sq] at *; omega

/-- Exact identity for the sum of `sumPairs (if x ∉ {i,j})` over `x ∈ {a, b, c, d}`! -/
private theorem sum_off_pairs_four {N a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) (W : Row3 → Int) :
    sumPairs N (fun i j => if i = a ∨ j = a then 0 else W (.two i j) * W (.two i j))
    + sumPairs N (fun i j => if i = b ∨ j = b then 0 else W (.two i j) * W (.two i j))
    + sumPairs N (fun i j => if i = c ∨ j = c then 0 else W (.two i j) * W (.two i j))
    + sumPairs N (fun i j => if i = d ∨ j = d then 0 else W (.two i j) * W (.two i j)) =
      2 * S2_in a b c d W + 3 * S2_mix N a b c d W + 4 * S2_out N a b c d W := by
  have ha : a < N := by omega
  have hb : b < N := by omega
  have hc : c < N := by omega
  -- For each `x ∈ e`, `sumPairs (x ∉ {i,j}) = sumPairs all - sumRange (i ≠ x) sq(pairRow x i)`!
  have hsub : ∀ x : Nat, x < N →
      sumPairs N (fun i j => if i = x ∨ j = x then 0 else W (.two i j) * W (.two i j)) =
      sumPairs N (fun i j => W (.two i j) * W (.two i j))
      - sumRange N (fun i => if i = x then 0 else W (pairRow x i) * W (pairRow x i)) := by
    intro x hx
    have h := sumPairs_split_one hx (fun i j => W (.two i j) * W (.two i j))
    have hc' : sumRange N (fun i => if i = x then 0 else if x < i then W (.two x i) * W (.two x i) else W (.two i x) * W (.two i x)) =
        sumRange N (fun i => if i = x then 0 else W (pairRow x i) * W (pairRow x i)) := by
      apply sumRange_congr; intro i _; by_cases hix : i = x
      · simp [hix]
      · by_cases hxi : x < i <;> simp [pairRow, hix, hxi]
    rw [hc'] at h; omega
  rw [hsub a ha, hsub b hb, hsub c hc, hsub d hd, sumPairs_split_four hab hbc hcd hd W]
  -- Split each `sumRange (i ≠ x) sq(pairRow x i)` over `{a, b, c, d}` + outside:
  have hs_a : sumRange N (fun i => if i = a then 0 else W (pairRow a i) * W (pairRow a i)) =
      W (.two a b) * W (.two a b) + W (.two a c) * W (.two a c) + W (.two a d) * W (.two a d)
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (pairRow a u) * W (pairRow a u)) := by
    rw [sumRange_split_four hab hbc hcd hd]
    simp only [↓reduceIte, show b ≠ a by omega, show c ≠ a by omega, show d ≠ a by omega,
               pairRow, hab, show a < c by omega, show a < d by omega, Int.zero_add]
    congr 1; apply sumRange_congr; intro u _
    by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
    · simp [hu]
    · have hna : u ≠ a := fun e => hu (Or.inl e)
      simp [hna]
  have hs_b : sumRange N (fun i => if i = b then 0 else W (pairRow b i) * W (pairRow b i)) =
      W (.two a b) * W (.two a b) + W (.two b c) * W (.two b c) + W (.two b d) * W (.two b d)
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (pairRow b u) * W (pairRow b u)) := by
    rw [sumRange_split_four hab hbc hcd hd]
    simp only [↓reduceIte, show a ≠ b by omega, show c ≠ b by omega, show d ≠ b by omega,
               pairRow, show ¬ b < a by omega, hbc, show b < d by omega, Int.add_zero]
    congr 1; apply sumRange_congr; intro u _
    by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
    · simp [hu]
    · have hnb : u ≠ b := fun e => hu (Or.inr (Or.inl e))
      simp [hnb]
  have hs_c : sumRange N (fun i => if i = c then 0 else W (pairRow c i) * W (pairRow c i)) =
      W (.two a c) * W (.two a c) + W (.two b c) * W (.two b c) + W (.two c d) * W (.two c d)
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (pairRow c u) * W (pairRow c u)) := by
    rw [sumRange_split_four hab hbc hcd hd]
    simp only [↓reduceIte, show a ≠ c by omega, show b ≠ c by omega, show d ≠ c by omega,
               pairRow, show ¬ c < a by omega, show ¬ c < b by omega, hcd, Int.add_zero]
    congr 1; apply sumRange_congr; intro u _
    by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
    · simp [hu]
    · have hnc : u ≠ c := fun e => hu (Or.inr (Or.inr (Or.inl e)))
      simp [hnc]
  have hs_d : sumRange N (fun i => if i = d then 0 else W (pairRow d i) * W (pairRow d i)) =
      W (.two a d) * W (.two a d) + W (.two b d) * W (.two b d) + W (.two c d) * W (.two c d)
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (pairRow d u) * W (pairRow d u)) := by
    rw [sumRange_split_four hab hbc hcd hd]
    simp only [↓reduceIte, show a ≠ d by omega, show b ≠ d by omega, show c ≠ d by omega,
               pairRow, show ¬ d < a by omega, show ¬ d < b by omega, show ¬ d < c by omega, Int.add_zero]
    congr 1; apply sumRange_congr; intro u _
    by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
    · simp [hu]
    · have hnd : u ≠ d := fun e => hu (Or.inr (Or.inr (Or.inr e)))
      simp [hnd]
  rw [hs_a, hs_b, hs_c, hs_d]
  have hmix :
      sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (pairRow a u) * W (pairRow a u))
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (pairRow b u) * W (pairRow b u))
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (pairRow c u) * W (pairRow c u))
      + sumRange N (fun u => if u = a ∨ u = b ∨ u = c ∨ u = d then 0 else W (pairRow d u) * W (pairRow d u)) =
      S2_mix N a b c d W := by
    unfold S2_mix
    rw [← sumRange_add_fn, ← sumRange_add_fn, ← sumRange_add_fn]
    apply sumRange_congr; intro u _; by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d <;> simp [hu]
  unfold S2_in at *; omega

/-- Exact sum of `(W_i + 16 W_{x,i})^2` over `x ∈ e, i ≠ x` bounded by linear combination of strata! -/
private theorem sum_cross16_four_le {N a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N)
    (W : Row3 → Int) (A B : Int)
    (hsq : ∀ u v : Int, (u + 16 * v) * (u + 16 * v) ≤ A * (u * u) + B * (v * v)) :
    sumRange N (fun i => if i = a then 0 else (W (.one i) + 16 * W (pairRow a i)) * (W (.one i) + 16 * W (pairRow a i)))
    + sumRange N (fun i => if i = b then 0 else (W (.one i) + 16 * W (pairRow b i)) * (W (.one i) + 16 * W (pairRow b i)))
    + sumRange N (fun i => if i = c then 0 else (W (.one i) + 16 * W (pairRow c i)) * (W (.one i) + 16 * W (pairRow c i)))
    + sumRange N (fun i => if i = d then 0 else (W (.one i) + 16 * W (pairRow d i)) * (W (.one i) + 16 * W (pairRow d i))) ≤
      3 * A * S1_in a b c d W + 4 * A * S1_out N a b c d W
      + 2 * B * S2_in a b c d W + B * S2_mix N a b c d W := by
  have h1 : ∀ x : Nat,
      sumRange N (fun i => if i = x then 0 else (W (.one i) + 16 * W (pairRow x i)) * (W (.one i) + 16 * W (pairRow x i))) ≤
      A * sumRange N (fun i => if i = x then 0 else W (.one i) * W (.one i))
      + B * sumRange N (fun i => if i = x then 0 else W (pairRow x i) * W (pairRow x i)) := by
    intro x
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add_fn]
    apply sumRange_le; intro i _
    by_cases hix : i = x
    · simp [hix]
    · simp only [hix, ↓reduceIte]; exact hsq _ _
  have ha1 := h1 a; have hb1 := h1 b; have hc1 := h1 c; have hd1 := h1 d
  -- Evaluate the sum of `sumRange (i ≠ x) W(.one i)^2` over `x ∈ e`:
  have hS1 :
      sumRange N (fun i => if i = a then 0 else W (.one i) * W (.one i))
      + sumRange N (fun i => if i = b then 0 else W (.one i) * W (.one i))
      + sumRange N (fun i => if i = c then 0 else W (.one i) * W (.one i))
      + sumRange N (fun i => if i = d then 0 else W (.one i) * W (.one i)) =
      3 * S1_in a b c d W + 4 * S1_out N a b c d W := by
    have hsplit : ∀ x : Nat, x < N →
        sumRange N (fun i => if i = x then 0 else W (.one i) * W (.one i)) =
        sumRange N (fun i => W (.one i) * W (.one i)) - W (.one x) * W (.one x) := by
      intro x hx; have := sumRange_split_one hx (fun i => W (.one i) * W (.one i)); omega
    rw [hsplit a (by omega), hsplit b (by omega), hsplit c (by omega), hsplit d hd,
        sumRange_split_four hab hbc hcd hd (fun i => W (.one i) * W (.one i))]
    unfold S1_in S1_out; omega
  -- Evaluate the sum of `sumRange (i ≠ x) W(pairRow x i)^2` over `x ∈ e`:
  have hS2 :
      sumRange N (fun i => if i = a then 0 else W (pairRow a i) * W (pairRow a i))
      + sumRange N (fun i => if i = b then 0 else W (pairRow b i) * W (pairRow b i))
      + sumRange N (fun i => if i = c then 0 else W (pairRow c i) * W (pairRow c i))
      + sumRange N (fun i => if i = d then 0 else W (pairRow d i) * W (pairRow d i)) =
      2 * S2_in a b c d W + S2_mix N a b c d W := by
    have hsub : ∀ x : Nat, x < N →
        sumRange N (fun i => if i = x then 0 else W (pairRow x i) * W (pairRow x i)) =
        sumPairs N (fun i j => W (.two i j) * W (.two i j))
        - sumPairs N (fun i j => if i = x ∨ j = x then 0 else W (.two i j) * W (.two i j)) := by
      intro x hx
      have h := sumPairs_split_one hx (fun i j => W (.two i j) * W (.two i j))
      have hc' : sumRange N (fun i => if i = x then 0 else if x < i then W (.two x i) * W (.two x i) else W (.two i x) * W (.two i x)) =
          sumRange N (fun i => if i = x then 0 else W (pairRow x i) * W (pairRow x i)) := by
        apply sumRange_congr; intro i _; by_cases hix : i = x
        · simp [hix]
        · by_cases hxi : x < i <;> simp [pairRow, hix, hxi]
      rw [hc'] at h; omega
    rw [hsub a (by omega), hsub b (by omega), hsub c (by omega), hsub d hd]
    have h4 := sum_off_pairs_four hab hbc hcd hd W
    have hall := sumPairs_split_four hab hbc hcd hd W
    omega
  have hm1 : A * (3 * S1_in a b c d W + 4 * S1_out N a b c d W) =
      3 * A * S1_in a b c d W + 4 * A * S1_out N a b c d W := by
    rw [Int.mul_add]; have e1 : A * (3 * S1_in a b c d W) = 3 * A * S1_in a b c d W := by ac_rfl
    have e2 : A * (4 * S1_out N a b c d W) = 4 * A * S1_out N a b c d W := by ac_rfl
    rw [e1, e2]
  have hm2 : B * (2 * S2_in a b c d W + S2_mix N a b c d W) =
      2 * B * S2_in a b c d W + B * S2_mix N a b c d W := by
    rw [Int.mul_add]; have e1 : B * (2 * S2_in a b c d W) = 2 * B * S2_in a b c d W := by ac_rfl
    rw [e1]
  have hsum : A * (sumRange N (fun i => if i = a then 0 else W (.one i) * W (.one i))
        + sumRange N (fun i => if i = b then 0 else W (.one i) * W (.one i))
        + sumRange N (fun i => if i = c then 0 else W (.one i) * W (.one i))
        + sumRange N (fun i => if i = d then 0 else W (.one i) * W (.one i)))
      + B * (sumRange N (fun i => if i = a then 0 else W (pairRow a i) * W (pairRow a i))
        + sumRange N (fun i => if i = b then 0 else W (pairRow b i) * W (pairRow b i))
        + sumRange N (fun i => if i = c then 0 else W (pairRow c i) * W (pairRow c i))
        + sumRange N (fun i => if i = d then 0 else W (pairRow d i) * W (pairRow d i))) =
      3 * A * S1_in a b c d W + 4 * A * S1_out N a b c d W + 2 * B * S2_in a b c d W + B * S2_mix N a b c d W := by
    rw [hS1, hS2, hm1, hm2]; omega
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add] at hsum
  omega

/-- **Exact Bernoulli Part Lower Bound (All `N`, All 4-Tuples `a < b < c < d < N`):**
    `3 · 289 · sumBern3(W) - ∑_{x ∈ e} sumBern3(Zx x W)` exceeds the 6-stratum diagonal slack! -/
theorem bernDiff_ge_slack {N a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) (W : Row3 → Int)
    (hW3 : ∀ i j k, i < j → j < k → k < N → W (.three i j k) = 0) :
    2040 * S0 W + 39168 * S1_in a b c d W + 67456 * S1_out N a b c d W
    + 313344 * S2_in a b c d W + 974848 * S2_mix N a b c d W + 1636352 * S2_out N a b c d W ≤
      3 * 289 * sumBern3 N W
      - sumBern3 N (Zx a W) - sumBern3 N (Zx b W) - sumBern3 N (Zx c W) - sumBern3 N (Zx d W) := by
  have ha : a < N := by omega
  have hb : b < N := by omega
  have hc : c < N := by omega
  rw [sumBern3_Zx_eq ha, sumBern3_Zx_eq hb, sumBern3_Zx_eq hc, sumBern3_Zx_eq hd]
  have hW_eval : sumBern3 N W =
      8 * S0 W + 128 * (S1_in a b c d W + S1_out N a b c d W)
      + 2048 * (S2_in a b c d W + S2_mix N a b c d W + S2_out N a b c d W) := by
    unfold sumBern3 S0 S1_in S1_out
    rw [sumRange_split_four hab hbc hcd hd (fun i => W (.one i) * W (.one i)),
        sumPairs_split_four hab hbc hcd hd W,
        sumTriples_eq_zero (fun i j k hij hjk hk => by rw [hW3 i j k hij hjk hk]; rfl)]
    omega
  have h0a := sq_add16_le_9_288 (W .empty) (W (.one a))
  have h0b := sq_add16_le_9_288 (W .empty) (W (.one b))
  have h0c := sq_add16_le_9_288 (W .empty) (W (.one c))
  have h0d := sq_add16_le_9_288 (W .empty) (W (.one d))
  have hcross := sum_cross16_four_le hab hbc hcd hd W 5 320 sq_add16_le_5_320
  have hoff := sum_off_pairs_four hab hbc hcd hd W
  rw [hW_eval]
  unfold S0 S1_in at hcross ⊢
  omega

/-! ## Section 4. Universal `N`-Independent Perturbation Bounds (Reusing `Lasserre3H4RowSums`) -/

private theorem amgm_16 (c x y : Int) :
    -(absInt c * (x * x) + 256 * absInt c * (y * y)) ≤ 32 * (x * y * c) := by
  unfold absInt
  by_cases hc : 0 ≤ c
  · rw [ite_eq_left hc]
    have hsq : 0 ≤ c * ((x + 16 * y) * (x + 16 * y)) := Int.mul_nonneg hc (sq_nonneg _)
    have hexp : (x + 16 * y) * (x + 16 * y) = x * x + 32 * (x * y) + 256 * (y * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : x * (16 * y) = 16 * (x * y) := by ac_rfl
      have a2 : 16 * y * x = 16 * (x * y) := by ac_rfl
      have a3 : 16 * y * (16 * y) = (16 * 16) * (y * y) := by ac_rfl
      rw [a1, a2, a3]; omega
    rw [hexp, Int.mul_add, Int.mul_add] at hsq
    have h1 : c * (32 * (x * y)) = 32 * (x * y * c) := by ac_rfl
    have h2 : c * (256 * (y * y)) = 256 * c * (y * y) := by ac_rfl
    omega
  · rw [ite_eq_right hc]
    have hnc : 0 ≤ -c := by omega
    have hsq : 0 ≤ (-c) * ((x - 16 * y) * (x - 16 * y)) := Int.mul_nonneg hnc (sq_nonneg _)
    have hexp : (x - 16 * y) * (x - 16 * y) = x * x - 32 * (x * y) + 256 * (y * y) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : x * (16 * y) = 16 * (x * y) := by ac_rfl
      have a2 : 16 * y * x = 16 * (x * y) := by ac_rfl
      have a3 : 16 * y * (16 * y) = (16 * 16) * (y * y) := by ac_rfl
      rw [a1, a2, a3]; omega
    rw [hexp, Int.mul_add, Int.mul_sub] at hsq
    have h1 : (-c) * (32 * (x * y)) = -(32 * (x * y * c)) := by
      rw [Int.neg_mul]; congr 1; ac_rfl
    have h2 : (-c) * (256 * (y * y)) = 256 * (-c) * (y * y) := by ac_rfl
    omega

/-- Upper-bound variants of AM-GM (`+2 x y c ≤ ...`, `+8 x y c ≤ ...`, `+32 x y c ≤ ...`). -/
private theorem amgm_sym_upper (c x y : Int) :
    2 * (x * y * c) ≤ absInt c * (x * x) + absInt c * (y * y) := by
  have h := amgm_sym (-c) x y
  rw [absInt_neg] at h
  have hn : 2 * (x * y * -c) = -(2 * (x * y * c)) := by rw [Int.mul_neg]; omega
  omega

private theorem amgm_4_upper (c x y : Int) :
    8 * (x * y * c) ≤ absInt c * (x * x) + 16 * absInt c * (y * y) := by
  have h := amgm_4 (-c) x y
  rw [absInt_neg] at h
  have hn : 8 * (x * y * -c) = -(8 * (x * y * c)) := by rw [Int.mul_neg]; omega
  omega

private theorem amgm_16_upper (c x y : Int) :
    32 * (x * y * c) ≤ absInt c * (x * x) + 256 * absInt c * (y * y) := by
  have h := amgm_16 (-c) x y
  rw [absInt_neg] at h
  have hn : 32 * (x * y * -c) = -(32 * (x * y * c)) := by rw [Int.mul_neg]; omega
  omega

/-- Exact block expansion of `sumDelta3 N Z` (zeroing all `|I ∪ J| ≤ 3` blocks). -/
private theorem sumDelta3_block_split (N : Nat) (Z : Row3 → Int) :
    sumDelta3 N Z =
      2 * sumRange N (fun i => sumTriples N (fun a b c =>
            Z (.one i) * Z (.three a b c) * deltaW N (.one i) (.three a b c)))
      + sumPairs N (fun a b => sumPairs N (fun c d =>
            Z (.two a b) * Z (.two c d) * deltaW N (.two a b) (.two c d)))
      + 2 * sumPairs N (fun a b => sumTriples N (fun x y z =>
            Z (.two a b) * Z (.three x y z) * deltaW N (.two a b) (.three x y z)))
      + sumTriples N (fun a b c => sumTriples N (fun x y z =>
            Z (.three a b c) * Z (.three x y z) * deltaW N (.three a b c) (.three x y z))) := by
  have hz_le3 : ∀ I J : Row3, I.valid N → J.valid N → I.card + J.card ≤ 3 → deltaW N I J = 0 := by
    intro I J hI hJ hsum
    unfold deltaW
    have hlen : (unionRow3 I J).length ≤ 3 := by
      have h1 := length_unionSorted_add_inter I.toList J.toList (strictlySorted_row3_toList hI) (strictlySorted_row3_toList hJ)
      have hIc : I.toList.length = I.card := by cases I <;> rfl
      have hJc : J.toList.length = J.card := by cases J <;> rfl
      unfold unionRow3; omega
    exact chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => fPert_len_le_3 N (by omega))
  unfold sumDelta3 sumRows3; dsimp only
  have hE : Z .empty * Z .empty * deltaW N .empty .empty
      + sumRange N (fun i => Z .empty * Z (.one i) * deltaW N .empty (.one i))
      + sumPairs N (fun a b => Z .empty * Z (.two a b) * deltaW N .empty (.two a b))
      + sumTriples N (fun a b c => Z .empty * Z (.three a b c) * deltaW N .empty (.three a b c)) = 0 := by
    rw [hz_le3 .empty .empty trivial trivial (by simp [Row3.card]), Int.mul_zero,
        sumRange_eq_zero (fun i hi => by rw [hz_le3 .empty (.one i) trivial hi (by simp [Row3.card]), Int.mul_zero]),
        sumPairs_eq_zero (fun a b hab hb => by rw [hz_le3 .empty (.two a b) trivial ⟨hab, hb⟩ (by simp [Row3.card]), Int.mul_zero]),
        sumTriples_eq_zero (fun a b c hab hbc hc => by rw [hz_le3 .empty (.three a b c) trivial ⟨hab, hbc, hc⟩ (by simp [Row3.card]), Int.mul_zero])]; rfl
  have h1 : sumRange N (fun i =>
      Z (.one i) * Z .empty * deltaW N (.one i) .empty
      + sumRange N (fun j => Z (.one i) * Z (.one j) * deltaW N (.one i) (.one j))
      + sumPairs N (fun a b => Z (.one i) * Z (.two a b) * deltaW N (.one i) (.two a b))
      + sumTriples N (fun a b c => Z (.one i) * Z (.three a b c) * deltaW N (.one i) (.three a b c))) =
      sumRange N (fun i => sumTriples N (fun a b c => Z (.one i) * Z (.three a b c) * deltaW N (.one i) (.three a b c))) := by
    apply sumRange_congr; intro i hi
    rw [hz_le3 (.one i) .empty hi trivial (by simp [Row3.card]), Int.mul_zero,
        sumRange_eq_zero (fun j hj => by rw [hz_le3 (.one i) (.one j) hi hj (by simp [Row3.card]), Int.mul_zero]),
        sumPairs_eq_zero (fun a b hab hb => by rw [hz_le3 (.one i) (.two a b) hi ⟨hab, hb⟩ (by simp [Row3.card]), Int.mul_zero])]; omega
  have h2 : sumPairs N (fun a b =>
      Z (.two a b) * Z .empty * deltaW N (.two a b) .empty
      + sumRange N (fun i => Z (.two a b) * Z (.one i) * deltaW N (.two a b) (.one i))
      + sumPairs N (fun c d => Z (.two a b) * Z (.two c d) * deltaW N (.two a b) (.two c d))
      + sumTriples N (fun x y z => Z (.two a b) * Z (.three x y z) * deltaW N (.two a b) (.three x y z))) =
      sumPairs N (fun a b => sumPairs N (fun c d => Z (.two a b) * Z (.two c d) * deltaW N (.two a b) (.two c d)))
      + sumPairs N (fun a b => sumTriples N (fun x y z => Z (.two a b) * Z (.three x y z) * deltaW N (.two a b) (.three x y z))) := by
    rw [← sumPairs_add_fn]
    apply sumPairs_congr; intro a b hab hb
    rw [hz_le3 (.two a b) .empty ⟨hab, hb⟩ trivial (by simp [Row3.card]), Int.mul_zero,
        sumRange_eq_zero (fun i hi => by rw [hz_le3 (.two a b) (.one i) ⟨hab, hb⟩ hi (by simp [Row3.card]), Int.mul_zero])]; omega
  have h3 : sumTriples N (fun a b c =>
      Z (.three a b c) * Z .empty * deltaW N (.three a b c) .empty
      + sumRange N (fun i => Z (.three a b c) * Z (.one i) * deltaW N (.three a b c) (.one i))
      + sumPairs N (fun p q => Z (.three a b c) * Z (.two p q) * deltaW N (.three a b c) (.two p q))
      + sumTriples N (fun x y z => Z (.three a b c) * Z (.three x y z) * deltaW N (.three a b c) (.three x y z))) =
      sumRange N (fun i => sumTriples N (fun a b c => Z (.one i) * Z (.three a b c) * deltaW N (.one i) (.three a b c)))
      + sumPairs N (fun p q => sumTriples N (fun a b c => Z (.two p q) * Z (.three a b c) * deltaW N (.two p q) (.three a b c)))
      + sumTriples N (fun a b c => sumTriples N (fun x y z => Z (.three a b c) * Z (.three x y z) * deltaW N (.three a b c) (.three x y z))) := by
    have hpt : ∀ a b c, a < b → b < c → c < N →
        Z (.three a b c) * Z .empty * deltaW N (.three a b c) .empty
        + sumRange N (fun i => Z (.three a b c) * Z (.one i) * deltaW N (.three a b c) (.one i))
        + sumPairs N (fun p q => Z (.three a b c) * Z (.two p q) * deltaW N (.three a b c) (.two p q))
        + sumTriples N (fun x y z => Z (.three a b c) * Z (.three x y z) * deltaW N (.three a b c) (.three x y z)) =
        sumRange N (fun i => Z (.one i) * Z (.three a b c) * deltaW N (.one i) (.three a b c))
        + sumPairs N (fun p q => Z (.two p q) * Z (.three a b c) * deltaW N (.two p q) (.three a b c))
        + sumTriples N (fun x y z => Z (.three a b c) * Z (.three x y z) * deltaW N (.three a b c) (.three x y z)) := by
      intro a b c hab hbc hc
      rw [hz_le3 (.three a b c) .empty ⟨hab, hbc, hc⟩ trivial (by simp [Row3.card]), Int.mul_zero, Int.zero_add]
      have s1 : sumRange N (fun i => Z (.three a b c) * Z (.one i) * deltaW N (.three a b c) (.one i)) =
          sumRange N (fun i => Z (.one i) * Z (.three a b c) * deltaW N (.one i) (.three a b c)) := by
        apply sumRange_congr; intro i hi
        rw [deltaW_symm (show (Row3.three a b c).valid N from ⟨hab, hbc, hc⟩) (show (Row3.one i).valid N from hi)]
        ac_rfl
      have s2 : sumPairs N (fun p q => Z (.three a b c) * Z (.two p q) * deltaW N (.three a b c) (.two p q)) =
          sumPairs N (fun p q => Z (.two p q) * Z (.three a b c) * deltaW N (.two p q) (.three a b c)) := by
        apply sumPairs_congr; intro p q hpq hq
        rw [deltaW_symm (show (Row3.three a b c).valid N from ⟨hab, hbc, hc⟩) (show (Row3.two p q).valid N from ⟨hpq, hq⟩)]
        ac_rfl
      rw [s1, s2]
    rw [sumTriples_congr hpt, sumTriples_add_fn, sumTriples_add_fn,
        sumTriples_swap_sumRange, sumTriples_swap_sumPairs]
  rw [hE, h1, h2, h3]; omega

/-- Universal `(1, 3)` row-sum bound for triples containing fixed vertex `x`: at most `6 * 8 = 48`! -/
private theorem rowSum_13_fix_x_le_48 (N x i : Nat) :
    sumTriples N (fun a b c =>
      if a = x ∨ b = x ∨ c = x then absInt (deltaW N (.one i) (.three a b c)) else 0) ≤ 48 := by
  have hpt : ∀ a b c, a < b → b < c → c < N →
      (if a = x ∨ b = x ∨ c = x then absInt (deltaW N (.one i) (.three a b c)) else 0) ≤
      8 * ((if a = x then bInt (is4AP22U x i b c = true) else 0)
           + (if b = x then bInt (is4AP22U x i a c = true) else 0)
           + (if c = x then bInt (is4AP22U x i a b = true) else 0)) := by
    intro a b c hab hbc _
    have hnn1 : 0 ≤ (if a = x then bInt (is4AP22U x i b c = true) else 0) := by split; exact bInt_nonneg _; exact Int.le_refl 0
    have hnn2 : 0 ≤ (if b = x then bInt (is4AP22U x i a c = true) else 0) := by split; exact bInt_nonneg _; exact Int.le_refl 0
    have hnn3 : 0 ≤ (if c = x then bInt (is4AP22U x i a b = true) else 0) := by split; exact bInt_nonneg _; exact Int.le_refl 0
    by_cases hmem : a = x ∨ b = x ∨ c = x
    · rw [ite_eq_left hmem, deltaW_one_three hab hbc]
      cases h4 : is4APTripleWith a b c i with
      | false => simp [absInt]; omega
      | true =>
        simp only [↓reduceIte, absInt, show ¬ (0 : Int) ≤ -8 by omega, Int.neg_neg]
        -- Since `{a, b, c, i}` is a 4-AP, `x ∈ {a, b, c}`, the remaining pair satisfies `is4AP22U x i p q = true`!
        have h4ap_to_22 : ∀ p q : Nat, p < q →
            (∀ w, memNat w [x, p, q] = memNat w [a, b, c]) →
            is4AP22U x i p q = true := by
          intro p q hpq hmx
          -- Extract the 4-AP `(t, s)` from `is4APTripleWith a b c i = true`:
          have hi_ne : i ≠ a ∧ i ≠ b ∧ i ≠ c := by
            unfold is4APTripleWith at h4
            by_cases c1 : i < a
            · omega
            · by_cases c2 : (i == a) = true
              · simp [c1, c2] at h4
              · by_cases c3 : i < b
                · have : i ≠ a := fun e => c2 (beq_iff_eq.mpr e); omega
                · by_cases c4 : (i == b) = true
                  · simp [c1, c2, c3, c4] at h4
                  · by_cases c5 : i < c
                    · have : i ≠ a := fun e => c2 (beq_iff_eq.mpr e); have : i ≠ b := fun e => c4 (beq_iff_eq.mpr e); omega
                    · by_cases c6 : (i == c) = true
                      · simp [c1, c2, c3, c4, c5, c6] at h4
                      · have : i ≠ a := fun e => c2 (beq_iff_eq.mpr e); have : i ≠ b := fun e => c4 (beq_iff_eq.mpr e); have : i ≠ c := fun e => c6 (beq_iff_eq.mpr e); omega
          have h4L : has4APList (insSorted i [a, b, c]) = true := by
            unfold is4APTripleWith at h4
            simp only [insSorted]
            by_cases c1 : i < a
            · rw [ite_eq_left c1] at h4 ⊢; rw [has4APList_len4 c1 hab hbc]; exact h4
            · have hb1 : (i == a) = false := beq_false_of_ne hi_ne.1
              rw [ite_eq_right c1, hb1] at h4 ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢
              by_cases c3 : i < b
              · rw [ite_eq_left c3] at h4 ⊢; rw [has4APList_len4 (by omega) c3 hbc]; exact h4
              · have hb2 : (i == b) = false := beq_false_of_ne hi_ne.2.1
                rw [ite_eq_right c3, hb2] at h4 ⊢
                simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢
                by_cases c5 : i < c
                · rw [ite_eq_left c5] at h4 ⊢; rw [has4APList_len4 hab (by omega) c5]; exact h4
                · have hb3 : (i == c) = false := beq_false_of_ne hi_ne.2.2
                  rw [ite_eq_right c5, hb3] at h4 ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢
                  rw [has4APList_len4 hab hbc (by omega)]; exact h4
          obtain ⟨t, s, hs_pos, m0, m1, m2, m3⟩ := has4APList_sound h4L
          have hmem_ins : ∀ w, memNat w (insSorted i [a, b, c]) = memNat w [x, i, p, q] := by
            intro w; rw [memNat_insSorted, ← hmx w]
            simp only [memNat, Bool.or_false]
            cases w == i <;> cases w == x <;> cases w == p <;> cases w == q <;> rfl
          have hx_in : x = a ∨ x = b ∨ x = c := by rcases hmem with h | h | h <;> omega
          have hxi : x ≠ i := by rcases hx_in with rfl | rfl | rfl <;> omega
          have hne_xp : x ≠ p := by
            intro e; subst e
            have ma : memNat a [x, x, q] = true := by rw [hmx a]; simp [memNat]
            have mb : memNat b [x, x, q] = true := by rw [hmx b]; simp [memNat]
            have mc : memNat c [x, x, q] = true := by rw [hmx c]; simp [memNat]
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at ma mb mc; omega
          have hne_xq : x ≠ q := by
            intro e; subst e
            have ma : memNat a [x, p, x] = true := by rw [hmx a]; simp [memNat]
            have mb : memNat b [x, p, x] = true := by rw [hmx b]; simp [memNat]
            have mc : memNat c [x, p, x] = true := by rw [hmx c]; simp [memNat]
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at ma mb mc; omega
          have hne_ip : i ≠ p := by
            have mp : memNat p [a, b, c] = true := by rw [← hmx p]; simp [memNat]
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at mp; omega
          have hne_iq : i ≠ q := by
            have mq : memNat q [a, b, c] = true := by rw [← hmx q]; simp [memNat]
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at mq; omega
          have h4eq : ∀ w, memNat w [x, i, p, q] = memNat w [t, t + s, t + 2 * s, t + 3 * s] := by
            have f0 : memNat t [x, i, p, q] = true := by rw [← hmem_ins]; exact m0
            have f1 : memNat (t + s) [x, i, p, q] = true := by rw [← hmem_ins]; exact m1
            have f2 : memNat (t + 2 * s) [x, i, p, q] = true := by rw [← hmem_ins]; exact m2
            have f3 : memNat (t + 3 * s) [x, i, p, q] = true := by rw [← hmem_ins]; exact m3
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at f0 f1 f2 f3
            intro w
            apply Bool.eq_iff_iff.mpr
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
            omega
          exact is4AP22U_of_4ap hs_pos hxi (by omega) h4eq
        rcases hmem with rfl | rfl | rfl
        · have h22 := h4ap_to_22 b c hbc (fun _ => rfl)
          rw [ite_eq_left rfl, bInt_pos h22]; omega
        · have h22 := h4ap_to_22 a c (by omega)
            (fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == c <;> rfl)
          rw [ite_eq_left rfl, bInt_pos h22]; omega
        · have h22 := h4ap_to_22 a b hab
            (fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == c <;> rfl)
          rw [ite_eq_left rfl, bInt_pos h22]; omega
    · rw [ite_eq_right hmem]; omega
  have hs := sumTriples_le hpt
  rw [sumTriples_mul_left] at hs
  have hfix := sumTriples_fixOne_le (N := N) (u := x) (g := fun p q => bInt (is4AP22U x i p q = true)) (fun _ _ _ _ => bInt_nonneg _)
  have h6 := sumPairs_is4AP22U_le_6 N x i
  omega

/-- Universal `(3, 1)` column-sum bound: every triple has at most `2` 4-AP completions (`2 * 8 = 16`). -/
private theorem colSum_31_le_16 {N a b c : Nat} (hab : a < b) (hbc : b < c) :
    sumRange N (fun i => absInt (deltaW N (.one i) (.three a b c))) ≤ 16 := by
  have hpt : ∀ i, i < N → absInt (deltaW N (.one i) (.three a b c)) = 8 * bInt (is4APTripleWith a b c i = true) := by
    intro i _
    rw [deltaW_one_three hab hbc]
    cases is4APTripleWith a b c i <;> simp [absInt, bInt]
  rw [sumRange_congr hpt, sumRange_mul_left]
  have h2 := sumRange_is4APTripleWith_le_2 (N := N) hab hbc
  omega

/-- Universal `(3, 3)` row-sum bound when BOTH triples contain `x`: `len(I ∪ J) ≤ 5`,
    so `rowSum_33_ov2_le_10800 + rowSum_33_ov1_le_6144 = 16,944` directly! -/
private theorem rowSum_33_fix_x_le_16944 {N x a b c : Nat}
    (hab : a < b) (hbc : b < c) (hax : a = x ∨ b = x ∨ c = x) :
    sumTriples N (fun p q r =>
      if p = x ∨ q = x ∨ r = x then absInt (deltaW N (.three a b c) (.three p q r)) else 0) ≤ 16944 := by
  have hpt : ∀ p q r, p < q → q < r → r < N →
      (if p = x ∨ q = x ∨ r = x then absInt (deltaW N (.three a b c) (.three p q r)) else 0) ≤
      (if (unionRow3 (.three a b c) (.three p q r)).length == 4 then absInt (deltaW N (.three a b c) (.three p q r)) else 0)
      + (if (unionRow3 (.three a b c) (.three p q r)).length == 5 then absInt (deltaW N (.three a b c) (.three p q r)) else 0) := by
    intro p q r hpq hqr _
    have hnn := absInt_nonneg (deltaW N (.three a b c) (.three p q r))
    by_cases hpx : p = x ∨ q = x ∨ r = x
    · rw [ite_eq_left hpx]
      -- Since `x ∈ [a, b, c]` and `x ∈ [p, q, r]`, `countBoth ≥ 1`, so `length(union) ≤ 5`!
      have hlen5 : (unionRow3 (.three a b c) (.three p q r)).length ≤ 5 := by
        have hl := length_unionSorted_add_inter [a, b, c] [p, q, r] ⟨hab, hbc, trivial⟩ ⟨hpq, hqr, trivial⟩
        have hx1 : memNat x [a, b, c] = true := by
          simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq]; rcases hax with rfl | rfl | rfl <;> omega
        have hx2 : memNat x [p, q, r] = true := by
          simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq]; rcases hpx with rfl | rfl | rfl <;> omega
        have hxU : memNat x (unionSorted [a, b, c] [p, q, r]) = true := by
          rw [memNat_unionSorted, hx1]; rfl
        have hcb_pos : 1 ≤ countBoth (fun z => memNat z [a, b, c]) (fun z => memNat z [p, q, r]) (unionSorted [a, b, c] [p, q, r]) := by
          have aux : ∀ L : List Nat, memNat x L = true →
              1 ≤ countBoth (fun z => memNat z [a, b, c]) (fun z => memNat z [p, q, r]) L := by
            intro L hm
            induction L with
            | nil => simp [memNat] at hm
            | cons y ys ih =>
              simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hm
              simp only [countBoth]
              rcases hm with rfl | hm'
              · simp [hx1, hx2]
              · have := ih hm'; omega
          exact aux _ hxU
        simp only [List.length_cons, List.length_nil] at hl
        dsimp only [unionRow3, Row3.toList]; omega
      by_cases h4 : (unionRow3 (.three a b c) (.three p q r)).length = 4
      · simp [h4]
      · by_cases h5 : (unionRow3 (.three a b c) (.three p q r)).length = 5
        · simp [h5]
        · have hz : deltaW N (.three a b c) (.three p q r) = 0 := by
            unfold deltaW
            exact chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => fPert_len_le_3 N (by omega))
          rw [hz, absInt_zero]; simp [h4, h5]
    · rw [ite_eq_right hpx]; split <;> split <;> omega
  have hs := sumTriples_le hpt
  rw [sumTriples_add_fn] at hs
  have b1 := rowSum_33_ov2_le_10800 (N := N) hab hbc
  have b2 := rowSum_33_ov1_le_6144 (N := N) hab hbc
  omega

/-- Lower bound on `sumDelta3 N W` when `W_3 = 0` (`3 * 289 * sumDelta3 N W ≥ -41616 * ∑ W_2^2`). -/
private theorem sumDelta3_deg2_lower (N : Nat) (W : Row3 → Int)
    (hW3 : ∀ a b c, a < b → b < c → c < N → W (.three a b c) = 0) :
    -48 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) ≤ sumDelta3 N W := by
  rw [sumDelta3_block_split]
  have z13 : sumRange N (fun i => sumTriples N (fun a b c => W (.one i) * W (.three a b c) * deltaW N (.one i) (.three a b c))) = 0 :=
    sumRange_eq_zero (fun _ _ => sumTriples_eq_zero (fun a b c hab hbc hc => by rw [hW3 a b c hab hbc hc]; simp))
  have z23 : sumPairs N (fun a b => sumTriples N (fun x y z => W (.two a b) * W (.three x y z) * deltaW N (.two a b) (.three x y z))) = 0 :=
    sumPairs_eq_zero (fun _ _ _ _ => sumTriples_eq_zero (fun x y z hxy hyz hz => by rw [hW3 x y z hxy hyz hz]; simp))
  have z33 : sumTriples N (fun a b c => sumTriples N (fun x y z => W (.three a b c) * W (.three x y z) * deltaW N (.three a b c) (.three x y z))) = 0 :=
    sumTriples_eq_zero (fun a b c hab hbc hc => by rw [hW3 a b c hab hbc hc]; exact sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp))
  rw [z13, z23, z33]
  have hpt : ∀ a b, a < b → b < N → ∀ c d, c < d → d < N →
      -(absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)) +
        absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d))) ≤
      2 * (W (.two a b) * W (.two c d) * deltaW N (.two a b) (.two c d)) :=
    fun a b _ _ c d _ _ => amgm_sym _ _ _
  have hsum := sumPairs_le (N := N) (fun a b hab hb => sumPairs_le (N := N) (fun c d hcd hd => hpt a b hab hb c d hcd hd))
  rw [sumPairs_congr (fun a b _ _ => sumPairs_mul_left N 2 _), sumPairs_mul_left] at hsum
  have hL : sumPairs N (fun a b => sumPairs N (fun c d =>
        -(absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)) +
          absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d))))) =
      -2 * sumPairs N (fun a b => (W (.two a b) * W (.two a b)) *
        sumPairs N (fun c d => absInt (deltaW N (.two a b) (.two c d)))) := by
    have hrew : ∀ a b c d : Nat,
        -(absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)) +
          absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d))) =
        (-1) * (absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b))) +
        (-1) * (absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d))) := fun _ _ _ _ => by omega
    rw [sumPairs_congr (fun a b _ _ => sumPairs_congr (fun c d _ _ => hrew a b c d)),
        sumPairs_congr (fun a b _ _ => sumPairs_add_fn N _ _), sumPairs_add_fn,
        sumPairs_congr (fun a b _ _ => sumPairs_mul_left N (-1) _), sumPairs_mul_left,
        sumPairs_congr (fun a b _ _ => sumPairs_mul_left N (-1) _), sumPairs_mul_left]
    have hp1 : sumPairs N (fun a b => sumPairs N (fun c d =>
          absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)))) =
        sumPairs N (fun a b => (W (.two a b) * W (.two a b)) *
          sumPairs N (fun c d => absInt (deltaW N (.two a b) (.two c d)))) := by
      apply sumPairs_congr; intro a b _ _
      rw [← sumPairs_mul_left]; exact sumPairs_congr (fun _ _ _ _ => Int.mul_comm _ _)
    have hp2 : sumPairs N (fun a b => sumPairs N (fun c d =>
          absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d)))) =
        sumPairs N (fun c d => (W (.two c d) * W (.two c d)) *
          sumPairs N (fun a b => absInt (deltaW N (.two c d) (.two a b)))) := by
      rw [sumPairs_swap_sumPairs]
      apply sumPairs_congr; intro c d hcd hd
      rw [← sumPairs_mul_left]
      apply sumPairs_congr; intro a b hab hb
      rw [deltaW_symm (show (Row3.two a b).valid N from ⟨hab, hb⟩) (show (Row3.two c d).valid N from ⟨hcd, hd⟩), Int.mul_comm]
    rw [hp1, hp2]; omega
  rw [hL] at hsum
  have hbd : sumPairs N (fun a b => (W (.two a b) * W (.two a b)) *
        sumPairs N (fun c d => absInt (deltaW N (.two a b) (.two c d)))) ≤
      48 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
    rw [← sumPairs_mul_left]
    apply sumPairs_le; intro a b hab _
    have hm := Int.mul_le_mul_of_nonneg_left (rowSum_22_le_48 (N := N) hab) (sq_nonneg (W (.two a b)))
    rw [Int.mul_comm _ 48] at hm; exact hm
  omega

/-- **Universal Upper Bound on `sumDelta3 N (Zx x W)` for ANY `x < N`:**
    `sumDelta3 N (Zx x W) ≤ 12 · Q1 + 143 · Q2 + 29808 · Q3`! -/
private theorem sumDelta3_Zx_upper (N x : Nat) (W : Row3 → Int) :
    sumDelta3 N (Zx x W) ≤
      12 * sumRange N (fun i => Zx x W (.one i) * Zx x W (.one i))
      + 143 * sumPairs N (fun a b => Zx x W (.two a b) * Zx x W (.two a b))
      + 29808 * sumTriples N (fun a b c => Zx x W (.three a b c) * Zx x W (.three a b c)) := by
  let Z := Zx x W
  let Q1 := sumRange N (fun i => Z (.one i) * Z (.one i))
  let Q2 := sumPairs N (fun a b => Z (.two a b) * Z (.two a b))
  let Q3 := sumTriples N (fun a b c => Z (.three a b c) * Z (.three a b c))
  have hZ3_zero : ∀ a b c, ¬ (a = x ∨ b = x ∨ c = x) → Z (.three a b c) = 0 := by
    intro a b c h; dsimp only [Z, Zx]
    have h1 : a ≠ x := fun e => h (Or.inl e)
    have h2 : b ≠ x := fun e => h (Or.inr (Or.inl e))
    have h3 : c ≠ x := fun e => h (Or.inr (Or.inr e))
    simp [h1, h2, h3]
  -- 1) `(1, 3)` upper bound: `2 * S13 ≤ 12 * Q1 + 64 * Q3`!
  have h13 : 2 * sumRange N (fun i => sumTriples N (fun a b c =>
        Z (.one i) * Z (.three a b c) * deltaW N (.one i) (.three a b c))) ≤ 12 * Q1 + 64 * Q3 := by
    have hpt : ∀ i, i < N → ∀ a b c, a < b → b < c → c < N →
        8 * (Z (.one i) * Z (.three a b c) * deltaW N (.one i) (.three a b c)) ≤
        (Z (.one i) * Z (.one i)) * (if a = x ∨ b = x ∨ c = x then absInt (deltaW N (.one i) (.three a b c)) else 0)
        + 16 * ((Z (.three a b c) * Z (.three a b c)) * absInt (deltaW N (.one i) (.three a b c))) := by
      intro i _ a b c _ _ _
      by_cases hm : a = x ∨ b = x ∨ c = x
      · rw [ite_eq_left hm]
        have ha := amgm_4_upper (deltaW N (.one i) (.three a b c)) (Z (.one i)) (Z (.three a b c))
        have e1 : absInt (deltaW N (.one i) (.three a b c)) * (Z (.one i) * Z (.one i)) =
            (Z (.one i) * Z (.one i)) * absInt (deltaW N (.one i) (.three a b c)) := Int.mul_comm _ _
        have e2 : 16 * absInt (deltaW N (.one i) (.three a b c)) * (Z (.three a b c) * Z (.three a b c)) =
            16 * ((Z (.three a b c) * Z (.three a b c)) * absInt (deltaW N (.one i) (.three a b c))) := by ac_rfl
        omega
      · rw [ite_eq_right hm, hZ3_zero a b c hm]; simp
    have hsum := sumRange_le (N := N) (fun i hi => sumTriples_le (N := N) (fun a b c hab hbc hc => hpt i hi a b c hab hbc hc))
    rw [sumRange_congr (fun i _ => sumTriples_mul_left N 8 _), sumRange_mul_left,
        sumRange_congr (fun i _ => sumTriples_add_fn N _ _), sumRange_add_fn,
        sumRange_congr (fun i _ => sumTriples_mul_left N _ _),
        sumRange_congr (fun i _ => sumTriples_mul_left N 16 _), sumRange_mul_left] at hsum
    have hsw3 : sumRange N (fun i => sumTriples N (fun a b c =>
          (Z (.three a b c) * Z (.three a b c)) * absInt (deltaW N (.one i) (.three a b c)))) =
        sumTriples N (fun a b c => (Z (.three a b c) * Z (.three a b c)) *
          sumRange N (fun i => absInt (deltaW N (.one i) (.three a b c)))) := by
      rw [← sumTriples_swap_sumRange]
      exact sumTriples_congr (fun _ _ _ _ _ _ => sumRange_mul_left N _ _)
    rw [hsw3] at hsum
    have hb1 : sumRange N (fun i => (Z (.one i) * Z (.one i)) *
          sumTriples N (fun a b c => if a = x ∨ b = x ∨ c = x then absInt (deltaW N (.one i) (.three a b c)) else 0)) ≤
        48 * Q1 := by
      dsimp only [Q1]; rw [← sumRange_mul_left]
      apply sumRange_le; intro i _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_13_fix_x_le_48 N x i) (sq_nonneg (Z (.one i)))
      rw [Int.mul_comm _ 48] at hm; exact hm
    have hb3 : sumTriples N (fun a b c => (Z (.three a b c) * Z (.three a b c)) *
          sumRange N (fun i => absInt (deltaW N (.one i) (.three a b c)))) ≤
        16 * Q3 := by
      dsimp only [Q3]; rw [← sumTriples_mul_left]
      apply sumTriples_le; intro a b c hab hbc _
      have hm := Int.mul_le_mul_of_nonneg_left (colSum_31_le_16 (N := N) hab hbc) (sq_nonneg (Z (.three a b c)))
      rw [Int.mul_comm _ 16] at hm; exact hm
    omega
  -- 2) `(2, 2)` upper bound: `S22 ≤ 48 * Q2`!
  have h22 : sumPairs N (fun a b => sumPairs N (fun c d =>
        Z (.two a b) * Z (.two c d) * deltaW N (.two a b) (.two c d))) ≤ 48 * Q2 := by
    have hpt : ∀ a b, a < b → b < N → ∀ c d, c < d → d < N →
        2 * (Z (.two a b) * Z (.two c d) * deltaW N (.two a b) (.two c d)) ≤
        (Z (.two a b) * Z (.two a b)) * absInt (deltaW N (.two a b) (.two c d))
        + (Z (.two c d) * Z (.two c d)) * absInt (deltaW N (.two a b) (.two c d)) := by
      intro a b _ _ c d _ _
      have ha := amgm_sym_upper (deltaW N (.two a b) (.two c d)) (Z (.two a b)) (Z (.two c d))
      rw [Int.mul_comm (absInt _) (Z (.two a b) * Z (.two a b)),
          Int.mul_comm (absInt _) (Z (.two c d) * Z (.two c d))] at ha; exact ha
    have hsum := sumPairs_le (N := N) (fun a b hab hb => sumPairs_le (N := N) (fun c d hcd hd => hpt a b hab hb c d hcd hd))
    rw [sumPairs_congr (fun a b _ _ => sumPairs_mul_left N 2 _), sumPairs_mul_left,
        sumPairs_congr (fun a b _ _ => sumPairs_add_fn N _ _), sumPairs_add_fn,
        sumPairs_congr (fun a b _ _ => sumPairs_mul_left N _ _)] at hsum
    have hswap : sumPairs N (fun a b => sumPairs N (fun c d =>
          (Z (.two c d) * Z (.two c d)) * absInt (deltaW N (.two a b) (.two c d)))) =
        sumPairs N (fun c d => (Z (.two c d) * Z (.two c d)) *
          sumPairs N (fun a b => absInt (deltaW N (.two c d) (.two a b)))) := by
      rw [sumPairs_swap_sumPairs]
      apply sumPairs_congr; intro c d hcd hd
      rw [← sumPairs_mul_left]
      apply sumPairs_congr; intro a b hab hb
      rw [deltaW_symm (show (Row3.two a b).valid N from ⟨hab, hb⟩) (show (Row3.two c d).valid N from ⟨hcd, hd⟩)]
    rw [hswap] at hsum
    have hbd : sumPairs N (fun a b => (Z (.two a b) * Z (.two a b)) *
          sumPairs N (fun c d => absInt (deltaW N (.two a b) (.two c d)))) ≤ 48 * Q2 := by
      dsimp only [Q2]; rw [← sumPairs_mul_left]
      apply sumPairs_le; intro a b hab _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_22_le_48 (N := N) hab) (sq_nonneg (Z (.two a b)))
      rw [Int.mul_comm _ 48] at hm; exact hm
    omega
  -- 3) `(2, 3)` upper bound: `2 * S23 ≤ 95 * Q2 + 12800 * Q3`!
  have h23 : 2 * sumPairs N (fun a b => sumTriples N (fun p q r =>
        Z (.two a b) * Z (.three p q r) * deltaW N (.two a b) (.three p q r))) ≤ 95 * Q2 + 12800 * Q3 := by
    have hpt : ∀ a b, a < b → b < N → ∀ p q r, p < q → q < r → r < N →
        32 * (Z (.two a b) * Z (.three p q r) * deltaW N (.two a b) (.three p q r)) ≤
        (Z (.two a b) * Z (.two a b)) * absInt (deltaW N (.two a b) (.three p q r))
        + 256 * ((Z (.three p q r) * Z (.three p q r)) * absInt (deltaW N (.two a b) (.three p q r))) := by
      intro a b _ _ p q r _ _ _
      have ha := amgm_16_upper (deltaW N (.two a b) (.three p q r)) (Z (.two a b)) (Z (.three p q r))
      have e1 : absInt (deltaW N (.two a b) (.three p q r)) * (Z (.two a b) * Z (.two a b)) =
          (Z (.two a b) * Z (.two a b)) * absInt (deltaW N (.two a b) (.three p q r)) := Int.mul_comm _ _
      have e2 : 256 * absInt (deltaW N (.two a b) (.three p q r)) * (Z (.three p q r) * Z (.three p q r)) =
          256 * ((Z (.three p q r) * Z (.three p q r)) * absInt (deltaW N (.two a b) (.three p q r))) := by ac_rfl
      omega
    have hsum := sumPairs_le (N := N) (fun a b hab hb => sumTriples_le (N := N) (fun p q r hpq hqr hr => hpt a b hab hb p q r hpq hqr hr))
    rw [sumPairs_congr (fun a b _ _ => sumTriples_mul_left N 32 _), sumPairs_mul_left,
        sumPairs_congr (fun a b _ _ => sumTriples_add_fn N _ _), sumPairs_add_fn,
        sumPairs_congr (fun a b _ _ => sumTriples_mul_left N _ _),
        sumPairs_congr (fun a b _ _ => sumTriples_mul_left N 256 _), sumPairs_mul_left] at hsum
    have hsw3 : sumPairs N (fun a b => sumTriples N (fun p q r =>
          (Z (.three p q r) * Z (.three p q r)) * absInt (deltaW N (.two a b) (.three p q r)))) =
        sumTriples N (fun p q r => (Z (.three p q r) * Z (.three p q r)) *
          sumPairs N (fun a b => absInt (deltaW N (.two a b) (.three p q r)))) := by
      rw [← sumTriples_swap_sumPairs]
      exact sumTriples_congr (fun _ _ _ _ _ _ => sumPairs_mul_left N _ _)
    rw [hsw3] at hsum
    have hb2 : sumPairs N (fun a b => (Z (.two a b) * Z (.two a b)) *
          sumTriples N (fun p q r => absInt (deltaW N (.two a b) (.three p q r)))) ≤ 1520 * Q2 := by
      dsimp only [Q2]; rw [← sumPairs_mul_left]
      apply sumPairs_le; intro a b hab _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_23_le_1520 (N := N) hab) (sq_nonneg (Z (.two a b)))
      rw [Int.mul_comm _ 1520] at hm; exact hm
    have hb3 : sumTriples N (fun p q r => (Z (.three p q r) * Z (.three p q r)) *
          sumPairs N (fun a b => absInt (deltaW N (.two a b) (.three p q r)))) ≤ 800 * Q3 := by
      dsimp only [Q3]; rw [← sumTriples_mul_left]
      apply sumTriples_le; intro p q r hpq hqr _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_32_le_800 (N := N) hpq hqr) (sq_nonneg (Z (.three p q r)))
      rw [Int.mul_comm _ 800] at hm; exact hm
    omega
  -- 4) `(3, 3)` upper bound: `S33 ≤ 16944 * Q3` (both triples share `x`, so `|I ∪ J| ≤ 5`!)
  have h33 : sumTriples N (fun a b c => sumTriples N (fun p q r =>
        Z (.three a b c) * Z (.three p q r) * deltaW N (.three a b c) (.three p q r))) ≤ 16944 * Q3 := by
    have hpt : ∀ a b c, a < b → b < c → c < N → ∀ p q r, p < q → q < r → r < N →
        2 * (Z (.three a b c) * Z (.three p q r) * deltaW N (.three a b c) (.three p q r)) ≤
        (Z (.three a b c) * Z (.three a b c)) * (if p = x ∨ q = x ∨ r = x then absInt (deltaW N (.three a b c) (.three p q r)) else 0)
        + (Z (.three p q r) * Z (.three p q r)) * (if a = x ∨ b = x ∨ c = x then absInt (deltaW N (.three a b c) (.three p q r)) else 0) := by
      intro a b c _ _ _ p q r _ _ _
      by_cases ha : a = x ∨ b = x ∨ c = x
      · by_cases hp : p = x ∨ q = x ∨ r = x
        · rw [ite_eq_left hp, ite_eq_left ha]
          have h := amgm_sym_upper (deltaW N (.three a b c) (.three p q r)) (Z (.three a b c)) (Z (.three p q r))
          rw [Int.mul_comm (absInt _) (Z (.three a b c) * Z (.three a b c)),
              Int.mul_comm (absInt _) (Z (.three p q r) * Z (.three p q r))] at h; exact h
        · rw [ite_eq_right hp, hZ3_zero p q r hp]; simp
      · rw [ite_eq_right ha, hZ3_zero a b c ha]; simp
    have hsum := sumTriples_le (N := N) (fun a b c hab hbc hc => sumTriples_le (N := N) (fun p q r hpq hqr hr => hpt a b c hab hbc hc p q r hpq hqr hr))
    rw [sumTriples_congr (fun a b c _ _ _ => sumTriples_mul_left N 2 _), sumTriples_mul_left,
        sumTriples_congr (fun a b c _ _ _ => sumTriples_add_fn N _ _), sumTriples_add_fn,
        sumTriples_congr (fun a b c _ _ _ => sumTriples_mul_left N _ _)] at hsum
    have hswap : sumTriples N (fun a b c => sumTriples N (fun p q r =>
          (Z (.three p q r) * Z (.three p q r)) * (if a = x ∨ b = x ∨ c = x then absInt (deltaW N (.three a b c) (.three p q r)) else 0))) =
        sumTriples N (fun p q r => (Z (.three p q r) * Z (.three p q r)) *
          sumTriples N (fun a b c => if a = x ∨ b = x ∨ c = x then absInt (deltaW N (.three p q r) (.three a b c)) else 0)) := by
      rw [sumTriples_swap_sumTriples]
      apply sumTriples_congr; intro p q r hpq hqr hr
      rw [← sumTriples_mul_left]
      apply sumTriples_congr; intro a b c hab hbc hc
      rw [deltaW_symm (show (Row3.three a b c).valid N from ⟨hab, hbc, hc⟩) (show (Row3.three p q r).valid N from ⟨hpq, hqr, hr⟩)]
    rw [hswap] at hsum
    have hbd : sumTriples N (fun a b c => (Z (.three a b c) * Z (.three a b c)) *
          sumTriples N (fun p q r => if p = x ∨ q = x ∨ r = x then absInt (deltaW N (.three a b c) (.three p q r)) else 0)) ≤
        16944 * Q3 := by
      dsimp only [Q3]; rw [← sumTriples_mul_left]
      apply sumTriples_le; intro a b c hab hbc _
      by_cases ha : a = x ∨ b = x ∨ c = x
      · have hm := Int.mul_le_mul_of_nonneg_left (rowSum_33_fix_x_le_16944 (N := N) hab hbc ha) (sq_nonneg (Z (.three a b c)))
        rw [Int.mul_comm _ 16944] at hm; exact hm
      · rw [hZ3_zero a b c ha]; simp
    omega
  rw [sumDelta3_block_split]
  dsimp only [Z, Q1, Q2, Q3] at h13 h22 h23 h33 ⊢
  omega

/-- Exact upper bounds on `∑_{x ∈ e} Q1(Zx x W)`, `∑_{x ∈ e} Q2(Zx x W)`, `∑_{x ∈ e} Q3(Zx x W)`! -/
private theorem sum_Q_strata_bounds {N a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) (W : Row3 → Int) :
    (sumRange N (fun i => Zx a W (.one i) * Zx a W (.one i))
     + sumRange N (fun i => Zx b W (.one i) * Zx b W (.one i))
     + sumRange N (fun i => Zx c W (.one i) * Zx c W (.one i))
     + sumRange N (fun i => Zx d W (.one i) * Zx d W (.one i)) ≤
     68 * S0 W + 323 * S1_in a b c d W + 68 * S1_out N a b c d W
     + 544 * S2_in a b c d W + 272 * S2_mix N a b c d W) ∧
    (sumPairs N (fun i j => Zx a W (.two i j) * Zx a W (.two i j))
     + sumPairs N (fun i j => Zx b W (.two i j) * Zx b W (.two i j))
     + sumPairs N (fun i j => Zx c W (.two i j) * Zx c W (.two i j))
     + sumPairs N (fun i j => Zx d W (.two i j) * Zx d W (.two i j)) ≤
     51 * S1_in a b c d W + 68 * S1_out N a b c d W
     + 546 * S2_in a b c d W + 275 * S2_mix N a b c d W + 4 * S2_out N a b c d W) ∧
    (sumTriples N (fun i j k => Zx a W (.three i j k) * Zx a W (.three i j k))
     + sumTriples N (fun i j k => Zx b W (.three i j k) * Zx b W (.three i j k))
     + sumTriples N (fun i j k => Zx c W (.three i j k) * Zx c W (.three i j k))
     + sumTriples N (fun i j k => Zx d W (.three i j k) * Zx d W (.three i j k)) =
     2 * S2_in a b c d W + 3 * S2_mix N a b c d W + 4 * S2_out N a b c d W) := by
  have hQ1_x : ∀ x : Nat, x < N →
      sumRange N (fun i => Zx x W (.one i) * Zx x W (.one i)) =
      (W .empty + 16 * W (.one x)) * (W .empty + 16 * W (.one x))
      + sumRange N (fun i => if i = x then 0 else
          (W (.one i) + 16 * W (pairRow x i)) * (W (.one i) + 16 * W (pairRow x i))) := by
    intro x hx; rw [sumRange_split_one hx]; simp only [Zx, ↓reduceIte]
    congr 1; apply sumRange_congr; intro i _; by_cases hix : i = x <;> simp [hix]
  have hQ2_x : ∀ x : Nat, x < N →
      sumPairs N (fun i j => Zx x W (.two i j) * Zx x W (.two i j)) =
      sumRange N (fun i => if i = x then 0 else
          (W (.one i) + 16 * W (pairRow x i)) * (W (.one i) + 16 * W (pairRow x i)))
      + sumPairs N (fun i j => if i = x ∨ j = x then 0 else W (.two i j) * W (.two i j)) := by
    intro x hx; rw [sumPairs_split_one hx]
    congr 1
    · apply sumRange_congr; intro i _; by_cases hix : i = x
      · simp [hix]
      · by_cases hxi : x < i <;> simp [Zx, pairRow, hix, hxi]
    · apply sumPairs_congr; intro i j _ _; by_cases hm : i = x ∨ j = x
      · simp [hm]
      · have hni : i ≠ x := fun e => hm (Or.inl e)
        have hnj : j ≠ x := fun e => hm (Or.inr e)
        simp [Zx, hni, hnj]
  have hQ3_x : ∀ x : Nat, x < N →
      sumTriples N (fun i j k => Zx x W (.three i j k) * Zx x W (.three i j k)) =
      sumPairs N (fun i j => if i = x ∨ j = x then 0 else W (.two i j) * W (.two i j)) := by
    intro x hx
    have hc : ∀ i j k, i < j → j < k → k < N →
        Zx x W (.three i j k) * Zx x W (.three i j k) =
        if i = x then W (.two j k) * W (.two j k)
        else if j = x then W (.two i k) * W (.two i k)
        else if k = x then W (.two i j) * W (.two i j) else 0 := by
      intro i j k _ _ _; simp only [Zx]
      by_cases hi : i = x
      · simp [hi]
      · by_cases hj : j = x
        · simp [hi, hj]
        · by_cases hk : k = x <;> simp [hi, hj, hk]
    rw [sumTriples_congr hc, sumTriples_fix_x_pair hx (fun p q => W (.two p q) * W (.two p q))]
  have hcross17 := sum_cross16_four_le hab hbc hcd hd W 17 272 sq_add16_le_17_272
  have hoff := sum_off_pairs_four hab hbc hcd hd W
  have h0a := sq_add16_le_17_272 (W .empty) (W (.one a))
  have h0b := sq_add16_le_17_272 (W .empty) (W (.one b))
  have h0c := sq_add16_le_17_272 (W .empty) (W (.one c))
  have h0d := sq_add16_le_17_272 (W .empty) (W (.one d))
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ1_x a (by omega), hQ1_x b (by omega), hQ1_x c (by omega), hQ1_x d hd]
    unfold S0 S1_in at hcross17 ⊢; omega
  · rw [hQ2_x a (by omega), hQ2_x b (by omega), hQ2_x c (by omega), hQ2_x d hd]; omega
  · rw [hQ3_x a (by omega), hQ3_x b (by omega), hQ3_x c (by omega), hQ3_x d hd]; exact hoff

/-! ## Section 5. Main Theorems: `L_3^{loc+}(H_4(N)) ≥ N / 17`, Non-Vacuity & Sharpness -/

/-- **Unconditional PSDness of EVERY Order-2 4-AP Localizing Matrix of `muL3H4 N` (ALL `N : Nat`):**
    `vᵀ M_2((3 - x_a - x_b - x_c - x_d) · muL3H4 N) v ≥ 0` for ALL `N`, ALL `a < b < c < d < N`,
    and ALL `v : Row3 → Int`! -/
theorem quadLoc2H4_muL3H4_nonneg (N a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) (v : Row3 → Int) :
    0 ≤ quadLoc2H4 N a b c d (muL3H4 N) v := by
  have ha : a < N := by omega
  have hb : b < N := by omega
  have hc : c < N := by omega
  let W := W3 N (trunc2 v)
  have hW3 : ∀ i j k, i < j → j < k → k < N → W (.three i j k) = 0 :=
    fun _ _ _ hij hjk _ => W3_trunc2_three_eq_zero hij hjk v
  have hdiff := quadLoc2H4_eq_quadL3_diff ha hb hc hd (muL3H4 N) v
  have hlift : ∀ x : Nat, x < N →
      289 * quadL3 N (muL3H4 N) (mulX x v) = sumBern3 N (Zx x W) + sumDelta3 N (Zx x W) := by
    intro x hx
    rw [quadL3_muL3H4_split, Int.mul_add]
    have h289 : (289 : Int) = 17 * 17 := by decide
    rw [h289, ← sumBern3_scale, ← sumDelta3_scale,
        sumBern3_congr (fun I hI => W3_mulX_eq hx v I hI),
        sumDelta3_congr (fun I hI => W3_mulX_eq hx v I hI)]
  have h289_all : 289 * quadLoc2H4 N a b c d (muL3H4 N) v =
      (3 * 289 * sumBern3 N W - sumBern3 N (Zx a W) - sumBern3 N (Zx b W) - sumBern3 N (Zx c W) - sumBern3 N (Zx d W))
      + 3 * 289 * sumDelta3 N W
      - sumDelta3 N (Zx a W) - sumDelta3 N (Zx b W) - sumDelta3 N (Zx c W) - sumDelta3 N (Zx d W) := by
    rw [hdiff]
    have hm1 : 289 * (3 * quadL3 N (muL3H4 N) (trunc2 v) - quadL3 N (muL3H4 N) (mulX a v)
          - quadL3 N (muL3H4 N) (mulX b v) - quadL3 N (muL3H4 N) (mulX c v) - quadL3 N (muL3H4 N) (mulX d v)) =
        3 * 289 * quadL3 N (muL3H4 N) (trunc2 v)
        - 289 * quadL3 N (muL3H4 N) (mulX a v) - 289 * quadL3 N (muL3H4 N) (mulX b v)
        - 289 * quadL3 N (muL3H4 N) (mulX c v) - 289 * quadL3 N (muL3H4 N) (mulX d v) := by omega
    rw [hm1, quadL3_muL3H4_split N (trunc2 v), hlift a ha, hlift b hb, hlift c hc, hlift d hd]
    dsimp only [W]; omega
  have hB := bernDiff_ge_slack hab hbc hcd hd W hW3
  have hD0 := sumDelta3_deg2_lower N W hW3
  rw [sumPairs_split_four hab hbc hcd hd W] at hD0
  have hDa := sumDelta3_Zx_upper N a W
  have hDb := sumDelta3_Zx_upper N b W
  have hDc := sumDelta3_Zx_upper N c W
  have hDd := sumDelta3_Zx_upper N d W
  obtain ⟨hQ1, hQ2, hQ3⟩ := sum_Q_strata_bounds hab hbc hcd hd W
  have nn0 : 0 ≤ S0 W := sq_nonneg _
  have nn1i : 0 ≤ S1_in a b c d W := by
    unfold S1_in; have := sq_nonneg (W (.one a)); have := sq_nonneg (W (.one b))
    have := sq_nonneg (W (.one c)); have := sq_nonneg (W (.one d)); omega
  have nn1o : 0 ≤ S1_out N a b c d W :=
    sumRange_nonneg (fun _ _ => by split; exact Int.le_refl 0; exact sq_nonneg _)
  have nn2i : 0 ≤ S2_in a b c d W := by
    unfold S2_in
    have := sq_nonneg (W (.two a b)); have := sq_nonneg (W (.two a c)); have := sq_nonneg (W (.two a d))
    have := sq_nonneg (W (.two b c)); have := sq_nonneg (W (.two b d)); have := sq_nonneg (W (.two c d)); omega
  have nn2m : 0 ≤ S2_mix N a b c d W :=
    sumRange_nonneg (fun u _ => by
      split
      · exact Int.le_refl 0
      · have := sq_nonneg (W (pairRow a u)); have := sq_nonneg (W (pairRow b u))
        have := sq_nonneg (W (pairRow c u)); have := sq_nonneg (W (pairRow d u)); omega)
  have nn2o : 0 ≤ S2_out N a b c d W :=
    sumPairs_nonneg (fun _ _ _ _ => by split; exact Int.le_refl 0; exact sq_nonneg _)
  -- Final universal margin check (`1.69×` to `10.14×` across all 6 strata!):
  -- S0: 2040 ≥ 816, S1_in: 39168 ≥ 11169, S1_out: 67456 ≥ 10540,
  -- S2_in: 313344 ≥ 185838, S2_mix: 974848 ≥ 173629, S2_out: 1636352 ≥ 161420!
  omega

/-- Complete Full Localizing Order-3 Lasserre feasibility of `muL3H4 N` for ALL `N : Nat`. -/
theorem muL3H4_feasibleL3LocH4 (N : Nat) : FeasibleL3LocH4 N D17 (muL3H4 N) :=
  ⟨muL3H4_feasibleL3H4 N, fun a b c d hab hbc hcd hd _ v =>
    quadLoc2H4_muL3H4_nonneg N a b c d hab hbc hcd hd v⟩

/-- **THEOREM 1C (Sub-Boundary Full Localizing Degree-6 SoS Barrier Two Steps Below `k = 2t`):**
    For EVERY `N : Nat`, the full localizing Order-3 Lasserre (Degree-6 SoS) relaxation on the
    4-AP hypergraph `H_4(N)` (`k = 4 < 6 = 2t`) satisfies
    `L_3^{loc+}(H_4(N)) ≥ N / 17` unconditionally, with zero density loss relative to `L_3^+(H_4(N))`! -/
theorem lasserre3_loc_H4_all_N (N : Nat) :
    ∃ (D : Int) (μ : List Nat → Int),
      FeasibleL3LocH4 N D μ ∧
      17 * sumRange N (fun i => μ [i]) = (N : Int) * D :=
  ⟨D17, muL3H4 N, muL3H4_feasibleL3LocH4 N, muL3H4_objective N⟩

/-- Concrete non-vacuity check at `N = 1000`: `D = 193,100,552`, `∑ μ([i]) = 11,358,856,000`,
    proving `L_3^{loc+}(H_4(1000)) ≥ 1000 / 17 > 58.8235`. -/
theorem lasserre3_loc_H4_nonvacuity :
    FeasibleL3LocH4 1000 193100552 (muL3H4 1000) ∧
    sumRange 1000 (fun i => muL3H4 1000 [i]) = 11358856000 := by
  refine ⟨muL3H4_feasibleL3LocH4 1000, ?_⟩
  have hobj := muL3H4_objective 1000
  have hd : D17 = 193100552 := by decide
  rw [hd] at hobj; omega

/-- **Sharpness Negative Control:** On the 4-AP `{0, 1, 2, 3}`, any uniform moment functional with
    density `p / q > 3 / 4` (i.e., `4 * p > 3 * q`) strictly violates Order-2 localizing PSD at
    the constant test vector `v = 1_∅`! -/
theorem loc2_sharpness_violated_above_three_quarters (p q : Int) (hgt : 3 * q < 4 * p)
    (μ : List Nat → Int) (h0 : μ [] = q)
    (h1 : μ [0] = p) (h2 : μ [1] = p) (h3 : μ [2] = p) (h4 : μ [3] = p) :
    quadLoc2H4 4 0 1 2 3 μ (fun I => match I with | .empty => 1 | _ => 0) < 0 := by
  unfold quadLoc2H4 sumRows2 locMoment4
  simp only [unionRow3, Row3.toList, unionSorted, insSorted, h0, h1, h2, h3, h4]
  rw [sumRange_eq_zero (fun _ _ => by simp), sumPairs_eq_zero (fun _ _ _ _ => by simp)]
  rw [sumRange_eq_zero (fun _ _ => by simp [sumRange_eq_zero, sumPairs_eq_zero]),
      sumPairs_eq_zero (fun _ _ _ _ => by simp [sumRange_eq_zero, sumPairs_eq_zero])]
  omega

end Lasserre3LocH4
