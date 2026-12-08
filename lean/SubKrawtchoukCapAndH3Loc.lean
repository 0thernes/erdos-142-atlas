-- SPDX-License-Identifier: Apache-2.0
import Lasserre2CapSetBarrier
import Lasserre2Sharp10

/-!
# Sub-Krawtchouk Critical-Diagonal Localizing Lasserre Barriers (`k = 3, t = 2`):
  1. Zero-Residual Localizing Cap-Set Barrier: `L_2^{loc+}(Cap(F_3^n)) ≥ 3^(n - 1)` (`∀ n ≥ 1`)
  2. Critical-Diagonal Localizing 3-AP Barrier: `L_2^{loc+}(H_3(N)) ≥ N / 10` (`∀ N : Nat`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

Directly resolves the open sub-Krawtchouk (`k < 2t`) localization problem at `k = 3, t = 2`
(where the Krawtchouk–Lasserre wall of `KrawtchoukLocalizingHypergraphs.lean` stops at `k = 2t = 4`):

## Headline Machine-Checked Theorems
1. **`lasserre2_capset_loc_barrier_all_n`** (`Cap(F_3^n)` — EXACT ZERO-RESIDUAL 5-TERM SoS):
   For EVERY `n : Nat`, `muCap n` (`D = 162`, objective `3^(n-1)`) satisfies BOTH:
   - full Order-2 moment PSD `M_2(muCap n) ⪰ 0` (`FeasibleL2F3`), AND
   - EVERY Order-1 affine-line localizing matrix `M_1((2 - x_a - x_b - x_c) * muCap n) ⪰ 0`
     via the exact zero-residual 5-term algebraic Sum-of-Squares identity:
     ```
     quadLoc1F3 n a b c (muCap n) v0 v
       = 2 * (9 v0 + v a + v b + v c + 3 ∑_{x ∉ e} v x)^2
       + 12 * ((v a)^2 + (v b)^2 + (v c)^2)
       + 2 * ((v a - v b)^2 + (v a - v c)^2 + (v b - v c)^2)
       + 18 * ∑_{x ∉ e} (v x)^2
       + 3 * ∑_{u ∈ {a, b, c}} ∑_{x ∉ e} (v x + v (-(x + u)))^2 ≥ 0.
     ```
   Combined with `capset_exponential_gap_all_ge_14`, this establishes an **exponential integrality
   gap `> (1/3) * 1.0885^n`** for FULL LOCALIZING Degree-4 Sum-of-Squares on `Cap(F_3^n)`!
2. **`indicator_feasibleL2LocF3`**: Soundness — every genuine cap set `A ⊆ F_3^n` induces a
   feasible `FeasibleL2LocF3` moment vector of objective `|A|`, proving `r_3(F_3^n) ≤ L_2^{loc+}(Cap(F_3^n))`.
3. **`lasserre2_H3_loc_barrier_tenth_all_N`** (`H_3(N)` — CRITICAL-DIAGONAL `N / 10` WITH ZERO LOSS):
   For EVERY `N : Nat`, `mu10` (`D = 60,000`, objective `N / 10` from `Lasserre2Sharp10`) satisfies BOTH:
   - full Order-2 moment PSD `M_2(mu10) ⪰ 0` (`FeasibleL2`), AND
   - EVERY Order-1 3-AP localizing matrix `M_1((2 - x_a - x_b - x_c) * mu10) ⪰ 0`
     via exact 17-scaled rank-1 SoS extraction + universal diagonal dominance (`13.9x` headroom)!
4. **`indicator_feasibleL2LocH3`**: Soundness — every genuine 3-AP-free `A ⊆ [0, N)` induces a
   feasible `FeasibleL2LocH3` moment vector of objective `|A|`, proving `r_3(N) ≤ L_2^{loc+}(H_3(N))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SubKrawtchoukCapAndH3Loc

open Lasserre2Cert Lasserre2CapSetBarrier Lasserre2Sharp10

/-! ## Section 1. Shared Order-1 Localizing Infrastructure & Involution Identity -/

/-- Exact evaluation of `(2 - x_a - x_b - x_c) · μ` on an Order-1 union `S : Supp4`. -/
def loc1Eval (a b c : Nat) (μ : Supp4 → Int) (S : Supp4) : Int :=
  2 * μ S - μ (S.insert a) - μ (S.insert b) - μ (S.insert c)

/-- Exact Order-1 hyperedge localizing quadratic form `v^T M_1((2 - x_a - x_b - x_c) · μ) v`
    over rows `{∅} ∪ { {x} : x < N }`. -/
def quadLoc1 (N a b c : Nat) (μ : Supp4 → Int) (v0 : Int) (v : Nat → Int) : Int :=
  v0 * v0 * loc1Eval a b c μ .s0
  + 2 * v0 * sumRange N (fun x => v x * loc1Eval a b c μ (.s1 x))
  + sumRange N (fun x => sumRange N (fun y =>
      v x * v y * loc1Eval a b c μ (Supp4.insert y (.s1 x))))

private theorem sq_nonneg_loc (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h1 := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul_neg] at h1; exact h1

private theorem sumRange_involution {M : Nat} {f : Nat → Nat} (g : Nat → Int)
    (hlt : ∀ x, x < M → f x < M) (hinv : ∀ x, x < M → f (f x) = x) :
    sumRange M (fun x => g (f x)) = sumRange M g := by
  have h1 : ∀ x, x < M → g (f x) = sumRange M (fun y => if y = f x then g y else 0) := by
    intro x hx
    exact (sumRange_single (hlt x hx) (f := g)).symm
  rw [sumRange_congr h1, sumRange_swap]
  apply sumRange_congr; intro y hy
  have h2 : ∀ x, x < M → (if y = f x then g y else 0) = (if x = f y then g y else 0) := by
    intro x hx
    by_cases hxy : y = f x
    · have hfx : x = f y := by rw [hxy, hinv x hx]
      rw [ite_eq_left hxy, ite_eq_left hfx]
    · have hfx : x ≠ f y := fun h => hxy (by rw [h, hinv y hy])
      rw [ite_eq_right hxy, ite_eq_right hfx]
  rw [sumRange_congr h2, sumRange_single (hlt y hy)]

private theorem sumRange_mul_right_loc (M : Nat) (f : Nat → Int) (c : Int) :
    sumRange M (fun i => f i * c) = sumRange M f * c := by
  have hc : ∀ i, i < M → f i * c = c * f i := fun i _ => Int.mul_comm _ _
  rw [sumRange_congr hc, sumRange_mul_left, Int.mul_comm]

private theorem sumRange_mul_sumRange (M : Nat) (f g : Nat → Int) :
    sumRange M f * sumRange M g = sumRange M (fun x => sumRange M (fun y => f x * g y)) := by
  have h1 : ∀ x, x < M → sumRange M (fun y => f x * g y) = f x * sumRange M g :=
    fun x _ => sumRange_mul_left M (f x) g
  rw [sumRange_congr h1, sumRange_mul_right_loc]

private theorem sumRange_split_triple {N a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < N) (f : Nat → Int) :
    sumRange N f = f a + f b + f c +
      sumRange N (fun x => if x = a ∨ x = b ∨ x = c then 0 else f x) := by
  have ha : a < N := Nat.lt_trans (Nat.lt_trans hab hbc) hc
  have hb : b < N := Nat.lt_trans hbc hc
  have hrew : ∀ x, x < N → f x =
      (if x = a then f x else 0) + (if x = b then f x else 0) + (if x = c then f x else 0) +
      (if x = a ∨ x = b ∨ x = c then 0 else f x) := by
    intro x _
    have hab' : a ≠ b := by omega
    have hac' : a ≠ c := by omega
    have hba' : b ≠ a := by omega
    have hbc' : b ≠ c := by omega
    have hca' : c ≠ a := by omega
    have hcb' : c ≠ b := by omega
    by_cases hxa : x = a
    · rw [hxa]; simp [hab', hac']
    · by_cases hxb : x = b
      · rw [hxb]; simp [hba', hbc']
      · by_cases hxc : x = c
        · rw [hxc]; simp [hca', hcb']
        · simp [hxa, hxb, hxc]
  rw [sumRange_congr hrew, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_single ha, sumRange_single hb, sumRange_single hc]

private def absIntLoc (x : Int) : Int := if 0 ≤ x then x else -x

private theorem amgm_int_loc (c x y : Int) :
    -(absIntLoc c * (x * x) + absIntLoc c * (y * y)) ≤ 2 * (x * y * c) := by
  have h1 : 0 ≤ (x + y) * (x + y) := sq_nonneg_loc (x + y)
  have h2 : 0 ≤ (x - y) * (x - y) := sq_nonneg_loc (x - y)
  have he1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  have he2 : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  unfold absIntLoc
  by_cases hc : 0 ≤ c
  · rw [ite_eq_left hc]
    have hm := Int.mul_nonneg hc (show 0 ≤ x * x + y * y + 2 * (x * y) by omega)
    rw [Int.mul_add, Int.mul_add, Int.mul_comm c (x * x), Int.mul_comm c (y * y)] at hm
    have ha : c * (2 * (x * y)) = 2 * (x * y * c) := by ac_rfl
    rw [ha] at hm; rw [Int.mul_comm c (x * x), Int.mul_comm c (y * y)]; omega
  · rw [ite_eq_right hc]
    have hnc : 0 ≤ -c := by omega
    have hm := Int.mul_nonneg hnc (show 0 ≤ x * x + y * y - 2 * (x * y) by omega)
    rw [Int.mul_sub, Int.mul_add] at hm
    have ha : (-c) * (2 * (x * y)) = -(2 * (x * y * c)) := by
      have : (-c) * (2 * (x * y)) = -(c * (2 * (x * y))) := Int.neg_mul _ _
      rw [this]; congr 1; ac_rfl
    rw [ha] at hm; omega

/-! ## Section 2. Part 1 — Exact Zero-Residual Localizing Cap-Set Barrier (`Cap(F_3^n) ≥ 3^(n-1)`) -/

/-- Full Localizing Order-2 Lasserre feasibility on `Cap(F_3^n)`:
    BOTH `FeasibleL2F3 n D μ` (`M_2(μ) ⪰ 0`) AND EVERY Order-1 affine-line localizing
    matrix `M_1((2 - x_a - x_b - x_c) · μ) ⪰ 0`! -/
structure FeasibleL2LocF3 (n : Nat) (D : Int) (μ : Supp4 → Int) : Prop where
  moment : FeasibleL2F3 n D μ
  loc1_psd : ∀ a b c : Nat, a < b → b < c → c < 3 ^ n → f3Third n a b = c →
    ∀ (v0 : Int) (v : Nat → Int), 0 ≤ quadLoc1 (3 ^ n) a b c μ v0 v

/-- Indicator moment vector of a subset `A : Nat → Bool` of `[0, N)`. -/
def indMu (A : Nat → Bool) : Supp4 → Int
  | .s0 => 1
  | .s1 a => if A a then 1 else 0
  | .s2 a b => if A a && A b then 1 else 0
  | .s3 a b c => if A a && A b && A c then 1 else 0
  | .s4 a b c d => if A a && A b && A c && A d then 1 else 0

private theorem indMu_insert_le2 (A : Nat → Bool) (x : Nat) (S : Supp4)
    (hS : S = .s0 ∨ (∃ a, S = .s1 a) ∨ (∃ a b, S = .s2 a b)) :
    indMu A (S.insert x) = (if A x then 1 else 0) * indMu A S := by
  rcases hS with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · dsimp only [Supp4.insert, indMu]; cases A x <;> rfl
  · dsimp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; dsimp only [indMu]; cases A x <;> cases A a <;> rfl
    · by_cases h2 : x = a
      · rw [ite_eq_right h1, ite_eq_left h2, h2]; dsimp only [indMu]; cases A a <;> rfl
      · rw [ite_eq_right h1, ite_eq_right h2]; dsimp only [indMu]; cases A x <;> cases A a <;> rfl
  · dsimp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; dsimp only [indMu]; cases A x <;> cases A a <;> cases A b <;> rfl
    · by_cases h2 : x = a
      · rw [ite_eq_right h1, ite_eq_left h2, h2]; dsimp only [indMu]; cases A a <;> cases A b <;> rfl
      · by_cases h3 : x < b
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; dsimp only [indMu]; cases A x <;> cases A a <;> cases A b <;> rfl
        · by_cases h4 : x = b
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, h4]; dsimp only [indMu]; cases A a <;> cases A b <;> rfl
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]; dsimp only [indMu]; cases A x <;> cases A a <;> cases A b <;> rfl

/-- Exact indicator factorization of `quadLoc1` for any subset `A` not containing `{a, b, c}`. -/
theorem quadLoc1_indMu_nonneg (N a b c : Nat) (A : Nat → Bool)
    (hfree : ¬ (A a = true ∧ A b = true ∧ A c = true)) (v0 : Int) (v : Nat → Int) :
    0 ≤ quadLoc1 N a b c (indMu A) v0 v := by
  let gA : Int := 2 - (if A a then 1 else 0) - (if A b then 1 else 0) - (if A c then 1 else 0)
  have hgA : 0 ≤ gA := by
    dsimp only [gA]
    cases ha : A a <;> cases hb : A b <;> cases hc : A c <;> simp_all
  have hle2_pair : ∀ x y, Supp4.insert y (.s1 x) = .s0 ∨
      (∃ u, Supp4.insert y (.s1 x) = .s1 u) ∨ (∃ u w, Supp4.insert y (.s1 x) = .s2 u w) := by
    intro x y; dsimp only [Supp4.insert]
    by_cases h1 : y < x
    · rw [ite_eq_left h1]; exact Or.inr (Or.inr ⟨y, x, rfl⟩)
    · by_cases h2 : y = x
      · rw [ite_eq_right h1, ite_eq_left h2]; exact Or.inr (Or.inl ⟨x, rfl⟩)
      · rw [ite_eq_right h1, ite_eq_right h2]; exact Or.inr (Or.inr ⟨x, y, rfl⟩)
  have heval : ∀ S : Supp4, (S = .s0 ∨ (∃ u, S = .s1 u) ∨ (∃ u w, S = .s2 u w)) →
      loc1Eval a b c (indMu A) S = gA * indMu A S := by
    intro S hS
    unfold loc1Eval
    rw [indMu_insert_le2 A a S hS, indMu_insert_le2 A b S hS, indMu_insert_le2 A c S hS]
    dsimp only [gA]; rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
  let S_lin : Int := v0 + sumRange N (fun x => if A x then v x else 0)
  have hquad : quadLoc1 N a b c (indMu A) v0 v = gA * (S_lin * S_lin) := by
    unfold quadLoc1
    rw [heval .s0 (Or.inl rfl), show indMu A .s0 = 1 from rfl, Int.mul_one]
    have hrow1 : sumRange N (fun x => v x * loc1Eval a b c (indMu A) (.s1 x)) =
        gA * sumRange N (fun x => if A x then v x else 0) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro x _
      rw [heval (.s1 x) (Or.inr (Or.inl ⟨x, rfl⟩))]
      dsimp only [indMu]; cases A x <;> simp <;> ac_rfl
    have hrow2 : sumRange N (fun x => sumRange N (fun y =>
          v x * v y * loc1Eval a b c (indMu A) (Supp4.insert y (.s1 x)))) =
        gA * (sumRange N (fun x => if A x then v x else 0) * sumRange N (fun x => if A x then v x else 0)) := by
      rw [sumRange_mul_sumRange, ← sumRange_mul_left]
      apply sumRange_congr; intro x _
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro y _
      rw [heval _ (hle2_pair x y), indMu_insert_le2 A y (.s1 x) (Or.inr (Or.inl ⟨x, rfl⟩))]
      dsimp only [indMu]; cases A x <;> cases A y <;> simp <;> ac_rfl
    rw [hrow1, hrow2]
    dsimp only [S_lin]
    have hsq : (v0 + sumRange N (fun x => if A x then v x else 0)) *
        (v0 + sumRange N (fun x => if A x then v x else 0)) =
        v0 * v0 + 2 * v0 * sumRange N (fun x => if A x then v x else 0) +
        sumRange N (fun x => if A x then v x else 0) * sumRange N (fun x => if A x then v x else 0) := by
      have h2 : 2 * v0 * sumRange N (fun x => if A x then v x else 0) =
          v0 * sumRange N (fun x => if A x then v x else 0) + v0 * sumRange N (fun x => if A x then v x else 0) := by
        rw [show (2 : Int) * v0 = v0 + v0 by omega, Int.add_mul]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (sumRange N _) v0, h2]; omega
    rw [hsq, Int.mul_add, Int.mul_add]
    have e1 : v0 * v0 * gA = gA * (v0 * v0) := Int.mul_comm _ _
    have e2 : 2 * v0 * (gA * sumRange N (fun x => if A x then v x else 0)) =
        gA * (2 * v0 * sumRange N (fun x => if A x then v x else 0)) := by ac_rfl
    omega
  rw [hquad]
  exact Int.mul_nonneg hgA (sq_nonneg_loc S_lin)

/-- Exact entry evaluation of `loc1Eval a b c (muCap n)` on every Order-1 support in `F_3^n`! -/
private theorem loc1Eval_muCap_s0 (n a b c : Nat) :
    loc1Eval a b c (muCap n) .s0 = 162 := by
  unfold loc1Eval; rfl

private theorem loc1Eval_muCap_s1 {n a b c x : Nat}
    (hab : a < b) (hbc : b < c) :
    loc1Eval a b c (muCap n) (.s1 x) =
      if x = a ∨ x = b ∨ x = c then 18 else 54 := by
  unfold loc1Eval
  have h1 : ∀ u : Nat, muCap n (Supp4.insert u (.s1 x)) = if u = x then 54 else 18 := by
    intro u; dsimp only [Supp4.insert]
    by_cases hlt : u < x
    · rw [ite_eq_left hlt, ite_eq_right (by omega)]; rfl
    · by_cases heq : u = x
      · rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_left heq]; rfl
      · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_right heq]; rfl
  rw [h1 a, h1 b, h1 c]
  change 2 * 54 - (if a = x then 54 else 18) - (if b = x then 54 else 18) - (if c = x then 54 else 18) = _
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hba' : b ≠ a := by omega
  have hbc' : b ≠ c := by omega
  have hca' : c ≠ a := by omega
  have hcb' : c ≠ b := by omega
  by_cases hxa : x = a
  · rw [hxa]; simp [hba', hca']
  · by_cases hxb : x = b
    · rw [hxb]; simp [hab', hcb']
    · by_cases hxc : x = c
      · rw [hxc]; simp [hac', hbc']
      · simp [hxa, hxb, hxc, Ne.symm hxa, Ne.symm hxb, Ne.symm hxc]

private theorem supp4_insert_s1 (y x : Nat) :
    Supp4.insert y (.s1 x) = if y < x then .s2 y x else if y = x then .s1 x else .s2 x y := rfl

private theorem muCap_insert_pair_f3 {n u x y : Nat}
    (hx : x < 3 ^ n) (hy : y < 3 ^ n) (hu : u < 3 ^ n) (hxy : x ≠ y) :
    muCap n (Supp4.insert u (Supp4.insert y (.s1 x))) =
      if u = x ∨ u = y then 18 else if f3Third n x y = u then 0 else 6 := by
  -- Helper for sorted pair `p < q`
  have hsorted : ∀ p q : Nat, p < q → q < 3 ^ n →
      muCap n (Supp4.insert u (.s2 p q)) =
        if u = p ∨ u = q then 18 else if f3Third n p q = u then 0 else 6 := by
    intro p q hpq hq
    have hp : p < 3 ^ n := Nat.lt_trans hpq hq
    dsimp only [Supp4.insert]
    by_cases h1 : u < p
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ (u = p ∨ u = q))]
      dsimp only [muCap]
      by_cases hL : f3Third n u p = q
      · have hL' : f3Third n p q = u := by
          rw [f3Third_comm n u p] at hL; exact (f3Third_rot1 hp hu hq).mp hL
        rw [beq_iff_eq.mpr hL, ite_eq_left hL']; rfl
      · have hL' : f3Third n p q ≠ u := fun h => hL ((f3Third_rot2 hu hp hq).mpr h)
        rw [beq_false_of_ne hL, ite_eq_right hL']; rfl
    · by_cases h2 : u = p
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inl h2)]; rfl
      · by_cases h3 : u < q
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right (by omega : ¬ (u = p ∨ u = q))]
          dsimp only [muCap]
          by_cases hL : f3Third n p u = q
          · have hL' : f3Third n p q = u := (f3Third_rot1 hp hu hq).mp hL
            rw [beq_iff_eq.mpr hL, ite_eq_left hL']; rfl
          · have hL' : f3Third n p q ≠ u := fun h => hL ((f3Third_rot1 hp hq hu).mp h)
            rw [beq_false_of_ne hL, ite_eq_right hL']; rfl
        · by_cases h4 : u = q
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, ite_eq_left (Or.inr h4)]; rfl
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
                ite_eq_right (by omega : ¬ (u = p ∨ u = q))]
            dsimp only [muCap]
            by_cases hL : f3Third n p q = u
            · rw [beq_iff_eq.mpr hL, ite_eq_left hL]; rfl
            · rw [beq_false_of_ne hL, ite_eq_right hL]; rfl
  rw [supp4_insert_s1]
  by_cases hyx : y < x
  · rw [ite_eq_left hyx, hsorted y x hyx hx]
    rw [f3Third_comm n y x]
    by_cases h : u = x ∨ u = y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
  · have hxy_lt : x < y := by omega
    rw [ite_eq_right hyx, ite_eq_right (by omega : y ≠ x)]
    exact hsorted x y hxy_lt hy

private theorem f3Third_in_line_cases {n a b c : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hline : f3Third n a b = c) :
    (f3Third n a c = b ∧ f3Third n b c = a) := by
  have h1 : f3Third n a c = b := (f3Third_rot1 ha hb hc).mp hline
  have h2 : f3Third n b c = a := by
    rw [f3Third_comm n a b] at hline
    exact (f3Third_rot1 hb ha hc).mp hline
  exact ⟨h1, h2⟩

/-- Exact evaluation of `loc1Eval a b c (muCap n) (Supp4.insert y (.s1 x))` across all 5 cases! -/
private theorem loc1Eval_muCap_pair {n a b c x y : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < 3 ^ n) (hline : f3Third n a b = c)
    (hx : x < 3 ^ n) (hy : y < 3 ^ n) :
    loc1Eval a b c (muCap n) (Supp4.insert y (.s1 x)) =
      if x = y then
        (if x = a ∨ x = b ∨ x = c then 18 else 54)
      else if (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) then 0
      else if (x = a ∨ x = b ∨ x = c) ∨ (y = a ∨ y = b ∨ y = c) then 6
      else 18 + 6 * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)) := by
  have ha : a < 3 ^ n := Nat.lt_trans (Nat.lt_trans hab hbc) hc
  have hb : b < 3 ^ n := Nat.lt_trans hbc hc
  have hrot := f3Third_in_line_cases ha hb hc hline
  by_cases hxy : x = y
  · subst hxy
    have hins : Supp4.insert x (.s1 x) = .s1 x := by dsimp only [Supp4.insert]; simp
    rw [ite_eq_left rfl, hins, loc1Eval_muCap_s1 hab hbc]
  · rw [ite_eq_right hxy]
    have hbase : muCap n (Supp4.insert y (.s1 x)) = 18 := by
      dsimp only [Supp4.insert]
      by_cases hlt : y < x
      · rw [ite_eq_left hlt]; rfl
      · rw [ite_eq_right hlt, ite_eq_right (by omega : y ≠ x)]; rfl
    unfold loc1Eval
    rw [hbase, muCap_insert_pair_f3 hx hy ha hxy, muCap_insert_pair_f3 hx hy hb hxy, muCap_insert_pair_f3 hx hy hc hxy]
    have hiff : ∀ u : Nat, u < 3 ^ n → (f3Third n x y = u ↔ y = f3Third n x u) := by
      intro u hu
      constructor
      · intro h; exact ((f3Third_rot1 hx hy hu).mp h).symm
      · intro h; exact (f3Third_rot1 hx hu hy).mp h.symm
    by_cases hxin : x = a ∨ x = b ∨ x = c
    · by_cases hyin : y = a ∨ y = b ∨ y = c
      · have hRHS :
            (if (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) then (0 : Int)
             else if (x = a ∨ x = b ∨ x = c) ∨ (y = a ∨ y = b ∨ y = c) then 6
             else 18 + 6 * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) = 0 :=
          ite_eq_left ⟨hxin, hyin⟩
        rw [hRHS]
        rcases hxin with hxa | hxb | hxc <;> rcases hyin with hya | hyb | hyc
        · exact False.elim (hxy (hxa.trans hya.symm))
        · rw [hxa, hyb]; simp [show c ≠ a by omega, show c ≠ b by omega, hline]
        · rw [hxa, hyc]; simp [show b ≠ a by omega, show b ≠ c by omega, hrot.1]
        · rw [hxb, hya, f3Third_comm n b a]; simp [show c ≠ b by omega, show c ≠ a by omega, hline]
        · exact False.elim (hxy (hxb.trans hyb.symm))
        · rw [hxb, hyc]; simp [show a ≠ b by omega, show a ≠ c by omega, hrot.2]
        · rw [hxc, hya, f3Third_comm n c a]; simp [show b ≠ c by omega, show b ≠ a by omega, hrot.1]
        · rw [hxc, hyb, f3Third_comm n c b]; simp [show a ≠ c by omega, show a ≠ b by omega, hrot.2]
        · exact False.elim (hxy (hxc.trans hyc.symm))
      · have hRHS :
            (if (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) then (0 : Int)
             else if (x = a ∨ x = b ∨ x = c) ∨ (y = a ∨ y = b ∨ y = c) then 6
             else 18 + 6 * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) = 6 := by
          rw [ite_eq_right (fun h => hyin h.2), ite_eq_left (Or.inl hxin)]
        rw [hRHS]
        have hno : ∀ u : Nat, u < 3 ^ n → (u = a ∨ u = b ∨ u = c) → u ≠ x → f3Third n x y ≠ u := by
          intro u hu huin hux hEq
          have hyu : y = f3Third n x u := (hiff u hu).mp hEq
          apply hyin; rw [hyu]
          rcases hxin with hxa | hxb | hxc <;> rcases huin with hua | hub | huc
          · exact False.elim (hux (hua.trans hxa.symm))
          · rw [hxa, hub]; exact Or.inr (Or.inr hline)
          · rw [hxa, huc]; exact Or.inr (Or.inl hrot.1)
          · rw [hxb, hua, f3Third_comm n b a]; exact Or.inr (Or.inr hline)
          · exact False.elim (hux (hub.trans hxb.symm))
          · rw [hxb, huc]; exact Or.inl hrot.2
          · rw [hxc, hua, f3Third_comm n c a]; exact Or.inr (Or.inl hrot.1)
          · rw [hxc, hub, f3Third_comm n c b]; exact Or.inl hrot.2
          · exact False.elim (hux (huc.trans hxc.symm))
        rcases hxin with hxa | hxb | hxc
        · have hnb := hno b hb (Or.inr (Or.inl rfl)) (by omega)
          have hnc := hno c hc (Or.inr (Or.inr rfl)) (by omega)
          have hyb : b ≠ y := fun h => hyin (Or.inr (Or.inl h.symm))
          have hyc : c ≠ y := fun h => hyin (Or.inr (Or.inr h.symm))
          rw [hxa] at hnb hnc ⊢
          simp [show b ≠ a by omega, show c ≠ a by omega, hyb, hyc, hnb, hnc]
        · have hna := hno a ha (Or.inl rfl) (by omega)
          have hnc := hno c hc (Or.inr (Or.inr rfl)) (by omega)
          have hya : a ≠ y := fun h => hyin (Or.inl h.symm)
          have hyc : c ≠ y := fun h => hyin (Or.inr (Or.inr h.symm))
          rw [hxb] at hna hnc ⊢
          simp [show a ≠ b by omega, show c ≠ b by omega, hya, hyc, hna, hnc]
        · have hna := hno a ha (Or.inl rfl) (by omega)
          have hnb := hno b hb (Or.inr (Or.inl rfl)) (by omega)
          have hya : a ≠ y := fun h => hyin (Or.inl h.symm)
          have hyb : b ≠ y := fun h => hyin (Or.inr (Or.inl h.symm))
          rw [hxc] at hna hnb ⊢
          simp [show a ≠ c by omega, show b ≠ c by omega, hya, hyb, hna, hnb]
    · by_cases hyin : y = a ∨ y = b ∨ y = c
      · have hRHS :
            (if (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) then (0 : Int)
             else if (x = a ∨ x = b ∨ x = c) ∨ (y = a ∨ y = b ∨ y = c) then 6
             else 18 + 6 * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) = 6 := by
          rw [ite_eq_right (fun h => hxin h.1), ite_eq_left (Or.inr hyin)]
        rw [hRHS]
        have hno : ∀ u : Nat, u < 3 ^ n → (u = a ∨ u = b ∨ u = c) → u ≠ y → f3Third n x y ≠ u := by
          intro u hu huin huy hEq
          rw [f3Third_comm n x y] at hEq
          have hxu : x = f3Third n y u := ((f3Third_rot1 hy hx hu).mp hEq).symm
          apply hxin; rw [hxu]
          rcases hyin with hya | hyb | hyc <;> rcases huin with hua | hub | huc
          · exact False.elim (huy (hua.trans hya.symm))
          · rw [hya, hub]; exact Or.inr (Or.inr hline)
          · rw [hya, huc]; exact Or.inr (Or.inl hrot.1)
          · rw [hyb, hua, f3Third_comm n b a]; exact Or.inr (Or.inr hline)
          · exact False.elim (huy (hub.trans hyb.symm))
          · rw [hyb, huc]; exact Or.inl hrot.2
          · rw [hyc, hua, f3Third_comm n c a]; exact Or.inr (Or.inl hrot.1)
          · rw [hyc, hub, f3Third_comm n c b]; exact Or.inl hrot.2
          · exact False.elim (huy (huc.trans hyc.symm))
        rcases hyin with hya | hyb | hyc
        · have hnb := hno b hb (Or.inr (Or.inl rfl)) (by omega)
          have hnc := hno c hc (Or.inr (Or.inr rfl)) (by omega)
          have hxb : b ≠ x := fun h => hxin (Or.inr (Or.inl h.symm))
          have hxc : c ≠ x := fun h => hxin (Or.inr (Or.inr h.symm))
          rw [hya] at hnb hnc ⊢
          simp [show b ≠ a by omega, show c ≠ a by omega, hxb, hxc, hnb, hnc]
        · have hna := hno a ha (Or.inl rfl) (by omega)
          have hnc := hno c hc (Or.inr (Or.inr rfl)) (by omega)
          have hxa : a ≠ x := fun h => hxin (Or.inl h.symm)
          have hxc : c ≠ x := fun h => hxin (Or.inr (Or.inr h.symm))
          rw [hyb] at hna hnc ⊢
          simp [show a ≠ b by omega, show c ≠ b by omega, hxa, hxc, hna, hnc]
        · have hna := hno a ha (Or.inl rfl) (by omega)
          have hnb := hno b hb (Or.inr (Or.inl rfl)) (by omega)
          have hxa : a ≠ x := fun h => hxin (Or.inl h.symm)
          have hxb : b ≠ x := fun h => hxin (Or.inr (Or.inl h.symm))
          rw [hyc] at hna hnb ⊢
          simp [show a ≠ c by omega, show b ≠ c by omega, hxa, hxb, hna, hnb]
      · have hRHS :
            (if (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) then (0 : Int)
             else if (x = a ∨ x = b ∨ x = c) ∨ (y = a ∨ y = b ∨ y = c) then 6
             else 18 + 6 * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) =
            18 + 6 * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)) := by
          rw [ite_eq_right (fun h => hxin h.1), ite_eq_right (by intro h; rcases h with h | h; exact hxin h; exact hyin h)]
        rw [hRHS]
        have hxa : a ≠ x := fun h => hxin (Or.inl h.symm)
        have hxb : b ≠ x := fun h => hxin (Or.inr (Or.inl h.symm))
        have hxc : c ≠ x := fun h => hxin (Or.inr (Or.inr h.symm))
        have hya : a ≠ y := fun h => hyin (Or.inl h.symm)
        have hyb : b ≠ y := fun h => hyin (Or.inr (Or.inl h.symm))
        have hyc : c ≠ y := fun h => hyin (Or.inr (Or.inr h.symm))
        simp only [hxa, hxb, hxc, hya, hyb, hyc, or_self, ↓reduceIte]
        rw [bInt_iff (hiff a ha).symm, bInt_iff (hiff b hb).symm, bInt_iff (hiff c hc).symm]
        unfold bInt
        by_cases h1 : f3Third n x y = a <;> by_cases h2 : f3Third n x y = b <;> by_cases h3 : f3Third n x y = c
        · omega
        · omega
        · omega
        · simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; decide
        · omega
        · simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]; decide
        · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; decide
        · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; decide

private theorem f3Third_self (n x : Nat) (hx : x < 3 ^ n) : f3Third n x x = x := by
  unfold f3Third; rw [f3Add_self_eq_neg, f3Neg_neg n x hx]

/-- Involution property of `x ↦ f3Third n x u` on `[0, 3^n) \ {a, b, c}` for `u ∈ {a, b, c}`! -/
private theorem f3Third_out_inv {n a b c u x : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hline : f3Third n a b = c)
    (huin : u = a ∨ u = b ∨ u = c) (hx : x < 3 ^ n) (hxout : ¬ (x = a ∨ x = b ∨ x = c)) :
    let y := f3Third n x u
    y < 3 ^ n ∧ y ≠ x ∧ ¬ (y = a ∨ y = b ∨ y = c) ∧ f3Third n y u = x := by
  have hu : u < 3 ^ n := by rcases huin with rfl | rfl | rfl <;> assumption
  have hrot := f3Third_in_line_cases ha hb hc hline
  have hylt : f3Third n x u < 3 ^ n := f3Third_lt n x u
  have hyinv : f3Third n (f3Third n x u) u = x := by
    rw [f3Third_comm n (f3Third n x u) u]
    exact (f3Third_rot1 hu hx hylt).mp (by rw [f3Third_comm])
  have hxne : x ≠ u := fun h => hxout (h ▸ huin)
  have hyne : f3Third n x u ≠ x := f3Third_ne_left hx hu hxne
  have hyout : ¬ (f3Third n x u = a ∨ f3Third n x u = b ∨ f3Third n x u = c) := by
    intro hyin
    apply hxout
    have hxu : x = f3Third n (f3Third n x u) u := hyinv.symm
    rw [hxu]
    rcases hyin with hy | hy | hy <;> rcases huin with hu' | hu' | hu'
    · rw [hy, hu', f3Third_self n a ha]; exact Or.inl rfl
    · rw [hy, hu']; exact Or.inr (Or.inr hline)
    · rw [hy, hu']; exact Or.inr (Or.inl hrot.1)
    · rw [hy, hu', f3Third_comm n b a]; exact Or.inr (Or.inr hline)
    · rw [hy, hu', f3Third_self n b hb]; exact Or.inr (Or.inl rfl)
    · rw [hy, hu']; exact Or.inl hrot.2
    · rw [hy, hu', f3Third_comm n c a]; exact Or.inr (Or.inl hrot.1)
    · rw [hy, hu', f3Third_comm n c b]; exact Or.inl hrot.2
    · rw [hy, hu', f3Third_self n c hc]; exact Or.inr (Or.inr rfl)
  exact ⟨hylt, hyne, hyout, hyinv⟩

/-- **EXACT ZERO-RESIDUAL 5-TERM ALGEBRAIC SoS IDENTITY FOR `M_1(g_e · muCap)` (`quadLoc1_muCap_eq_sos`):** -/
theorem quadLoc1_muCap_eq_sos {n a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < 3 ^ n) (hline : f3Third n a b = c)
    (v0 : Int) (v : Nat → Int) :
    let N := 3 ^ n
    let vOut : Nat → Int := fun x => if x = a ∨ x = b ∨ x = c then 0 else v x
    let Sout : Int := sumRange N vOut
    quadLoc1 N a b c (muCap n) v0 v =
      2 * (9 * v0 + v a + v b + v c + 3 * Sout) * (9 * v0 + v a + v b + v c + 3 * Sout)
      + 12 * (v a * v a + v b * v b + v c * v c)
      + 2 * ((v a - v b) * (v a - v b) + (v a - v c) * (v a - v c) + (v b - v c) * (v b - v c))
      + 18 * sumRange N (fun x => vOut x * vOut x)
      + 3 * sumRange N (fun x => (vOut x + vOut (f3Third n x a)) * (vOut x + vOut (f3Third n x a)))
      + 3 * sumRange N (fun x => (vOut x + vOut (f3Third n x b)) * (vOut x + vOut (f3Third n x b)))
      + 3 * sumRange N (fun x => (vOut x + vOut (f3Third n x c)) * (vOut x + vOut (f3Third n x c))) := by
  dsimp only
  have ha : a < 3 ^ n := Nat.lt_trans (Nat.lt_trans hab hbc) hc
  have hb : b < 3 ^ n := Nat.lt_trans hbc hc
  let N := 3 ^ n
  let vOut : Nat → Int := fun x => if x = a ∨ x = b ∨ x = c then 0 else v x
  let Sout : Int := sumRange N vOut
  let Se : Int := v a + v b + v c
  -- Step 1: Expand the 3 matching sums `∑_{x} (vOut x + vOut (f3Third n x u))^2` using our 4-line involution lemma!
  have hmatch : ∀ u : Nat, (u = a ∨ u = b ∨ u = c) →
      sumRange N (fun x => (vOut x + vOut (f3Third n x u)) * (vOut x + vOut (f3Third n x u))) =
      2 * sumRange N (fun x => vOut x * vOut x) +
      2 * sumRange N (fun x => sumRange N (fun y => vOut x * vOut y * bInt (y = f3Third n x u))) := by
    intro u huin
    have hu : u < N := by rcases huin with rfl | rfl | rfl <;> assumption
    have hsq : ∀ x, x < N →
        (vOut x + vOut (f3Third n x u)) * (vOut x + vOut (f3Third n x u)) =
        vOut x * vOut x + vOut (f3Third n x u) * vOut (f3Third n x u) +
        2 * (vOut x * vOut (f3Third n x u)) := by
      intro x _; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (vOut (f3Third n x u)) (vOut x)]; omega
    rw [sumRange_congr hsq, sumRange_add_fn, sumRange_add_fn, sumRange_mul_left]
    have hinv_sum : sumRange N (fun x => vOut (f3Third n x u) * vOut (f3Third n x u)) =
        sumRange N (fun x => vOut x * vOut x) :=
      sumRange_involution (fun x => vOut x * vOut x)
        (fun x _ => f3Third_lt n x u)
        (fun x hx => by
          rw [f3Third_comm n (f3Third n x u) u]
          exact (f3Third_rot1 hu hx (f3Third_lt n x u)).mp (by rw [f3Third_comm]))
    have hcross : sumRange N (fun x => vOut x * vOut (f3Third n x u)) =
        sumRange N (fun x => sumRange N (fun y => vOut x * vOut y * bInt (y = f3Third n x u))) := by
      apply sumRange_congr; intro x hx
      have hterm : ∀ y, y < N →
          vOut x * vOut y * bInt (y = f3Third n x u) =
          if y = f3Third n x u then vOut x * vOut y else 0 := by
        intro y _; unfold bInt; split <;> simp
      rw [sumRange_congr hterm, sumRange_single (f3Third_lt n x u)]
    rw [hinv_sum, hcross]; omega
  -- Step 2: Expand `quadLoc1` by splitting `sumRange N` into `{a, b, c}` and `vOut`!
  have hlin : sumRange N (fun x => v x * loc1Eval a b c (muCap n) (.s1 x)) = 18 * Se + 54 * Sout := by
    have hrew : ∀ x, x < N → v x * loc1Eval a b c (muCap n) (.s1 x) =
        if x = a ∨ x = b ∨ x = c then 18 * v x else 54 * v x := by
      intro x _; rw [loc1Eval_muCap_s1 hab hbc]; split <;> omega
    rw [sumRange_congr hrew, sumRange_split_triple hab hbc hc]
    have htail : sumRange N (fun x => if x = a ∨ x = b ∨ x = c then 0 else if x = a ∨ x = b ∨ x = c then 18 * v x else 54 * v x) =
        54 * Sout := by
      dsimp only [Sout, vOut]; rw [← sumRange_mul_left]
      apply sumRange_congr; intro x _; split <;> omega
    simp only [or_true, true_or, ↓reduceIte]
    rw [htail]; dsimp only [Se]; omega
  have hbilin : sumRange N (fun x => sumRange N (fun y =>
        v x * v y * loc1Eval a b c (muCap n) (Supp4.insert y (.s1 x)))) =
      18 * (v a * v a + v b * v b + v c * v c)
      + 12 * Se * Sout
      + 36 * sumRange N (fun x => vOut x * vOut x)
      + 18 * (Sout * Sout)
      + 6 * sumRange N (fun x => sumRange N (fun y =>
          vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)))) := by
    -- Compute inner sum for fixed `x < N`!
    have hinner : ∀ x, x < N →
        sumRange N (fun y => v x * v y * loc1Eval a b c (muCap n) (Supp4.insert y (.s1 x))) =
        if x = a ∨ x = b ∨ x = c then
          18 * (v x * v x) + 6 * v x * Sout
        else
          6 * v x * Se + 36 * (v x * v x) + 18 * v x * Sout +
          6 * sumRange N (fun y => vOut x * vOut y *
            (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) := by
      intro x hx
      rw [sumRange_split_triple hab hbc hc]
      by_cases hxin : x = a ∨ x = b ∨ x = c
      · rw [ite_eq_left hxin]
        have hE : v x * v a * loc1Eval a b c (muCap n) (Supp4.insert a (.s1 x)) +
            v x * v b * loc1Eval a b c (muCap n) (Supp4.insert b (.s1 x)) +
            v x * v c * loc1Eval a b c (muCap n) (Supp4.insert c (.s1 x)) = 18 * (v x * v x) := by
          rw [loc1Eval_muCap_pair hab hbc hc hline hx ha,
              loc1Eval_muCap_pair hab hbc hc hline hx hb,
              loc1Eval_muCap_pair hab hbc hc hline hx hc]
          rcases hxin with hxa | hxb | hxc
          · rw [hxa]; simp [show a ≠ b by omega, show b ≠ a by omega, show a ≠ c by omega, show c ≠ a by omega]; ac_rfl
          · rw [hxb]; simp [show a ≠ b by omega, show b ≠ a by omega, show b ≠ c by omega, show c ≠ b by omega]; ac_rfl
          · rw [hxc]; simp [show a ≠ c by omega, show c ≠ a by omega, show b ≠ c by omega, show c ≠ b by omega]; ac_rfl
        have hOut : sumRange N (fun y => if y = a ∨ y = b ∨ y = c then 0 else
              v x * v y * loc1Eval a b c (muCap n) (Supp4.insert y (.s1 x))) = 6 * v x * Sout := by
          dsimp only [Sout, vOut]; rw [← sumRange_mul_left]
          apply sumRange_congr; intro y hy
          by_cases hyin : y = a ∨ y = b ∨ y = c
          · simp [hyin]
          · rw [ite_eq_right hyin, ite_eq_right hyin, loc1Eval_muCap_pair hab hbc hc hline hx hy]
            have hne : x ≠ y := fun h => hyin (h ▸ hxin)
            rw [ite_eq_right hne, ite_eq_right (fun h => hyin h.2), ite_eq_left (Or.inl hxin)]; ac_rfl
        rw [hE, hOut]
      · rw [ite_eq_right hxin]
        have hE : v x * v a * loc1Eval a b c (muCap n) (Supp4.insert a (.s1 x)) +
            v x * v b * loc1Eval a b c (muCap n) (Supp4.insert b (.s1 x)) +
            v x * v c * loc1Eval a b c (muCap n) (Supp4.insert c (.s1 x)) = 6 * v x * Se := by
          rw [loc1Eval_muCap_pair hab hbc hc hline hx ha,
              loc1Eval_muCap_pair hab hbc hc hline hx hb,
              loc1Eval_muCap_pair hab hbc hc hline hx hc]
          have hxa : x ≠ a := fun h => hxin (Or.inl h)
          have hxb : x ≠ b := fun h => hxin (Or.inr (Or.inl h))
          have hxc : x ≠ c := fun h => hxin (Or.inr (Or.inr h))
          simp [hxa, hxb, hxc]
          dsimp only [Se]; rw [Int.mul_add, Int.mul_add]
          have e1 : v x * v a * 6 = 6 * v x * v a := by ac_rfl
          have e2 : v x * v b * 6 = 6 * v x * v b := by ac_rfl
          have e3 : v x * v c * 6 = 6 * v x * v c := by ac_rfl
          omega
        have hOut : sumRange N (fun y => if y = a ∨ y = b ∨ y = c then 0 else
              v x * v y * loc1Eval a b c (muCap n) (Supp4.insert y (.s1 x))) =
            36 * (v x * v x) + 18 * v x * Sout +
            6 * sumRange N (fun y => vOut x * vOut y *
              (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) := by
          have hsplit : ∀ y, y < N →
              (if y = a ∨ y = b ∨ y = c then 0 else v x * v y * loc1Eval a b c (muCap n) (Supp4.insert y (.s1 x))) =
              (if y = x then 36 * (v x * v x) else 0) +
              (18 * v x) * vOut y +
              6 * (vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) := by
            intro y hy
            by_cases hyin : y = a ∨ y = b ∨ y = c
            · have hyx : y ≠ x := fun h => hxin (h ▸ hyin)
              simp [vOut, hyin, hyx]
            · rw [ite_eq_right hyin, loc1Eval_muCap_pair hab hbc hc hline hx hy]
              have hvx : vOut x = v x := ite_eq_right hxin
              have hvy : vOut y = v y := ite_eq_right hyin
              rw [hvx, hvy]
              by_cases hxy : x = y
              · subst hxy
                have hna := (f3Third_out_inv ha hb hc hline (Or.inl rfl) hx hxin).2.1
                have hnb := (f3Third_out_inv ha hb hc hline (Or.inr (Or.inl rfl)) hx hxin).2.1
                have hnc := (f3Third_out_inv ha hb hc hline (Or.inr (Or.inr rfl)) hx hxin).2.1
                simp only [ite_eq_right hxin, bInt_neg (Ne.symm hna), bInt_neg (Ne.symm hnb), bInt_neg (Ne.symm hnc), ↓reduceIte]
                have e1 : v x * v x * 54 = 36 * (v x * v x) + 18 * v x * v x := by
                  have : 18 * v x * v x = 18 * (v x * v x) := by ac_rfl
                  omega
                omega
              · rw [ite_eq_right hxy, ite_eq_right (fun h => hxin h.1),
                    ite_eq_right (by intro h; rcases h with h | h; exact hxin h; exact hyin h),
                    ite_eq_right (Ne.symm hxy)]
                have e1 : v x * v y * (18 + 6 * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) =
                    18 * v x * v y + 6 * (v x * v y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) := by
                  rw [Int.mul_add]; have h1 : v x * v y * 18 = 18 * v x * v y := by ac_rfl
                  have h2 : v x * v y * (6 * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) =
                      6 * (v x * v y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) := by ac_rfl
                  omega
                omega
          rw [sumRange_congr hsplit, sumRange_add_fn, sumRange_add_fn,
              sumRange_single hx, sumRange_mul_left, sumRange_mul_left]
        rw [hE, hOut]; omega
    rw [sumRange_congr hinner, sumRange_split_triple hab hbc hc]
    simp only [or_true, true_or, ↓reduceIte]
    have htail : sumRange N (fun x => if x = a ∨ x = b ∨ x = c then 0 else
          if x = a ∨ x = b ∨ x = c then 18 * (v x * v x) + 6 * v x * Sout
          else 6 * v x * Se + 36 * (v x * v x) + 18 * v x * Sout +
            6 * sumRange N (fun y => vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)))) =
        6 * Sout * Se + 36 * sumRange N (fun x => vOut x * vOut x) + 18 * (Sout * Sout) +
        6 * sumRange N (fun x => sumRange N (fun y => vOut x * vOut y *
          (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)))) := by
      have hrew : ∀ x, x < N →
          (if x = a ∨ x = b ∨ x = c then 0 else
            if x = a ∨ x = b ∨ x = c then 18 * (v x * v x) + 6 * v x * Sout
            else 6 * v x * Se + 36 * (v x * v x) + 18 * v x * Sout +
              6 * sumRange N (fun y => vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)))) =
          6 * Se * vOut x + 36 * (vOut x * vOut x) + 18 * Sout * vOut x +
          6 * sumRange N (fun y => vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) := by
        intro x _
        by_cases hxin : x = a ∨ x = b ∨ x = c
        · have hv0 : vOut x = 0 := ite_eq_left hxin
          have hz : sumRange N (fun y => vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c))) = 0 :=
            sumRange_eq_zero (fun _ _ => by rw [hv0]; simp)
          rw [ite_eq_left hxin, hz, hv0]; simp
        · have hvx : vOut x = v x := ite_eq_right hxin
          rw [ite_eq_right hxin, ite_eq_right hxin, hvx]
          have e1 : 6 * v x * Se = 6 * Se * v x := by ac_rfl
          have e2 : 18 * v x * Sout = 18 * Sout * v x := by ac_rfl
          omega
      rw [sumRange_congr hrew, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
          sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left]
      change 6 * Se * Sout + 36 * sumRange N (fun x => vOut x * vOut x) + 18 * Sout * Sout +
          6 * sumRange N (fun x => sumRange N (fun y => vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)))) = _
      have e1 : 6 * Se * Sout = 6 * Sout * Se := by ac_rfl
      have e2 : 18 * Sout * Sout = 18 * (Sout * Sout) := by ac_rfl
      omega
    rw [htail]
    have he1 : 6 * v a * Sout + 6 * v b * Sout + 6 * v c * Sout = 6 * Se * Sout := by
      dsimp only [Se]; rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
    have he2 : 6 * Sout * Se = 6 * Se * Sout := by ac_rfl
    have he3 : 6 * Se * Sout + 6 * Se * Sout = 12 * Se * Sout := by
      rw [show (12 : Int) * Se = 6 * Se + 6 * Se by omega, Int.add_mul]
    omega
  -- Step 3: Combine LHS and RHS via exact integer polynomial identity!
  have hmatch_sum :
      3 * sumRange N (fun x => (vOut x + vOut (f3Third n x a)) * (vOut x + vOut (f3Third n x a))) +
      3 * sumRange N (fun x => (vOut x + vOut (f3Third n x b)) * (vOut x + vOut (f3Third n x b))) +
      3 * sumRange N (fun x => (vOut x + vOut (f3Third n x c)) * (vOut x + vOut (f3Third n x c))) =
      18 * sumRange N (fun x => vOut x * vOut x) +
      6 * sumRange N (fun x => sumRange N (fun y =>
        vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)))) := by
    rw [hmatch a (Or.inl rfl), hmatch b (Or.inr (Or.inl rfl)), hmatch c (Or.inr (Or.inr rfl))]
    have hcomb :
        sumRange N (fun x => sumRange N (fun y => vOut x * vOut y * bInt (y = f3Third n x a))) +
        sumRange N (fun x => sumRange N (fun y => vOut x * vOut y * bInt (y = f3Third n x b))) +
        sumRange N (fun x => sumRange N (fun y => vOut x * vOut y * bInt (y = f3Third n x c))) =
        sumRange N (fun x => sumRange N (fun y =>
          vOut x * vOut y * (bInt (y = f3Third n x a) + bInt (y = f3Third n x b) + bInt (y = f3Third n x c)))) := by
      rw [← sumRange_add_fn, ← sumRange_add_fn]
      apply sumRange_congr; intro x _
      rw [← sumRange_add_fn, ← sumRange_add_fn]
      apply sumRange_congr; intro y _
      rw [Int.mul_add, Int.mul_add]
    omega
  unfold quadLoc1
  rw [loc1Eval_muCap_s0, hlin, hbilin]
  have hsq_exp :
      2 * (9 * v0 + v a + v b + v c + 3 * Sout) * (9 * v0 + v a + v b + v c + 3 * Sout) +
      12 * (v a * v a + v b * v b + v c * v c) +
      2 * ((v a - v b) * (v a - v b) + (v a - v c) * (v a - v c) + (v b - v c) * (v b - v c)) =
      162 * (v0 * v0) + 36 * v0 * Se + 108 * v0 * Sout +
      18 * (v a * v a + v b * v b + v c * v c) + 12 * Se * Sout + 18 * (Sout * Sout) := by
    dsimp only [Se]
    -- Expand cleanly via `grind` on pure `Int`!
    grind
  grind

theorem quadLoc1_muCap_nonneg {n a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < 3 ^ n) (hline : f3Third n a b = c)
    (v0 : Int) (v : Nat → Int) :
    0 ≤ quadLoc1 (3 ^ n) a b c (muCap n) v0 v := by
  rw [quadLoc1_muCap_eq_sos hab hbc hc hline]
  dsimp only
  have h1 : 0 ≤ 2 * (9 * v0 + v a + v b + v c + 3 * sumRange (3 ^ n) (fun x => if x = a ∨ x = b ∨ x = c then 0 else v x)) *
      (9 * v0 + v a + v b + v c + 3 * sumRange (3 ^ n) (fun x => if x = a ∨ x = b ∨ x = c then 0 else v x)) := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (sq_nonneg_loc _)
  have h2 : 0 ≤ 12 * (v a * v a + v b * v b + v c * v c) :=
    Int.mul_nonneg (by decide) (by have := sq_nonneg_loc (v a); have := sq_nonneg_loc (v b); have := sq_nonneg_loc (v c); omega)
  have h3 : 0 ≤ 2 * ((v a - v b) * (v a - v b) + (v a - v c) * (v a - v c) + (v b - v c) * (v b - v c)) :=
    Int.mul_nonneg (by decide) (by have := sq_nonneg_loc (v a - v b); have := sq_nonneg_loc (v a - v c); have := sq_nonneg_loc (v b - v c); omega)
  have h4 : 0 ≤ 18 * sumRange (3 ^ n) (fun x => (if x = a ∨ x = b ∨ x = c then 0 else v x) * (if x = a ∨ x = b ∨ x = c then 0 else v x)) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sq_nonneg_loc _))
  have h5a : 0 ≤ 3 * sumRange (3 ^ n) (fun x =>
      ((if x = a ∨ x = b ∨ x = c then 0 else v x) + (if f3Third n x a = a ∨ f3Third n x a = b ∨ f3Third n x a = c then 0 else v (f3Third n x a))) *
      ((if x = a ∨ x = b ∨ x = c then 0 else v x) + (if f3Third n x a = a ∨ f3Third n x a = b ∨ f3Third n x a = c then 0 else v (f3Third n x a)))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sq_nonneg_loc _))
  have h5b : 0 ≤ 3 * sumRange (3 ^ n) (fun x =>
      ((if x = a ∨ x = b ∨ x = c then 0 else v x) + (if f3Third n x b = a ∨ f3Third n x b = b ∨ f3Third n x b = c then 0 else v (f3Third n x b))) *
      ((if x = a ∨ x = b ∨ x = c then 0 else v x) + (if f3Third n x b = a ∨ f3Third n x b = b ∨ f3Third n x b = c then 0 else v (f3Third n x b)))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sq_nonneg_loc _))
  have h5c : 0 ≤ 3 * sumRange (3 ^ n) (fun x =>
      ((if x = a ∨ x = b ∨ x = c then 0 else v x) + (if f3Third n x c = a ∨ f3Third n x c = b ∨ f3Third n x c = c then 0 else v (f3Third n x c))) *
      ((if x = a ∨ x = b ∨ x = c then 0 else v x) + (if f3Third n x c = a ∨ f3Third n x c = b ∨ f3Third n x c = c then 0 else v (f3Third n x c)))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sq_nonneg_loc _))
  omega

/-- **THEOREM 2.1 (`lasserre2_capset_loc_barrier_all_n` — ZERO-RESIDUAL LOCALIZING CAP-SET BARRIER):**
    For EVERY `n : Nat`, `L_2^{loc+}(Cap(F_3^n)) ≥ 3^(n - 1)` (satisfying BOTH `M_2(μ) ⪰ 0` AND
    EVERY Order-1 affine-line localizing matrix `M_1((2 - x_a - x_b - x_c) · μ) ⪰ 0`)! -/
theorem lasserre2_capset_loc_barrier_all_n (n : Nat) :
    ∃ (D : Int) (μ : Supp4 → Int),
      FeasibleL2LocF3 n D μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      3 * sumObj (3 ^ n) μ = ((3 ^ n : Nat) : Int) * D :=
  ⟨162, muCap n,
   ⟨muCap_feasible n, fun _ _ _ hab hbc hc hline v0 v => quadLoc1_muCap_nonneg hab hbc hc hline v0 v⟩,
   muCap_nonneg n, muCap_sumObj n⟩

/-! ## Section 3. Part 2 — Critical-Diagonal Localizing 3-AP Barrier (`L_2^{loc+}(H_3(N)) ≥ N / 10`) -/

/-- Full Localizing Order-2 Lasserre feasibility on `H_3(N)`:
    BOTH `FeasibleL2 N D μ` (`M_2(μ) ⪰ 0`) AND EVERY Order-1 3-AP localizing
    matrix `M_1((2 - x_a - x_b - x_c) · μ) ⪰ 0`! -/
structure FeasibleL2LocH3 (N : Nat) (D : Nat) (μ : Supp4 → Int) : Prop where
  moment : FeasibleL2 N D μ
  loc1_psd : ∀ a b c : Nat, a < b → b < c → c < N → a + c = 2 * b →
    ∀ (v0 : Int) (v : Nat → Int), 0 ≤ quadLoc1 N a b c μ v0 v

/-- Decidable 3-AP predicate on any unordered pair `(x, y)` with third point `u`. -/
def is3APUnord (x y u : Nat) : Prop :=
  x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ (x + y = 2 * u ∨ x + u = 2 * y ∨ y + u = 2 * x)

instance (x y u : Nat) : Decidable (is3APUnord x y u) := by
  unfold is3APUnord; infer_instance

private theorem mu10_insert_pair {u x y : Nat} (hxy : x ≠ y) :
    mu10 (Supp4.insert u (Supp4.insert y (.s1 x))) =
      if u = x ∨ u = y then 600 else if is3APUnord x y u then 0 else 60 := by
  have hsorted : ∀ p q : Nat, p < q →
      mu10 (Supp4.insert u (.s2 p q)) =
        if u = p ∨ u = q then 600 else if is3APUnord p q u then 0 else 60 := by
    intro p q hpq
    dsimp only [Supp4.insert]
    by_cases h1 : u < p
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ (u = p ∨ u = q))]
      dsimp only [mu10]
      have hiff : (u + q == 2 * p) = true ↔ is3APUnord p q u := by
        rw [beq_iff_eq]; unfold is3APUnord; omega
      by_cases h : is3APUnord p q u
      · rw [hiff.mpr h, ite_eq_left h]; rfl
      · have hf : (u + q == 2 * p) = false := by
          cases hc : (u + q == 2 * p) with | false => rfl | true => exact False.elim (h (hiff.mp hc))
        rw [hf, ite_eq_right h]; rfl
    · by_cases h2 : u = p
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inl h2)]; rfl
      · by_cases h3 : u < q
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right (by omega : ¬ (u = p ∨ u = q))]
          dsimp only [mu10]
          have hiff : (p + q == 2 * u) = true ↔ is3APUnord p q u := by
            rw [beq_iff_eq]; unfold is3APUnord; omega
          by_cases h : is3APUnord p q u
          · rw [hiff.mpr h, ite_eq_left h]; rfl
          · have hf : (p + q == 2 * u) = false := by
              cases hc : (p + q == 2 * u) with | false => rfl | true => exact False.elim (h (hiff.mp hc))
            rw [hf, ite_eq_right h]; rfl
        · by_cases h4 : u = q
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, ite_eq_left (Or.inr h4)]; rfl
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
                ite_eq_right (by omega : ¬ (u = p ∨ u = q))]
            dsimp only [mu10]
            have hiff : (p + u == 2 * q) = true ↔ is3APUnord p q u := by
              rw [beq_iff_eq]; unfold is3APUnord; omega
            by_cases h : is3APUnord p q u
            · rw [hiff.mpr h, ite_eq_left h]; rfl
            · have hf : (p + u == 2 * q) = false := by
                cases hc : (p + u == 2 * q) with | false => rfl | true => exact False.elim (h (hiff.mp hc))
              rw [hf, ite_eq_right h]; rfl
  rw [supp4_insert_s1]
  by_cases hyx : y < x
  · rw [ite_eq_left hyx, hsorted y x hyx]
    have hsym : is3APUnord y x u ↔ is3APUnord x y u := by unfold is3APUnord; omega
    by_cases hor : u = x ∨ u = y
    · rw [ite_eq_left hor, ite_eq_left hor.symm]
    · rw [ite_eq_right hor, ite_eq_right (fun h => hor h.symm)]
      by_cases h3 : is3APUnord x y u
      · rw [ite_eq_left h3, ite_eq_left (hsym.mpr h3)]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (hsym.mp h))]
  · rw [ite_eq_right hyx, ite_eq_right (by omega : y ≠ x)]
    exact hsorted x y (by omega)

/-- Count of vertices `u ∈ {a, b, c}` forming a 3-AP with `{x, y}` (`∈ {0, 1, 2, 3}`). -/
def c3e (a b c x y : Nat) : Int :=
  bInt (is3APUnord x y a) + bInt (is3APUnord x y b) + bInt (is3APUnord x y c)

private theorem c3e_symm (a b c x y : Nat) : c3e a b c x y = c3e a b c y x := by
  unfold c3e
  have h : ∀ u, bInt (is3APUnord x y u) = bInt (is3APUnord y x u) := fun u =>
    bInt_iff (by unfold is3APUnord; omega)
  rw [h a, h b, h c]

private theorem c3e_nonneg (a b c x y : Nat) : 0 ≤ c3e a b c x y := by
  unfold c3e; have := bInt_nonneg (is3APUnord x y a); have := bInt_nonneg (is3APUnord x y b); have := bInt_nonneg (is3APUnord x y c); omega

private theorem sumRange_is3AP_le_3 (N x u : Nat) :
    sumRange N (fun y => bInt (is3APUnord x y u)) ≤ 3 := by
  have hle : ∀ y, y < N → bInt (is3APUnord x y u) ≤
      bInt (x + y = 2 * u) + bInt (x + u = 2 * y) + bInt (y + u = 2 * x) := by
    intro y _; unfold bInt is3APUnord; split <;> split <;> split <;> split <;> omega
  have hsum := sumRange_le hle
  rw [sumRange_add_fn, sumRange_add_fn] at hsum
  have h1 : sumRange N (fun y => bInt (x + y = 2 * u)) ≤ 1 := by
    have hu : ∀ i j, i < N → j < N → x + i = 2 * u → x + j = 2 * u → i = j := by omega
    exact sumRange_bInt_unique hu
  have h2 : sumRange N (fun y => bInt (x + u = 2 * y)) ≤ 1 := by
    have hu : ∀ i j, i < N → j < N → x + u = 2 * i → x + u = 2 * j → i = j := by omega
    exact sumRange_bInt_unique hu
  have h3 : sumRange N (fun y => bInt (y + u = 2 * x)) ≤ 1 := by
    have hu : ∀ i j, i < N → j < N → i + u = 2 * x → j + u = 2 * x → i = j := by omega
    exact sumRange_bInt_unique hu
  omega
where
  sumRange_bInt_unique {M : Nat} {P : Nat → Prop} [DecidablePred P]
      (hu : ∀ i j, i < M → j < M → P i → P j → i = j) :
      sumRange M (fun i => bInt (P i)) ≤ 1 := by
    induction M with
    | zero => simp [sumRange]
    | succ m ih =>
      simp only [sumRange]
      by_cases hm : P m
      · have hz : sumRange m (fun i => bInt (P i)) = 0 :=
          sumRange_eq_zero (fun i hi => bInt_neg (fun hp => by
            have := hu i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) hp hm; omega))
        rw [hz, bInt_pos hm]; omega
      · rw [bInt_neg hm]
        have := ih (fun i j hi hj => hu i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
        omega

private theorem sumRange_c3e_le_9 (N a b c x : Nat) :
    sumRange N (fun y => c3e a b c x y) ≤ 9 := by
  unfold c3e
  rw [sumRange_add_fn, sumRange_add_fn]
  have h1 := sumRange_is3AP_le_3 N x a
  have h2 := sumRange_is3AP_le_3 N x b
  have h3 := sumRange_is3AP_le_3 N x c
  omega

/-- Exact 17-scaled residual off-diagonal matrix of `M_1((2 - x_a - x_b - x_c) · mu10)`
    after subtracting the rank-1 SoS term `60 * (170 v0 + 8 (v a + v b + v c) + 17 ∑_{x ∉ e} v x)^2`! -/
private def rLoc10 (a b c x y : Nat) : Int :=
  if x = y then 0
  else if (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) then -3840
  else 1020 * c3e a b c x y

private theorem rLoc10_symm (a b c x y : Nat) : rLoc10 a b c x y = rLoc10 a b c y x := by
  unfold rLoc10
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]
    by_cases h : (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c)
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), c3e_symm]

private theorem sumRange_abs_rLoc10_le {N a b c x : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < N) :
    sumRange N (fun y => absIntLoc (rLoc10 a b c x y)) ≤
      if x = a ∨ x = b ∨ x = c then 16860 else 9180 := by
  have ha : a < N := Nat.lt_trans (Nat.lt_trans hab hbc) hc
  have hb : b < N := Nat.lt_trans hbc hc
  by_cases hxin : x = a ∨ x = b ∨ x = c
  · rw [ite_eq_left hxin]
    have hpt2 : ∀ y, y < N → absIntLoc (rLoc10 a b c x y) ≤
        (if y ≠ x ∧ (y = a ∨ y = b ∨ y = c) then 3840 else 0) + 1020 * c3e a b c x y := by
      intro y _
      have hc0 := c3e_nonneg a b c x y
      unfold rLoc10
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]; unfold absIntLoc; simp; split <;> omega
      · rw [ite_eq_right hxy]
        by_cases hyin : y = a ∨ y = b ∨ y = c
        · rw [ite_eq_left ⟨hxin, hyin⟩, ite_eq_left ⟨Ne.symm hxy, hyin⟩]; unfold absIntLoc; simp; omega
        · rw [ite_eq_right (fun h => hyin h.2), ite_eq_right (fun h => hyin h.2)]
          unfold absIntLoc; rw [ite_eq_left (by omega : 0 ≤ 1020 * c3e a b c x y)]; omega
    have hsum2 := sumRange_le hpt2
    rw [sumRange_add_fn, sumRange_mul_left] at hsum2
    have hfirst : sumRange N (fun y => if y ≠ x ∧ (y = a ∨ y = b ∨ y = c) then (3840 : Int) else 0) = 7680 := by
      rw [sumRange_split_triple hab hbc hc]
      have hzero2 : sumRange N (fun y => if y = a ∨ y = b ∨ y = c then 0 else if y ≠ x ∧ (y = a ∨ y = b ∨ y = c) then (3840 : Int) else 0) = 0 :=
        sumRange_eq_zero (fun y _ => by by_cases h : y = a ∨ y = b ∨ y = c <;> simp [h])
      rw [hzero2]
      rcases hxin with hxa | hxb | hxc
      · rw [hxa]; simp [show b ≠ a by omega, show c ≠ a by omega]
      · rw [hxb]; simp [show a ≠ b by omega, show c ≠ b by omega]
      · rw [hxc]; simp [show a ≠ c by omega, show b ≠ c by omega]
    have hc9 : sumRange N (c3e a b c x) ≤ 9 := sumRange_c3e_le_9 N a b c x
    rw [hfirst] at hsum2
    omega
  · rw [ite_eq_right hxin]
    have hpt : ∀ y, y < N → absIntLoc (rLoc10 a b c x y) ≤ 1020 * c3e a b c x y := by
      intro y _
      have hc0 := c3e_nonneg a b c x y
      unfold rLoc10
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]; unfold absIntLoc; simp; omega
      · rw [ite_eq_right hxy, ite_eq_right (fun h => hxin h.1)]
        unfold absIntLoc; rw [ite_eq_left (by omega : 0 ≤ 1020 * c3e a b c x y)]; exact Int.le_refl _
    have hsum := sumRange_le hpt
    rw [sumRange_mul_left] at hsum
    have hc9 : sumRange N (c3e a b c x) ≤ 9 := sumRange_c3e_le_9 N a b c x
    omega

/-- Exact 17-scaled identity for `M_1((2 - x_a - x_b - x_c) · mu10)`! -/
private theorem quadLoc1_mu10_split {N a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < N) (hap : a + c = 2 * b)
    (v0 : Int) (v : Nat → Int) :
    let Se := v a + v b + v c
    let Sout := sumRange N (fun x => if x = a ∨ x = b ∨ x = c then 0 else v x)
    17 * quadLoc1 N a b c mu10 v0 v =
      60 * (170 * v0 + 8 * Se + 17 * Sout) * (170 * v0 + 8 * Se + 17 * Sout)
      + sumRange N (fun x => (if x = a ∨ x = b ∨ x = c then 77760 else 156060) * (v x * v x))
      + sumRange N (fun x => sumRange N (fun y => v x * v y * rLoc10 a b c x y)) := by
  have ha : a < N := Nat.lt_trans (Nat.lt_trans hab hbc) hc
  have hb : b < N := Nat.lt_trans hbc hc
  let Se := v a + v b + v c
  let Sout := sumRange N (fun x => if x = a ∨ x = b ∨ x = c then 0 else v x)
  have hs0 : loc1Eval a b c mu10 .s0 = 102000 := by unfold loc1Eval; rfl
  have hs1 : ∀ x : Nat, loc1Eval a b c mu10 (.s1 x) =
      if x = a ∨ x = b ∨ x = c then 4800 else 10200 := by
    intro x; unfold loc1Eval
    have h1 : ∀ u : Nat, mu10 (Supp4.insert u (.s1 x)) = if u = x then 6000 else 600 := by
      intro u; dsimp only [Supp4.insert]
      by_cases hlt : u < x
      · rw [ite_eq_left hlt, ite_eq_right (by omega)]; rfl
      · by_cases heq : u = x
        · rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_left heq]; rfl
        · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_right heq]; rfl
    rw [h1 a, h1 b, h1 c]
    change 2 * 6000 - (if a = x then 6000 else 600) - (if b = x then 6000 else 600) - (if c = x then 6000 else 600) = _
    have hab' : a ≠ b := by omega
    have hac' : a ≠ c := by omega
    have hba' : b ≠ a := by omega
    have hbc' : b ≠ c := by omega
    have hca' : c ≠ a := by omega
    have hcb' : c ≠ b := by omega
    by_cases hxa : x = a
    · rw [hxa]; simp [hba', hca']
    · by_cases hxb : x = b
      · rw [hxb]; simp [hab', hcb']
      · by_cases hxc : x = c
        · rw [hxc]; simp [hac', hbc']
        · simp [hxa, hxb, hxc, Ne.symm hxa, Ne.symm hxb, Ne.symm hxc]
  have hpair : ∀ x y : Nat,
      17 * loc1Eval a b c mu10 (Supp4.insert y (.s1 x)) =
      60 * ((if x = a ∨ x = b ∨ x = c then 8 else 17) * (if y = a ∨ y = b ∨ y = c then 8 else 17)) +
      (if x = y then (if x = a ∨ x = b ∨ x = c then 77760 else 156060) else 0) +
      rLoc10 a b c x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have hins : Supp4.insert x (.s1 x) = .s1 x := by dsimp only [Supp4.insert]; simp
      rw [hins, hs1, ite_eq_left rfl]
      unfold rLoc10; rw [ite_eq_left rfl]
      by_cases hxin : x = a ∨ x = b ∨ x = c <;> simp [hxin]
    · have hbase : mu10 (Supp4.insert y (.s1 x)) = 600 := by
        dsimp only [Supp4.insert]
        by_cases hlt : y < x
        · rw [ite_eq_left hlt]; rfl
        · rw [ite_eq_right hlt, ite_eq_right (by omega : y ≠ x)]; rfl
      have hLHS : 17 * loc1Eval a b c mu10 (Supp4.insert y (.s1 x)) =
          17 * (2 * 600
            - (if a = x ∨ a = y then 600 else if is3APUnord x y a then 0 else 60)
            - (if b = x ∨ b = y then 600 else if is3APUnord x y b then 0 else 60)
            - (if c = x ∨ c = y then 600 else if is3APUnord x y c then 0 else 60)) := by
        unfold loc1Eval
        rw [hbase, mu10_insert_pair hxy, mu10_insert_pair hxy, mu10_insert_pair hxy]
      rw [hLHS]
      by_cases hxin : x = a ∨ x = b ∨ x = c <;> by_cases hyin : y = a ∨ y = b ∨ y = c
      · have hRHS :
            60 * ((if x = a ∨ x = b ∨ x = c then 8 else 17) * (if y = a ∨ y = b ∨ y = c then 8 else 17)) +
            (if x = y then (if x = a ∨ x = b ∨ x = c then 77760 else 156060) else 0) +
            rLoc10 a b c x y = 0 := by
          unfold rLoc10
          rw [ite_eq_left hxin, ite_eq_left hyin, ite_eq_right hxy, ite_eq_right hxy, ite_eq_left ⟨hxin, hyin⟩]; decide
        rw [hRHS]
        rcases hxin with hxa | hxb | hxc <;> rcases hyin with hya | hyb | hyc
        · exact False.elim (hxy (hxa.trans hya.symm))
        · have hc3 : is3APUnord a b c := ⟨by omega, by omega, by omega, Or.inr (Or.inl hap)⟩
          rw [hxa, hyb]; simp [show c ≠ a by omega, show c ≠ b by omega, hc3]
        · have hb3 : is3APUnord a c b := ⟨by omega, by omega, by omega, Or.inl hap⟩
          rw [hxa, hyc]; simp [show b ≠ a by omega, show b ≠ c by omega, hb3]
        · have hc3 : is3APUnord b a c := ⟨by omega, by omega, by omega, Or.inr (Or.inr (by omega))⟩
          rw [hxb, hya]; simp [show c ≠ b by omega, show c ≠ a by omega, hc3]
        · exact False.elim (hxy (hxb.trans hyb.symm))
        · have ha3 : is3APUnord b c a := ⟨by omega, by omega, by omega, Or.inr (Or.inr (by omega))⟩
          rw [hxb, hyc]; simp [show a ≠ b by omega, show a ≠ c by omega, ha3]
        · have hb3 : is3APUnord c a b := ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
          rw [hxc, hya]; simp [show b ≠ c by omega, show b ≠ a by omega, hb3]
        · have ha3 : is3APUnord c b a := ⟨by omega, by omega, by omega, Or.inr (Or.inl (by omega))⟩
          rw [hxc, hyb]; simp [show a ≠ c by omega, show a ≠ b by omega, ha3]
        · exact False.elim (hxy (hxc.trans hyc.symm))
      · have hRHS :
            60 * ((if x = a ∨ x = b ∨ x = c then 8 else 17) * (if y = a ∨ y = b ∨ y = c then 8 else 17)) +
            (if x = y then (if x = a ∨ x = b ∨ x = c then 77760 else 156060) else 0) +
            rLoc10 a b c x y = 8160 + 1020 * c3e a b c x y := by
          unfold rLoc10
          rw [ite_eq_left hxin, ite_eq_right hyin, ite_eq_right hxy, ite_eq_right hxy, ite_eq_right (fun h => hyin h.2)]; omega
        rw [hRHS]; unfold c3e bInt
        rcases hxin with hxa | hxb | hxc
        · have hba : b ≠ a := by omega
          have hca : c ≠ a := by omega
          have hby : b ≠ y := fun h => hyin (Or.inr (Or.inl h.symm))
          have hcy : c ≠ y := fun h => hyin (Or.inr (Or.inr h.symm))
          have hna : ¬ is3APUnord a y a := fun h => h.2.1 rfl
          rw [hxa]; simp only [true_or, hba, hca, hby, hcy, or_self, ↓reduceIte, hna]
          by_cases h1 : is3APUnord a y b <;> by_cases h2 : is3APUnord a y c <;> simp [h1, h2]
        · have hab' : a ≠ b := by omega
          have hcb : c ≠ b := by omega
          have hay : a ≠ y := fun h => hyin (Or.inl h.symm)
          have hcy : c ≠ y := fun h => hyin (Or.inr (Or.inr h.symm))
          have hnb : ¬ is3APUnord b y b := fun h => h.2.1 rfl
          rw [hxb]; simp only [true_or, hab', hcb, hay, hcy, or_self, ↓reduceIte, hnb]
          by_cases h1 : is3APUnord b y a <;> by_cases h2 : is3APUnord b y c <;> simp [h1, h2]
        · have hac' : a ≠ c := by omega
          have hbc' : b ≠ c := by omega
          have hay : a ≠ y := fun h => hyin (Or.inl h.symm)
          have hby : b ≠ y := fun h => hyin (Or.inr (Or.inl h.symm))
          have hnc : ¬ is3APUnord c y c := fun h => h.2.1 rfl
          rw [hxc]; simp only [true_or, hac', hbc', hay, hby, or_self, ↓reduceIte, hnc]
          by_cases h1 : is3APUnord c y a <;> by_cases h2 : is3APUnord c y b <;> simp [h1, h2]
      · have hRHS :
            60 * ((if x = a ∨ x = b ∨ x = c then 8 else 17) * (if y = a ∨ y = b ∨ y = c then 8 else 17)) +
            (if x = y then (if x = a ∨ x = b ∨ x = c then 77760 else 156060) else 0) +
            rLoc10 a b c x y = 8160 + 1020 * c3e a b c x y := by
          unfold rLoc10
          rw [ite_eq_right hxin, ite_eq_left hyin, ite_eq_right hxy, ite_eq_right hxy, ite_eq_right (fun h => hxin h.1)]; omega
        rw [hRHS]; unfold c3e bInt
        rcases hyin with hya | hyb | hyc
        · have hba : b ≠ a := by omega
          have hca : c ≠ a := by omega
          have hbx : b ≠ x := fun h => hxin (Or.inr (Or.inl h.symm))
          have hcx : c ≠ x := fun h => hxin (Or.inr (Or.inr h.symm))
          have hna : ¬ is3APUnord x a a := fun h => h.2.2.1 rfl
          rw [hya]; simp only [or_true, hba, hca, hbx, hcx, or_self, ↓reduceIte, hna]
          by_cases h1 : is3APUnord x a b <;> by_cases h2 : is3APUnord x a c <;> simp [h1, h2]
        · have hab' : a ≠ b := by omega
          have hcb : c ≠ b := by omega
          have hax : a ≠ x := fun h => hxin (Or.inl h.symm)
          have hcx : c ≠ x := fun h => hxin (Or.inr (Or.inr h.symm))
          have hnb : ¬ is3APUnord x b b := fun h => h.2.2.1 rfl
          rw [hyb]; simp only [or_true, hab', hcb, hax, hcx, or_self, ↓reduceIte, hnb]
          by_cases h1 : is3APUnord x b a <;> by_cases h2 : is3APUnord x b c <;> simp [h1, h2]
        · have hac' : a ≠ c := by omega
          have hbc' : b ≠ c := by omega
          have hax : a ≠ x := fun h => hxin (Or.inl h.symm)
          have hbx : b ≠ x := fun h => hxin (Or.inr (Or.inl h.symm))
          have hnc : ¬ is3APUnord x c c := fun h => h.2.2.1 rfl
          rw [hyc]; simp only [or_true, hac', hbc', hax, hbx, or_self, ↓reduceIte, hnc]
          by_cases h1 : is3APUnord x c a <;> by_cases h2 : is3APUnord x c b <;> simp [h1, h2]
      · have hRHS :
            60 * ((if x = a ∨ x = b ∨ x = c then 8 else 17) * (if y = a ∨ y = b ∨ y = c then 8 else 17)) +
            (if x = y then (if x = a ∨ x = b ∨ x = c then 77760 else 156060) else 0) +
            rLoc10 a b c x y = 17340 + 1020 * c3e a b c x y := by
          unfold rLoc10
          rw [ite_eq_right hxin, ite_eq_right hyin, ite_eq_right hxy, ite_eq_right hxy, ite_eq_right (fun h => hxin h.1)]; omega
        rw [hRHS]
        have hax : a ≠ x := fun h => hxin (Or.inl h.symm)
        have hbx : b ≠ x := fun h => hxin (Or.inr (Or.inl h.symm))
        have hcx : c ≠ x := fun h => hxin (Or.inr (Or.inr h.symm))
        have hay : a ≠ y := fun h => hyin (Or.inl h.symm)
        have hby : b ≠ y := fun h => hyin (Or.inr (Or.inl h.symm))
        have hcy : c ≠ y := fun h => hyin (Or.inr (Or.inr h.symm))
        simp only [hax, hbx, hcx, hay, hby, hcy, or_self, ↓reduceIte]
        unfold c3e bInt
        by_cases h1 : is3APUnord x y a <;> by_cases h2 : is3APUnord x y b <;> by_cases h3 : is3APUnord x y c <;>
        simp [h1, h2, h3]
  -- Assemble the full quadratic form!
  let w : Nat → Int := fun x => if x = a ∨ x = b ∨ x = c then 8 else 17
  have hSw : sumRange N (fun x => w x * v x) = 8 * Se + 17 * Sout := by
    rw [sumRange_split_triple hab hbc hc]
    simp only [w, or_true, true_or, ↓reduceIte]
    have htail : sumRange N (fun x => if x = a ∨ x = b ∨ x = c then 0 else
          (if x = a ∨ x = b ∨ x = c then 8 else 17) * v x) = 17 * Sout := by
      dsimp only [Sout]; rw [← sumRange_mul_left]
      apply sumRange_congr; intro x _; split <;> omega
    rw [htail]; dsimp only [Se]; omega
  have hlin : 17 * (2 * v0 * sumRange N (fun x => v x * loc1Eval a b c mu10 (.s1 x))) =
      20400 * v0 * (8 * Se + 17 * Sout) := by
    have h1 : sumRange N (fun x => v x * loc1Eval a b c mu10 (.s1 x)) = 600 * (8 * Se + 17 * Sout) := by
      rw [← hSw, ← sumRange_mul_left]
      apply sumRange_congr; intro x _; rw [hs1]; dsimp only [w]; split <;> omega
    rw [h1]; grind
  have hbilin : 17 * sumRange N (fun x => sumRange N (fun y => v x * v y * loc1Eval a b c mu10 (Supp4.insert y (.s1 x)))) =
      60 * ((8 * Se + 17 * Sout) * (8 * Se + 17 * Sout))
      + sumRange N (fun x => (if x = a ∨ x = b ∨ x = c then 77760 else 156060) * (v x * v x))
      + sumRange N (fun x => sumRange N (fun y => v x * v y * rLoc10 a b c x y)) := by
    rw [← sumRange_mul_left]
    have hrew : ∀ x, x < N →
        17 * sumRange N (fun y => v x * v y * loc1Eval a b c mu10 (Supp4.insert y (.s1 x))) =
        60 * sumRange N (fun y => (w x * v x) * (w y * v y)) +
        (if x = a ∨ x = b ∨ x = c then 77760 else 156060) * (v x * v x) +
        sumRange N (fun y => v x * v y * rLoc10 a b c x y) := by
      intro x hx
      rw [← sumRange_mul_left]
      have hinner : ∀ y, y < N →
          17 * (v x * v y * loc1Eval a b c mu10 (Supp4.insert y (.s1 x))) =
          60 * ((w x * v x) * (w y * v y)) +
          (if y = x then (if x = a ∨ x = b ∨ x = c then 77760 else 156060) * (v x * v x) else 0) +
          v x * v y * rLoc10 a b c x y := by
        intro y _
        have h1 : 17 * (v x * v y * loc1Eval a b c mu10 (Supp4.insert y (.s1 x))) =
            v x * v y * (17 * loc1Eval a b c mu10 (Supp4.insert y (.s1 x))) := by ac_rfl
        rw [h1, hpair x y]
        dsimp only [w]
        by_cases hxy : x = y
        · subst hxy; rw [ite_eq_left rfl, ite_eq_left rfl]; grind
        · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]; grind
      rw [sumRange_congr hinner, sumRange_add_fn, sumRange_add_fn, sumRange_mul_left, sumRange_single hx]
    rw [sumRange_congr hrew, sumRange_add_fn, sumRange_add_fn, sumRange_mul_left, ← sumRange_mul_sumRange, hSw]
  dsimp only
  unfold quadLoc1
  rw [Int.mul_add, Int.mul_add, hs0, hlin, hbilin]
  have hsq : 60 * (170 * v0 + 8 * Se + 17 * Sout) * (170 * v0 + 8 * Se + 17 * Sout) =
      17 * (v0 * v0 * 102000) + 20400 * v0 * (8 * Se + 17 * Sout) +
      60 * ((8 * Se + 17 * Sout) * (8 * Se + 17 * Sout)) := by
    grind
  dsimp only [Se, Sout] at hsq ⊢
  omega

/-- **THEOREM 3.1 (`quadLoc1_mu10_nonneg` — 13.9x DIAGONAL DOMINANCE MARGIN):** -/
theorem quadLoc1_mu10_nonneg {N a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < N) (hap : a + c = 2 * b)
    (v0 : Int) (v : Nat → Int) :
    0 ≤ quadLoc1 N a b c mu10 v0 v := by
  have h17 := quadLoc1_mu10_split hab hbc hc hap v0 v
  have hrank1 : 0 ≤ 60 * (170 * v0 + 8 * (v a + v b + v c) +
      17 * sumRange N (fun x => if x = a ∨ x = b ∨ x = c then 0 else v x)) *
      (170 * v0 + 8 * (v a + v b + v c) +
      17 * sumRange N (fun x => if x = a ∨ x = b ∨ x = c then 0 else v x)) := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (sq_nonneg_loc _)
  -- AM-GM bound on the off-diagonal sum:
  -- `2 * ∑_x ∑_y v_x v_y r(x, y) ≥ -2 * ∑_x v_x^2 * (∑_y |r(x, y)|)`!
  have hamgm : -(2 * sumRange N (fun x => (v x * v x) * sumRange N (fun y => absIntLoc (rLoc10 a b c x y)))) ≤
      2 * sumRange N (fun x => sumRange N (fun y => v x * v y * rLoc10 a b c x y)) := by
    have hpt : ∀ x, x < N → ∀ y, y < N →
        -(absIntLoc (rLoc10 a b c x y) * (v x * v x) + absIntLoc (rLoc10 a b c x y) * (v y * v y)) ≤
        2 * (v x * v y * rLoc10 a b c x y) := fun x _ y _ => amgm_int_loc _ _ _
    have hsum := sumRange_le (fun x hx => sumRange_le (fun y hy => hpt x hx y hy))
    rw [sumRange_congr (fun x _ => sumRange_mul_left N 2 _), sumRange_mul_left] at hsum
    have hL :
        sumRange N (fun x => sumRange N (fun y =>
          -(absIntLoc (rLoc10 a b c x y) * (v x * v x) + absIntLoc (rLoc10 a b c x y) * (v y * v y)))) =
        -(2 * sumRange N (fun x => (v x * v x) * sumRange N (fun y => absIntLoc (rLoc10 a b c x y)))) := by
      have hrew : ∀ x y : Nat,
          -(absIntLoc (rLoc10 a b c x y) * (v x * v x) + absIntLoc (rLoc10 a b c x y) * (v y * v y)) =
          (-1) * ((v x * v x) * absIntLoc (rLoc10 a b c x y)) +
          (-1) * ((v y * v y) * absIntLoc (rLoc10 a b c x y)) := by
        intro x y; rw [Int.mul_comm (absIntLoc _) (v x * v x), Int.mul_comm (absIntLoc _) (v y * v y)]; omega
      rw [sumRange_congr (fun x _ => sumRange_congr (fun y _ => hrew x y)),
          sumRange_congr (fun x _ => sumRange_add_fn N _ _), sumRange_add_fn,
          sumRange_congr (fun x _ => sumRange_mul_left N (-1) _), sumRange_mul_left,
          sumRange_congr (fun x _ => sumRange_mul_left N (-1) _), sumRange_mul_left,
          sumRange_congr (fun x _ => sumRange_mul_left N (v x * v x) _),
          sumRange_swap N N (fun x y => (v y * v y) * absIntLoc (rLoc10 a b c x y))]
      have hsym : sumRange N (fun y => sumRange N (fun x => (v y * v y) * absIntLoc (rLoc10 a b c x y))) =
          sumRange N (fun x => (v x * v x) * sumRange N (fun y => absIntLoc (rLoc10 a b c x y))) := by
        apply sumRange_congr; intro y _
        rw [sumRange_mul_left]
        congr 1; apply sumRange_congr; intro x _; rw [rLoc10_symm]
      rw [hsym]; omega
    rwa [hL] at hsum
  have hdiag : sumRange N (fun x => (v x * v x) * sumRange N (fun y => absIntLoc (rLoc10 a b c x y))) ≤
      sumRange N (fun x => (if x = a ∨ x = b ∨ x = c then 77760 else 156060) * (v x * v x)) := by
    apply sumRange_le; intro x _
    have hbd := sumRange_abs_rLoc10_le (N := N) (x := x) hab hbc hc
    have hsq := sq_nonneg_loc (v x)
    by_cases hxin : x = a ∨ x = b ∨ x = c
    · rw [ite_eq_left hxin] at hbd ⊢
      have hm := Int.mul_le_mul_of_nonneg_left (show sumRange N (fun y => absIntLoc (rLoc10 a b c x y)) ≤ 77760 by omega) hsq
      rw [Int.mul_comm (v x * v x) 77760] at hm; exact hm
    · rw [ite_eq_right hxin] at hbd ⊢
      have hm := Int.mul_le_mul_of_nonneg_left (show sumRange N (fun y => absIntLoc (rLoc10 a b c x y)) ≤ 156060 by omega) hsq
      rw [Int.mul_comm (v x * v x) 156060] at hm; exact hm
  omega

/-- **THEOREM 3.2 (`lasserre2_H3_loc_barrier_tenth_all_N` — CRITICAL-DIAGONAL LOCALIZING `N / 10`):**
    For EVERY `N : Nat`, `L_2^{loc+}(H_3(N)) ≥ N / 10` (satisfying BOTH `M_2(μ) ⪰ 0` AND
    EVERY Order-1 3-AP localizing matrix `M_1((2 - x_a - x_b - x_c) · μ) ⪰ 0` with ZERO loss
    relative to the non-localizing `Lasserre2Sharp10` record)! -/
theorem lasserre2_H3_loc_barrier_tenth_all_N (N : Nat) :
    ∃ (D : Nat) (μ : Supp4 → Int),
      FeasibleL2LocH3 N D μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj N μ = (N : Int) * (D : Int) :=
  ⟨60000, mu10,
    ⟨mu10_feasible N, fun _ _ _ hab hbc hc hap v0 v => quadLoc1_mu10_nonneg hab hbc hc hap v0 v⟩,
    mu10_nonneg, mu10_sumObj N⟩

/-- Non-vacuity witnesses on `F_3^2` (`N = 9`) and `H_3(10)` (`N = 10`). -/
theorem subkrawtchouk_cap_h3_nonvacuity :
    (FeasibleL2LocF3 2 162 (muCap 2) ∧ sumObj 9 (muCap 2) = 486) ∧
    (FeasibleL2LocH3 10 60000 mu10 ∧ sumObj 10 mu10 = 60000) := by
  refine ⟨⟨⟨muCap_feasible 2, fun _ _ _ hab hbc hc hline v0 v => quadLoc1_muCap_nonneg hab hbc hc hline v0 v⟩,
           lasserre2_capset_nonvacuity.2⟩,
          ⟨⟨mu10_feasible 10, fun _ _ _ hab hbc hc hap v0 v => quadLoc1_mu10_nonneg hab hbc hc hap v0 v⟩,
           by have h := mu10_sumObj 10; omega⟩⟩

end SubKrawtchoukCapAndH3Loc
