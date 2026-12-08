-- SPDX-License-Identifier: Apache-2.0

import Lasserre2Sharp10
import Lasserre2LocalizingCapSet

/-!
# Full Localizing Order-2 Lasserre Linear Barrier on `H_3(N)`:
  `L_2^{loc+}(H_3(N)) ≥ N / 10` for EVERY `N : Nat`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 formalization upgrading `Lasserre2Sharp10` (`L_2^+(H_3(N)) ≥ N / 10`) to the
**full localizing Order-2 nonnegative Lasserre hierarchy** `L_2^{loc+}(H_3(N))` — proving
that in addition to `M_2(mu10) ⪰ 0` and `mu10 ≥ 0`, the exact integer moment vector `mu10`
(`D = 60,000`) simultaneously satisfies **EVERY** Order-1 3-AP localizing PSD matrix:
$$
  M_1\bigl((2 - x_a - x_b - x_c)\,\mu_{10}\bigr) \;\succeq\; 0
  \qquad (\forall\, 0 \le a < b < c < N \text{ with } a + c = 2b,\; \forall N \in \mathbb{N}).
$$

## Proof Architecture (Pure Integer Krawtchouk–Diagonal Decomposition, 4.5× Safety Margin)
Because `M_1((2 - x_a - x_b - x_c) μ)` only depends on moments of size `≤ 3`, it NEVER
touches the degree-4 shadow terms `smm4`/`see4` of `mu10`. Writing `C_0 = 10 v_∅ + ∑_{u<N} v_u`:
1. The exact Bernoulli `B(1/10)` baseline localizing form decomposes with ZERO fractions as:
   ```
     quadBern10 = 660 C_0^2
                + 30 (2 C_0 - 9 v_a)^2 + 30 (2 C_0 - 9 v_b)^2 + 30 (2 C_0 - 9 v_c)^2
                + 2430 (v_a^2 + v_b^2 + v_c^2) + 9180 ∑_{u ∉ P} v_u^2.
   ```
2. The exact 3-AP-vanishing perturbation `R_loc({u}, {v}) = 60 * #{x ∈ {a,b,c} : {u,v,x} is 3-AP}`
   (for `u ≠ v`, and `0` on `∅` and the diagonal) has row sum `≤ 60 * 3 * 3 = 540` at EVERY vertex `u`
   (independent of `N`), crushed by the `≥ 2430` diagonal slack with `+1890` (`4.5×`) margin!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2LocalizingH3

open Lasserre2Cert
open Lasserre2Sharp10
open Lasserre2LocalizingCapSet

/-! ## Section 1. Full Localizing Order-2 Lasserre Feasibility on `H_3(N)` -/

/-- Full Localizing Order-2 Nonnegative Lasserre Feasibility on `[0, N)`:
    `FeasibleL2 N D μ` + moment nonnegativity + EVERY Order-1 3-AP localizing matrix `M_1 ⪰ 0`. -/
structure FeasibleL2LocH3 (N D : Nat) (μ : Supp4 → Int) : Prop where
  base : FeasibleL2 N D μ
  nonneg : ∀ S : Supp4, 0 ≤ μ S
  loc1_psd : ∀ a b c, a < b → b < c → c < N → a + c = 2 * b →
    ∀ v : Row1 → Int, 0 ≤ quadLoc1 N μ a b c v

/-- Soundness for EVERY 3-AP-free subset `A ⊆ [0, N)` (immediate corollary of `indicator_loc1F3_nonneg`). -/
theorem indicator_loc1H3_nonneg (N a b c : Nat) (A : Nat → Bool)
    (hAvoid : ¬ (A a = true ∧ A b = true ∧ A c = true)) (v : Row1 → Int) :
    0 ≤ quadLoc1 N (indSupp4 A) a b c v :=
  indicator_loc1F3_nonneg N a b c A hAvoid v

/-! ## Section 2. Exact `loc1Mat mu10` Evaluation = `bern10LocMat + pert10LocMat` -/

/-- Exact 3-AP test on an arbitrary triple `(u, v, x)` of distinct naturals. -/
def is3AP3 (u v x : Nat) : Prop :=
  u ≠ v ∧ u ≠ x ∧ v ≠ x ∧ (u + v = 2 * x ∨ u + x = 2 * v ∨ v + x = 2 * u)

instance (u v x : Nat) : Decidable (is3AP3 u v x) := by
  unfold is3AP3; infer_instance

private theorem mu10_one_one (u x : Nat) :
    mu10 (unionRow2 (.one u) (.one x)) = if u = x then 6000 else 600 := by
  simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases hlt : x < u
  · rw [ite_eq_left hlt, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right hlt]
    by_cases h : x = u
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]; rfl

private theorem mu10_two_one (u v x : Nat) (huv : u ≠ v) :
    mu10 (unionRow2 (if u < v then .two u v else .two v u) (.one x)) =
    if x = u ∨ x = v then 600 else if is3AP3 u v x then 0 else 60 := by
  by_cases hxu : x = u
  · subst hxu
    have hr : (if x = x ∨ x = v then (600 : Int) else if is3AP3 x v x then 0 else 60) = 600 :=
      ite_eq_left (Or.inl rfl)
    rw [hr]
    by_cases hlt : x < v
    · rw [ite_eq_left hlt]; simp [unionRow2, Supp4.ofRow2, Supp4.insert, mu10]
    · rw [ite_eq_right hlt]
      have h1 : ¬ x < v := hlt
      have h2 : ¬ x < x := Nat.lt_irrefl x
      simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, huv, mu10]
  · by_cases hxv : x = v
    · subst hxv
      have hr : (if x = u ∨ x = x then (600 : Int) else if is3AP3 u x x then 0 else 60) = 600 :=
        ite_eq_left (Or.inr rfl)
      rw [hr]
      by_cases hlt : u < x
      · rw [ite_eq_left hlt]
        have h1 : ¬ x < u := by omega
        have h2 : ¬ x < x := Nat.lt_irrefl x
        simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, hxu, mu10]
      · rw [ite_eq_right hlt]; simp [unionRow2, Supp4.ofRow2, Supp4.insert, mu10]
    · have hr : (if x = u ∨ x = v then (600 : Int) else if is3AP3 u v x then 0 else 60) =
          if is3AP3 u v x then 0 else 60 :=
        ite_eq_right (by intro h; rcases h with h | h <;> contradiction)
      rw [hr]
      have h3ap_eq : ∀ p q r : Nat, p < q → q < r →
          ((p + r == 2 * q) = true ↔ is3AP3 p q r) := by
        intro p q r hpq hqr
        simp only [beq_iff_eq, is3AP3]
        constructor
        · intro h; exact ⟨by omega, by omega, by omega, Or.inr (Or.inl h)⟩
        · rintro ⟨_, _, _, h | h | h⟩ <;> omega
      have hsym_perm : ∀ p q r : Nat,
          (p = u ∨ p = v ∨ p = x) → (q = u ∨ q = v ∨ q = x) → (r = u ∨ r = v ∨ r = x) →
          p < q → q < r → (is3AP3 p q r ↔ is3AP3 u v x) := by
        intro p q r hp hq hr hpq hqr
        simp only [is3AP3]
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
          constructor <;> intro h <;> omega
      by_cases hlt : u < v
      · rw [ite_eq_left hlt]
        simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        by_cases h1 : x < u
        · rw [ite_eq_left h1]; dsimp only [mu10]
          have hiff := (h3ap_eq x u v h1 hlt).trans (hsym_perm x u v (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) h1 hlt)
          by_cases ha : is3AP3 u v x
          · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
          · have hf : (x + v == 2 * u) = false := by
              cases h : (x + v == 2 * u)
              · rfl
              · exact False.elim (ha (hiff.mp h))
            rw [hf, ite_eq_right ha]; rfl
        · rw [ite_eq_right h1, ite_eq_right hxu]
          by_cases h2 : x < v
          · rw [ite_eq_left h2]; dsimp only [mu10]
            have hux : u < x := by omega
            have hiff := (h3ap_eq u x v hux h2).trans (hsym_perm u x v (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hux h2)
            by_cases ha : is3AP3 u v x
            · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
            · have hf : (u + v == 2 * x) = false := by
                cases h : (u + v == 2 * x)
                · rfl
                · exact False.elim (ha (hiff.mp h))
              rw [hf, ite_eq_right ha]; rfl
          · rw [ite_eq_right h2, ite_eq_right hxv]; dsimp only [mu10]
            have hvx : v < x := by omega
            have hiff := (h3ap_eq u v x hlt hvx).trans (hsym_perm u v x (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hlt hvx)
            by_cases ha : is3AP3 u v x
            · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
            · have hf : (u + x == 2 * v) = false := by
                cases h : (u + x == 2 * v)
                · rfl
                · exact False.elim (ha (hiff.mp h))
              rw [hf, ite_eq_right ha]; rfl
      · rw [ite_eq_right hlt]
        have hvu : v < u := by omega
        simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        by_cases h1 : x < v
        · rw [ite_eq_left h1]; dsimp only [mu10]
          have hiff := (h3ap_eq x v u h1 hvu).trans (hsym_perm x v u (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) h1 hvu)
          by_cases ha : is3AP3 u v x
          · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
          · have hf : (x + u == 2 * v) = false := by
              cases h : (x + u == 2 * v)
              · rfl
              · exact False.elim (ha (hiff.mp h))
            rw [hf, ite_eq_right ha]; rfl
        · rw [ite_eq_right h1, ite_eq_right hxv]
          by_cases h2 : x < u
          · rw [ite_eq_left h2]; dsimp only [mu10]
            have hvx : v < x := by omega
            have hiff := (h3ap_eq v x u hvx h2).trans (hsym_perm v x u (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) hvx h2)
            by_cases ha : is3AP3 u v x
            · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
            · have hf : (v + u == 2 * x) = false := by
                cases h : (v + u == 2 * x)
                · rfl
                · exact False.elim (ha (hiff.mp h))
              rw [hf, ite_eq_right ha]; rfl
          · rw [ite_eq_right h2, ite_eq_right hxu]; dsimp only [mu10]
            have hux : u < x := by omega
            have hiff := (h3ap_eq v u x hvu hux).trans (hsym_perm v u x (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) hvu hux)
            by_cases ha : is3AP3 u v x
            · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha]
            · have hf : (v + x == 2 * u) = false := by
                cases h : (v + x == 2 * u)
                · rfl
                · exact False.elim (ha (hiff.mp h))
              rw [hf, ite_eq_right ha]; rfl

/-- Exact Bernoulli `B(1/10)` baseline localizing matrix (scaled by `D = 60,000`). -/
def bern10LocMat (a b c : Nat) (I J : Row1) : Int :=
  let inP (x : Nat) : Prop := x = a ∨ x = b ∨ x = c
  match I, J with
  | .empty, .empty => 102000
  | .empty, .one u => if inP u then 4800 else 10200
  | .one u, .empty => if inP u then 4800 else 10200
  | .one u, .one v =>
    if u = v then (if inP u then 4800 else 10200)
    else if inP u ∧ inP v then -60
    else if inP u ∨ inP v then 480
    else 1020

/-- Exact 3-AP-vanishing perturbation `R_loc(I, J) = loc1Mat mu10 - bern10LocMat`. -/
def pert10LocMat (a b c : Nat) (I J : Row1) : Int :=
  match I, J with
  | .one u, .one v =>
    60 * ((if is3AP3 u v a then 1 else 0) +
          (if is3AP3 u v b then 1 else 0) +
          (if is3AP3 u v c then 1 else 0))
  | _, _ => 0

theorem loc1Mat_mu10_eq_bern_plus_pert (a b c : Nat) (hab : a < b) (hbc : b < c) (hap : a + c = 2 * b)
    (I J : Row1) :
    loc1Mat mu10 a b c I J = bern10LocMat a b c I J + pert10LocMat a b c I J := by
  let inP (x : Nat) : Prop := x = a ∨ x = b ∨ x = c
  cases I with
  | empty =>
    cases J with
    | empty => rfl
    | one u =>
      simp only [loc1Mat, unionRow1ToRow2, mu10_one_one, bern10LocMat, pert10LocMat]
      change 2 * 6000 - (if u = a then 6000 else 600) - (if u = b then 6000 else 600) - (if u = c then 6000 else 600) =
        (if inP u then 4800 else 10200) + 0
      dsimp only [inP]
      by_cases h1 : u = a
      · subst h1; simp only [↓reduceIte, true_or, show ¬ u = b by omega, show ¬ u = c by omega]; omega
      · by_cases h2 : u = b
        · subst h2; simp only [↓reduceIte, true_or, or_true, h1, show ¬ u = c by omega]; omega
        · by_cases h3 : u = c
          · subst h3; simp only [↓reduceIte, or_true, h1, h2]; omega
          · simp only [h1, h2, h3, or_self, ↓reduceIte]; omega
  | one u =>
    cases J with
    | empty =>
      simp only [loc1Mat, unionRow1ToRow2, mu10_one_one, bern10LocMat, pert10LocMat]
      change 2 * 6000 - (if u = a then 6000 else 600) - (if u = b then 6000 else 600) - (if u = c then 6000 else 600) =
        (if inP u then 4800 else 10200) + 0
      dsimp only [inP]
      by_cases h1 : u = a
      · subst h1; simp only [↓reduceIte, true_or, show ¬ u = b by omega, show ¬ u = c by omega]; omega
      · by_cases h2 : u = b
        · subst h2; simp only [↓reduceIte, true_or, or_true, h1, show ¬ u = c by omega]; omega
        · by_cases h3 : u = c
          · subst h3; simp only [↓reduceIte, or_true, h1, h2]; omega
          · simp only [h1, h2, h3, or_self, ↓reduceIte]; omega
    | one v =>
      by_cases huv : u = v
      · subst huv
        have hu1 : unionRow1ToRow2 (.one u) (.one u) = .one u := by simp [unionRow1ToRow2]
        unfold loc1Mat bern10LocMat pert10LocMat; dsimp only
        rw [hu1, mu10_one_one, mu10_one_one, mu10_one_one]
        have hn : ∀ x, ¬ is3AP3 u u x := fun x h => h.1 rfl
        simp only [hn, ↓reduceIte]
        change 2 * 6000 - (if u = a then 6000 else 600) - (if u = b then 6000 else 600) - (if u = c then 6000 else 600) =
          (if inP u then 4800 else 10200) + 60 * (0 + 0 + 0)
        dsimp only [inP]
        by_cases h1 : u = a
        · subst h1; simp only [↓reduceIte, true_or, show ¬ u = b by omega, show ¬ u = c by omega]; omega
        · by_cases h2 : u = b
          · subst h2; simp only [↓reduceIte, true_or, or_true, h1, show ¬ u = c by omega]; omega
          · by_cases h3 : u = c
            · subst h3; simp only [↓reduceIte, or_true, h1, h2]; omega
            · simp only [h1, h2, h3, or_self, ↓reduceIte]; omega
      · have hU : unionRow1ToRow2 (.one u) (.one v) = if u < v then .two u v else .two v u := by
          simp [unionRow1ToRow2, huv]
        have hbase : mu10 (unionRow2 (if u < v then .two u v else .two v u) .empty) = 600 := by
          by_cases hlt : u < v <;> simp [hlt, unionRow2, Supp4.ofRow2, mu10]
        unfold loc1Mat bern10LocMat pert10LocMat; dsimp only
        rw [hU, hbase, mu10_two_one u v a huv, mu10_two_one u v b huv, mu10_two_one u v c huv]
        simp only [huv, ↓reduceIte]
        -- Helper: `(if a = u ∨ a = v then 600 else if is3AP3 u v a then 0 else 60) + 60 * (if is3AP3 u v a then 1 else 0) = if a = u ∨ a = v then 600 else 60`!
        have hcancel : ∀ x,
            (if x = u ∨ x = v then (600 : Int) else if is3AP3 u v x then 0 else 60) +
            60 * (if is3AP3 u v x then 1 else 0) =
            if x = u ∨ x = v then 600 else 60 := by
          intro x
          by_cases hmem : x = u ∨ x = v
          · have hn : ¬ is3AP3 u v x := by
              intro h; rcases hmem with rfl | rfl
              · exact h.2.1 rfl
              · exact h.2.2.1 rfl
            simp only [hmem, hn, ↓reduceIte]; omega
          · by_cases hap3 : is3AP3 u v x <;> simp only [hmem, hap3, ↓reduceIte] <;> omega
        have ha_c := hcancel a
        have hb_c := hcancel b
        have hc_c := hcancel c
        -- Reduce to checking `1200 - (if a∈{u,v} 600 else 60) - (if b∈{u,v} 600 else 60) - (if c∈{u,v} 600 else 60)`!
        have hgoal_core :
            1200 - (if a = u ∨ a = v then (600 : Int) else 60)
                 - (if b = u ∨ b = v then 600 else 60)
                 - (if c = u ∨ c = v then 600 else 60) =
            if (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) then -60
            else if (u = a ∨ u = b ∨ u = c) ∨ (v = a ∨ v = b ∨ v = c) then 480
            else 1020 := by
          by_cases ha : a = u ∨ a = v <;> by_cases hb : b = u ∨ b = v <;> by_cases hc : c = u ∨ c = v <;>
            by_cases hu : u = a ∨ u = b ∨ u = c <;> by_cases hv : v = a ∨ v = b ∨ v = c <;>
            simp only [ha, hb, hc, hu, hv, and_self, and_false, false_and, true_or, or_true, or_self, ↓reduceIte] <;>
            omega
        have h_ap_unused := hap
        omega

/-! ## Section 3. Pure-Integer Krawtchouk–Diagonal Decomposition of `bern10LocMat` -/

/-- Exact integer identity for the Bernoulli `B(1/10)` localizing form:
    `∑_{I,J} v_I v_J bern10LocMat(I, J) = 660 C_0^2 + 30 ∑_{x ∈ P} (2 C_0 - 9 v_x)^2 + 2430 ∑_{x ∈ P} v_x^2 + 9180 ∑_{u ∉ P} v_u^2`,
    where `C_0 = 10 v_∅ + ∑_{u < N} v_u`! -/
theorem quadBern10_exact_sos (N a b c : Nat) (hab : a < b) (hbc : b < c) (hc : c < N)
    (v : Row1 → Int) :
    let S := sumRange N (fun u => v (.one u))
    let C0 := 10 * v .empty + S
    sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * bern10LocMat a b c I J)) =
      660 * (C0 * C0)
      + 30 * ((2 * C0 - 9 * v (.one a)) * (2 * C0 - 9 * v (.one a)))
      + 30 * ((2 * C0 - 9 * v (.one b)) * (2 * C0 - 9 * v (.one b)))
      + 30 * ((2 * C0 - 9 * v (.one c)) * (2 * C0 - 9 * v (.one c)))
      + 2430 * (v (.one a) * v (.one a) + v (.one b) * v (.one b) + v (.one c) * v (.one c))
      + 9180 * sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v (.one u) * v (.one u)) := by
  intro S C0
  have ha : a < N := by omega
  have hb : b < N := by omega
  let inP (x : Nat) : Prop := x = a ∨ x = b ∨ x = c
  let va := v (.one a); let vb := v (.one b); let vc := v (.one c)
  let SP : Int := va + vb + vc
  let V2 : Int := sumRange N (fun u => v (.one u) * v (.one u))
  -- Helper: sum of `if inP u then f u else 0` over `[0, N)` equals `f a + f b + f c`!
  have hsum_inP : ∀ (f : Nat → Int),
      sumRange N (fun u => if inP u then f u else 0) = f a + f b + f c := by
    intro f
    have hsp : ∀ u, u < N →
        (if inP u then f u else 0) =
        (if u = a then f u else 0) + (if u = b then f u else 0) + (if u = c then f u else 0) := by
      intro u _
      dsimp only [inP]
      by_cases e1 : u = a
      · subst e1; simp only [↓reduceIte, true_or, show ¬ u = b by omega, show ¬ u = c by omega]; omega
      · by_cases e2 : u = b
        · subst e2; simp only [↓reduceIte, true_or, or_true, e1, show ¬ u = c by omega]; omega
        · by_cases e3 : u = c
          · subst e3; simp only [↓reduceIte, or_true, e1, e2]; omega
          · simp only [e1, e2, e3, or_self, ↓reduceIte]; omega
    rw [sumRange_congr hsp, sumRange_add_fn, sumRange_add_fn,
        sumRange_single ha f, sumRange_single hb f, sumRange_single hc f]
  have hS_inP : sumRange N (fun u => if inP u then v (.one u) else 0) = SP := hsum_inP (fun u => v (.one u))
  have hV2_out : sumRange N (fun u => if inP u then 0 else v (.one u) * v (.one u)) =
      V2 - (va * va + vb * vb + vc * vc) := by
    have hsp : ∀ u, u < N →
        (if inP u then 0 else v (.one u) * v (.one u)) =
        v (.one u) * v (.one u) - (if inP u then v (.one u) * v (.one u) else 0) := by
      intro u _; by_cases h : inP u <;> simp only [h, ↓reduceIte] <;> omega
    rw [sumRange_congr hsp, Lasserre2CapSetBarrier.sumRange_sub_fn, hsum_inP (fun u => v (.one u) * v (.one u))]
  -- Step 1: Write `bern10LocMat` cleanly as rank-1 + rank-2 + diagonal!
  -- Specifically, for EVERY `u, w < N`:
  --   bern10LocMat (.one u) (.one w) = 1020 - 540 * bInt (inP u) - 540 * bInt (inP w)
  --                                    + (if u = w then (if inP u then 4860 else 9180) else 0)!
  have hmat11 : ∀ u w, bern10LocMat a b c (.one u) (.one w) =
      1020 - (if inP u then 540 else 0) - (if inP w then 540 else 0) +
      (if u = w then (if inP u then 4860 else 9180) else 0) := by
    intro u w
    unfold bern10LocMat; dsimp only
    change (if u = w then if inP u then 4800 else 10200
            else if inP u ∧ inP w then -60 else if inP u ∨ inP w then 480 else 1020) = _
    by_cases huw : u = w
    · subst huw
      by_cases hu : inP u <;> simp only [hu, ↓reduceIte] <;> omega
    · by_cases hu : inP u <;> by_cases hw : inP w
      · simp only [huw, hu, hw, and_self, ↓reduceIte]; omega
      · simp only [huw, hu, hw, and_false, true_or, ↓reduceIte]; omega
      · simp only [huw, hu, hw, false_and, or_true, ↓reduceIte]; omega
      · simp only [huw, hu, hw, and_self, or_self, ↓reduceIte]; omega
  -- Evaluate LHS directly by expanding `sumRows1` into `(∅,∅) + (∅,one) + (one,∅) + (one,one)`!
  have hLHS :
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * bern10LocMat a b c I J)) =
      102000 * (v .empty * v .empty) + 20400 * v .empty * S - 10800 * v .empty * SP
      + 1020 * (S * S) - 1080 * S * SP + 4860 * (va * va + vb * vb + vc * vc)
      + 9180 * (V2 - (va * va + vb * vb + vc * vc)) := by
    unfold sumRows1; dsimp only
    have h00 : v .empty * v .empty * bern10LocMat a b c .empty .empty = 102000 * (v .empty * v .empty) := by
      unfold bern10LocMat; dsimp only; ac_rfl
    have h01 : sumRange N (fun u => v .empty * v (.one u) * bern10LocMat a b c .empty (.one u)) =
        10200 * v .empty * S - 5400 * v .empty * SP := by
      have hc1 : ∀ u, u < N →
          v .empty * v (.one u) * bern10LocMat a b c .empty (.one u) =
          (10200 * v .empty) * v (.one u) - (5400 * v .empty) * (if inP u then v (.one u) else 0) := by
        intro u _; unfold bern10LocMat; dsimp only
        change v .empty * v (.one u) * (if inP u then 4800 else 10200) = _
        by_cases hu : inP u
        · simp only [hu, ↓reduceIte]; generalize v .empty = e; generalize v (.one u) = x
          have a1 : e * x * 4800 = 4800 * (e * x) := by ac_rfl
          have a2 : 10200 * e * x = 10200 * (e * x) := by ac_rfl
          have a3 : 5400 * e * x = 5400 * (e * x) := by ac_rfl
          omega
        · simp only [hu, ↓reduceIte, Int.mul_zero, Int.sub_zero]; ac_rfl
      rw [sumRange_congr hc1, Lasserre2CapSetBarrier.sumRange_sub_fn,
          sumRange_mul_left, sumRange_mul_left, hS_inP]
    have h10 : sumRange N (fun u => v (.one u) * v .empty * bern10LocMat a b c (.one u) .empty) =
        10200 * v .empty * S - 5400 * v .empty * SP := by
      have hc1 : ∀ u, u < N →
          v (.one u) * v .empty * bern10LocMat a b c (.one u) .empty =
          v .empty * v (.one u) * bern10LocMat a b c .empty (.one u) := by
        intro u _; unfold bern10LocMat; dsimp only; ac_rfl
      rw [sumRange_congr hc1, h01]
    have h11 : sumRange N (fun u => sumRange N (fun w => v (.one u) * v (.one w) * bern10LocMat a b c (.one u) (.one w))) =
        1020 * (S * S) - 1080 * S * SP + 4860 * (va * va + vb * vb + vc * vc) + 9180 * (V2 - (va * va + vb * vb + vc * vc)) := by
      have hrow : ∀ u, u < N →
          sumRange N (fun w => v (.one u) * v (.one w) * bern10LocMat a b c (.one u) (.one w)) =
          (1020 * v (.one u)) * S - (540 * (if inP u then v (.one u) else 0)) * S
          - (540 * v (.one u)) * SP
          + (if inP u then 4860 * (v (.one u) * v (.one u)) else 9180 * (v (.one u) * v (.one u))) := by
        intro u hu
        have hc1 : ∀ w, w < N →
            v (.one u) * v (.one w) * bern10LocMat a b c (.one u) (.one w) =
            (1020 * v (.one u)) * v (.one w)
            - (540 * (if inP u then v (.one u) else 0)) * v (.one w)
            - (540 * v (.one u)) * (if inP w then v (.one w) else 0)
            + (if w = u then (if inP u then 4860 * (v (.one u) * v (.one u)) else 9180 * (v (.one u) * v (.one u))) else 0) := by
          intro w _
          rw [hmat11 u w]
          by_cases huw : u = w
          · subst huw
            by_cases hpu : inP u
            · simp only [hpu, ↓reduceIte]
              generalize v (.one u) = x
              have e1 : x * x * (1020 - 540 - 540 + 4860) = 4800 * (x * x) := by ac_rfl
              have e2 : 1020 * x * x = 1020 * (x * x) := by ac_rfl
              have e3 : 540 * x * x = 540 * (x * x) := by ac_rfl
              omega
            · simp only [hpu, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.sub_zero]
              generalize v (.one u) = x
              have e1 : x * x * (1020 - 0 - 0 + 9180) = 10200 * (x * x) := by ac_rfl
              have e2 : 1020 * x * x = 1020 * (x * x) := by ac_rfl
              omega
          · have hwu : w ≠ u := fun h => huw h.symm
            by_cases hpu : inP u <;> by_cases hpw : inP w
            · simp only [huw, hwu, hpu, hpw, ↓reduceIte, Int.add_zero]
              generalize v (.one u) = x; generalize v (.one w) = y
              have e1 : x * y * (1020 - 540 - 540) = -(60 * (x * y)) := by
                have hn : (1020 - 540 - 540 : Int) = -(60 : Int) := rfl
                rw [hn, Int.mul_neg]; congr 1; ac_rfl
              have e2 : 1020 * x * y = 1020 * (x * y) := by ac_rfl
              have e3 : 540 * x * y = 540 * (x * y) := by ac_rfl
              omega
            · simp only [huw, hwu, hpu, hpw, ↓reduceIte, Int.mul_zero, Int.sub_zero, Int.add_zero]
              generalize v (.one u) = x; generalize v (.one w) = y
              have e1 : x * y * (1020 - 540 - 0) = 480 * (x * y) := by ac_rfl
              have e2 : 1020 * x * y = 1020 * (x * y) := by ac_rfl
              have e3 : 540 * x * y = 540 * (x * y) := by ac_rfl
              omega
            · simp only [huw, hwu, hpu, hpw, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]
              generalize v (.one u) = x; generalize v (.one w) = y
              have e1 : x * y * (1020 - 0 - 540) = 480 * (x * y) := by ac_rfl
              have e2 : 1020 * x * y = 1020 * (x * y) := by ac_rfl
              have e3 : 540 * x * y = 540 * (x * y) := by ac_rfl
              omega
            · simp only [huw, hwu, hpu, hpw, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]
              ac_rfl
        rw [sumRange_congr hc1, sumRange_add_fn, Lasserre2CapSetBarrier.sumRange_sub_fn,
            Lasserre2CapSetBarrier.sumRange_sub_fn, sumRange_mul_left, sumRange_mul_left,
            sumRange_mul_left, hS_inP, sumRange_single hu]
      rw [sumRange_congr hrow, sumRange_add_fn, Lasserre2CapSetBarrier.sumRange_sub_fn,
          Lasserre2CapSetBarrier.sumRange_sub_fn]
      have s1 : sumRange N (fun u => (1020 * v (.one u)) * S) = 1020 * (S * S) := by
        rw [sumRange_mul_right, sumRange_mul_left]; ac_rfl
      have s2 : sumRange N (fun u => (540 * if inP u then v (.one u) else 0) * S) = 540 * S * SP := by
        rw [sumRange_mul_right, sumRange_mul_left, hS_inP]; ac_rfl
      have s3 : sumRange N (fun u => (540 * v (.one u)) * SP) = 540 * S * SP := by
        rw [sumRange_mul_right, sumRange_mul_left]
      have s4 : sumRange N (fun u => if inP u then 4860 * (v (.one u) * v (.one u)) else 9180 * (v (.one u) * v (.one u))) =
          4860 * (va * va + vb * vb + vc * vc) + 9180 * (V2 - (va * va + vb * vb + vc * vc)) := by
        have hsp : ∀ u, u < N →
            (if inP u then 4860 * (v (.one u) * v (.one u)) else 9180 * (v (.one u) * v (.one u))) =
            4860 * (if inP u then v (.one u) * v (.one u) else 0) +
            9180 * (if inP u then 0 else v (.one u) * v (.one u)) := by
          intro u _; by_cases h : inP u <;> simp only [h, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add]
        rw [sumRange_congr hsp, sumRange_add_fn, sumRange_mul_left, sumRange_mul_left,
            hsum_inP (fun u => v (.one u) * v (.one u)), hV2_out]
      rw [s1, s2, s3, s4]
      have h1080 : 540 * S * SP + 540 * S * SP = 1080 * S * SP := by
        have h1 : 540 * S * SP = 540 * (S * SP) := by ac_rfl
        have h2 : 1080 * S * SP = 1080 * (S * SP) := by ac_rfl
        omega
      omega
    rw [sumRange_add_fn, h00, h01, h10, h11]
    have h204 : 10200 * v .empty * S + 10200 * v .empty * S = 20400 * v .empty * S := by
      have a1 : 10200 * v .empty * S = 10200 * (v .empty * S) := by ac_rfl
      have a2 : 20400 * v .empty * S = 20400 * (v .empty * S) := by ac_rfl
      omega
    have h108 : 5400 * v .empty * SP + 5400 * v .empty * SP = 10800 * v .empty * SP := by
      have a1 : 5400 * v .empty * SP = 5400 * (v .empty * SP) := by ac_rfl
      have a2 : 10800 * v .empty * SP = 10800 * (v .empty * SP) := by ac_rfl
      omega
    omega
  rw [hLHS, hV2_out]
  -- Pure polynomial identity in `(v0, S, va, vb, vc)`!
  dsimp only [C0, SP, va, vb, vc]
  generalize v .empty = e
  generalize v (.one a) = xa
  generalize v (.one b) = xb
  generalize v (.one c) = xc
  have hsqC : (10 * e + S) * (10 * e + S) = 100 * (e * e) + 20 * (e * S) + S * S := by
    simp only [Int.add_mul, Int.mul_add]
    have t1 : 10 * e * (10 * e) = 100 * (e * e) := by ac_rfl
    have t2 : 10 * e * S = 10 * (e * S) := by ac_rfl
    have t3 : S * (10 * e) = 10 * (e * S) := by ac_rfl
    omega
  have hsqX : ∀ x : Int,
      30 * ((2 * (10 * e + S) - 9 * x) * (2 * (10 * e + S) - 9 * x)) =
      120 * ((10 * e + S) * (10 * e + S)) - 1080 * ((10 * e + S) * x) + 2430 * (x * x) := by
    intro x
    generalize 10 * e + S = C
    simp only [Int.sub_mul, Int.mul_sub]
    have t1 : 30 * (2 * C * (2 * C)) = 120 * (C * C) := by ac_rfl
    have t2 : 30 * (2 * C * (9 * x)) = 540 * (C * x) := by ac_rfl
    have t3 : 30 * (9 * x * (2 * C)) = 540 * (C * x) := by ac_rfl
    have t4 : 30 * (9 * x * (9 * x)) = 2430 * (x * x) := by ac_rfl
    omega
  rw [hsqX xa, hsqX xb, hsqX xc, hsqC]
  have hCx : ∀ x : Int, 1080 * ((10 * e + S) * x) = 10800 * (e * x) + 1080 * (S * x) := by
    intro x; simp only [Int.add_mul, Int.mul_add]
    have t1 : 1080 * (10 * e * x) = 10800 * (e * x) := by ac_rfl
    have t2 : 1080 * (S * x) = 1080 * (S * x) := rfl
    omega
  rw [hCx xa, hCx xb, hCx xc]
  have h1 : 20400 * e * S = 20400 * (e * S) := by ac_rfl
  have h2 : 10800 * e * (xa + xb + xc) = 10800 * (e * xa) + 10800 * (e * xb) + 10800 * (e * xc) := by
    simp only [Int.mul_add]
    have a1 : 10800 * e * xa = 10800 * (e * xa) := by ac_rfl
    have a2 : 10800 * e * xb = 10800 * (e * xb) := by ac_rfl
    have a3 : 10800 * e * xc = 10800 * (e * xc) := by ac_rfl
    omega
  have h3 : 1080 * S * (xa + xb + xc) = 1080 * (S * xa) + 1080 * (S * xb) + 1080 * (S * xc) := by
    simp only [Int.mul_add]
    have a1 : 1080 * S * xa = 1080 * (S * xa) := by ac_rfl
    have a2 : 1080 * S * xb = 1080 * (S * xb) := by ac_rfl
    have a3 : 1080 * S * xc = 1080 * (S * xc) := by ac_rfl
    omega
  have hc660 : 660 * (100 * (e * e) + 20 * (e * S) + S * S) =
      66000 * (e * e) + 13200 * (e * S) + 660 * (S * S) := by
    simp only [Int.mul_add]
    have a1 : 660 * (100 * (e * e)) = 66000 * (e * e) := by ac_rfl
    have a2 : 660 * (20 * (e * S)) = 13200 * (e * S) := by ac_rfl
    omega
  have hc120 : 120 * (100 * (e * e) + 20 * (e * S) + S * S) =
      12000 * (e * e) + 2400 * (e * S) + 120 * (S * S) := by
    simp only [Int.mul_add]
    have a1 : 120 * (100 * (e * e)) = 12000 * (e * e) := by ac_rfl
    have a2 : 120 * (20 * (e * S)) = 2400 * (e * S) := by ac_rfl
    omega
  have hl3 : 4860 * (xa * xa + xb * xb + xc * xc) =
      4860 * (xa * xa) + 4860 * (xb * xb) + 4860 * (xc * xc) := by
    simp only [Int.mul_add]
  have hr3 : 2430 * (xa * xa + xb * xb + xc * xc) =
      2430 * (xa * xa) + 2430 * (xb * xb) + 2430 * (xc * xc) := by
    simp only [Int.mul_add]
  rw [h1, h2, h3, hc660, hc120, hl3, hr3]
  omega

/-! ## Section 4. Uniform `N`-Independent Row-Sum Bound (`≤ 540 ≪ 2430`) & Main Theorem -/

/-- For fixed `u, x : Nat`, at most `3` naturals `v < N` satisfy `is3AP3 u v x`! -/
private theorem sumRange_is3AP3_le_3 (N u x : Nat) :
    sumRange N (fun v => if is3AP3 u v x then (1 : Int) else 0) ≤ 3 := by
  have hle : ∀ v, v < N →
      (if is3AP3 u v x then (1 : Int) else 0) ≤
      (if v = 2 * x - u ∧ u + v = 2 * x then 1 else 0) +
      (if v = 2 * u - x ∧ x + v = 2 * u then 1 else 0) +
      (if v = (u + x) / 2 ∧ 2 * v = u + x then 1 else 0) := by
    intro v _
    by_cases h : is3AP3 u v x
    · rw [ite_eq_left h]
      rcases h with ⟨_, _, _, h1 | h2 | h3⟩
      · have e1 : v = 2 * x - u ∧ u + v = 2 * x := ⟨by omega, h1⟩
        rw [ite_eq_left e1]
        have s2 : (0 : Int) ≤ if v = 2 * u - x ∧ x + v = 2 * u then 1 else 0 := by split <;> omega
        have s3 : (0 : Int) ≤ if v = (u + x) / 2 ∧ 2 * v = u + x then 1 else 0 := by split <;> omega
        omega
      · have e3 : v = (u + x) / 2 ∧ 2 * v = u + x := ⟨by omega, by omega⟩
        rw [ite_eq_left e3]
        have s1 : (0 : Int) ≤ if v = 2 * x - u ∧ u + v = 2 * x then 1 else 0 := by split <;> omega
        have s2 : (0 : Int) ≤ if v = 2 * u - x ∧ x + v = 2 * u then 1 else 0 := by split <;> omega
        omega
      · have e2 : v = 2 * u - x ∧ x + v = 2 * u := ⟨by omega, by omega⟩
        rw [ite_eq_left e2]
        have s1 : (0 : Int) ≤ if v = 2 * x - u ∧ u + v = 2 * x then 1 else 0 := by split <;> omega
        have s3 : (0 : Int) ≤ if v = (u + x) / 2 ∧ 2 * v = u + x then 1 else 0 := by split <;> omega
        omega
    · rw [ite_eq_right h]
      have s1 : (0 : Int) ≤ if v = 2 * x - u ∧ u + v = 2 * x then 1 else 0 := by split <;> omega
      have s2 : (0 : Int) ≤ if v = 2 * u - x ∧ x + v = 2 * u then 1 else 0 := by split <;> omega
      have s3 : (0 : Int) ≤ if v = (u + x) / 2 ∧ 2 * v = u + x then 1 else 0 := by split <;> omega
      omega
  have hsingle_le_1 : ∀ (k : Nat) (P : Nat → Prop) [DecidablePred P],
      sumRange N (fun v => if v = k ∧ P v then (1 : Int) else 0) ≤ 1 := by
    intro k P _
    have hpt : ∀ v, v < N → (if v = k ∧ P v then (1 : Int) else 0) ≤ (if v = k then 1 else 0) := by
      intro v _; by_cases h : v = k
      · subst h; by_cases hp : P v <;> simp [hp]
      · simp [h]
    refine Int.le_trans (sumRange_le hpt) ?_
    by_cases hk : k < N
    · rw [sumRange_single hk (fun _ => (1 : Int))]; omega
    · rw [sumRange_eq_zero (fun v hv => by simp [show v ≠ k by omega])]; omega
  refine Int.le_trans (sumRange_le hle) ?_
  rw [sumRange_add_fn, sumRange_add_fn]
  have b1 := hsingle_le_1 (2 * x - u) (fun v => u + v = 2 * x)
  have b2 := hsingle_le_1 (2 * u - x) (fun v => x + v = 2 * u)
  have b3 := hsingle_le_1 ((u + x) / 2) (fun v => 2 * v = u + x)
  omega

/-- Row-sum bound on `pert10LocMat`: for EVERY `u < N`, `∑_{v < N} pert10LocMat (.one u) (.one v) ≤ 540`! -/
private theorem pert10_row_sum_le_540 (N a b c u : Nat) :
    sumRange N (fun v => pert10LocMat a b c (.one u) (.one v)) ≤ 540 := by
  unfold pert10LocMat
  dsimp only
  rw [sumRange_mul_left, sumRange_add_fn, sumRange_add_fn]
  have h1 := sumRange_is3AP3_le_3 N u a
  have h2 := sumRange_is3AP3_le_3 N u b
  have h3 := sumRange_is3AP3_le_3 N u c
  omega

private theorem pert10_symm (a b c u v : Nat) :
    pert10LocMat a b c (.one u) (.one v) = pert10LocMat a b c (.one v) (.one u) := by
  unfold pert10LocMat; dsimp only
  have hsym : ∀ x, is3AP3 u v x ↔ is3AP3 v u x := fun x => by
    unfold is3AP3; constructor <;> rintro ⟨h1, h2, h3, h | h | h⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩
  have c1 : (if is3AP3 u v a then (1 : Int) else 0) = if is3AP3 v u a then 1 else 0 := by
    by_cases h : is3AP3 u v a
    · rw [ite_eq_left h, ite_eq_left ((hsym a).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hsym a).mpr h'))]
  have c2 : (if is3AP3 u v b then (1 : Int) else 0) = if is3AP3 v u b then 1 else 0 := by
    by_cases h : is3AP3 u v b
    · rw [ite_eq_left h, ite_eq_left ((hsym b).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hsym b).mpr h'))]
  have c3 : (if is3AP3 u v c then (1 : Int) else 0) = if is3AP3 v u c then 1 else 0 := by
    by_cases h : is3AP3 u v c
    · rw [ite_eq_left h, ite_eq_left ((hsym c).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hsym c).mpr h'))]
  rw [c1, c2, c3]

private theorem pert10_nonneg (a b c u v : Nat) : 0 ≤ pert10LocMat a b c (.one u) (.one v) := by
  unfold pert10LocMat; dsimp only
  have s1 : (0 : Int) ≤ if is3AP3 u v a then 1 else 0 := by split <;> omega
  have s2 : (0 : Int) ≤ if is3AP3 u v b then 1 else 0 := by split <;> omega
  have s3 : (0 : Int) ≤ if is3AP3 u v c then 1 else 0 := by split <;> omega
  omega

/-- By AM-GM (`0 ≤ w * (x + y)^2 ⇒ -2 w x y ≤ w (x^2 + y^2)`), the perturbation form satisfies
    `∑_{u,v} v_u v_v pert10(u, v) + 540 ∑_u v_u^2 ≥ 0`! -/
private theorem quadPert10_plus_540_diag_nonneg (N a b c : Nat) (v : Row1 → Int) :
    0 ≤ sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * pert10LocMat a b c I J)) +
        540 * sumRange N (fun u => v (.one u) * v (.one u)) := by
  have h1 : sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * pert10LocMat a b c I J)) =
      sumRange N (fun u => sumRange N (fun w => v (.one u) * v (.one w) * pert10LocMat a b c (.one u) (.one w))) := by
    unfold sumRows1; dsimp only [pert10LocMat]
    rw [Int.mul_zero, sumRange_eq_zero (fun _ _ => Int.mul_zero _), Int.zero_add, Int.zero_add]
    apply sumRange_congr; intro u _
    rw [Int.mul_zero, Int.zero_add]
  rw [h1]
  -- `0 ≤ ∑_{u,w} pert10(u, w) * (v_u + v_w)^2`!
  have hsq_sum : 0 ≤ sumRange N (fun u => sumRange N (fun w =>
      pert10LocMat a b c (.one u) (.one w) * ((v (.one u) + v (.one w)) * (v (.one u) + v (.one w))))) :=
    sumRange_nonneg (fun u _ => sumRange_nonneg (fun w _ =>
      Int.mul_nonneg (pert10_nonneg a b c u w) (Lasserre2Cert.sq_nonneg _)))
  have hexp : sumRange N (fun u => sumRange N (fun w =>
      pert10LocMat a b c (.one u) (.one w) * ((v (.one u) + v (.one w)) * (v (.one u) + v (.one w))))) =
      2 * sumRange N (fun u => (v (.one u) * v (.one u)) * sumRange N (fun w => pert10LocMat a b c (.one u) (.one w))) +
      2 * sumRange N (fun u => sumRange N (fun w => v (.one u) * v (.one w) * pert10LocMat a b c (.one u) (.one w))) := by
    have hpt : ∀ u w, u < N → w < N →
        pert10LocMat a b c (.one u) (.one w) * ((v (.one u) + v (.one w)) * (v (.one u) + v (.one w))) =
        (v (.one u) * v (.one u)) * pert10LocMat a b c (.one u) (.one w) +
        (v (.one w) * v (.one w)) * pert10LocMat a b c (.one u) (.one w) +
        2 * (v (.one u) * v (.one w) * pert10LocMat a b c (.one u) (.one w)) := by
      intro u w _ _
      generalize pert10LocMat a b c (.one u) (.one w) = p
      generalize v (.one u) = x; generalize v (.one w) = y
      simp only [Int.add_mul, Int.mul_add]
      have t1 : p * (x * x) = x * x * p := by ac_rfl
      have t2 : p * (y * y) = y * y * p := by ac_rfl
      have t3 : p * (x * y) = x * y * p := by ac_rfl
      have t4 : p * (y * x) = x * y * p := by ac_rfl
      omega
    rw [sumRange_congr (fun u hu => sumRange_congr (fun w hw => hpt u w hu hw))]
    simp only [sumRange_add_fn, sumRange_mul_left]
    have hswap : sumRange N (fun u => sumRange N (fun w => (v (.one w) * v (.one w)) * pert10LocMat a b c (.one u) (.one w))) =
        sumRange N (fun u => sumRange N (fun w => (v (.one u) * v (.one u)) * pert10LocMat a b c (.one u) (.one w))) := by
      rw [sumRange_swap]
      apply sumRange_congr; intro w _
      apply sumRange_congr; intro u _
      rw [pert10_symm a b c u w]
    rw [hswap]
    have hfac : sumRange N (fun u => sumRange N (fun w => (v (.one u) * v (.one u)) * pert10LocMat a b c (.one u) (.one w))) =
        sumRange N (fun u => (v (.one u) * v (.one u)) * sumRange N (fun w => pert10LocMat a b c (.one u) (.one w))) :=
      sumRange_congr (fun u _ => sumRange_mul_left N _ _)
    rw [hfac]; omega
  rw [hexp] at hsq_sum
  have hrow_bd : sumRange N (fun u => (v (.one u) * v (.one u)) * sumRange N (fun w => pert10LocMat a b c (.one u) (.one w))) ≤
      540 * sumRange N (fun u => v (.one u) * v (.one u)) := by
    rw [← sumRange_mul_left]
    apply sumRange_le; intro u _
    have hs := Lasserre2Cert.sq_nonneg (v (.one u))
    have hr := pert10_row_sum_le_540 N a b c u
    have hdiff := Int.mul_nonneg hs (show 0 ≤ 540 - sumRange N (fun w => pert10LocMat a b c (.one u) (.one w)) by omega)
    rw [Int.mul_sub] at hdiff
    have hcomm : v (.one u) * v (.one u) * 540 = 540 * (v (.one u) * v (.one u)) := Int.mul_comm _ _
    omega
  omega

/-- **THEOREM 2.3 (`mu10_loc1_psd_all_N`):**
    For EVERY `N : Nat` and EVERY 3-AP `a < b < c < N` (`a + c = 2b`),
    the Order-1 localizing matrix `M_1((2 - x_a - x_b - x_c) mu10)` is positive semidefinite! -/
theorem mu10_loc1_psd_all_N (N a b c : Nat) (hab : a < b) (hbc : b < c) (hc : c < N)
    (hap : a + c = 2 * b) (v : Row1 → Int) :
    0 ≤ quadLoc1 N mu10 a b c v := by
  have hsplit : quadLoc1 N mu10 a b c v =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * bern10LocMat a b c I J)) +
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * pert10LocMat a b c I J)) := by
    unfold quadLoc1
    rw [← sumRows1_add]
    apply sumRows1_congr; intro I _
    rw [← sumRows1_add]
    apply sumRows1_congr; intro J _
    rw [loc1Mat_mu10_eq_bern_plus_pert a b c hab hbc hap I J, Int.mul_add]
  rw [hsplit, quadBern10_exact_sos N a b c hab hbc hc v]
  have ha : a < N := by omega
  have hb : b < N := by omega
  -- Split `2430 ∑_{x∈P} v_x^2 + 9180 ∑_{u∉P} v_u^2 ≥ 540 ∑_{u<N} v_u^2`!
  have hdiag_dom :
      540 * sumRange N (fun u => v (.one u) * v (.one u)) ≤
      2430 * (v (.one a) * v (.one a) + v (.one b) * v (.one b) + v (.one c) * v (.one c)) +
      9180 * sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v (.one u) * v (.one u)) := by
    have hV2_split : sumRange N (fun u => v (.one u) * v (.one u)) =
        (v (.one a) * v (.one a) + v (.one b) * v (.one b) + v (.one c) * v (.one c)) +
        sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v (.one u) * v (.one u)) := by
      have hsp : ∀ u, u < N →
          v (.one u) * v (.one u) =
          (if u = a then v (.one u) * v (.one u) else 0) +
          (if u = b then v (.one u) * v (.one u) else 0) +
          (if u = c then v (.one u) * v (.one u) else 0) +
          (if u = a ∨ u = b ∨ u = c then 0 else v (.one u) * v (.one u)) := by
        intro u _
        by_cases e1 : u = a
        · subst e1; simp only [↓reduceIte, true_or, show ¬ u = b by omega, show ¬ u = c by omega]; omega
        · by_cases e2 : u = b
          · subst e2; simp only [↓reduceIte, true_or, or_true, e1, show ¬ u = c by omega]; omega
          · by_cases e3 : u = c
            · subst e3; simp only [↓reduceIte, or_true, e1, e2]; omega
            · simp only [e1, e2, e3, or_self, ↓reduceIte]; omega
      rw [sumRange_congr hsp, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
          sumRange_single ha (fun u => v (.one u) * v (.one u)),
          sumRange_single hb (fun u => v (.one u) * v (.one u)),
          sumRange_single hc (fun u => v (.one u) * v (.one u))]
    rw [hV2_split, Int.mul_add]
    have sP : 0 ≤ v (.one a) * v (.one a) + v (.one b) * v (.one b) + v (.one c) * v (.one c) := by
      have sa := Lasserre2Cert.sq_nonneg (v (.one a))
      have sb := Lasserre2Cert.sq_nonneg (v (.one b))
      have sc := Lasserre2Cert.sq_nonneg (v (.one c))
      omega
    have sO : 0 ≤ sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v (.one u) * v (.one u)) := by
      apply sumRange_nonneg; intro u _
      by_cases h : u = a ∨ u = b ∨ u = c
      · rw [ite_eq_left h]; exact Int.le_refl 0
      · rw [ite_eq_right h]; exact Lasserre2Cert.sq_nonneg _
    omega
  have hpert := quadPert10_plus_540_diag_nonneg N a b c v
  have hs0 : 0 ≤ 660 * ((10 * v .empty + sumRange N (fun u => v (.one u))) * (10 * v .empty + sumRange N (fun u => v (.one u)))) :=
    Int.mul_nonneg (by decide) (Lasserre2Cert.sq_nonneg _)
  have hsa : 0 ≤ 30 * ((2 * (10 * v .empty + sumRange N (fun u => v (.one u))) - 9 * v (.one a)) *
                       (2 * (10 * v .empty + sumRange N (fun u => v (.one u))) - 9 * v (.one a))) :=
    Int.mul_nonneg (by decide) (Lasserre2Cert.sq_nonneg _)
  have hsb : 0 ≤ 30 * ((2 * (10 * v .empty + sumRange N (fun u => v (.one u))) - 9 * v (.one b)) *
                       (2 * (10 * v .empty + sumRange N (fun u => v (.one u))) - 9 * v (.one b))) :=
    Int.mul_nonneg (by decide) (Lasserre2Cert.sq_nonneg _)
  have hsc : 0 ≤ 30 * ((2 * (10 * v .empty + sumRange N (fun u => v (.one u))) - 9 * v (.one c)) *
                       (2 * (10 * v .empty + sumRange N (fun u => v (.one u))) - 9 * v (.one c))) :=
    Int.mul_nonneg (by decide) (Lasserre2Cert.sq_nonneg _)
  omega

/-- **THEOREM 2.4 (`lasserre2_localizing_H3_all_N` — Full Localizing Order-2 Linear Barrier):**
    For EVERY `N : Nat`, the **full localizing Order-2 nonnegative Lasserre hierarchy**
    `L_2^{loc+}(H_3(N))` (global `M_2 ⪰ 0`, all `μ ≥ 0`, AND EVERY Order-1 3-AP localizing
    matrix `M_1((2 - x_a - x_b - x_c) μ) ⪰ 0`) satisfies:
      `L_2^{loc+}(H_3(N)) ≥ N / 10`! -/
theorem lasserre2_localizing_H3_all_N (N : Nat) :
    ∃ μ : Supp4 → Int,
      FeasibleL2LocH3 N 60000 μ ∧
      10 * sumObj N μ = (N : Int) * 60000 :=
  ⟨mu10,
   ⟨mu10_feasible N, mu10_nonneg, fun a b c hab hbc hc hap v => mu10_loc1_psd_all_N N a b c hab hbc hc hap v⟩,
   mu10_sumObj N⟩

/-- Non-vacuity witness at `N = 1000`: `L_2^{loc+}(H_3(1000)) ≥ 100`. -/
theorem lasserre2_localizing_H3_nonvacuity :
    FeasibleL2LocH3 1000 60000 mu10 ∧ sumObj 1000 mu10 = 6000000 :=
  ⟨⟨mu10_feasible 1000, mu10_nonneg, fun a b c hab hbc hc hap v => mu10_loc1_psd_all_N 1000 a b c hab hbc hc hap v⟩,
   by have h := mu10_sumObj 1000; omega⟩

end Lasserre2LocalizingH3
