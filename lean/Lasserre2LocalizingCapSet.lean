-- SPDX-License-Identifier: Apache-2.0

import Lasserre2CapSetBarrier

/-!
# Full Localizing Exponential Degree-4 Sum-of-Squares Blindness on the Cap-Set Problem `F_3^n`
  (`L_2^{loc+}(H_3(F_3^n)) ≥ 3^{n-1}` for EVERY `n ≥ 1`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 formalization upgrading `Lasserre2CapSetBarrier` (`L_2^+(H_3(F_3^n)) ≥ 3^{n-1}`)
to the **full localizing Order-2 Lasserre hierarchy** `L_2^{loc+}(H_3(F_3^n))` — proving that
in addition to global moment PSD `M_2(μ) ⪰ 0` and nonnegativity `μ ≥ 0`, Paper 9's explicit
integer moment vector `muCap n` (`D = 162`) simultaneously satisfies **EVERY** Order-1
affine-line localizing PSD constraint:
$$
  M_1\bigl((2 - x_a - x_b - x_c)\,\mu_{\mathrm{Cap}}\bigr) \;\succeq\; 0
  \qquad (\forall \text{ affine line } \{a, b, c\} \subset \mathbb{F}_3^n,\; \forall n \ge 1).
$$

This shatters the `k ≥ 2t` Krawtchouk–Lasserre localizing barrier (`k = 3 < 2t = 4`) via an
**exact zero-residual 5-term algebraic Sum-of-Squares identity** valid for EVERY dimension `n`
and EVERY affine line `P = {a, b, c}` (`d = b - a ≠ 0`, `C(z) = {z, z+d, z-d}`, `C'(z) = {-a-z, -b-z, -c-z}`):
```
  quadLoc1 (3^n) (muCap n) a b c v
    = 2 * (9 v_∅ + v_a + v_b + v_c + 3 ∑_{u ∉ P} v_u)^2
    + 12 * (v_a^2 + v_b^2 + v_c^2)
    + 2 * ((v_a - v_b)^2 + (v_a - v_c)^2 + (v_b - v_c)^2)
    + ∑_{z ∉ P} (∑_{u ∈ C(z) ∪ C'(z)} v_u)^2
    + 3 * ∑_{z ∉ P} ((v_z - v_{z+d})^2 + (v_z - v_{z-d})^2)
    + 18 * ∑_{u ∉ P} v_u^2.
```
We also prove **literal soundness** (`indicator_loc1F3_nonneg`): every true cap set `A ⊆ F_3^n`
satisfies `0 ≤ quadLoc1 (3^n) (indSupp4 A) a b c v` for every affine line `{a, b, c}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2LocalizingCapSet

open Lasserre2Cert
open Lasserre2CapSetBarrier

/-! ## Section 1. Literal Order-1 Localizing Matrix `M_1((2 - x_a - x_b - x_c) μ)` & Soundness -/

/-- Row index of the Order-1 moment / localizing matrix `M_1` (subsets of size `≤ 1`). -/
inductive Row1 where
  | empty : Row1
  | one : Nat → Row1
  deriving DecidableEq, Repr

def Row1.valid (N : Nat) : Row1 → Prop
  | .empty => True
  | .one i => i < N

def sumRows1 (N : Nat) (f : Row1 → Int) : Int :=
  f .empty + sumRange N (fun i => f (.one i))

theorem sumRows1_congr {N : Nat} {f g : Row1 → Int} (h : ∀ I, I.valid N → f I = g I) :
    sumRows1 N f = sumRows1 N g := by
  unfold sumRows1
  rw [h .empty trivial, sumRange_congr (fun i hi => h (.one i) hi)]

theorem sumRows1_add (N : Nat) (f g : Row1 → Int) :
    sumRows1 N (fun I => f I + g I) = sumRows1 N f + sumRows1 N g := by
  unfold sumRows1
  dsimp only
  rw [sumRange_add_fn]
  omega

theorem sumRows1_mul_left (N : Nat) (c : Int) (f : Row1 → Int) :
    sumRows1 N (fun I => c * f I) = c * sumRows1 N f := by
  unfold sumRows1
  rw [sumRange_mul_left, Int.mul_add]

theorem sumRows1_swap_sumRange (N K : Nat) (f : Row1 → Nat → Int) :
    sumRows1 N (fun I => sumRange K (fun k => f I k)) =
    sumRange K (fun k => sumRows1 N (fun I => f I k)) := by
  unfold sumRows1
  rw [sumRange_swap, ← sumRange_add_fn]

theorem sumRows1_mul_sumRows1 (N : Nat) (f g : Row1 → Int) :
    sumRows1 N f * sumRows1 N g = sumRows1 N (fun I => sumRows1 N (fun J => f I * g J)) := by
  have h1 : ∀ I, sumRows1 N (fun J => f I * g J) = f I * sumRows1 N g :=
    fun I => sumRows1_mul_left N (f I) g
  have h2 : sumRows1 N (fun I => f I * sumRows1 N g) = sumRows1 N f * sumRows1 N g := by
    unfold sumRows1
    dsimp only
    rw [Int.add_mul, sumRange_mul_right]
  rw [sumRows1_congr (fun I _ => h1 I), h2]

/-- Canonical `Row2` representing `I ∪ J` for any `I, J : Row1`. -/
def unionRow1ToRow2 : Row1 → Row1 → Row2
  | .empty, .empty => .empty
  | .empty, .one j => .one j
  | .one i, .empty => .one i
  | .one i, .one j => if i = j then .one i else if i < j then .two i j else .two j i

/-- Literal `(I, J)` entry of the Order-1 localizing matrix `M_1((2 - x_a - x_b - x_c) μ)`. -/
def loc1Mat (μ : Supp4 → Int) (a b c : Nat) (I J : Row1) : Int :=
  let U := unionRow1ToRow2 I J
  2 * μ (unionRow2 U .empty)
  - μ (unionRow2 U (.one a))
  - μ (unionRow2 U (.one b))
  - μ (unionRow2 U (.one c))

/-- Literal Order-1 localizing quadratic form `v^T M_1((2 - x_a - x_b - x_c) μ) v`. -/
def quadLoc1 (N : Nat) (μ : Supp4 → Int) (a b c : Nat) (v : Row1 → Int) : Int :=
  sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * loc1Mat μ a b c I J))

/-- Boolean indicator moment vector of any subset `A : Nat → Bool` on `Supp4`. -/
def indRow1 (A : Nat → Bool) : Row1 → Int
  | .empty => 1
  | .one i => bInt (A i = true)

def indSupp4 (A : Nat → Bool) : Supp4 → Int
  | .s0 => 1
  | .s1 i => bInt (A i = true)
  | .s2 i j => bInt (A i = true) * bInt (A j = true)
  | .s3 i j k => bInt (A i = true) * bInt (A j = true) * bInt (A k = true)
  | .s4 i j k l => bInt (A i = true) * bInt (A j = true) * bInt (A k = true) * bInt (A l = true)

private theorem bInt_sq (p : Prop) [Decidable p] : bInt p * bInt p = bInt p := by
  by_cases h : p
  · rw [bInt_pos h]; decide
  · rw [bInt_neg h]; decide

private theorem indSupp4_insert1 (A : Nat → Bool) (x : Nat) (U : Row2) :
    indSupp4 A (unionRow2 U (.one x)) = indSupp4 A (unionRow2 U .empty) * bInt (A x = true) := by
  cases U with
  | empty => simp [unionRow2, Supp4.ofRow2, Supp4.insert, indSupp4]
  | one i =>
    simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    by_cases h1 : x < i
    · rw [ite_eq_left h1]; simp only [indSupp4]; ac_rfl
    · rw [ite_eq_right h1]
      by_cases h2 : x = i
      · subst h2; rw [ite_eq_left rfl]; simp only [indSupp4, bInt_sq]
      · rw [ite_eq_right h2]; rfl
  | two a b =>
    simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; simp only [indSupp4]; ac_rfl
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · subst h2; rw [ite_eq_left rfl]; simp only [indSupp4]
        have hsq : bInt (A x = true) * bInt (A b = true) * bInt (A x = true) =
            (bInt (A x = true) * bInt (A x = true)) * bInt (A b = true) := by ac_rfl
        rw [hsq, bInt_sq]
      · rw [ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3]; simp only [indSupp4]; ac_rfl
        · rw [ite_eq_right h3]
          by_cases h4 : x = b
          · subst h4; rw [ite_eq_left rfl]; simp only [indSupp4]; rw [Int.mul_assoc, bInt_sq]
          · rw [ite_eq_right h4]; rfl

private theorem indSupp4_unionRow1 (A : Nat → Bool) (I J : Row1) :
    indSupp4 A (unionRow2 (unionRow1ToRow2 I J) .empty) = indRow1 A I * indRow1 A J := by
  cases I with
  | empty =>
    cases J with
    | empty => rfl
    | one j => simp [unionRow1ToRow2, unionRow2, Supp4.ofRow2, indSupp4, indRow1]
  | one i =>
    cases J with
    | empty => simp [unionRow1ToRow2, unionRow2, Supp4.ofRow2, indSupp4, indRow1]
    | one j =>
      simp only [unionRow1ToRow2, indRow1]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]; simp only [unionRow2, Supp4.ofRow2, indSupp4, bInt_sq]
      · rw [ite_eq_right hij]
        by_cases hlt : i < j
        · rw [ite_eq_left hlt]; rfl
        · rw [ite_eq_right hlt]; simp only [unionRow2, Supp4.ofRow2, indSupp4]; ac_rfl

/-- **SOUNDNESS (`indicator_loc1F3_nonneg`):**
    For EVERY Boolean set `A` avoiding the triple `{a, b, c}` (i.e., `A a + A b + A c ≤ 2`),
    the Order-1 localizing matrix `M_1((2 - x_a - x_b - x_c) μ_A)` is positive semidefinite! -/
theorem indicator_loc1F3_nonneg (N a b c : Nat) (A : Nat → Bool)
    (hAvoid : ¬ (A a = true ∧ A b = true ∧ A c = true)) (v : Row1 → Int) :
    0 ≤ quadLoc1 N (indSupp4 A) a b c v := by
  let g : Int := 2 - bInt (A a = true) - bInt (A b = true) - bInt (A c = true)
  have hg : 0 ≤ g := by
    dsimp only [g]
    by_cases ha : A a = true <;> by_cases hb : A b = true <;> by_cases hc : A c = true
    · exact False.elim (hAvoid ⟨ha, hb, hc⟩)
    · rw [bInt_pos ha, bInt_pos hb, bInt_neg hc]; omega
    · rw [bInt_pos ha, bInt_neg hb, bInt_pos hc]; omega
    · rw [bInt_pos ha, bInt_neg hb, bInt_neg hc]; omega
    · rw [bInt_neg ha, bInt_pos hb, bInt_pos hc]; omega
    · rw [bInt_neg ha, bInt_pos hb, bInt_neg hc]; omega
    · rw [bInt_neg ha, bInt_neg hb, bInt_pos hc]; omega
    · rw [bInt_neg ha, bInt_neg hb, bInt_neg hc]; omega
  have hmat : ∀ I J, loc1Mat (indSupp4 A) a b c I J = g * (indRow1 A I * indRow1 A J) := by
    intro I J
    unfold loc1Mat
    dsimp only
    rw [indSupp4_insert1 A a, indSupp4_insert1 A b, indSupp4_insert1 A c, indSupp4_unionRow1]
    dsimp only [g]
    generalize indRow1 A I * indRow1 A J = M
    simp only [Int.sub_mul]
    have c1 : M * bInt (A a = true) = bInt (A a = true) * M := Int.mul_comm _ _
    have c2 : M * bInt (A b = true) = bInt (A b = true) * M := Int.mul_comm _ _
    have c3 : M * bInt (A c = true) = bInt (A c = true) * M := Int.mul_comm _ _
    rw [c1, c2, c3]
  have hq : quadLoc1 N (indSupp4 A) a b c v =
      g * (sumRows1 N (fun I => indRow1 A I * v I) * sumRows1 N (fun I => indRow1 A I * v I)) := by
    unfold quadLoc1
    rw [sumRows1_mul_sumRows1, ← sumRows1_mul_left]
    apply sumRows1_congr; intro I _
    rw [← sumRows1_mul_left]
    apply sumRows1_congr; intro J _
    rw [hmat I J]
    ac_rfl
  rw [hq]
  exact Int.mul_nonneg hg (Lasserre2Cert.sq_nonneg _)

/-- Full Localizing Order-2 Nonnegative Lasserre Feasibility on `H_3(F_3^n)`:
    Paper 9's `FeasibleL2F3` + moment nonnegativity + EVERY Order-1 affine-line localizing PSD! -/
structure FeasibleL2LocF3 (n : Nat) (D : Int) (μ : Supp4 → Int) : Prop where
  base : FeasibleL2F3 n D μ
  nonneg : ∀ S : Supp4, 0 ≤ μ S
  loc1_psd : ∀ a b, a < 3 ^ n → b < 3 ^ n → a ≠ b →
    ∀ v : Row1 → Int, 0 ≤ quadLoc1 (3 ^ n) μ a b (f3Third n a b) v

/-! ## Section 2. Exact `F_3^n` Coset Geometry & Evaluation of `loc1Mat (muCap n)` -/

private theorem muCap_s3_val (n x y z : Nat) (hx : x < 3 ^ n) (hy : y < 3 ^ n) (hz : z < 3 ^ n)
    (_hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    muCap n (unionRow2 (if x < y then .two x y else .two y x) (.one z)) =
    if f3Third n x y = z then 0 else 6 := by
  by_cases hlt : x < y
  · rw [ite_eq_left hlt]
    simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    by_cases h1 : z < x
    · rw [ite_eq_left h1]
      simp only [muCap]
      by_cases hl : f3Third n x y = z
      · have hl' : f3Third n z x = y := by
          rw [f3Third_comm n z x, ← f3Third_rot1 hx hy hz]; exact hl
        rw [ite_eq_left hl]
        have hb : (f3Third n z x == y) = true := beq_iff_eq.mpr hl'
        rw [ite_eq_left hb]
      · rw [ite_eq_right hl]
        have hne : f3Third n z x ≠ y := by
          intro h; apply hl; rw [f3Third_rot1 hx hy hz, f3Third_comm n x z]; exact h
        have hb : (f3Third n z x == y) = false := beq_false_of_ne hne
        rw [hb]; rfl
    · rw [ite_eq_right h1, ite_eq_right hxz.symm]
      by_cases h2 : z < y
      · rw [ite_eq_left h2]
        simp only [muCap]
        by_cases hl : f3Third n x y = z
        · have hl' : f3Third n x z = y := (f3Third_rot1 hx hy hz).mp hl
          rw [ite_eq_left hl]
          have hb : (f3Third n x z == y) = true := beq_iff_eq.mpr hl'
          rw [ite_eq_left hb]
        · rw [ite_eq_right hl]
          have hne : f3Third n x z ≠ y := fun h => hl ((f3Third_rot1 hx hy hz).mpr h)
          have hb : (f3Third n x z == y) = false := beq_false_of_ne hne
          rw [hb]; rfl
      · rw [ite_eq_right h2, ite_eq_right hyz.symm]
        simp only [muCap]
        by_cases hl : f3Third n x y = z
        · rw [ite_eq_left hl]
          have hb : (f3Third n x y == z) = true := beq_iff_eq.mpr hl
          rw [ite_eq_left hb]
        · rw [ite_eq_right hl]
          have hb : (f3Third n x y == z) = false := beq_false_of_ne hl
          rw [hb]; rfl
  · rw [ite_eq_right hlt]
    simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    by_cases h1 : z < y
    · rw [ite_eq_left h1]
      simp only [muCap]
      by_cases hl : f3Third n x y = z
      · have hl' : f3Third n z y = x := by
          rw [f3Third_comm n z y, ← f3Third_rot1 hy hx hz, f3Third_comm n y x]; exact hl
        rw [ite_eq_left hl]
        have hb : (f3Third n z y == x) = true := beq_iff_eq.mpr hl'
        rw [ite_eq_left hb]
      · rw [ite_eq_right hl]
        have hne : f3Third n z y ≠ x := by
          intro h; apply hl; rw [f3Third_comm n x y, f3Third_rot1 hy hx hz, f3Third_comm n y z]; exact h
        have hb : (f3Third n z y == x) = false := beq_false_of_ne hne
        rw [hb]; rfl
    · rw [ite_eq_right h1, ite_eq_right hyz.symm]
      by_cases h2 : z < x
      · rw [ite_eq_left h2]
        simp only [muCap]
        by_cases hl : f3Third n x y = z
        · have hl' : f3Third n y z = x := by
            rw [← f3Third_rot1 hy hx hz, f3Third_comm n y x]; exact hl
          rw [ite_eq_left hl]
          have hb : (f3Third n y z == x) = true := beq_iff_eq.mpr hl'
          rw [ite_eq_left hb]
        · rw [ite_eq_right hl]
          have hne : f3Third n y z ≠ x := by
            intro h; apply hl; rw [f3Third_comm n x y, f3Third_rot1 hy hx hz]; exact h
          have hb : (f3Third n y z == x) = false := beq_false_of_ne hne
          rw [hb]; rfl
      · rw [ite_eq_right h2, ite_eq_right hxz.symm]
        simp only [muCap]
        by_cases hl : f3Third n x y = z
        · have hl' : f3Third n y x = z := by rw [f3Third_comm]; exact hl
          rw [ite_eq_left hl]
          have hb : (f3Third n y x == z) = true := beq_iff_eq.mpr hl'
          rw [ite_eq_left hb]
        · rw [ite_eq_right hl]
          have hne : f3Third n y x ≠ z := by rw [f3Third_comm]; exact hl
          have hb : (f3Third n y x == z) = false := beq_false_of_ne hne
          rw [hb]; rfl

private theorem muCap_one_one (n u x : Nat) :
    muCap n (unionRow2 (.one u) (.one x)) = if u = x then 54 else 18 := by
  simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases hlt : x < u
  · rw [ite_eq_left hlt, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right hlt]
    by_cases h : x = u
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]; rfl

private theorem muCap_two_one_mem_left (n u v : Nat) (huv : u ≠ v) :
    muCap n (unionRow2 (if u < v then .two u v else .two v u) (.one u)) = 18 := by
  by_cases hlt : u < v
  · rw [ite_eq_left hlt]; simp [unionRow2, Supp4.ofRow2, Supp4.insert, muCap]
  · rw [ite_eq_right hlt]
    have hlt2 : v < u := by omega
    have h1 : ¬ u < v := hlt
    have h2 : ¬ u < u := Nat.lt_irrefl u
    simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, huv, muCap]

private theorem muCap_two_one_mem_right (n u v : Nat) (huv : u ≠ v) :
    muCap n (unionRow2 (if u < v then .two u v else .two v u) (.one v)) = 18 := by
  by_cases hlt : u < v
  · rw [ite_eq_left hlt]
    have h1 : ¬ v < u := by omega
    have h2 : ¬ v < v := Nat.lt_irrefl v
    simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, huv.symm, muCap]
  · rw [ite_eq_right hlt]; simp [unionRow2, Supp4.ofRow2, Supp4.insert, muCap]

/-- Exact closed-form evaluation of `loc1Mat (muCap n) a b (f3Third n a b) I J` for ANY affine line `{a, b, c}`. -/
theorem loc1Mat_muCap_eval (n a b : Nat) (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hab : a ≠ b)
    (I J : Row1) (hI : I.valid (3 ^ n)) (hJ : J.valid (3 ^ n)) :
    let c := f3Third n a b
    let inP (x : Nat) : Prop := x = a ∨ x = b ∨ x = c
    loc1Mat (muCap n) a b c I J =
    match I, J with
    | .empty, .empty => 162
    | .empty, .one u => if inP u then 18 else 54
    | .one u, .empty => if inP u then 18 else 54
    | .one u, .one v =>
      if u = v then (if inP u then 18 else 54)
      else if inP u ∧ inP v then 0
      else if inP u ∨ inP v then 6
      else if inP (f3Third n u v) then 24 else 18 := by
  intro c inP
  have hc : c < 3 ^ n := f3Third_lt n a b
  have hac : a ≠ c := (f3Third_ne_left ha hb hab).symm
  have hbc : b ≠ c := (f3Third_ne_right ha hb hab).symm
  have hthird_ab : f3Third n a b = c := rfl
  have hthird_ac : f3Third n a c = b := (f3Third_rot1 ha hb hc).mp hthird_ab
  have hthird_bc : f3Third n b c = a := (f3Third_rot2 ha hb hc).mp hthird_ab
  cases I with
  | empty =>
    cases J with
    | empty => rfl
    | one u =>
      simp only [loc1Mat, unionRow1ToRow2, muCap_one_one]
      change 2 * 54 - (if u = a then 54 else 18) - (if u = b then 54 else 18) - (if u = c then 54 else 18) =
        if inP u then 18 else 54
      dsimp only [inP]
      by_cases h1 : u = a
      · subst h1; simp [hab, hac]
      · by_cases h2 : u = b
        · subst h2; simp [hab.symm, hbc]
        · by_cases h3 : u = c
          · subst h3; simp [hac.symm, hbc.symm]
          · simp [h1, h2, h3]
  | one u =>
    cases J with
    | empty =>
      simp only [loc1Mat, unionRow1ToRow2, muCap_one_one]
      change 2 * 54 - (if u = a then 54 else 18) - (if u = b then 54 else 18) - (if u = c then 54 else 18) =
        if inP u then 18 else 54
      dsimp only [inP]
      by_cases h1 : u = a
      · subst h1; simp [hab, hac]
      · by_cases h2 : u = b
        · subst h2; simp [hab.symm, hbc]
        · by_cases h3 : u = c
          · subst h3; simp [hac.symm, hbc.symm]
          · simp [h1, h2, h3]
    | one v =>
      have hu : u < 3 ^ n := hI
      have hv : v < 3 ^ n := hJ
      dsimp only
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl]
        have hu1 : unionRow1ToRow2 (.one u) (.one u) = .one u := by simp [unionRow1ToRow2]
        unfold loc1Mat; dsimp only; rw [hu1, muCap_one_one, muCap_one_one, muCap_one_one]
        change 2 * 54 - (if u = a then 54 else 18) - (if u = b then 54 else 18) - (if u = c then 54 else 18) =
          if inP u then 18 else 54
        dsimp only [inP]
        by_cases h1 : u = a
        · subst h1; simp [hab, hac]
        · by_cases h2 : u = b
          · subst h2; simp [hab.symm, hbc]
          · by_cases h3 : u = c
            · subst h3; simp [hac.symm, hbc.symm]
            · simp [h1, h2, h3]
      · rw [ite_eq_right huv]
        have hbase : muCap n (unionRow2 (unionRow1ToRow2 (.one u) (.one v)) .empty) = 18 := by
          simp only [unionRow1ToRow2, ite_eq_right huv]
          by_cases hlt : u < v <;> simp [hlt, unionRow2, Supp4.ofRow2, muCap]
        have hloc : loc1Mat (muCap n) a b c (.one u) (.one v) =
            36 - muCap n (unionRow2 (if u < v then .two u v else .two v u) (.one a))
               - muCap n (unionRow2 (if u < v then .two u v else .two v u) (.one b))
               - muCap n (unionRow2 (if u < v then .two u v else .two v u) (.one c)) := by
          unfold loc1Mat; dsimp only
          have hU : unionRow1ToRow2 (.one u) (.one v) = if u < v then .two u v else .two v u := by
            simp [unionRow1ToRow2, huv]
          rw [hbase, hU]
          rfl
        rw [hloc]
        by_cases huP : inP u <;> by_cases hvP : inP v
        · simp only [huP, hvP, and_self, ↓reduceIte]
          have hpair : ∀ x y z, x < 3 ^ n → y < 3 ^ n → z < 3 ^ n →
              x ≠ y → x ≠ z → y ≠ z → f3Third n x y = z →
              muCap n (unionRow2 (if x < y then .two x y else .two y x) (.one x)) = 18 ∧
              muCap n (unionRow2 (if x < y then .two x y else .two y x) (.one y)) = 18 ∧
              muCap n (unionRow2 (if x < y then .two x y else .two y x) (.one z)) = 0 := by
            intro x y z hx hy hz hxy hxz hyz ht
            refine ⟨muCap_two_one_mem_left n x y hxy, muCap_two_one_mem_right n x y hxy, ?_⟩
            rw [muCap_s3_val n x y z hx hy hz hxy hxz hyz, ite_eq_left ht]
          rcases huP with hua | hub | huc <;> rcases hvP with hva | hvb | hvc
          · exact False.elim (huv (hua.trans hva.symm))
          · rw [hua, hvb]; have ⟨m1, m2, m3⟩ := hpair a b c ha hb hc hab hac hbc hthird_ab; rw [m1, m2, m3]; omega
          · rw [hua, hvc]; have ⟨m1, m2, m3⟩ := hpair a c b ha hc hb hac hab hbc.symm hthird_ac; rw [m1, m2, m3]; omega
          · rw [hub, hva]; have ⟨m1, m2, m3⟩ := hpair b a c hb ha hc hab.symm hbc hac (by rw [f3Third_comm]); rw [m1, m2, m3]; omega
          · exact False.elim (huv (hub.trans hvb.symm))
          · rw [hub, hvc]; have ⟨m1, m2, m3⟩ := hpair b c a hb hc ha hbc hab.symm hac.symm hthird_bc; rw [m1, m2, m3]; omega
          · rw [huc, hva]; have ⟨m1, m2, m3⟩ := hpair c a b hc ha hb hac.symm hbc.symm hab (by rw [f3Third_comm]; exact hthird_ac); rw [m1, m2, m3]; omega
          · rw [huc, hvb]; have ⟨m1, m2, m3⟩ := hpair c b a hc hb ha hbc.symm hac.symm hab.symm (by rw [f3Third_comm]; exact hthird_bc); rw [m1, m2, m3]; omega
          · exact False.elim (huv (huc.trans hvc.symm))
        · simp only [huP, hvP, and_false, true_or, ↓reduceIte]
          have hva : v ≠ a := fun h => hvP (Or.inl h)
          have hvb : v ≠ b := fun h => hvP (Or.inr (Or.inl h))
          have hvc : v ≠ c := fun h => hvP (Or.inr (Or.inr h))
          rcases huP with hua | hub | huc
          · rw [hua]
            rw [muCap_two_one_mem_left n a v (hua ▸ huv),
                muCap_s3_val n a v b ha hv hb (hua ▸ huv) hab hvb,
                muCap_s3_val n a v c ha hv hc (hua ▸ huv) hac hvc]
            have hnb : f3Third n a v ≠ b := fun h => hvc (((f3Third_rot1 ha hv hb).mp h).symm.trans hthird_ab)
            have hnc : f3Third n a v ≠ c := fun h => hvb (((f3Third_rot1 ha hv hc).mp h).symm.trans hthird_ac)
            rw [ite_eq_right hnb, ite_eq_right hnc]; omega
          · rw [hub]
            rw [muCap_two_one_mem_left n b v (hub ▸ huv),
                muCap_s3_val n b v a hb hv ha (hub ▸ huv) hab.symm hva,
                muCap_s3_val n b v c hb hv hc (hub ▸ huv) hbc hvc]
            have hna : f3Third n b v ≠ a := fun h => hvc (by
              have := (f3Third_rot1 hb hv ha).mp h; rw [f3Third_comm] at this; exact this.symm.trans hthird_ab)
            have hnc : f3Third n b v ≠ c := fun h => hva (((f3Third_rot1 hb hv hc).mp h).symm.trans hthird_bc)
            rw [ite_eq_right hna, ite_eq_right hnc]; omega
          · rw [huc]
            rw [muCap_two_one_mem_left n c v (huc ▸ huv),
                muCap_s3_val n c v a hc hv ha (huc ▸ huv) hac.symm hva,
                muCap_s3_val n c v b hc hv hb (huc ▸ huv) hbc.symm hvb]
            have hna : f3Third n c v ≠ a := fun h => hvb (by
              have := (f3Third_rot1 hc hv ha).mp h; rw [f3Third_comm] at this; exact this.symm.trans hthird_ac)
            have hnb : f3Third n c v ≠ b := fun h => hva (by
              have := (f3Third_rot1 hc hv hb).mp h; rw [f3Third_comm] at this; exact this.symm.trans hthird_bc)
            rw [ite_eq_right hna, ite_eq_right hnb]; omega
        · simp only [huP, hvP, false_and, or_true, ↓reduceIte]
          have hua : u ≠ a := fun h => huP (Or.inl h)
          have hub : u ≠ b := fun h => huP (Or.inr (Or.inl h))
          have huc : u ≠ c := fun h => huP (Or.inr (Or.inr h))
          rcases hvP with hva | hvb | hvc
          · rw [hva]
            rw [muCap_two_one_mem_right n u a (hva ▸ huv),
                muCap_s3_val n u a b hu ha hb (hva ▸ huv) hub hab,
                muCap_s3_val n u a c hu ha hc (hva ▸ huv) huc hac]
            have hnb : f3Third n u a ≠ b := fun h => huc (by
              rw [f3Third_comm] at h; exact ((f3Third_rot1 ha hu hb).mp h).symm.trans hthird_ab)
            have hnc : f3Third n u a ≠ c := fun h => hub (by
              rw [f3Third_comm] at h; exact ((f3Third_rot1 ha hu hc).mp h).symm.trans hthird_ac)
            rw [ite_eq_right hnb, ite_eq_right hnc]; omega
          · rw [hvb]
            rw [muCap_two_one_mem_right n u b (hvb ▸ huv),
                muCap_s3_val n u b a hu hb ha (hvb ▸ huv) hua hab.symm,
                muCap_s3_val n u b c hu hb hc (hvb ▸ huv) huc hbc]
            have hna : f3Third n u b ≠ a := fun h => huc (by
              rw [f3Third_comm] at h; have := (f3Third_rot1 hb hu ha).mp h; rw [f3Third_comm] at this; exact this.symm.trans hthird_ab)
            have hnc : f3Third n u b ≠ c := fun h => hua (by
              rw [f3Third_comm] at h; exact ((f3Third_rot1 hb hu hc).mp h).symm.trans hthird_bc)
            rw [ite_eq_right hna, ite_eq_right hnc]; omega
          · rw [hvc]
            rw [muCap_two_one_mem_right n u c (hvc ▸ huv),
                muCap_s3_val n u c a hu hc ha (hvc ▸ huv) hua hac.symm,
                muCap_s3_val n u c b hu hc hb (hvc ▸ huv) hub hbc.symm]
            have hna : f3Third n u c ≠ a := fun h => hub (by
              rw [f3Third_comm] at h; have := (f3Third_rot1 hc hu ha).mp h; rw [f3Third_comm] at this; exact this.symm.trans hthird_ac)
            have hnb : f3Third n u c ≠ b := fun h => hua (by
              rw [f3Third_comm] at h; have := (f3Third_rot1 hc hu hb).mp h; rw [f3Third_comm] at this; exact this.symm.trans hthird_bc)
            rw [ite_eq_right hna, ite_eq_right hnb]; omega
        · simp only [huP, hvP, and_self, or_self, ↓reduceIte]
          have hua : u ≠ a := fun h => huP (Or.inl h)
          have hub : u ≠ b := fun h => huP (Or.inr (Or.inl h))
          have huc : u ≠ c := fun h => huP (Or.inr (Or.inr h))
          have hva : v ≠ a := fun h => hvP (Or.inl h)
          have hvb : v ≠ b := fun h => hvP (Or.inr (Or.inl h))
          have hvc : v ≠ c := fun h => hvP (Or.inr (Or.inr h))
          rw [muCap_s3_val n u v a hu hv ha huv hua hva,
              muCap_s3_val n u v b hu hv hb huv hub hvb,
              muCap_s3_val n u v c hu hv hc huv huc hvc]
          dsimp only [inP]
          by_cases hta : f3Third n u v = a
          · simp [hta, hab, hac]
          · by_cases htb : f3Third n u v = b
            · simp [htb, hab.symm, hbc]
            · by_cases htc : f3Third n u v = c
              · simp [htc, hac.symm, hbc.symm]
              · simp [hta, htb, htc]

/-! ## Section 3. Exact Zero-Residual 5-Term Localizing SoS Identity for ALL `n ≥ 1` -/

/-- Exact 5-term manifestly-nonnegative Sum-of-Squares form matching `quadLoc1 (3^n) (muCap n) a b c v`
    with ZERO residual for EVERY dimension `n` and EVERY affine line `{a, b, c}`! -/
def quadLoc1CapSOS (n a b : Nat) (v : Row1 → Int) : Int :=
  let N := 3 ^ n
  let c := f3Third n a b
  let d := f3Sub n b a
  let inP (x : Nat) : Prop := x = a ∨ x = b ∨ x = c
  let w0 : Row1 → Int := fun I =>
    match I with
    | .empty => 9
    | .one x => if inP x then 1 else 3
  -- Term 1: 2 * (9 v_∅ + v_a + v_b + v_c + 3 ∑_{u ∉ P} v_u)^2
  let s0 := sumRows1 N (fun I => w0 I * v I)
  -- Term 2: 12 * (v_a^2 + v_b^2 + v_c^2) + 2 * ((v_a - v_b)^2 + (v_a - v_c)^2 + (v_b - v_c)^2)
  let va := v (.one a)
  let vb := v (.one b)
  let vc := v (.one c)
  -- Term 3: ∑_{z ∉ P} (∑_{u ∈ C(z) ∪ C'(z)} v_u)^2
  let term3 := sumRange N (fun z =>
    if inP z then 0 else
      let sz := v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d))
              + v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z))
      sz * sz)
  -- Term 4: 3 * ∑_{z ∉ P} ((v_z - v_{z+d})^2 + (v_z - v_{z-d})^2)
  let term4 := 3 * sumRange N (fun z =>
    if inP z then 0 else
      let e1 := v (.one z) - v (.one (f3Add n z d))
      let e2 := v (.one z) - v (.one (f3Sub n z d))
      e1 * e1 + e2 * e2)
  -- Term 5: 18 * ∑_{u ∉ P} v_u^2
  let term5 := 18 * sumRange N (fun u =>
    if inP u then 0 else v (.one u) * v (.one u))
  2 * (s0 * s0)
  + 12 * (va * va + vb * vb + vc * vc)
  + 2 * ((va - vb) * (va - vb) + (va - vc) * (va - vc) + (vb - vc) * (vb - vc))
  + term3
  + term4
  + term5

theorem quadLoc1CapSOS_nonneg (n a b : Nat) (v : Row1 → Int) :
    0 ≤ quadLoc1CapSOS n a b v := by
  unfold quadLoc1CapSOS
  dsimp only
  have h1 : 0 ≤ 2 * (sumRows1 (3 ^ n) (fun I =>
      (match I with | .empty => 9 | .one x => if x = a ∨ x = b ∨ x = f3Third n a b then 1 else 3) * v I) *
      sumRows1 (3 ^ n) (fun I =>
      (match I with | .empty => 9 | .one x => if x = a ∨ x = b ∨ x = f3Third n a b then 1 else 3) * v I)) :=
    Int.mul_nonneg (by decide) (Lasserre2Cert.sq_nonneg _)
  have h2 : 0 ≤ 12 * (v (.one a) * v (.one a) + v (.one b) * v (.one b) + v (.one (f3Third n a b)) * v (.one (f3Third n a b))) := by
    apply Int.mul_nonneg (by decide)
    have s1 := Lasserre2Cert.sq_nonneg (v (.one a)); have s2 := Lasserre2Cert.sq_nonneg (v (.one b)); have s3 := Lasserre2Cert.sq_nonneg (v (.one (f3Third n a b)))
    omega
  have h3 : 0 ≤ 2 * ((v (.one a) - v (.one b)) * (v (.one a) - v (.one b)) +
      (v (.one a) - v (.one (f3Third n a b))) * (v (.one a) - v (.one (f3Third n a b))) +
      (v (.one b) - v (.one (f3Third n a b))) * (v (.one b) - v (.one (f3Third n a b)))) := by
    apply Int.mul_nonneg (by decide)
    have s1 := Lasserre2Cert.sq_nonneg (v (.one a) - v (.one b))
    have s2 := Lasserre2Cert.sq_nonneg (v (.one a) - v (.one (f3Third n a b)))
    have s3 := Lasserre2Cert.sq_nonneg (v (.one b) - v (.one (f3Third n a b)))
    omega
  have h4 : 0 ≤ sumRange (3 ^ n) (fun z =>
      if z = a ∨ z = b ∨ z = f3Third n a b then 0 else
        (v (.one z) + v (.one (f3Add n z (f3Sub n b a))) + v (.one (f3Sub n z (f3Sub n b a))) +
         v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n (f3Third n a b) z))) *
        (v (.one z) + v (.one (f3Add n z (f3Sub n b a))) + v (.one (f3Sub n z (f3Sub n b a))) +
         v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n (f3Third n a b) z)))) := by
    apply sumRange_nonneg; intro z _; split
    · omega
    · exact Lasserre2Cert.sq_nonneg _
  have h5 : 0 ≤ 3 * sumRange (3 ^ n) (fun z =>
      if z = a ∨ z = b ∨ z = f3Third n a b then 0 else
        (v (.one z) - v (.one (f3Add n z (f3Sub n b a)))) * (v (.one z) - v (.one (f3Add n z (f3Sub n b a)))) +
        (v (.one z) - v (.one (f3Sub n z (f3Sub n b a)))) * (v (.one z) - v (.one (f3Sub n z (f3Sub n b a))))) := by
    apply Int.mul_nonneg (by decide)
    apply sumRange_nonneg; intro z _; split
    · omega
    · have s1 := Lasserre2Cert.sq_nonneg (v (.one z) - v (.one (f3Add n z (f3Sub n b a))))
      have s2 := Lasserre2Cert.sq_nonneg (v (.one z) - v (.one (f3Sub n z (f3Sub n b a))))
      omega
  have h6 : 0 ≤ 18 * sumRange (3 ^ n) (fun u =>
      if u = a ∨ u = b ∨ u = f3Third n a b then 0 else v (.one u) * v (.one u)) := by
    apply Int.mul_nonneg (by decide)
    apply sumRange_nonneg; intro u _; split
    · omega
    · exact Lasserre2Cert.sq_nonneg _
  omega

/-! ### Exact `F_3^n` Coset Algebra Helpers for Matching `quadLoc1CapSOS` Term-by-Term -/

private theorem f3_line_steps {n a b : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) :
    let c := f3Third n a b
    let d := f3Sub n b a
    f3Add n a d = b ∧ f3Sub n a d = c ∧
    f3Add n b d = c ∧ f3Sub n b d = a ∧
    f3Add n c d = a ∧ f3Sub n c d = b := by
  intro c d
  have h_ad : f3Add n a d = b := by
    dsimp only [d, f3Sub]
    rw [f3Add_comm n a _, f3Add_assoc, f3Add_comm n (f3Neg n a) a, f3Add_neg_self, f3Add_zero n b hb]
  have h_asub : f3Sub n a d = c := by
    dsimp only [c, d, f3Sub, f3Third]
    rw [f3Neg_add, f3Neg_neg n a ha, f3Add_comm n (f3Neg n b) a, ← f3Add_assoc,
        f3Add_self_eq_neg, ← f3Neg_add]
  have h_bd : f3Add n b d = c := by
    dsimp only [c, d, f3Sub, f3Third]
    rw [← f3Add_assoc, f3Add_self_eq_neg, ← f3Neg_add, f3Add_comm]
  have h_bsub : f3Sub n b d = a := by
    dsimp only [d, f3Sub]
    rw [f3Neg_add, f3Neg_neg n a ha, ← f3Add_assoc, f3Add_neg_self, f3Zero_add n a ha]
  have h_cd : f3Add n c d = a := by
    rw [← h_asub]; dsimp only [f3Sub]
    rw [f3Add_assoc, f3Add_comm n (f3Neg n d) d, f3Add_neg_self, f3Add_zero n a ha]
  have h_csub : f3Sub n c d = b := by
    rw [← h_bd]; dsimp only [f3Sub]
    rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n b hb]
  exact ⟨h_ad, h_asub, h_bd, h_bsub, h_cd, h_csub⟩

/-- Adding `d` or subtracting `d` preserves `∉ P` (and keeps points in `[0, 3^n)`). -/
private theorem f3_shift_not_inP {n a b u : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hu : u < 3 ^ n)
    (hnot : ¬ (u = a ∨ u = b ∨ u = f3Third n a b)) :
    let c := f3Third n a b
    let d := f3Sub n b a
    ¬ (f3Add n u d = a ∨ f3Add n u d = b ∨ f3Add n u d = c) ∧
    ¬ (f3Sub n u d = a ∨ f3Sub n u d = b ∨ f3Sub n u d = c) := by
  intro c d
  have hc : c < 3 ^ n := f3Third_lt n a b
  have ⟨h_ad, h_asub, h_bd, h_bsub, h_cd, h_csub⟩ := f3_line_steps ha hb
  constructor
  · rintro (h | h | h)
    · have := f3Add_cancel_right hu hc (by rw [h, h_cd]); exact hnot (Or.inr (Or.inr this))
    · have := f3Add_cancel_right hu ha (by rw [h, h_ad]); exact hnot (Or.inl this)
    · have := f3Add_cancel_right hu hb (by rw [h, h_bd]); exact hnot (Or.inr (Or.inl this))
  · rintro (h | h | h)
    · have := f3Add_cancel_right hu hb (by rw [← h_bsub] at h; exact h); exact hnot (Or.inr (Or.inl this))
    · have := f3Add_cancel_right hu hc (by rw [← h_csub] at h; exact h); exact hnot (Or.inr (Or.inr this))
    · have := f3Add_cancel_right hu ha (by dsimp only [c] at h; rw [← h_asub] at h; exact h); exact hnot (Or.inl this)

/-- `f3Third n x u ∉ P` for every `x ∈ P` and `u ∉ P`! -/
private theorem f3_third_not_inP {n a b u x : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hu : u < 3 ^ n)
    (hx : x = a ∨ x = b ∨ x = f3Third n a b)
    (hnot : ¬ (u = a ∨ u = b ∨ u = f3Third n a b)) :
    ¬ (f3Third n x u = a ∨ f3Third n x u = b ∨ f3Third n x u = f3Third n a b) := by
  have hc : f3Third n a b < 3 ^ n := f3Third_lt n a b
  have hxlt : x < 3 ^ n := by rcases hx with rfl | rfl | rfl <;> assumption
  rintro (h | h | h)
  · have hu' : u = f3Third n x a := ((f3Third_rot1 hxlt hu ha).mp h).symm
    rcases hx with hxa | hxb | hxc
    · rw [hxa, f3Third, f3Add_self_eq_neg, f3Neg_neg n a ha] at hu'; exact hnot (Or.inl hu')
    · rw [hxb, f3Third_comm] at hu'; exact hnot (Or.inr (Or.inr hu'))
    · rw [hxc, f3Third_comm, (f3Third_rot1 ha hb hc).mp rfl] at hu'; exact hnot (Or.inr (Or.inl hu'))
  · have hu' : u = f3Third n x b := ((f3Third_rot1 hxlt hu hb).mp h).symm
    rcases hx with hxa | hxb | hxc
    · rw [hxa] at hu'; exact hnot (Or.inr (Or.inr hu'))
    · rw [hxb, f3Third, f3Add_self_eq_neg, f3Neg_neg n b hb] at hu'; exact hnot (Or.inr (Or.inl hu'))
    · rw [hxc, f3Third_comm, (f3Third_rot2 ha hb hc).mp rfl] at hu'; exact hnot (Or.inl hu')
  · have hu' : u = f3Third n x (f3Third n a b) := ((f3Third_rot1 hxlt hu hc).mp h).symm
    rcases hx with hxa | hxb | hxc
    · rw [hxa, (f3Third_rot1 ha hb hc).mp rfl] at hu'; exact hnot (Or.inr (Or.inl hu'))
    · rw [hxb, (f3Third_rot2 ha hb hc).mp rfl] at hu'; exact hnot (Or.inl hu')
    · rw [hxc, f3Third, f3Add_self_eq_neg, f3Neg_neg n _ hc] at hu'; exact hnot (Or.inr (Or.inr hu'))

/-- Opposite-coset membership characterization: for `u, v ∉ P`, the 6 points
    `{u, u+d, u-d, f3Third a u, f3Third b u, f3Third c u}` are pairwise distinct! -/
private theorem f3_six_coset_distinct {n a b u : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n)
    (hab : a ≠ b) (hu : u < 3 ^ n) (hnot : ¬ (u = a ∨ u = b ∨ u = f3Third n a b)) :
    let c := f3Third n a b
    let d := f3Sub n b a
    let pts : List Nat := [u, f3Add n u d, f3Sub n u d, f3Third n a u, f3Third n b u, f3Third n c u]
    (∀ x ∈ pts, x < 3 ^ n ∧ ¬ (x = a ∨ x = b ∨ x = c)) ∧
    pts.Nodup := by
  intro c d pts
  have hc : c < 3 ^ n := f3Third_lt n a b
  have hd_ne : d ≠ 0 := fun h => hab ((f3Sub_eq_zero_iff hb ha).mp h).symm
  have hd_lt : d < 3 ^ n := f3Sub_lt n b a
  have hnd_ne : f3Neg n d ≠ 0 := by
    intro h
    have h1 : d = f3Neg n 0 := (f3Neg_eq_iff hd_lt (pow3_pos n)).mp h
    rw [f3Neg_zero] at h1
    exact hd_ne h1
  have hd_ne_neg : d ≠ f3Neg n d := fun h => hd_ne ((f3Neg_eq_self_iff hd_lt).mp h.symm)
  have ⟨hsh1, hsh2⟩ := f3_shift_not_inP ha hb hu hnot
  have hta := f3_third_not_inP ha hb hu (Or.inl rfl) hnot
  have htb := f3_third_not_inP ha hb hu (Or.inr (Or.inl rfl)) hnot
  have htc := f3_third_not_inP ha hb hu (Or.inr (Or.inr rfl)) hnot
  have hnot_opp : ∀ x y, (x = a ∨ x = b ∨ x = c) → (y = u ∨ y = f3Add n u d ∨ y = f3Sub n u d) →
      y ≠ f3Third n x u := by
    intro x y hx hy heq
    have hxlt : x < 3 ^ n := by rcases hx with rfl | rfl | rfl <;> assumption
    have hylt : y < 3 ^ n := by
      rcases hy with rfl | rfl | rfl
      · exact hu
      · exact f3Add_lt n u d
      · exact f3Sub_lt n u d
    -- `y = -x - u` ⇒ `u + y = -x` ⇒ `u = ... ∈ P`, contradiction!
    have hsum : f3Add n (f3Add n x u) y = 0 := (f3Third_eq_iff hxlt hu hylt).mp heq.symm
    rcases hy with hyu | hyd | hys
    · rw [hyu, f3Add_assoc, f3Add_self_eq_neg] at hsum
      have hxu : x = u := (f3Sub_eq_zero_iff hxlt hu).mp hsum
      rw [hxu] at hx; exact hnot hx
    · rw [hyd] at hsum
      have hr : f3Add n (f3Add n x d) (f3Neg n u) = 0 := by
        have h1 : f3Add n (f3Add n x u) (f3Add n u d) = f3Add n (f3Add n x d) (f3Add n u u) := by ac_rfl
        rw [h1, f3Add_self_eq_neg] at hsum; exact hsum
      have hu_eq : u = f3Add n x d := ((f3Sub_eq_zero_iff (f3Add_lt n x d) hu).mp hr).symm
      have ⟨h_ad, _, h_bd, _, h_cd, _⟩ := f3_line_steps ha hb
      rcases hx with rfl | rfl | rfl
      · rw [h_ad] at hu_eq; exact hnot (Or.inr (Or.inl hu_eq))
      · rw [h_bd] at hu_eq; exact hnot (Or.inr (Or.inr hu_eq))
      · rw [h_cd] at hu_eq; exact hnot (Or.inl hu_eq)
    · rw [hys] at hsum
      have hr : f3Add n (f3Sub n x d) (f3Neg n u) = 0 := by
        have h1 : f3Add n (f3Add n x u) (f3Sub n u d) = f3Add n (f3Sub n x d) (f3Add n u u) := by
          unfold f3Sub; ac_rfl
        rw [h1, f3Add_self_eq_neg] at hsum; exact hsum
      have hu_eq : u = f3Sub n x d := ((f3Sub_eq_zero_iff (f3Sub_lt n x d) hu).mp hr).symm
      have ⟨_, h_asub, _, h_bsub, _, h_csub⟩ := f3_line_steps ha hb
      rcases hx with rfl | rfl | rfl
      · rw [h_asub] at hu_eq; exact hnot (Or.inr (Or.inr hu_eq))
      · rw [h_bsub] at hu_eq; exact hnot (Or.inl hu_eq)
      · rw [h_csub] at hu_eq; exact hnot (Or.inr (Or.inl hu_eq))
  have h12 : u ≠ f3Add n u d := fun h => hd_ne (f3Add_cancel_left (pow3_pos n) hd_lt (by rw [f3Add_zero n u hu]; exact h)).symm
  have h13 : u ≠ f3Sub n u d := fun h => hnd_ne (f3Add_cancel_left (pow3_pos n) (f3Neg_lt n d) (by rw [f3Add_zero n u hu]; exact h)).symm
  have h23 : f3Add n u d ≠ f3Sub n u d := fun h => hd_ne_neg (f3Add_cancel_left hd_lt (f3Neg_lt n d) h)
  have h45 : f3Third n a u ≠ f3Third n b u := fun h => hab (f3Add_cancel_right ha hb ((f3Add_eq_add_iff_third ha hu hb hu).mpr h))
  have hac : a ≠ c := (f3Third_ne_left ha hb hab).symm
  have hbc : b ≠ c := (f3Third_ne_right ha hb hab).symm
  have h46 : f3Third n a u ≠ f3Third n c u := fun h => hac (f3Add_cancel_right ha hc ((f3Add_eq_add_iff_third ha hu hc hu).mpr h))
  have h56 : f3Third n b u ≠ f3Third n c u := fun h => hbc (f3Add_cancel_right hb hc ((f3Add_eq_add_iff_third hb hu hc hu).mpr h))
  constructor
  · intro x hx
    simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hu, hnot⟩
    · exact ⟨f3Add_lt n u d, hsh1⟩
    · exact ⟨f3Sub_lt n u d, hsh2⟩
    · exact ⟨f3Third_lt n a u, hta⟩
    · exact ⟨f3Third_lt n b u, htb⟩
    · exact ⟨f3Third_lt n c u, htc⟩
  · dsimp only [pts]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨h12, h13, hnot_opp a u (Or.inl rfl) (Or.inl rfl), hnot_opp b u (Or.inr (Or.inl rfl)) (Or.inl rfl), hnot_opp c u (Or.inr (Or.inr rfl)) (Or.inl rfl)⟩,
           ⟨h23, hnot_opp a _ (Or.inl rfl) (Or.inr (Or.inl rfl)), hnot_opp b _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)), hnot_opp c _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))⟩,
           ⟨hnot_opp a _ (Or.inl rfl) (Or.inr (Or.inr rfl)), hnot_opp b _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)), hnot_opp c _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))⟩,
           ⟨h45, h46⟩, h56, not_false⟩

/-- Key equivalence for Term 3: for any `z, u ∉ P`, `u ∈ C(z) ∪ C'(z)` iff `z ∈ C(u) ∪ C'(u)`! -/
private theorem f3_in_double_coset_symm {n a b z u : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hz : z < 3 ^ n) (hu : u < 3 ^ n) :
    let c := f3Third n a b
    let d := f3Sub n b a
    (u = z ∨ u = f3Add n z d ∨ u = f3Sub n z d ∨
     u = f3Third n a z ∨ u = f3Third n b z ∨ u = f3Third n c z) ↔
    (z = u ∨ z = f3Add n u d ∨ z = f3Sub n u d ∨
     z = f3Third n a u ∨ z = f3Third n b u ∨ z = f3Third n c u) := by
  intro c d
  have hc : c < 3 ^ n := f3Third_lt n a b
  have hstep : ∀ x y, x < 3 ^ n → y < 3 ^ n →
      (x = f3Add n y d ↔ y = f3Sub n x d) := by
    intro x y hx hy
    constructor
    · intro h; subst h; unfold f3Sub; rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n y hy]
    · intro h; subst h; unfold f3Sub; rw [f3Add_assoc, f3Add_comm n (f3Neg n d) d, f3Add_neg_self, f3Add_zero n x hx]
  have hrot : ∀ p x y, p < 3 ^ n → x < 3 ^ n → y < 3 ^ n →
      (x = f3Third n p y ↔ y = f3Third n p x) := by
    intro p x y hp hx hy
    constructor
    · intro h; exact ((f3Third_rot1 hp hy hx).mp h.symm).symm
    · intro h; exact ((f3Third_rot1 hp hx hy).mp h.symm).symm
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl ((hstep u z hu hz).mp h)))
    · exact Or.inr (Or.inl ((hstep z u hz hu).mpr h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((hrot a u z ha hu hz).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hrot b u z hb hu hz).mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hrot c u z hc hu hz).mp h)))))
  · rintro (h | h | h | h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl ((hstep z u hz hu).mp h)))
    · exact Or.inr (Or.inl ((hstep u z hu hz).mpr h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((hrot a z u ha hz hu).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hrot b z u hb hz hu).mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hrot c z u hc hz hu).mp h)))))

/-- Transitivity of the double coset relation `v ∈ C(u) ∪ C'(u)` in `F_3^n`:
    if `z ∈ C(u) ∪ C'(u)` and `z ∈ C(v) ∪ C'(v)`, then `v ∈ C(u) ∪ C'(u)`; and conversely,
    if `v ∈ C(u) ∪ C'(u)`, then `C(u) ∪ C'(u) = C(v) ∪ C'(v)`! -/
private theorem f3_double_coset_equiv {n a b z u v : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hz : z < 3 ^ n) (hu : u < 3 ^ n) (hv : v < 3 ^ n) :
    let c := f3Third n a b
    let d := f3Sub n b a
    let rel (x y : Nat) : Prop :=
      y = x ∨ y = f3Add n x d ∨ y = f3Sub n x d ∨
      y = f3Third n a x ∨ y = f3Third n b x ∨ y = f3Third n c x
    rel u v → (rel u z ↔ rel v z) := by
  intro c d rel huv
  -- Express `rel x y` via linear equations mod `d`:
  -- Either `y - x ∈ {0, d, -d}` OR `x + y ∈ {-a, -b, -c} = {2a, 2a + d, 2a - d}`!
  have hc : c < 3 ^ n := f3Third_lt n a b
  have ⟨h_ad, h_asub, h_bd, h_bsub, h_cd, h_csub⟩ := f3_line_steps ha hb
  have hd_lt : d < 3 ^ n := f3Sub_lt n b a
  have h2d : f3Add n d d = f3Neg n d := f3Add_self_eq_neg n d
  have h2nd : f3Add n (f3Neg n d) (f3Neg n d) = d := by
    rw [f3Add_self_eq_neg, f3Neg_neg n d hd_lt]
  -- Helper: prove `rel x y → rel y w → rel x w` for ALL `x, y, w < 3^n`!
  have htrans : ∀ x y w, x < 3 ^ n → y < 3 ^ n → w < 3 ^ n → rel x y → rel y w → rel x w := by
    intro x y w hx hy hw hxy hyw
    -- Helper: `f3Third n p (f3Third n q x) = x + (q - p)`!
    have hTT : ∀ p q, p < 3 ^ n → q < 3 ^ n → f3Third n p (f3Third n q x) = f3Add n x (f3Sub n q p) := by
      intro p q _ _
      unfold f3Third f3Sub
      rw [f3Neg_add, f3Neg_neg n _ (f3Add_lt n q x)]; ac_rfl
    -- Helper: `f3Third n p (f3Add n x d) = f3Third n (f3Add n p d) x` and `f3Sub`!
    have hTA : ∀ p, f3Third n p (f3Add n x d) = f3Third n (f3Add n p d) x := by
      intro p; unfold f3Third; congr 1; ac_rfl
    have hTS : ∀ p, f3Third n p (f3Sub n x d) = f3Third n (f3Sub n p d) x := by
      intro p; unfold f3Third f3Sub; congr 1; ac_rfl
    have hAT : ∀ p, f3Add n (f3Third n p x) d = f3Third n (f3Sub n p d) x := by
      intro p; unfold f3Third f3Sub
      rw [f3Neg_add, f3Neg_add, f3Neg_add, f3Neg_neg n d hd_lt]; ac_rfl
    have hST : ∀ p, f3Sub n (f3Third n p x) d = f3Third n (f3Add n p d) x := by
      intro p; unfold f3Third f3Sub
      rw [f3Neg_add, f3Neg_add, f3Neg_add]; ac_rfl
    have hSub_ab : f3Sub n b a = d := rfl
    have hSub_ba : f3Sub n a b = f3Neg n d := (f3Neg_sub n b a ha).symm
    have hSub_ca : f3Sub n c a = f3Neg n d := by
      have h1 : f3Sub n c a = f3Add n (f3Add n a (f3Neg n d)) (f3Neg n a) := by
        dsimp only [c]; rw [← h_asub]; rfl
      rw [h1, f3Add_comm n a (f3Neg n d), f3Add_assoc, f3Add_neg_self, f3Add_zero n _ (f3Neg_lt n d)]
    have hSub_ac : f3Sub n a c = d := by
      rw [← f3Neg_sub n c a ha, hSub_ca, f3Neg_neg n d hd_lt]
    have hSub_bc : f3Sub n b c = f3Neg n d := by
      have h1 : f3Sub n b c = f3Add n b (f3Neg n (f3Add n b d)) := by
        dsimp only [c]; rw [← h_bd]; rfl
      rw [h1, f3Neg_add, ← f3Add_assoc, f3Add_neg_self, f3Zero_add n _ (f3Neg_lt n d)]
    have hSub_cb : f3Sub n c b = d := by
      rw [← f3Neg_sub n b c hc, hSub_bc, f3Neg_neg n d hd_lt]
    rcases hxy with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hyw with rfl | rfl | rfl | rfl | rfl | rfl
    -- 1. y = x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    -- 2. y = x + d
    · exact Or.inr (Or.inl rfl)
    · right; right; left; unfold f3Sub; rw [f3Add_assoc, h2d]
    · left; unfold f3Sub; rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n x hx]
    · right; right; right; right; left; rw [hTA, h_ad]
    · right; right; right; right; right; rw [hTA, h_bd]
    · right; right; right; left; rw [hTA, h_cd]
    -- 3. y = x - d
    · exact Or.inr (Or.inr (Or.inl rfl))
    · left; unfold f3Sub; rw [f3Add_assoc, f3Add_comm n (f3Neg n d) d, f3Add_neg_self, f3Add_zero n x hx]
    · right; left; unfold f3Sub; rw [f3Add_assoc, h2nd]
    · right; right; right; right; right; rw [hTS, h_asub]
    · right; right; right; left; rw [hTS, h_bsub]
    · right; right; right; right; left; rw [hTS, h_csub]
    -- 4. y = f3Third a x
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · right; right; right; right; right; rw [hAT, h_asub]
    · right; right; right; right; left; rw [hST, h_ad]
    · left; rw [hTT a a ha ha, (f3Sub_eq_zero_iff ha ha).mpr rfl, f3Add_zero n x hx]
    · right; right; left; rw [hTT b a hb ha, hSub_ba]; rfl
    · right; left; rw [hTT c a hc ha, hSub_ac]
    -- 5. y = f3Third b x
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · right; right; right; left; rw [hAT, h_bsub]
    · right; right; right; right; right; rw [hST, h_bd]
    · right; left; rw [hTT a b ha hb, hSub_ab]
    · left; rw [hTT b b hb hb, (f3Sub_eq_zero_iff hb hb).mpr rfl, f3Add_zero n x hx]
    · right; right; left; rw [hTT c b hc hb, hSub_bc]; rfl
    -- 6. y = f3Third c x
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · right; right; right; right; left; rw [hAT, h_csub]
    · right; right; right; left; rw [hST, h_cd]
    · right; right; left; rw [hTT a c ha hc, hSub_ca]; rfl
    · right; left; rw [hTT b c hb hc, hSub_cb]
    · left; rw [hTT c c hc hc, (f3Sub_eq_zero_iff hc hc).mpr rfl, f3Add_zero n x hx]
  have hvu : rel v u := (f3_in_double_coset_symm ha hb hu hv).mp huv
  exact ⟨fun huz => htrans v u z hv hu hz hvu huz, fun hvz => htrans u v z hu hv hz huv hvz⟩

/-- Indicator sum over a 6-element distinct subset of `[0, 3^n)` equals `6`! -/
private theorem sumRange_indicator_six {N x1 x2 x3 x4 x5 x6 : Nat}
    (h1 : x1 < N) (h2 : x2 < N) (h3 : x3 < N) (h4 : x4 < N) (h5 : x5 < N) (h6 : x6 < N)
    (hnd : [x1, x2, x3, x4, x5, x6].Nodup) :
    sumRange N (fun z => bInt (z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 ∨ z = x5 ∨ z = x6)) = 6 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56, _⟩ := hnd
  have hsplit : ∀ z, z < N →
      bInt (z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 ∨ z = x5 ∨ z = x6) =
      (if z = x1 then 1 else 0) + (if z = x2 then 1 else 0) + (if z = x3 then 1 else 0) +
      (if z = x4 then 1 else 0) + (if z = x5 then 1 else 0) + (if z = x6 then 1 else 0) := by
    intro z _
    by_cases e1 : z = x1
    · subst e1; rw [bInt_pos (Or.inl rfl), ite_eq_left rfl, ite_eq_right n12, ite_eq_right n13, ite_eq_right n14, ite_eq_right n15, ite_eq_right n16]; omega
    · by_cases e2 : z = x2
      · subst e2; rw [bInt_pos (Or.inr (Or.inl rfl)), ite_eq_right e1, ite_eq_left rfl, ite_eq_right n23, ite_eq_right n24, ite_eq_right n25, ite_eq_right n26]; omega
      · by_cases e3 : z = x3
        · subst e3; rw [bInt_pos (Or.inr (Or.inr (Or.inl rfl))), ite_eq_right e1, ite_eq_right e2, ite_eq_left rfl, ite_eq_right n34, ite_eq_right n35, ite_eq_right n36]; omega
        · by_cases e4 : z = x4
          · subst e4; rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_left rfl, ite_eq_right n45, ite_eq_right n46]; omega
          · by_cases e5 : z = x5
            · subst e5; rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_left rfl, ite_eq_right n56]; omega
            · by_cases e6 : z = x6
              · subst e6; rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5, ite_eq_left rfl]; omega
              · rw [bInt_neg (by intro h; rcases h with h | h | h | h | h | h <;> contradiction),
                    ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5, ite_eq_right e6]; omega
  rw [sumRange_congr hsplit]
  simp only [sumRange_add_fn]
  rw [sumRange_single h1, sumRange_single h2, sumRange_single h3,
      sumRange_single h4, sumRange_single h5, sumRange_single h6]
  omega

/-- Bilinear expansion of `quadLoc1CapSOS` and exact entrywise match to `quadLoc1 (3^n) (muCap n) a b c v`! -/
theorem quadLoc1_muCap_eq_quadLoc1CapSOS (n a b : Nat) (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hab : a ≠ b)
    (v : Row1 → Int) :
    quadLoc1 (3 ^ n) (muCap n) a b (f3Third n a b) v = quadLoc1CapSOS n a b v := by
  let N := 3 ^ n
  let c := f3Third n a b
  let d := f3Sub n b a
  let inP (x : Nat) : Prop := x = a ∨ x = b ∨ x = c
  have hc : c < N := f3Third_lt n a b
  have hac : a ≠ c := (f3Third_ne_left ha hb hab).symm
  have hbc : b ≠ c := (f3Third_ne_right ha hb hab).symm
  have hd_lt : d < N := f3Sub_lt n b a
  have hd_ne : d ≠ 0 := fun h => hab ((f3Sub_eq_zero_iff hb ha).mp h).symm
  have hd_ne_neg : d ≠ f3Neg n d := fun h => hd_ne ((f3Neg_eq_self_iff hd_lt).mp h.symm)
  -- Express every one of the 5 SoS terms in bilinear `sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * K_r I J))` form!
  let w0 : Row1 → Int := fun I =>
    match I with
    | .empty => 9
    | .one x => if inP x then 1 else 3
  let K1 (I J : Row1) : Int := 2 * w0 I * w0 J
  let K2 (I J : Row1) : Int :=
    match I, J with
    | .one u, .one w =>
      if inP u ∧ inP w then (if u = w then 16 else -2) else 0
    | _, _ => 0
  let rel (x y : Nat) : Prop :=
    y = x ∨ y = f3Add n x d ∨ y = f3Sub n x d ∨
    y = f3Third n a x ∨ y = f3Third n b x ∨ y = f3Third n c x
  let w3 (z : Nat) : Row1 → Int := fun I =>
    match I with
    | .empty => 0
    | .one u => if inP z then 0 else bInt (rel z u)
  let K3 (I J : Row1) : Int := sumRange N (fun z => w3 z I * w3 z J)
  let w4a (z : Nat) : Row1 → Int := fun I =>
    match I with
    | .empty => 0
    | .one u => if inP z then 0 else bInt (u = z) - bInt (u = f3Add n z d)
  let w4b (z : Nat) : Row1 → Int := fun I =>
    match I with
    | .empty => 0
    | .one u => if inP z then 0 else bInt (u = z) - bInt (u = f3Sub n z d)
  let K4 (I J : Row1) : Int := 3 * sumRange N (fun z => w4a z I * w4a z J + w4b z I * w4b z J)
  let K5 (I J : Row1) : Int :=
    match I, J with
    | .one u, .one w => if ¬ inP u ∧ u = w then 18 else 0
    | _, _ => 0
  -- Helper: expand `(sumRows1 N (fun I => w I * v I))^2`!
  have hsq1 : ∀ (w : Row1 → Int),
      sumRows1 N (fun I => w I * v I) * sumRows1 N (fun I => w I * v I) =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * (w I * w J))) := by
    intro w
    rw [sumRows1_mul_sumRows1]
    apply sumRows1_congr; intro I _
    apply sumRows1_congr; intro J _
    ac_rfl
  -- Expand Term 1
  have hT1 : 2 * (sumRows1 N (fun I => w0 I * v I) * sumRows1 N (fun I => w0 I * v I)) =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * K1 I J)) := by
    rw [hsq1 w0, ← sumRows1_mul_left]
    apply sumRows1_congr; intro I _
    rw [← sumRows1_mul_left]
    apply sumRows1_congr; intro J _
    dsimp only [K1]; ac_rfl
  -- Expand Term 2
  have hT2 :
      12 * (v (.one a) * v (.one a) + v (.one b) * v (.one b) + v (.one c) * v (.one c)) +
      2 * ((v (.one a) - v (.one b)) * (v (.one a) - v (.one b)) +
           (v (.one a) - v (.one c)) * (v (.one a) - v (.one c)) +
           (v (.one b) - v (.one c)) * (v (.one b) - v (.one c))) =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * K2 I J)) := by
    -- Compute RHS directly using `sumRange_single` on `a, b, c`!
    have hrow : ∀ I, I.valid N →
        sumRows1 N (fun J => v I * v J * K2 I J) =
        match I with
        | .empty => 0
        | .one u =>
          if u = a then v (.one a) * (16 * v (.one a) - 2 * v (.one b) - 2 * v (.one c))
          else if u = b then v (.one b) * (-2 * v (.one a) + 16 * v (.one b) - 2 * v (.one c))
          else if u = c then v (.one c) * (-2 * v (.one a) - 2 * v (.one b) + 16 * v (.one c))
          else 0 := by
      intro I _
      cases I with
      | empty =>
        unfold sumRows1
        simp only [K2, Int.mul_zero]
        rw [sumRange_eq_zero (fun _ _ => rfl)]; omega
      | one u =>
        unfold sumRows1
        simp only [K2, Int.mul_zero, Int.zero_add]
        have hinner : ∀ x, x < N →
            (v (.one u) * v (.one x) * if inP u ∧ inP x then if u = x then (16 : Int) else -2 else 0) =
            (if x = a then (v (.one u) * v (.one a) * if inP u then if u = a then 16 else -2 else 0) else 0) +
            (if x = b then (v (.one u) * v (.one b) * if inP u then if u = b then 16 else -2 else 0) else 0) +
            (if x = c then (v (.one u) * v (.one c) * if inP u then if u = c then 16 else -2 else 0) else 0) := by
          intro x _
          by_cases e1 : x = a
          · subst e1; simp [inP, hab, hac]
          · by_cases e2 : x = b
            · subst e2; simp [inP, hab.symm, hbc]
            · by_cases e3 : x = c
              · subst e3; simp [inP, hac.symm, hbc.symm]
              · have hnx : ¬ inP x := fun h => by rcases h with h | h | h <;> contradiction
                rw [ite_eq_right (fun h => hnx h.2), ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]; omega
        rw [sumRange_congr hinner, sumRange_add_fn, sumRange_add_fn,
            sumRange_single ha, sumRange_single hb, sumRange_single hc]
        by_cases h1 : u = a
        · subst h1
          have hP : inP u := Or.inl rfl
          simp only [ite_eq_left hP, ite_eq_right hab, ite_eq_right hac, ↓reduceIte]
          generalize v (.one u) = x; generalize v (.one b) = y; generalize v (.one c) = z
          simp only [Int.mul_sub]
          have c1 : x * x * 16 = x * (16 * x) := by ac_rfl
          have c2 : x * y * -2 = -(x * (2 * y)) := by
            have hneg : (-2 : Int) = -(2 : Int) := rfl
            rw [hneg, Int.mul_neg]; congr 1; ac_rfl
          have c3 : x * z * -2 = -(x * (2 * z)) := by
            have hneg : (-2 : Int) = -(2 : Int) := rfl
            rw [hneg, Int.mul_neg]; congr 1; ac_rfl
          omega
        · by_cases h2 : u = b
          · subst h2
            have hP : inP u := Or.inr (Or.inl rfl)
            simp only [ite_eq_right h1, ite_eq_left hP, ite_eq_right hbc, ↓reduceIte]
            generalize v (.one u) = x; generalize v (.one a) = y; generalize v (.one c) = z
            simp only [Int.mul_add, Int.mul_sub]
            have c1 : x * y * -2 = x * (-2 * y) := by ac_rfl
            have c2 : x * x * 16 = x * (16 * x) := by ac_rfl
            have c3 : x * z * -2 = -(x * (2 * z)) := by
              have hneg : (-2 : Int) = -(2 : Int) := rfl
              rw [hneg, Int.mul_neg]; congr 1; ac_rfl
            omega
          · by_cases h3 : u = c
            · have hP : inP c := Or.inr (Or.inr rfl)
              rw [h3]
              simp only [ite_eq_right hac.symm, ite_eq_right hbc.symm, ite_eq_left hP, ↓reduceIte]
              generalize v (.one c) = x; generalize v (.one a) = y; generalize v (.one b) = z
              simp only [Int.mul_add, Int.mul_sub]
              have c1 : x * y * -2 = x * (-2 * y) := by ac_rfl
              have c2 : x * z * -2 = -(x * (2 * z)) := by
                have hneg : (-2 : Int) = -(2 : Int) := rfl
                rw [hneg, Int.mul_neg]; congr 1; ac_rfl
              have c3 : x * x * 16 = x * (16 * x) := by ac_rfl
              omega
            · have hnu : ¬ inP u := fun h => by rcases h with h | h | h <;> contradiction
              simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right hnu]; omega
    rw [sumRows1_congr hrow]
    unfold sumRows1
    rw [Int.zero_add]
    have hsplit3 : ∀ u, u < N →
        (if u = a then v (.one a) * (16 * v (.one a) - 2 * v (.one b) - 2 * v (.one c))
         else if u = b then v (.one b) * (-2 * v (.one a) + 16 * v (.one b) - 2 * v (.one c))
         else if u = c then v (.one c) * (-2 * v (.one a) - 2 * v (.one b) + 16 * v (.one c))
         else 0) =
        (if u = a then v (.one a) * (16 * v (.one a) - 2 * v (.one b) - 2 * v (.one c)) else 0) +
        (if u = b then v (.one b) * (-2 * v (.one a) + 16 * v (.one b) - 2 * v (.one c)) else 0) +
        (if u = c then v (.one c) * (-2 * v (.one a) - 2 * v (.one b) + 16 * v (.one c)) else 0) := by
      intro u _
      by_cases e1 : u = a
      · subst e1; simp [hab, hac]
      · by_cases e2 : u = b
        · subst e2; simp [hab.symm, hbc]
        · by_cases e3 : u = c
          · subst e3; simp [hac.symm, hbc.symm]
          · simp [e1, e2, e3]
    rw [sumRange_congr hsplit3, sumRange_add_fn, sumRange_add_fn,
        sumRange_single ha, sumRange_single hb, sumRange_single hc]
    generalize v (.one a) = xa; generalize v (.one b) = xb; generalize v (.one c) = xc
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have ab : xb * xa = xa * xb := Int.mul_comm _ _
    have ac : xc * xa = xa * xc := Int.mul_comm _ _
    have bc : xc * xb = xb * xc := Int.mul_comm _ _
    have h1 : xa * (16 * xa) = 16 * (xa * xa) := by ac_rfl
    have h2 : xb * (16 * xb) = 16 * (xb * xb) := by ac_rfl
    have h3 : xc * (16 * xc) = 16 * (xc * xc) := by ac_rfl
    have h4 : xa * (2 * xb) = 2 * (xa * xb) := by ac_rfl
    have h5 : xa * (2 * xc) = 2 * (xa * xc) := by ac_rfl
    have h6 : xb * (-2 * xa) = -(2 * (xa * xb)) := by
      have hneg : (-2 : Int) = -(2 : Int) := rfl
      rw [hneg, Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
    have h7 : xb * (2 * xc) = 2 * (xb * xc) := by ac_rfl
    have h8 : xc * (-2 * xa) = -(2 * (xa * xc)) := by
      have hneg : (-2 : Int) = -(2 : Int) := rfl
      rw [hneg, Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
    have h9 : xc * (2 * xb) = 2 * (xb * xc) := by ac_rfl
    omega
  -- Expand Term 3: match `sumRows1 N (fun I => w3 z I * v I)` to the 6-point sum `sz`!
  have hT3 :
      sumRange N (fun z =>
        if inP z then 0 else
          let sz := v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d))
                  + v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z))
          sz * sz) =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * K3 I J)) := by
    have hsz : ∀ z, z < N →
        (if inP z then 0 else
          (v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d))
           + v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z))) *
          (v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d))
           + v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z)))) =
        sumRows1 N (fun I => w3 z I * v I) * sumRows1 N (fun I => w3 z I * v I) := by
      intro z hz
      by_cases hzP : inP z
      · rw [ite_eq_left hzP]
        have hz0 : sumRows1 N (fun I => w3 z I * v I) = 0 := by
          unfold sumRows1; dsimp only [w3]; rw [Int.zero_mul, Int.zero_add]
          exact sumRange_eq_zero (fun u _ => by rw [ite_eq_left hzP, Int.zero_mul])
        rw [hz0]; rfl
      · rw [ite_eq_right hzP]
        have ⟨_, hnd⟩ := f3_six_coset_distinct ha hb hab hz hzP
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
        obtain ⟨⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56, _⟩ := hnd
        have heval : sumRows1 N (fun I => w3 z I * v I) =
            v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d)) +
            v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z)) := by
          unfold sumRows1; dsimp only [w3]; rw [Int.zero_mul, Int.zero_add]
          have hsp : ∀ u, u < N →
              (if inP z then 0 else bInt (rel z u)) * v (.one u) =
              (if u = z then v (.one z) else 0) +
              (if u = f3Add n z d then v (.one (f3Add n z d)) else 0) +
              (if u = f3Sub n z d then v (.one (f3Sub n z d)) else 0) +
              (if u = f3Third n a z then v (.one (f3Third n a z)) else 0) +
              (if u = f3Third n b z then v (.one (f3Third n b z)) else 0) +
              (if u = f3Third n c z then v (.one (f3Third n c z)) else 0) := by
            intro u _
            rw [ite_eq_right hzP]
            by_cases e1 : u = z
            · subst e1; rw [bInt_pos (Or.inl rfl), Int.one_mul, ite_eq_left rfl, ite_eq_right n12, ite_eq_right n13, ite_eq_right n14, ite_eq_right n15, ite_eq_right n16]; omega
            · by_cases e2 : u = f3Add n z d
              · subst e2; rw [bInt_pos (Or.inr (Or.inl rfl)), Int.one_mul, ite_eq_right e1, ite_eq_left rfl, ite_eq_right n23, ite_eq_right n24, ite_eq_right n25, ite_eq_right n26]; omega
              · by_cases e3 : u = f3Sub n z d
                · subst e3; rw [bInt_pos (Or.inr (Or.inr (Or.inl rfl))), Int.one_mul, ite_eq_right e1, ite_eq_right e2, ite_eq_left rfl, ite_eq_right n34, ite_eq_right n35, ite_eq_right n36]; omega
                · by_cases e4 : u = f3Third n a z
                  · subst e4; rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Int.one_mul, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_left rfl, ite_eq_right n45, ite_eq_right n46]; omega
                  · by_cases e5 : u = f3Third n b z
                    · subst e5; rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), Int.one_mul, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_left rfl, ite_eq_right n56]; omega
                    · by_cases e6 : u = f3Third n c z
                      · subst e6; rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), Int.one_mul, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5, ite_eq_left rfl]; omega
                      · rw [bInt_neg (by intro h; rcases h with h | h | h | h | h | h <;> contradiction), Int.zero_mul,
                            ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5, ite_eq_right e6]; omega
          rw [sumRange_congr hsp]
          simp only [sumRange_add_fn]
          rw [sumRange_single hz, sumRange_single (f3Add_lt n z d), sumRange_single (f3Sub_lt n z d),
              sumRange_single (f3Third_lt n a z), sumRange_single (f3Third_lt n b z), sumRange_single (f3Third_lt n c z)]
        rw [heval]
    rw [sumRange_congr hsz]
    rw [sumRange_congr (fun z _ => hsq1 (w3 z)), ← sumRows1_swap_sumRange]
    apply sumRows1_congr; intro I _
    rw [← sumRows1_swap_sumRange]
    apply sumRows1_congr; intro J _
    rw [← sumRange_mul_left]
  -- Expand Term 4
  have hT4 :
      3 * sumRange N (fun z =>
        if inP z then 0 else
          (v (.one z) - v (.one (f3Add n z d))) * (v (.one z) - v (.one (f3Add n z d))) +
          (v (.one z) - v (.one (f3Sub n z d))) * (v (.one z) - v (.one (f3Sub n z d)))) =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * K4 I J)) := by
    have hsz : ∀ z, z < N →
        (if inP z then 0 else
          (v (.one z) - v (.one (f3Add n z d))) * (v (.one z) - v (.one (f3Add n z d))) +
          (v (.one z) - v (.one (f3Sub n z d))) * (v (.one z) - v (.one (f3Sub n z d)))) =
        sumRows1 N (fun I => w4a z I * v I) * sumRows1 N (fun I => w4a z I * v I) +
        sumRows1 N (fun I => w4b z I * v I) * sumRows1 N (fun I => w4b z I * v I) := by
      intro z hz
      by_cases hzP : inP z
      · rw [ite_eq_left hzP]
        have ha0 : sumRows1 N (fun I => w4a z I * v I) = 0 := by
          unfold sumRows1; dsimp only [w4a]; rw [Int.zero_mul, Int.zero_add]
          exact sumRange_eq_zero (fun _ _ => by rw [ite_eq_left hzP, Int.zero_mul])
        have hb0 : sumRows1 N (fun I => w4b z I * v I) = 0 := by
          unfold sumRows1; dsimp only [w4b]; rw [Int.zero_mul, Int.zero_add]
          exact sumRange_eq_zero (fun _ _ => by rw [ite_eq_left hzP, Int.zero_mul])
        rw [ha0, hb0]; rfl
      · rw [ite_eq_right hzP]
        have heva : sumRows1 N (fun I => w4a z I * v I) = v (.one z) - v (.one (f3Add n z d)) := by
          unfold sumRows1; dsimp only [w4a]; rw [Int.zero_mul, Int.zero_add]
          have hsp : ∀ u, u < N →
              (if inP z then 0 else bInt (u = z) - bInt (u = f3Add n z d)) * v (.one u) =
              (if u = z then v (.one z) else 0) - (if u = f3Add n z d then v (.one (f3Add n z d)) else 0) := by
            intro u _; rw [ite_eq_right hzP, Int.sub_mul]
            have t1 : bInt (u = z) * v (.one u) = if u = z then v (.one z) else 0 := by
              by_cases h : u = z <;> simp [bInt, h]
            have t2 : bInt (u = f3Add n z d) * v (.one u) = if u = f3Add n z d then v (.one (f3Add n z d)) else 0 := by
              by_cases h : u = f3Add n z d <;> simp [bInt, h]
            rw [t1, t2]
          rw [sumRange_congr hsp, sumRange_sub_fn, sumRange_single hz, sumRange_single (f3Add_lt n z d)]
        have hevb : sumRows1 N (fun I => w4b z I * v I) = v (.one z) - v (.one (f3Sub n z d)) := by
          unfold sumRows1; dsimp only [w4b]; rw [Int.zero_mul, Int.zero_add]
          have hsp : ∀ u, u < N →
              (if inP z then 0 else bInt (u = z) - bInt (u = f3Sub n z d)) * v (.one u) =
              (if u = z then v (.one z) else 0) - (if u = f3Sub n z d then v (.one (f3Sub n z d)) else 0) := by
            intro u _; rw [ite_eq_right hzP, Int.sub_mul]
            have t1 : bInt (u = z) * v (.one u) = if u = z then v (.one z) else 0 := by
              by_cases h : u = z <;> simp [bInt, h]
            have t2 : bInt (u = f3Sub n z d) * v (.one u) = if u = f3Sub n z d then v (.one (f3Sub n z d)) else 0 := by
              by_cases h : u = f3Sub n z d <;> simp [bInt, h]
            rw [t1, t2]
          rw [sumRange_congr hsp, sumRange_sub_fn, sumRange_single hz, sumRange_single (f3Sub_lt n z d)]
        rw [heva, hevb]
    rw [sumRange_congr hsz, sumRange_add_fn]
    rw [sumRange_congr (fun z _ => hsq1 (w4a z)), sumRange_congr (fun z _ => hsq1 (w4b z)),
        ← sumRows1_swap_sumRange, ← sumRows1_swap_sumRange, ← sumRows1_add, ← sumRows1_mul_left]
    apply sumRows1_congr; intro I _
    rw [← sumRows1_swap_sumRange, ← sumRows1_swap_sumRange, ← sumRows1_add, ← sumRows1_mul_left]
    apply sumRows1_congr; intro J _
    dsimp only [K4]
    rw [← sumRange_add_fn, sumRange_congr (fun z _ => (Int.mul_add (v I * v J) _ _).symm), sumRange_mul_left]
    ac_rfl
  -- Expand Term 5
  have hT5 :
      18 * sumRange N (fun u => if inP u then 0 else v (.one u) * v (.one u)) =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * K5 I J)) := by
    have hrow : ∀ I, I.valid N →
        sumRows1 N (fun J => v I * v J * K5 I J) =
        match I with
        | .empty => 0
        | .one u => if inP u then 0 else 18 * (v (.one u) * v (.one u)) := by
      intro I hI
      cases I with
      | empty =>
        unfold sumRows1; simp only [K5, Int.mul_zero]
        rw [sumRange_eq_zero (fun _ _ => rfl)]; omega
      | one u =>
        unfold sumRows1; simp only [K5, Int.mul_zero, Int.zero_add]
        by_cases huP : inP u
        · rw [ite_eq_left huP]
          exact sumRange_eq_zero (fun w _ => by rw [ite_eq_right (fun h => h.1 huP), Int.mul_zero])
        · rw [ite_eq_right huP]
          have hcon : ∀ w, w < N →
              (v (.one u) * v (.one w) * if ¬ inP u ∧ u = w then 18 else 0) =
              if w = u then 18 * (v (.one u) * v (.one u)) else 0 := by
            intro w _
            by_cases hwu : w = u
            · subst hwu; rw [ite_eq_left ⟨huP, rfl⟩, ite_eq_left rfl]; ac_rfl
            · rw [ite_eq_right (fun h => hwu h.2.symm), ite_eq_right hwu, Int.mul_zero]
          rw [sumRange_congr hcon, sumRange_single hI]
    rw [sumRows1_congr hrow]
    unfold sumRows1; dsimp only; rw [Int.zero_add, ← sumRange_mul_left]
    apply sumRange_congr; intro u _
    by_cases huP : inP u
    · simp only [huP, ↓reduceIte, Int.mul_zero]
    · simp only [huP, ↓reduceIte]
  -- Assemble RHS = sumRows1 I (sumRows1 J (v I * v J * (K1 + K2 + K3 + K4 + K5)))
  have hRHS : quadLoc1CapSOS n a b v =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * (K1 I J + K2 I J + K3 I J + K4 I J + K5 I J))) := by
    unfold quadLoc1CapSOS
    dsimp only
    change 2 * (sumRows1 N (fun I => w0 I * v I) * sumRows1 N (fun I => w0 I * v I)) +
        12 * (v (.one a) * v (.one a) + v (.one b) * v (.one b) + v (.one c) * v (.one c)) +
        2 * ((v (.one a) - v (.one b)) * (v (.one a) - v (.one b)) +
             (v (.one a) - v (.one c)) * (v (.one a) - v (.one c)) +
             (v (.one b) - v (.one c)) * (v (.one b) - v (.one c))) +
        sumRange N (fun z =>
          if inP z then 0 else
            let sz := v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d))
                    + v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z))
            sz * sz) +
        3 * sumRange N (fun z =>
          if inP z then 0 else
            (v (.one z) - v (.one (f3Add n z d))) * (v (.one z) - v (.one (f3Add n z d))) +
            (v (.one z) - v (.one (f3Sub n z d))) * (v (.one z) - v (.one (f3Sub n z d)))) +
        18 * sumRange N (fun u => if inP u then 0 else v (.one u) * v (.one u)) = _
    have hre : ∀ A B C D E F : Int, A + B + C + D + E + F = A + (B + C) + D + E + F := fun _ _ _ _ _ _ => by omega
    rw [hre, hT1, hT2, hT3, hT4, hT5]
    simp only [← sumRows1_add]
    apply sumRows1_congr; intro I _
    apply sumRows1_congr; intro J _
    simp only [← Int.mul_add]
  rw [hRHS]
  unfold quadLoc1
  apply sumRows1_congr; intro I hI
  apply sumRows1_congr; intro J hJ
  congr 1
  -- Entrywise identity: `loc1Mat (muCap n) a b c I J = K1 I J + K2 I J + K3 I J + K4 I J + K5 I J`!
  rw [loc1Mat_muCap_eval n a b ha hb hab I J hI hJ]
  have hK3_zero_if_P : ∀ I J, (I = .empty ∨ J = .empty ∨ (∃ u, I = .one u ∧ inP u) ∨ (∃ w, J = .one w ∧ inP w)) →
      K3 I J = 0 := by
    intro I J hcase
    dsimp only [K3]
    apply sumRange_eq_zero; intro z hz
    by_cases hzP : inP z
    · cases I <;> simp [w3, hzP]
    · rcases hcase with rfl | rfl | ⟨u, rfl, huP⟩ | ⟨w, rfl, hwP⟩
      · simp [w3]
      · simp [w3]
      · dsimp only [w3]; rw [ite_eq_right hzP]
        have ⟨hall, _⟩ := f3_six_coset_distinct ha hb hab hz hzP
        have hnr : ¬ rel z u := by
          intro hr
          have hmem : u ∈ [z, f3Add n z d, f3Sub n z d, f3Third n a z, f3Third n b z, f3Third n c z] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr
          exact (hall u hmem).2 huP
        rw [bInt_neg hnr, Int.zero_mul]
      · dsimp only [w3]; rw [ite_eq_right hzP]
        have ⟨hall, _⟩ := f3_six_coset_distinct ha hb hab hz hzP
        have hnr : ¬ rel z w := by
          intro hr
          have hmem : w ∈ [z, f3Add n z d, f3Sub n z d, f3Third n a z, f3Third n b z, f3Third n c z] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr
          exact (hall w hmem).2 hwP
        rw [bInt_neg hnr, Int.mul_zero]
  have hK4_zero_if_P : ∀ I J, (I = .empty ∨ J = .empty ∨ (∃ u, I = .one u ∧ inP u) ∨ (∃ w, J = .one w ∧ inP w)) →
      K4 I J = 0 := by
    intro I J hcase
    dsimp only [K4]
    have h0 : sumRange N (fun z => w4a z I * w4a z J + w4b z I * w4b z J) = 0 := by
      apply sumRange_eq_zero; intro z hz
      by_cases hzP : inP z
      · cases I <;> simp [w4a, w4b, hzP]
      · have ⟨hsh1, hsh2⟩ := f3_shift_not_inP ha hb hz hzP
        rcases hcase with rfl | rfl | ⟨u, rfl, huP⟩ | ⟨w, rfl, hwP⟩
        · simp [w4a, w4b]
        · simp [w4a, w4b]
        · have n1 : u ≠ z := fun h => hzP (h ▸ huP)
          have n2 : u ≠ f3Add n z d := fun h => hsh1 (h ▸ huP)
          have n3 : u ≠ f3Sub n z d := fun h => hsh2 (h ▸ huP)
          dsimp only [w4a, w4b]; simp only [ite_eq_right hzP, bInt_neg n1, bInt_neg n2, bInt_neg n3, Int.sub_self, Int.zero_mul, Int.add_zero]
        · have n1 : w ≠ z := fun h => hzP (h ▸ hwP)
          have n2 : w ≠ f3Add n z d := fun h => hsh1 (h ▸ hwP)
          have n3 : w ≠ f3Sub n z d := fun h => hsh2 (h ▸ hwP)
          dsimp only [w4a, w4b]; simp only [ite_eq_right hzP, bInt_neg n1, bInt_neg n2, bInt_neg n3, Int.sub_self, Int.mul_zero, Int.add_zero]
    rw [h0, Int.mul_zero]
  cases I with
  | empty =>
    cases J with
    | empty =>
      rw [hK3_zero_if_P .empty .empty (Or.inl rfl), hK4_zero_if_P .empty .empty (Or.inl rfl)]
      rfl
    | one u =>
      rw [hK3_zero_if_P .empty (.one u) (Or.inl rfl), hK4_zero_if_P .empty (.one u) (Or.inl rfl)]
      dsimp only [K1, K2, K5, w0]
      by_cases huP : inP u
      · rw [ite_eq_left huP]; omega
      · rw [ite_eq_right huP]; omega
  | one u =>
    cases J with
    | empty =>
      rw [hK3_zero_if_P (.one u) .empty (Or.inr (Or.inl rfl)), hK4_zero_if_P (.one u) .empty (Or.inr (Or.inl rfl))]
      dsimp only [K1, K2, K5, w0]
      by_cases huP : inP u
      · rw [ite_eq_left huP]; omega
      · rw [ite_eq_right huP]; omega
    | one w =>
      have hu : u < N := hI
      have hw : w < N := hJ
      change (if u = w then (if inP u then 18 else 54)
              else if inP u ∧ inP w then 0
              else if inP u ∨ inP w then 6
              else if inP (f3Third n u w) then 24 else 18) =
             K1 (.one u) (.one w) + K2 (.one u) (.one w) + K3 (.one u) (.one w) + K4 (.one u) (.one w) + K5 (.one u) (.one w)
      by_cases huP : inP u
      · rw [hK3_zero_if_P (.one u) (.one w) (Or.inr (Or.inr (Or.inl ⟨u, rfl, huP⟩))),
            hK4_zero_if_P (.one u) (.one w) (Or.inr (Or.inr (Or.inl ⟨u, rfl, huP⟩)))]
        dsimp only [K1, K2, K5, w0]
        by_cases huw : u = w
        · subst huw; simp only [huP, and_self, not_true_eq_false, false_and, ↓reduceIte]; omega
        · by_cases hwP : inP w
          · simp only [huw, huP, hwP, and_self, not_true_eq_false, ↓reduceIte]; omega
          · simp only [huw, huP, hwP, and_false, true_or, not_true_eq_false, ↓reduceIte]; omega
      · by_cases hwP : inP w
        · rw [hK3_zero_if_P (.one u) (.one w) (Or.inr (Or.inr (Or.inr ⟨w, rfl, hwP⟩))),
              hK4_zero_if_P (.one u) (.one w) (Or.inr (Or.inr (Or.inr ⟨w, rfl, hwP⟩)))]
          have huw : u ≠ w := fun h => huP (h ▸ hwP)
          dsimp only [K1, K2, K5, w0]
          simp only [huw, huP, hwP, false_and, and_false, or_true, ↓reduceIte]; omega
        · -- Core case: BOTH `u ∉ P` and `w ∉ P`!
          have hK1 : K1 (.one u) (.one w) = 18 := by
            dsimp only [K1, w0]; rw [ite_eq_right huP, ite_eq_right hwP]; decide
          have hK2 : K2 (.one u) (.one w) = 0 := by
            dsimp only [K2]; rw [ite_eq_right (fun h => huP h.1)]
          have hK5 : K5 (.one u) (.one w) = if u = w then 18 else 0 := by
            dsimp only [K5]
            by_cases h : u = w
            · rw [ite_eq_left ⟨huP, h⟩, ite_eq_left h]
            · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
          have hK3 : K3 (.one u) (.one w) = if rel u w then 6 else 0 := by
            dsimp only [K3, w3]
            by_cases hrel : rel u w
            · rw [ite_eq_left hrel]
              have ⟨hall, hnd⟩ := f3_six_coset_distinct ha hb hab hu huP
              have hcon : ∀ z, z < N →
                  (if inP z then 0 else bInt (rel z u)) * (if inP z then 0 else bInt (rel z w)) =
                  bInt (rel u z) := by
                intro z hz
                by_cases hzP : inP z
                · rw [ite_eq_left hzP, Int.zero_mul]
                  have hnr : ¬ rel u z := by
                    intro hr
                    have hmem : z ∈ [u, f3Add n u d, f3Sub n u d, f3Third n a u, f3Third n b u, f3Third n c u] := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr
                    exact (hall z hmem).2 hzP
                  rw [bInt_neg hnr]
                · simp only [ite_eq_right hzP]
                  have he1 : rel z u ↔ rel u z := f3_in_double_coset_symm ha hb hz hu
                  have he2 : rel z w ↔ rel w z := f3_in_double_coset_symm ha hb hz hw
                  have he3 : rel u z ↔ rel w z := f3_double_coset_equiv ha hb hz hu hw hrel
                  rw [bInt_iff he1, bInt_iff (he2.trans he3.symm), bInt_sq]
              rw [sumRange_congr hcon]
              exact sumRange_indicator_six hu (f3Add_lt n u d) (f3Sub_lt n u d)
                (f3Third_lt n a u) (f3Third_lt n b u) (f3Third_lt n c u) hnd
            · rw [ite_eq_right hrel]
              apply sumRange_eq_zero; intro z hz
              by_cases hzP : inP z
              · rw [ite_eq_left hzP, Int.zero_mul]
              · simp only [ite_eq_right hzP]
                by_cases hzu : rel z u
                · have huz : rel u z := (f3_in_double_coset_symm ha hb hz hu).mp hzu
                  have hnz : ¬ rel z w := by
                    intro hzw
                    have hvw : rel u w := (f3_double_coset_equiv ha hb hw hu hz huz).mpr hzw
                    exact hrel hvw
                  rw [bInt_neg hnz, Int.mul_zero]
                · rw [bInt_neg hzu, Int.zero_mul]
          have hK4 : K4 (.one u) (.one w) =
              if u = w then 12 else if w = f3Add n u d ∨ w = f3Sub n u d then -6 else 0 := by
            dsimp only [K4, w4a, w4b]
            have hstep : ∀ x y, x < N → y < N → (x = f3Add n y d ↔ y = f3Sub n x d) := by
              intro x y hx hy
              constructor
              · intro h; subst h; unfold f3Sub; rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n y hy]
              · intro h; subst h; unfold f3Sub; rw [f3Add_assoc, f3Add_comm n (f3Neg n d) d, f3Add_neg_self, f3Add_zero n x hx]
            have hstep' : ∀ x y, x < N → y < N → (x = f3Sub n y d ↔ y = f3Add n x d) := by
              intro x y hx hy; exact (hstep y x hy hx).symm
            have ⟨hshu1, hshu2⟩ := f3_shift_not_inP ha hb hu huP
            have hcon : ∀ z, z < N →
                (if inP z then 0 else bInt (u = z) - bInt (u = f3Add n z d)) *
                (if inP z then 0 else bInt (w = z) - bInt (w = f3Add n z d)) +
                (if inP z then 0 else bInt (u = z) - bInt (u = f3Sub n z d)) *
                (if inP z then 0 else bInt (w = z) - bInt (w = f3Sub n z d)) =
                (bInt (z = u) - bInt (z = f3Sub n u d)) * (bInt (z = w) - bInt (z = f3Sub n w d)) +
                (bInt (z = u) - bInt (z = f3Add n u d)) * (bInt (z = w) - bInt (z = f3Add n w d)) := by
              intro z hz
              by_cases hzP : inP z
              · simp only [ite_eq_left hzP, Int.zero_mul, Int.zero_add]
                have n1 : z ≠ u := fun h => huP (h ▸ hzP)
                have n2 : z ≠ f3Sub n u d := fun h => hshu2 (h ▸ hzP)
                have n3 : z ≠ f3Add n u d := fun h => hshu1 (h ▸ hzP)
                rw [bInt_neg n1, bInt_neg n2, bInt_neg n3]
                simp only [Int.sub_self, Int.zero_mul, Int.add_zero]
              · simp only [ite_eq_right hzP]
                rw [bInt_iff (show u = z ↔ z = u from eq_comm),
                    bInt_iff (show w = z ↔ z = w from eq_comm),
                    bInt_iff (hstep u z hu hz), bInt_iff (hstep w z hw hz),
                    bInt_iff (hstep' u z hu hz), bInt_iff (hstep' w z hw hz)]
            rw [sumRange_congr hcon]
            have hexp : ∀ z, z < N →
                (bInt (z = u) - bInt (z = f3Sub n u d)) * (bInt (z = w) - bInt (z = f3Sub n w d)) +
                (bInt (z = u) - bInt (z = f3Add n u d)) * (bInt (z = w) - bInt (z = f3Add n w d)) =
                2 * (bInt (z = u) * bInt (z = w))
                + bInt (z = f3Sub n u d) * bInt (z = f3Sub n w d)
                + bInt (z = f3Add n u d) * bInt (z = f3Add n w d)
                - bInt (z = u) * bInt (z = f3Sub n w d)
                - bInt (z = f3Sub n u d) * bInt (z = w)
                - bInt (z = u) * bInt (z = f3Add n w d)
                - bInt (z = f3Add n u d) * bInt (z = w) := by
              intro z _; simp only [Int.sub_mul, Int.mul_sub]; omega
            rw [sumRange_congr hexp]
            simp only [sumRange_sub_fn, sumRange_add_fn, sumRange_mul_left]
            rw [sumRange_bInt_pair_eq N u w hu,
                sumRange_bInt_pair_eq N (f3Sub n u d) (f3Sub n w d) (f3Sub_lt n u d),
                sumRange_bInt_pair_eq N (f3Add n u d) (f3Add n w d) (f3Add_lt n u d),
                sumRange_bInt_pair_eq N u (f3Sub n w d) hu,
                sumRange_bInt_pair_eq N (f3Sub n u d) w (f3Sub_lt n u d),
                sumRange_bInt_pair_eq N u (f3Add n w d) hu,
                sumRange_bInt_pair_eq N (f3Add n u d) w (f3Add_lt n u d)]
            have eSub : f3Sub n u d = f3Sub n w d ↔ u = w :=
              ⟨fun h => f3Add_cancel_right hu hw h, fun h => by rw [h]⟩
            have eAdd : f3Add n u d = f3Add n w d ↔ u = w :=
              ⟨fun h => f3Add_cancel_right hu hw h, fun h => by rw [h]⟩
            have eU_Sw : u = f3Sub n w d ↔ w = f3Add n u d := hstep' u w hu hw
            have eSu_W : f3Sub n u d = w ↔ w = f3Sub n u d := eq_comm
            have eU_Aw : u = f3Add n w d ↔ w = f3Sub n u d := hstep u w hu hw
            have eAu_W : f3Add n u d = w ↔ w = f3Add n u d := eq_comm
            rw [bInt_iff eSub, bInt_iff eAdd, bInt_iff eU_Sw, bInt_iff eSu_W, bInt_iff eU_Aw, bInt_iff eAu_W]
            have h12 : u ≠ f3Add n u d := fun h => hd_ne (f3Add_cancel_left (pow3_pos n) hd_lt (by rw [f3Add_zero n u hu]; exact h)).symm
            have h13 : u ≠ f3Sub n u d := by
              intro h
              have h0 : 0 = f3Neg n d := f3Add_cancel_left (pow3_pos n) (f3Neg_lt n d) (by rw [f3Add_zero n u hu]; exact h)
              have h2 : d = f3Neg n 0 := (f3Neg_eq_iff hd_lt (pow3_pos n)).mp h0.symm
              rw [f3Neg_zero] at h2
              exact hd_ne h2
            have h23 : f3Add n u d ≠ f3Sub n u d := fun h => hd_ne_neg (f3Add_cancel_left hd_lt (f3Neg_lt n d) h)
            by_cases huw : u = w
            · subst huw
              rw [ite_eq_left rfl, bInt_pos rfl, bInt_neg h12, bInt_neg h13]; omega
            · rw [ite_eq_right huw, bInt_neg huw]
              by_cases hwa : w = f3Add n u d
              · subst hwa
                rw [ite_eq_left (Or.inl rfl), bInt_pos rfl, bInt_neg h23]; omega
              · by_cases hws : w = f3Sub n u d
                · subst hws
                  rw [ite_eq_left (Or.inr rfl), bInt_neg hwa, bInt_pos rfl]; omega
                · rw [ite_eq_right (by intro h; rcases h with h | h <;> contradiction),
                      bInt_neg hwa, bInt_neg hws]; omega
          rw [hK1, hK2, hK3, hK4, hK5]
          by_cases huw : u = w
          · subst huw
            have hrel_self : rel u u := Or.inl rfl
            simp only [huP, hrel_self, ↓reduceIte]; omega
          · have hopp : inP (f3Third n u w) ↔ (w = f3Third n a u ∨ w = f3Third n b u ∨ w = f3Third n c u) := by
              dsimp only [inP]
              have hcyc : ∀ p, p < N → (f3Third n u w = p ↔ w = f3Third n p u) := fun p hp => by
                have h1 := (f3Third_rot2 hu hw hp).trans (f3Third_rot2 hw hp hu)
                exact ⟨fun h => (h1.mp h).symm, fun h => h1.mpr h.symm⟩
              rw [hcyc a ha, hcyc b hb, hcyc c hc]
            have ⟨_, hnd⟩ := f3_six_coset_distinct ha hb hab hu huP
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
            obtain ⟨_, ⟨_, n24, n25, n26⟩, ⟨n34, n35, n36⟩, _, _⟩ := hnd
            by_cases hsame : w = f3Add n u d ∨ w = f3Sub n u d
            · have hrel : rel u w := by rcases hsame with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
              have hno_opp : ¬ inP (f3Third n u w) := by
                rw [hopp]; rintro (h | h | h) <;> rcases hsame with hs | hs <;> rw [hs] at h
                · exact n24 h
                · exact n34 h
                · exact n25 h
                · exact n35 h
                · exact n26 h
                · exact n36 h
              simp only [huw, huP, hwP, hno_opp, hrel, hsame, and_self, or_self, ↓reduceIte]; omega
            · by_cases hiopp : inP (f3Third n u w)
              · have hrel : rel u w := by
                  rcases hopp.mp hiopp with h | h | h
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
                simp only [huw, huP, hwP, hiopp, hrel, hsame, and_self, or_self, ↓reduceIte]; omega
              · have hnrel : ¬ rel u w := by
                  rintro (h | h | h | h | h | h)
                  · exact huw h.symm
                  · exact hsame (Or.inl h)
                  · exact hsame (Or.inr h)
                  · exact hiopp (hopp.mpr (Or.inl h))
                  · exact hiopp (hopp.mpr (Or.inr (Or.inl h)))
                  · exact hiopp (hopp.mpr (Or.inr (Or.inr h)))
                simp only [huw, huP, hwP, hiopp, hnrel, hsame, and_self, or_self, ↓reduceIte]; omega

/-! ## Section 4. Headline Unconditional Theorem (`lasserre2_localizing_capset_all_n`) -/

/-- **THEOREM 2.1 (`muCap_loc1_psd_all_n`):**
    For EVERY dimension `n : Nat` and EVERY affine line `{a, b, f3Third n a b} ⊂ F_3^n`,
    `M_1((2 - x_a - x_b - x_c) muCap) ⪰ 0` with ZERO residual! -/
theorem muCap_loc1_psd_all_n (n a b : Nat) (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hab : a ≠ b)
    (v : Row1 → Int) :
    0 ≤ quadLoc1 (3 ^ n) (muCap n) a b (f3Third n a b) v := by
  rw [quadLoc1_muCap_eq_quadLoc1CapSOS n a b ha hb hab v]
  exact quadLoc1CapSOS_nonneg n a b v

/-- **THEOREM 2.2 (`lasserre2_localizing_capset_all_n` — Shattering the `k ≥ 2t` Localizing Wall):**
    For EVERY dimension `n : Nat`, the **full localizing Order-2 nonnegative Lasserre hierarchy**
    `L_2^{loc+}(H_3(F_3^n))` (global `M_2 ⪰ 0`, all `μ ≥ 0`, AND EVERY Order-1 affine-line
    localizing matrix `M_1((2 - x_a - x_b - x_c) μ) ⪰ 0`) satisfies:
      `L_2^{loc+}(H_3(F_3^n)) ≥ 3^n / 3 = 3^{n-1}`!
    Combined with `capset_exponential_gap_all_ge_14`, this gives an unconditional **exponential
    integrality gap** `(3000/2756)^n / 3` against Ellenberg–Gijswijt (`2.756^n`) even WITH
    every localizing hyperedge constraint enforced! -/
theorem lasserre2_localizing_capset_all_n (n : Nat) :
    ∃ (D : Int) (μ : Supp4 → Int),
      FeasibleL2LocF3 n D μ ∧
      3 * sumObj (3 ^ n) μ = ((3 ^ n : Nat) : Int) * D :=
  ⟨162, muCap n,
   ⟨muCap_feasible n, muCap_nonneg n, fun a b ha hb hab v => muCap_loc1_psd_all_n n a b ha hb hab v⟩,
   muCap_sumObj n⟩

/-- Explicit non-vacuity witness on `AG(2, 3) = F_3^2` (`N = 9`): `L_2^{loc+}(H_3(F_3^2)) ≥ 3`. -/
theorem lasserre2_localizing_capset_nonvacuity :
    FeasibleL2LocF3 2 162 (muCap 2) ∧ sumObj 9 (muCap 2) = 486 :=
  ⟨⟨muCap_feasible 2, muCap_nonneg 2, fun a b ha hb hab v => muCap_loc1_psd_all_n 2 a b ha hb hab v⟩,
   by have h := muCap_sumObj 2; change 3 * sumObj 9 (muCap 2) = (9 : Int) * 162 at h; omega⟩

end Lasserre2LocalizingCapSet
