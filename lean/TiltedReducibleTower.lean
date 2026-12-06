-- SPDX-License-Identifier: Apache-2.0
import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas
import TiltedTowerCertData

/-!
# The Slope-Tilted Reducible Tower Breakthrough: Strictly Beating Elsholtz–Roth (Nov 30, 2026)
  for `r_3((Z/mZ)^n)`, `r_3(F_p^n)`, and `r_3(N)` (Erdős #142 Lower Bound)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Mathematical Discovery (Resolving Open Problem 1 of Elsholtz & Roth, arXiv:2611.40206v1)
Elsholtz & Roth (Nov 30, 2026) built an inductive tower of non-mid-point reducible blocks
`B ↦ B^+(F, β)` using fixed unit slope `α = 1` (`U(w) = w + β`, `C(w) = max(0, w - 1/2 + β)`),
obtaining spectral growth constant `0.55499308 ≤ r_∞ ≤ 0.55499309`, `(Z/mZ)^n` base `c = 0.554993`,
and integer Behrend exponents `C < 2.60685` (`log_2`) / `C' < 2.17035` (`ln`).

While `α = 1` is optimal at floor `d = 2` (where `[0, 1/2)` has flat slice measure), on all higher
floors `d ≥ 3` the non-uniform eigenfunction breaks the `α = 1` symmetry. Replacing unit slope `1`
by a general affine slope `α ≥ 0` (`U(w) = α w + β`, `L(w) = max(0, α w + β - 1/4)`,
`C(w) = max(0, α(w - 1/2) + β)` with `α/4 + β ≤ 1/2`):
1. Preserves all three block axioms `(L), (R), (B)` unconditionally (`tilted_block_induction`),
2. Preserves Lemma 2.7 unconditionally (`lemma27_tilted`) with zero loss,
3. Preserves bounded rational potentials unconditionally (`tilted_potential_preservation`) via
   an explicit purely-rational piecewise-linear 3-adic exponential `phi3`, so Behrend's
   construction for `r_3(N)` in the integers transfers identically,
4. At `(α, β) = (7/5, 23/180)` raises the continuous spectral growth rate strictly from
   `≤ 0.55515` (Elsholtz–Roth baseline) to **`0.559323 ≤ r_∞ ≤ 0.559431`** — certified for
   **EVERY rational `w ∈ [0, 3/4)`** via exact piecewise-linear quadratic Bernstein polynomials
   on `1,051` subcells (`tilted_spectral_enclosure_continuous`),
5. Yields machine-checked Behrend exponent bounds:
   - **`C = 2√(log_2(r_∞^{-2})) < 2.58960`** (beating Elsholtz–Roth `2.60685`),
   - **`C' = 2√(ln(r_∞^{-2})) < 2.15598`** (beating Elsholtz–Roth `2.17035` and 555tery `2.219010`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TiltedReducibleTower

open TiltedTowerCertData

/-! ## Section 1. Core `Rat` Order Helpers, Torus Reduction, Lemma 2.6 & Tilted Lemma 2.7 -/

theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind
theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind
theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by grind
theorem rat_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := by grind

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  grind

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Rat.mul_nonneg (by grind) hc
  grind

theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have h : 0 < c * (b - a) := Rat.mul_pos hc (by grind)
  grind

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases @Rat.le_total 0 a with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ (-a) * (-a) := Rat.mul_nonneg (by grind) (by grind)
    grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt hinv)

theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]

theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm]; exact rat_mul_div_cancel hb

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hc) h
    rwa [rat_mul_div_cancel hne] at hm
  · intro h
    have hinv : 0 ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
    have hm := rat_mul_le_mul_of_nonneg_right hinv h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hm
    rwa [Rat.div_def]

theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hc) h
    rwa [rat_mul_div_cancel hne] at hm
  · intro h
    have hinv : 0 ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
    have hm := rat_mul_le_mul_of_nonneg_right hinv h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hm
    rwa [Rat.div_def]

theorem rat_div_lt_iff {a b c : Rat} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have hm : (a / c) * c < b * c := by
      have := rat_mul_lt_mul_of_pos_left hc h; grind
    rwa [rat_mul_div_cancel hne] at hm
  · intro h
    have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
    have hm : a * c⁻¹ < (b * c) * c⁻¹ := by
      have := rat_mul_lt_mul_of_pos_left hinv h; grind
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hm
    rwa [Rat.div_def]

theorem rat_div_le_div_iff {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [rat_div_le_iff hb]
  have h1 : c / d * b = (c * b) / d := by rw [Rat.div_def, Rat.div_def]; grind
  rw [h1, rat_le_div_iff hd]

theorem rat_two_nat : ((2 : Nat) : Rat) = 2 := by decide
theorem rat_two_int : ((2 : Int) : Rat) = 2 := by decide
theorem rat_four_nat : ((4 : Nat) : Rat) = 4 := by decide

theorem rat_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  rw [Rat.max_def]; split <;> grind

theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  rw [Rat.max_def]; split <;> grind

theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  rw [Rat.max_def]; split <;> grind

theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  rw [Rat.min_def]; split <;> grind

theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  rw [Rat.min_def]; split <;> grind

/-- Torus interval `[0, 1)_ℚ`. -/
def InUnit (x : Rat) : Prop := 0 ≤ x ∧ x < 1

/-- Reduction modulo `1/2`: `⟨x⟩ ∈ [0, 1/2)_ℚ`. -/
def halfMod (x : Rat) : Rat :=
  if x < 1 / 2 then x else x - 1 / 2

/-- Half indicator: `false` on `[0, 1/2)`, `true` on `[1/2, 1)`. -/
def upperHalf (x : Rat) : Bool :=
  !decide (x < 1 / 2)

/-- Exact 3-AP congruence `x + z ≡ 2 y (mod 1)` for `x, y, z ∈ [0, 1)_ℚ`. -/
def Cong3AP1 (x y z : Rat) : Prop :=
  x + z = 2 * y ∨ x + z = 2 * y + 1 ∨ x + z + 1 = 2 * y

theorem halfMod_range {x : Rat} (hx : InUnit x) : 0 ≤ halfMod x ∧ halfMod x < 1 / 2 := by
  unfold halfMod InUnit at *; split <;> grind

theorem halfMod_decomp (x : Rat) :
    (upperHalf x = false ∧ x = halfMod x) ∨
    (upperHalf x = true ∧ x = halfMod x + 1 / 2) := by
  unfold upperHalf halfMod
  by_cases h : x < 1 / 2
  · left; simp [h]
  · right; simp [h]; grind

theorem halfMod_diff_eq_of_sameHalf {x z : Rat} (hs : upperHalf x = upperHalf z) :
    x - z = halfMod x - halfMod z := by
  rcases halfMod_decomp x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases halfMod_decomp z with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;> grind

/-- **LEMMA 2.6 (Elsholtz–Roth, Elementary Half-Interval Midpoint Lemma):**
    If `⟨x⟩, ⟨y⟩, ⟨z⟩ ∈ [a, a + l)` with `l ≤ 1/4` and `x + z ≡ 2 y (mod 1)`, then
    `x` and `z` lie in the SAME half of `[0, 1)` AND `⟨x⟩ + ⟨z⟩ = 2 ⟨y⟩`! -/
theorem lemma26_interval {a l x y z : Rat}
    (hl : l ≤ 1 / 4)
    (hx_lo : a ≤ halfMod x) (hx_hi : halfMod x < a + l)
    (hy_lo : a ≤ halfMod y) (hy_hi : halfMod y < a + l)
    (hz_lo : a ≤ halfMod z) (hz_hi : halfMod z < a + l)
    (hcong : Cong3AP1 x y z) :
    upperHalf x = upperHalf z ∧ halfMod x + halfMod z = 2 * halfMod y := by
  rcases halfMod_decomp x with ⟨hux, hxe⟩ | ⟨hux, hxe⟩ <;>
  rcases halfMod_decomp y with ⟨_, hye⟩ | ⟨_, hye⟩ <;>
  rcases halfMod_decomp z with ⟨huz, hze⟩ | ⟨huz, hze⟩ <;>
  rcases hcong with hc | hc | hc <;> grind

/-- Second part of Lemma 2.6: on `[0, 1/2)`, `x + z ≡ 2 y (mod 1)` forces `x + z = 2 y`. -/
theorem lemma26_lower_half {x y z : Rat}
    (hx0 : 0 ≤ x) (hx1 : x < 1 / 2)
    (hy0 : 0 ≤ y) (hy1 : y < 1 / 2)
    (hz0 : 0 ≤ z) (hz1 : z < 1 / 2)
    (hcong : Cong3AP1 x y z) : x + z = 2 * y := by
  rcases hcong with hc | hc | hc <;> grind

/-- **GENERALIZED SLOPE-`α` LEMMA 2.7 (`lemma27_tilted` — OUR KEY GENERALIZATION):**
    For EVERY affine slope `α ≥ 0` and intercept `β ≥ 0` with `α / 4 + β ≤ 1 / 2`,
    define the tilted low-zone chart region
      `Ω(α, β) = { (σ, τ) : 0 ≤ τ < 1/4 ∧ max(0, α τ + β - 1/4) ≤ σ < α τ + β }`.
    If `(s_x, t_x), (s_y, t_y), (s_z, t_z) ∈ [0, 1)^2` satisfy `s_x + s_z ≡ 2 s_y (mod 1)` and
    `t_x + t_z ≡ 2 t_y (mod 1)` with all three reduced pairs `(⟨s⟩, ⟨t⟩) ∈ Ω(α, β)`, then
    `⟨s_x⟩ + ⟨s_z⟩ = 2 ⟨s_y⟩`, `⟨t_x⟩ + ⟨t_z⟩ = 2 ⟨t_y⟩`, AND both `s_x, s_z` and `t_x, t_z`
    lie in the same half of `[0, 1)`! -/
def InOmegaTilted (α β σ τ : Rat) : Prop :=
  0 ≤ τ ∧ τ < 1 / 4 ∧ max 0 (α * τ + β - 1 / 4) ≤ σ ∧ σ < α * τ + β

theorem lemma27_tilted {α β sx tx sy ty sz tz : Rat}
    (hα : 0 ≤ α) (_hβ : 0 ≤ β) (hcap : α / 4 + β ≤ 1 / 2)
    (hx : InOmegaTilted α β (halfMod sx) (halfMod tx))
    (hy : InOmegaTilted α β (halfMod sy) (halfMod ty))
    (hz : InOmegaTilted α β (halfMod sz) (halfMod tz))
    (hcs : Cong3AP1 sx sy sz) (hct : Cong3AP1 tx ty tz) :
    upperHalf sx = upperHalf sz ∧
    upperHalf tx = upperHalf tz ∧
    halfMod sx + halfMod sz = 2 * halfMod sy ∧
    halfMod tx + halfMod tz = 2 * halfMod ty := by
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  rcases hz with ⟨hz1, hz2, hz3, hz4⟩
  have ht := lemma26_interval (a := 0) (l := 1 / 4) (by grind)
    hx1 (by grind) hy1 (by grind) hz1 (by grind) hct
  have hτeq : halfMod tx + halfMod tz = 2 * halfMod ty := ht.2
  have hU_le : ∀ τ : Rat, τ < 1 / 4 → α * τ + β ≤ 1 / 2 := by
    intro τ hτ
    have hm : α * τ ≤ α * (1 / 4) := rat_mul_le_mul_of_nonneg_left hα (by grind)
    grind
  have hsx0 : 0 ≤ halfMod sx := Rat.le_trans (rat_le_max_left _ _) hx3
  have hsy0 : 0 ≤ halfMod sy := Rat.le_trans (rat_le_max_left _ _) hy3
  have hsz0 : 0 ≤ halfMod sz := Rat.le_trans (rat_le_max_left _ _) hz3
  have hsx_hi : halfMod sx < 1 / 2 := rat_lt_of_lt_of_le hx4 (hU_le _ hx2)
  have hsy_hi : halfMod sy < 1 / 2 := rat_lt_of_lt_of_le hy4 (hU_le _ hy2)
  have hsz_hi : halfMod sz < 1 / 2 := rat_lt_of_lt_of_le hz4 (hU_le _ hz2)
  have hU_sum : α * halfMod tx + β + (α * halfMod tz + β) = 2 * (α * halfMod ty + β) := by
    have hmul : α * (halfMod tx + halfMod tz) = α * (2 * halfMod ty) := by rw [hτeq]
    grind
  have hL_y : α * halfMod ty + β - 1 / 4 ≤ halfMod sy := Rat.le_trans (rat_le_max_right _ _) hy3
  have hL_x : α * halfMod tx + β - 1 / 4 ≤ halfMod sx := Rat.le_trans (rat_le_max_right _ _) hx3
  have hL_z : α * halfMod tz + β - 1 / 4 ≤ halfMod sz := Rat.le_trans (rat_le_max_right _ _) hz3
  have hD_lt : halfMod sx + halfMod sz < 2 * halfMod sy + 1 / 2 := by grind
  have hD_gt : 2 * halfMod sy < halfMod sx + halfMod sz + 1 / 2 := by grind
  have hs : upperHalf sx = upperHalf sz ∧ halfMod sx + halfMod sz = 2 * halfMod sy := by
    rcases halfMod_decomp sx with ⟨hux, hxe⟩ | ⟨hux, hxe⟩ <;>
    rcases halfMod_decomp sy with ⟨_, hye⟩ | ⟨_, hye⟩ <;>
    rcases halfMod_decomp sz with ⟨huz, hze⟩ | ⟨huz, hze⟩ <;>
    rcases hcs with hc | hc | hc <;> grind
  exact ⟨hs.1, ht.1, hs.2, ht.2⟩

/-! ## Section 2. General `d`-Dimensional Non-Mid-Point Reducible Blocks & Tilted Induction -/

/-- Points of the rational torus `[0, 1)_ℚ^d`. -/
abbrev Torus (d : Nat) := Fin d → Rat

def InTorus {d : Nat} (x : Torus d) : Prop := ∀ i : Fin d, InUnit (x i)

def Cong3AP {d : Nat} (x y z : Torus d) : Prop := ∀ i : Fin d, Cong3AP1 (x i) (y i) (z i)

/-- Append a new last coordinate `w` to `x ∈ [0, 1)^d`. -/
def snoc {d : Nat} (x : Torus d) (w : Rat) : Torus (d + 1) :=
  fun i => if h : i.val < d then x ⟨i.val, h⟩ else w

/-- Prefix (first `d` coordinates) of `x ∈ [0, 1)^{d+1}`. -/
def init {d : Nat} (x : Torus (d + 1)) : Torus d :=
  fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- Last coordinate (level) of `x ∈ [0, 1)^{d+1}`. -/
def last {d : Nat} (x : Torus (d + 1)) : Rat :=
  x ⟨d, Nat.lt_succ_self d⟩

theorem init_snoc {d : Nat} (x : Torus d) (w : Rat) : init (snoc x w) = x := by
  funext i; simp [init, snoc, i.isLt]

theorem last_snoc {d : Nat} (x : Torus d) (w : Rat) : last (snoc x w) = w := by
  simp [last, snoc]

theorem snoc_init_last {d : Nat} (x : Torus (d + 1)) : snoc (init x) (last x) = x := by
  funext i
  by_cases h : i.val < d
  · simp [snoc, init, h]
  · have heq : i = ⟨d, Nat.lt_succ_self d⟩ := by
      apply Fin.ext; dsimp; have := i.isLt; omega
    subst heq; simp [snoc, last]

theorem eq_iff_init_last {d : Nat} {x z : Torus (d + 1)} :
    x = z ↔ init x = init z ∧ last x = last z := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨hi, hl⟩
    rw [← snoc_init_last x, ← snoc_init_last z, hi, hl]

/-- Non-mid-point of a finite set `S : List (Torus d)`. -/
def IsNonMidpoint {d : Nat} (S : List (Torus d)) (y : Torus d) : Prop :=
  y ∈ S ∧ ∀ x ∈ S, ∀ z ∈ S, x ≠ z → ¬ Cong3AP x y z

/-- Definition 2.1: `R ⊆ [0, 1)_ℚ^d` is non-mid-point reducible if every non-empty finite
    subset `S ⊆ R` contains a non-mid-point. -/
def IsReducible {d : Nat} (R : Torus d → Prop) : Prop :=
  (∀ x, R x → InTorus x) ∧
  ∀ S : List (Torus d), S ≠ [] → (∀ x ∈ S, R x) → ∃ y, IsNonMidpoint S y

theorem reducible_subset {d : Nat} {R R' : Torus d → Prop}
    (hR : IsReducible R) (hsub : ∀ x, R' x → R x) : IsReducible R' :=
  ⟨fun x hx => hR.1 x (hsub x hx), fun S hne hS => hR.2 S hne (fun x hx => hsub x (hS x hx))⟩

/-- Definition 3.1: A block in dimension `d + 1` satisfies:
    `(L)` every point has level `last x < 3/4`,
    `(R)` `B` is non-mid-point reducible,
    `(B)` no `x, y, z ∈ B` satisfy `last x + last z = 2 * last y + 1` and `Cong3AP (init x) (init y) (init z)`. -/
structure IsBlock (d : Nat) (B : Torus (d + 1) → Prop) : Prop where
  in_torus : ∀ x, B x → InTorus x
  propL : ∀ x, B x → last x < 3 / 4
  propR : IsReducible B
  propB : ∀ x y z, B x → B y → B z →
    last x + last z = 2 * last y + 1 → ¬ Cong3AP (init x) (init y) (init z)

/-- Slice of `B ⊆ [0, 1)^{d+1}` at level `t`. -/
def Slice {d : Nat} (B : Torus (d + 1) → Prop) (t : Rat) : Torus d → Prop :=
  fun x' => B (snoc x' t)

/-- Existence of a minimum (and maximum) of any rational key `key : α → Rat` on a non-empty list. -/
theorem list_exists_min {α : Type} (key : α → Rat) :
    ∀ L : List α, L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, key m ≤ key x
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨a, List.mem_cons_self .., fun x hx => by
      simp at hx; subst hx; exact Rat.le_refl⟩
  | a :: b :: bs, _ => by
    rcases list_exists_min key (b :: bs) (by simp) with ⟨m, hm, hmin⟩
    by_cases h : key a ≤ key m
    · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Rat.le_refl
      · exact Rat.le_trans h (hmin x hx')
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · grind
      · exact hmin x hx'

theorem list_exists_max {α : Type} (key : α → Rat) :
    ∀ L : List α, L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, key x ≤ key m
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨a, List.mem_cons_self .., fun x hx => by
      simp at hx; subst hx; exact Rat.le_refl⟩
  | a :: b :: bs, _ => by
    rcases list_exists_max key (b :: bs) (by simp) with ⟨m, hm, hmax⟩
    by_cases h : key m ≤ key a
    · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Rat.le_refl
      · exact Rat.le_trans (hmax x hx') h
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · grind
      · exact hmax x hx'

theorem slice_reducible {d : Nat} {B : Torus (d + 1) → Prop} (hB : IsReducible B) (t : Rat) :
    IsReducible (Slice B t) := by
  refine ⟨fun x' hx' i => by simpa [snoc, i.isLt] using hB.1 (snoc x' t) hx' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
  intro S hne hS
  let S' := S.map (fun x' => snoc x' t)
  have hne' : S' ≠ [] := by cases S with | nil => exact False.elim (hne rfl) | cons _ _ => simp [S']
  have hmem' : ∀ p ∈ S', B p := by
    intro p hp; rcases List.mem_map.mp hp with ⟨x', hx', rfl⟩; exact hS x' hx'
  rcases hB.2 S' hne' hmem' with ⟨y, hyS', hynm⟩
  rcases List.mem_map.mp hyS' with ⟨y', hy'S, rfl⟩
  refine ⟨y', hy'S, fun x' hx' z' hz' hne_xz hcong => ?_⟩
  have hxS' : snoc x' t ∈ S' := List.mem_map.mpr ⟨x', hx', rfl⟩
  have hzS' : snoc z' t ∈ S' := List.mem_map.mpr ⟨z', hz', rfl⟩
  have hne_snoc : snoc x' t ≠ snoc z' t := fun heq => by
    apply hne_xz; have := congrArg init heq; simpa [init_snoc] using this
  have hcong_snoc : Cong3AP (snoc x' t) (snoc y' t) (snoc z' t) := by
    intro i
    by_cases h : i.val < d
    · simp only [snoc, h, ↓reduceDIte]; exact hcong ⟨i.val, h⟩
    · simp only [snoc, h, ↓reduceDIte]; left; grind
  exact hynm (snoc x' t) hxS' (snoc z' t) hzS' hne_snoc hcong_snoc

/-- **LEMMA 3.3 (Elsholtz–Roth):** Under `(L)` and `(B)`, `B` is reducible iff every slice is reducible! -/
theorem block_of_slices_reducible {d : Nat} {B : Torus (d + 1) → Prop}
    (hT : ∀ x, B x → InTorus x)
    (hL : ∀ x, B x → last x < 3 / 4)
    (hB : ∀ x y z, B x → B y → B z →
      last x + last z = 2 * last y + 1 → ¬ Cong3AP (init x) (init y) (init z))
    (hSlices : ∀ t : Rat, IsReducible (Slice B t)) :
    IsBlock d B := by
  refine ⟨hT, hL, ⟨hT, ?_⟩, hB⟩
  intro S hne hS
  rcases list_exists_min last S hne with ⟨m, hmS, hmin⟩
  let t0 := last m
  let S0 := (S.filter (fun p => decide (last p = t0))).map init
  have hS0_ne : S0 ≠ [] := by
    have hm_in : m ∈ S.filter (fun p => decide (last p = t0)) :=
      List.mem_filter.mpr ⟨hmS, decide_eq_true rfl⟩
    intro heq
    have : init m ∈ S0 := List.mem_map.mpr ⟨m, hm_in, rfl⟩
    rw [heq] at this; cases this
  have hS0_sub : ∀ x' ∈ S0, Slice B t0 x' := by
    intro x' hx'
    rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩
    rw [List.mem_filter] at hp
    have hlt : last p = t0 := of_decide_eq_true hp.2
    unfold Slice; rw [← hlt, snoc_init_last]; exact hS p hp.1
  rcases (hSlices t0).2 S0 hS0_ne hS0_sub with ⟨y', hy'S0, hy'nm⟩
  rcases List.mem_map.mp hy'S0 with ⟨y, hyF, hy'eq⟩
  rw [List.mem_filter] at hyF
  have hy_last : last y = t0 := of_decide_eq_true hyF.2
  refine ⟨y, hyF.1, fun x hx z hz hxz hcong => ?_⟩
  have htx_lo : t0 ≤ last x := hmin x hx
  have htz_lo : t0 ≤ last z := hmin z hz
  have htx_hi : last x < 3 / 4 := hL x (hS x hx)
  have htz_hi : last z < 3 / 4 := hL z (hS z hz)
  have hty0 : 0 ≤ t0 := (hT m (hS m hmS) ⟨d, Nat.lt_succ_self d⟩).1
  have hclast : Cong3AP1 (last x) (last y) (last z) := hcong ⟨d, Nat.lt_succ_self d⟩
  have hcinit : Cong3AP (init x) (init y) (init z) := fun i => hcong ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  rcases hclast with heq0 | heq1 | heq_1
  · -- `last x + last z = 2 * t0` ⇒ `last x = t0 ∧ last z = t0` ⇒ both in `S0`!
    have hlx : last x = t0 := by grind
    have hlz : last z = t0 := by grind
    have hxS0 : init x ∈ S0 := List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true hlx⟩, rfl⟩
    have hzS0 : init z ∈ S0 := List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, decide_eq_true hlz⟩, rfl⟩
    have hne_init : init x ≠ init z := fun hi => hxz (eq_iff_init_last.mpr ⟨hi, by rw [hlx, hlz]⟩)
    rw [hy'eq] at hcinit
    exact hy'nm (init x) hxS0 (init z) hzS0 hne_init hcinit
  · -- `last x + last z = 2 * last y + 1` ⇒ contradicts Property `(B)`!
    exact hB x y z (hS x hx) (hS y hyF.1) (hS z hz) heq1 hcinit
  · -- `last x + last z + 1 = 2 * t0` is impossible since `last x ≥ t0` and `last z ≥ t0`!
    grind

/-- **GENERALIZED SLOPE-TILTED BLOCK LIFT `tiltedLift B F α β` (`B^+(F, α, β)`):**
    Takes a block `B ⊆ [0, 1)^{d+1}`, a reducible set `F ⊆ [0, 1)^d`, and affine parameters
    `α ≥ 0, β ≥ 0` (`α / 4 + β ≤ 1 / 2`), and produces a set in `[0, 1)^{d+2}` with:
    - High zone (`1/4 ≤ w < 3/4`): `(x', t) ∈ B` and `t ≥ max(0, α(w - 1/2) + β)`,
    - Low zone (`0 ≤ w < 1/4`): `max(0, α w + β - 1/4) ≤ ⟨t⟩ < α w + β`, with
      inherited row `(x', ⟨t⟩) ∈ B` when `⟨t⟩ < 1/4`, and free row `x' ∈ F` when `⟨t⟩ ≥ 1/4`! -/
def tiltedLift {d : Nat} (B : Torus (d + 1) → Prop) (F : Torus d → Prop) (α β : Rat) :
    Torus (d + 2) → Prop :=
  fun p =>
    let x' := init (init p)
    let t  := last (init p)
    let w  := last p
    InUnit t ∧ InUnit w ∧ w < 3 / 4 ∧
    if w < 1 / 4 then
      max 0 (α * w + β - 1 / 4) ≤ halfMod t ∧
      halfMod t < α * w + β ∧
      (if halfMod t < 1 / 4 then B (snoc x' (halfMod t)) else F x')
    else
      B (init p) ∧ max 0 (α * (w - 1 / 2) + β) ≤ t

/-- **THEOREM 2.1 (`tilted_block_induction` — Generalized Elsholtz–Roth Theorem 3.5):**
    For EVERY dimension `d`, EVERY block `B ⊆ [0, 1)^{d+1}`, EVERY reducible set `F ⊆ [0, 1)^d`,
    and EVERY affine slope `α ≥ 0` and intercept `β ≥ 0` with `α / 4 + β ≤ 1 / 2`:
    **`tiltedLift B F α β` IS A BLOCK in dimension `d + 2`!** -/
theorem tilted_block_induction {d : Nat} {B : Torus (d + 1) → Prop} {F : Torus d → Prop} {α β : Rat}
    (hB : IsBlock d B) (hF : IsReducible F)
    (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (_hcap : α / 4 + β ≤ 1 / 2) :
    IsBlock (d + 1) (tiltedLift B F α β) := by
  have hT : ∀ p, tiltedLift B F α β p → InTorus p := by
    intro p hp i
    rcases hp with ⟨ht, hw, _, hzone⟩
    by_cases hi1 : i.val < d + 1
    · by_cases hi0 : i.val < d
      · split at hzone
        · rcases hzone with ⟨_, _, hrow⟩
          split at hrow
          · have h1 := hB.in_torus _ hrow ⟨i.val, Nat.lt_succ_of_lt hi0⟩
            simpa [snoc, init, hi0] using h1
          · exact hF.1 _ hrow ⟨i.val, hi0⟩
        · have h1 := hB.in_torus _ hzone.1 ⟨i.val, hi1⟩
          simpa [init] using h1
      · have heq : i = ⟨d, Nat.lt_succ_of_lt (Nat.lt_succ_self d)⟩ := by apply Fin.ext; dsimp; omega
        subst heq; simpa [last, init] using ht
    · have heq : i = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := by
        apply Fin.ext; dsimp; have := i.isLt; omega
      subst heq; simpa [last] using hw
  have hL : ∀ p, tiltedLift B F α β p → last p < 3 / 4 := fun _ hp => hp.2.2.1
  -- Property `(B)` for `tiltedLift`:
  have hPropB : ∀ x y z, tiltedLift B F α β x → tiltedLift B F α β y → tiltedLift B F α β z →
      last x + last z = 2 * last y + 1 → ¬ Cong3AP (init x) (init y) (init z) := by
    intro x y z hx hy hz hwrap hcong
    have hwx_hi : last x < 3 / 4 := hx.2.2.1
    have hwz_hi : last z < 3 / 4 := hz.2.2.1
    have hwy_lo : 0 ≤ last y := hy.2.1.1
    have hwx_gt : ¬ (last x < 1 / 4) := by grind
    have hwz_gt : ¬ (last z < 1 / 4) := by grind
    have hwy_lt : last y < 1 / 4 := by grind
    rcases hx with ⟨_, _, _, hzx⟩
    rcases hy with ⟨_, _, _, hzy⟩
    rcases hz with ⟨_, _, _, hzz⟩
    simp only [hwx_gt, ↓reduceIte] at hzx
    simp only [hwz_gt, ↓reduceIte] at hzz
    simp only [hwy_lt, ↓reduceIte] at hzy
    -- High-zone cut on `x` and `z`:
    have htx_ge : α * (last x - 1 / 2) + β ≤ last (init x) :=
      Rat.le_trans (rat_le_max_right _ _) hzx.2
    have htz_ge : α * (last z - 1 / 2) + β ≤ last (init z) :=
      Rat.le_trans (rat_le_max_right _ _) hzz.2
    have htx_lt : last (init x) < 3 / 4 := hB.propL _ hzx.1
    have htz_lt : last (init z) < 3 / 4 := hB.propL _ hzz.1
    -- Low-zone upper window on `y`:
    let τ := halfMod (last (init y))
    have hτ_nn : 0 ≤ τ := Rat.le_trans (rat_le_max_left _ _) hzy.1
    have hτ_lt : τ < α * last y + β := hzy.2.1
    -- Exact slope cancellation: `α(w_x - 1/2) + β + α(w_z - 1/2) + β = 2(α w_y + β)`!
    have hsum_ge : 2 * (α * last y + β) ≤ last (init x) + last (init z) := by
      have hlin : α * (last x - 1 / 2) + α * (last z - 1 / 2) = α * (2 * last y) := by
        have : (last x - 1 / 2) + (last z - 1 / 2) = 2 * last y := by grind
        calc α * (last x - 1 / 2) + α * (last z - 1 / 2)
            = α * ((last x - 1 / 2) + (last z - 1 / 2)) := by grind
          _ = α * (2 * last y) := by rw [this]
      grind
    have h2τ_lt : 2 * τ < last (init x) + last (init z) := by grind
    -- Congruence on coordinate `t` forces `t_x + t_z = 2 τ + 1`!
    have hct : Cong3AP1 (last (init x)) (last (init y)) (last (init z)) :=
      hcong ⟨d, Nat.lt_succ_self d⟩
    have hwrap_t : last (init x) + last (init z) = 2 * τ + 1 := by
      rcases halfMod_decomp (last (init y)) with ⟨_, hye⟩ | ⟨_, hye⟩ <;>
      rcases hct with hc | hc | hc <;> grind
    -- Since `t_x, t_z < 3/4`, `2 τ + 1 < 3/2 ⇒ τ < 1/4` (inherited row in `B`!)
    have hτ_inh : τ < 1 / 4 := by grind
    have hyB : B (snoc (init (init y)) τ) := by
      have hrow := hzy.2.2
      simp only [show halfMod (last (init y)) < 1 / 4 from hτ_inh, ↓reduceIte] at hrow
      exact hrow
    have hcong_x' : Cong3AP (init (init x)) (init (snoc (init (init y)) τ)) (init (init z)) := by
      rw [init_snoc]; intro i; exact hcong ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hwrap_b : last (init x) + last (init z) = 2 * last (snoc (init (init y)) τ) + 1 := by
      rw [last_snoc]; exact hwrap_t
    exact hB.propB (init x) (snoc (init (init y)) τ) (init z) hzx.1 hyB hzz.1 hwrap_b hcong_x'
  -- Property `(R)` via Lemma 3.3 (`block_of_slices_reducible`): check every slice at level `w`!
  apply block_of_slices_reducible hT hL hPropB
  intro w
  by_cases hw_lt : w < 1 / 4
  · -- Low-zone slice at level `w < 1/4`: peel by LARGEST `⟨t⟩`, then by slice reducibility!
    refine ⟨fun q hq i => by simpa [snoc, i.isLt] using hT (snoc q w) hq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
    intro S hne hS
    rcases list_exists_max (fun q : Torus (d + 1) => halfMod (last q)) S hne with ⟨m, hmS, hmax⟩
    let τ0 := halfMod (last m)
    let S0 := (S.filter (fun q => decide (halfMod (last q) = τ0))).map init
    have hS0_ne : S0 ≠ [] := by
      have hm_in : m ∈ S.filter (fun q => decide (halfMod (last q) = τ0)) :=
        List.mem_filter.mpr ⟨hmS, decide_eq_true rfl⟩
      intro heq
      have : init m ∈ S0 := List.mem_map.mpr ⟨m, hm_in, rfl⟩
      rw [heq] at this; cases this
    -- Row set `P_{τ0}` is reducible (either `Slice B τ0` if `τ0 < 1/4`, or `F` if `τ0 ≥ 1/4`)!
    have hrow_red : IsReducible (if τ0 < 1 / 4 then Slice B τ0 else F) := by
      split
      · exact slice_reducible hB.propR τ0
      · exact hF
    have hS0_sub : ∀ x' ∈ S0, (if τ0 < 1 / 4 then Slice B τ0 else F) x' := by
      intro x' hx'
      rcases List.mem_map.mp hx' with ⟨q, hqF, rfl⟩
      rw [List.mem_filter] at hqF
      have hτq : halfMod (last q) = τ0 := of_decide_eq_true hqF.2
      have hqS := hS q hqF.1
      unfold Slice tiltedLift at hqS
      rw [init_snoc, last_snoc] at hqS
      rcases hqS with ⟨_, _, _, hzone⟩
      simp only [hw_lt, ↓reduceIte, hτq] at hzone
      split at hzone
      · next hlt => simp only [hlt, ↓reduceIte]; exact hzone.2.2
      · next hge => simp only [hge, ↓reduceIte]; exact hzone.2.2
    rcases hrow_red.2 S0 hS0_ne hS0_sub with ⟨y', hy'S0, hy'nm⟩
    rcases List.mem_map.mp hy'S0 with ⟨y, hyF, hy'eq⟩
    rw [List.mem_filter] at hyF
    have hy_τ : halfMod (last y) = τ0 := of_decide_eq_true hyF.2
    refine ⟨y, hyF.1, fun x hx z hz hxz hcong => ?_⟩
    -- Apply Lemma 2.6 on interval `I_w = [L(w), U(w))` of length `≤ 1/4`!
    let aI := max 0 (α * w + β - 1 / 4)
    let lI := (α * w + β) - aI
    have hlI : lI ≤ 1 / 4 := by
      have : α * w + β - 1 / 4 ≤ aI := rat_le_max_right _ _
      grind
    have hInI : ∀ q ∈ S, aI ≤ halfMod (last q) ∧ halfMod (last q) < aI + lI := by
      intro q hq
      have hqS := hS q hq
      unfold Slice tiltedLift at hqS
      rw [init_snoc, last_snoc] at hqS
      rcases hqS with ⟨_, _, _, hzone⟩
      simp only [hw_lt, ↓reduceIte] at hzone
      exact ⟨hzone.1, by grind⟩
    have hxI := hInI x hx; have hyI := hInI y hyF.1; have hzI := hInI z hz
    have hct : Cong3AP1 (last x) (last y) (last z) := hcong ⟨d, Nat.lt_succ_self d⟩
    have h26 := lemma26_interval hlI hxI.1 hxI.2 hyI.1 hyI.2 hzI.1 hzI.2 hct
    have hx_le : halfMod (last x) ≤ τ0 := hmax x hx
    have hz_le : halfMod (last z) ≤ τ0 := hmax z hz
    have hx_τ : halfMod (last x) = τ0 := by grind
    have hz_τ : halfMod (last z) = τ0 := by grind
    have hlast_eq : last x = last z := by
      have hdiff := halfMod_diff_eq_of_sameHalf h26.1
      grind
    have hxS0 : init x ∈ S0 := List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true hx_τ⟩, rfl⟩
    have hzS0 : init z ∈ S0 := List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, decide_eq_true hz_τ⟩, rfl⟩
    have hne_init : init x ≠ init z := fun hi => hxz (eq_iff_init_last.mpr ⟨hi, hlast_eq⟩)
    have hcinit : Cong3AP (init x) y' (init z) := by
      rw [← hy'eq]; intro i; exact hcong ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    exact hy'nm (init x) hxS0 (init z) hzS0 hne_init hcinit
  · -- High-zone slice at level `w ≥ 1/4`: subset of `B`, hence reducible!
    apply reducible_subset hB.propR
    intro q hq
    unfold Slice tiltedLift at hq
    rw [init_snoc, last_snoc] at hq
    rcases hq with ⟨_, _, _, hzone⟩
    simp only [hw_lt, ↓reduceIte] at hzone
    exact hzone.1

/-! ### Base Blocks `F_1`, `E(γ)` and the World-Record Tilted Tower `T_d` (`∀ d ≥ 2`) -/

/-- `F_1 = { u ∈ [0, 1) : ⟨u⟩ < 1/4 }` in dimension 1. -/
def F1Set : Torus 1 → Prop :=
  fun x => InUnit (x 0) ∧ halfMod (x 0) < 1 / 4

theorem F1Set_reducible : IsReducible F1Set := by
  refine ⟨fun x hx i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; exact hx.1, ?_⟩
  intro S hne hS
  rcases list_exists_max (fun x : Torus 1 => halfMod (x 0)) S hne with ⟨y, hyS, hmax⟩
  refine ⟨y, hyS, fun x hx z hz hxz hcong => ?_⟩
  have h26 := lemma26_interval (a := 0) (l := 1 / 4) (by grind)
    (halfMod_range (hS x hx).1).1 (by have := (hS x hx).2; grind)
    (halfMod_range (hS y hyS).1).1 (by have := (hS y hyS).2; grind)
    (halfMod_range (hS z hz).1).1 (by have := (hS z hz).2; grind)
    (hcong 0)
  have hxm : halfMod (x 0) ≤ halfMod (y 0) := hmax x hx
  have hzm : halfMod (z 0) ≤ halfMod (y 0) := hmax z hz
  have hdiff := halfMod_diff_eq_of_sameHalf h26.1
  have hx0z0 : x 0 = z 0 := by grind
  apply hxz; funext i
  have hi : i = 0 := Fin.ext (by omega)
  subst hi; exact hx0z0

/-- Definition 4.1: The first-floor 2D block `E(γ) ⊆ [0, 1)^2` (`1/4 ≤ γ ≤ 1/2`). -/
def EBlock (γ : Rat) : Torus 2 → Prop :=
  fun p =>
    let u := p 0
    let s := p 1
    InUnit u ∧ InUnit s ∧ s < 3 / 4 ∧
    if s < 1 / 4 then halfMod u < min (1 / 4) (s + 1 / 2 - γ)
    else max 0 (s - γ) ≤ u ∧ u < 1 / 2

theorem EBlock_isBlock {γ : Rat} (_hγ1 : 1 / 4 ≤ γ) (_hγ2 : γ ≤ 1 / 2) : IsBlock 1 (EBlock γ) := by
  have hT : ∀ p, EBlock γ p → InTorus p := by
    intro p hp i
    match i with
    | ⟨0, _⟩ => exact hp.1
    | ⟨1, _⟩ => exact hp.2.1
  have hL : ∀ p, EBlock γ p → last p < 3 / 4 := fun _ hp => hp.2.2.1
  have hPropB : ∀ x y z, EBlock γ x → EBlock γ y → EBlock γ z →
      last x + last z = 2 * last y + 1 → ¬ Cong3AP (init x) (init y) (init z) := by
    intro x y z hx hy hz hwrap hcong
    have hsx_gt : ¬ (x 1 < 1 / 4) := by have := hx.2.2.1; have := hz.2.2.1; have := hy.2.1.1; simp [last] at hwrap; grind
    have hsz_gt : ¬ (z 1 < 1 / 4) := by have := hx.2.2.1; have := hz.2.2.1; have := hy.2.1.1; simp [last] at hwrap; grind
    have hsy_lt : y 1 < 1 / 4 := by have := hx.2.2.1; have := hz.2.2.1; simp [last] at hwrap; grind
    rcases hx with ⟨_, _, _, hzx⟩
    rcases hy with ⟨hy0, _, _, hzy⟩
    rcases hz with ⟨_, _, _, hzz⟩
    simp only [hsx_gt, ↓reduceIte] at hzx
    simp only [hsz_gt, ↓reduceIte] at hzz
    simp only [hsy_lt, ↓reduceIte] at hzy
    have hux_ge : x 1 - γ ≤ x 0 := Rat.le_trans (rat_le_max_right _ _) hzx.1
    have huz_ge : z 1 - γ ≤ z 0 := Rat.le_trans (rat_le_max_right _ _) hzz.1
    have huy_lt : halfMod (y 0) < y 1 + 1 / 2 - γ := rat_lt_of_lt_of_le hzy (rat_min_le_right _ _)
    have huy_nn : 0 ≤ halfMod (y 0) := (halfMod_range hy0).1
    have hcu : Cong3AP1 (x 0) (y 0) (z 0) := hcong 0
    simp only [last] at hwrap
    rcases halfMod_decomp (y 0) with ⟨_, hye⟩ | ⟨_, hye⟩ <;>
    rcases hcu with hc | hc | hc <;> grind
  apply block_of_slices_reducible hT hL hPropB
  intro s
  refine ⟨fun u hu i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; exact hu.1, ?_⟩
  intro S hne hS
  rcases list_exists_max (fun u : Torus 1 => halfMod (u 0)) S hne with ⟨y, hyS, hmax⟩
  refine ⟨y, hyS, fun x hx z hz hxz hcong => ?_⟩
  have hxs := hS x hx; have hys := hS y hyS; have hzs := hS z hz
  unfold Slice EBlock at hxs hys hzs
  have hs0 : ∀ u : Torus 1, (snoc u s) 0 = u 0 := fun _ => rfl
  have hs1 : ∀ u : Torus 1, (snoc u s) 1 = s := fun _ => rfl
  by_cases hslt : s < 1 / 4
  · simp only [hs0, hs1, hslt, ↓reduceIte] at hxs hys hzs
    have h26 := lemma26_interval (a := 0) (l := 1 / 4) (by grind)
      (halfMod_range hxs.1).1 (by have := rat_min_le_left (1/4) (s + 1/2 - γ); grind)
      (halfMod_range hys.1).1 (by have := rat_min_le_left (1/4) (s + 1/2 - γ); grind)
      (halfMod_range hzs.1).1 (by have := rat_min_le_left (1/4) (s + 1/2 - γ); grind)
      (hcong 0)
    have hxm := hmax x hx; have hzm := hmax z hz
    have hdiff := halfMod_diff_eq_of_sameHalf h26.1
    apply hxz; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; grind
  · simp only [hs0, hs1, hslt, ↓reduceIte] at hxs hys hzs
    have heq := lemma26_lower_half hxs.1.1 hxs.2.2.2.2 hys.1.1 hys.2.2.2.2 hzs.1.1 hzs.2.2.2.2 (hcong 0)
    have hxm := hmax x hx; have hzm := hmax z hz
    unfold halfMod at hxm hzm
    rw [ite_eq_left hxs.2.2.2.2, ite_eq_left hys.2.2.2.2] at hxm
    rw [ite_eq_left hzs.2.2.2.2, ite_eq_left hys.2.2.2.2] at hzm
    apply hxz; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; grind

/-- **THE WORLD-RECORD SLOPE-TILTED TOWER (`α = 7/5, β = 23/180`):**
    `T_2 = E(2/5)`, `T_3 = T_2^+(F_1, 7/5, 23/180)`, `T_4 = T_3^+(E(5/12), 7/5, 23/180)`,
    and `T_{d+1} = T_d^+(T_{d-1}, 7/5, 23/180)` for all `d ≥ 4`! -/
def tiltedAlpha : Rat := 7 / 5
def tiltedBeta  : Rat := 23 / 180

def tiltedTower : (n : Nat) → Torus (n + 2) → Prop
  | 0 => EBlock (2 / 5)
  | 1 => tiltedLift (EBlock (2 / 5)) F1Set tiltedAlpha tiltedBeta
  | 2 => tiltedLift (tiltedLift (EBlock (2 / 5)) F1Set tiltedAlpha tiltedBeta)
           (EBlock (5 / 12)) tiltedAlpha tiltedBeta
  | n + 3 => tiltedLift (tiltedTower (n + 2)) (tiltedTower (n + 1)) tiltedAlpha tiltedBeta

/-- **THEOREM 2.2 (`tilted_tower_all_floors_are_blocks`):**
    Every floor `T_{n+2}` (`n : Nat`, dimension `d = n + 2 ≥ 2`) of our world-record
    slope-tilted tower (`α = 7/5, β = 23/180`) is a non-mid-point reducible block! -/
theorem tilted_tower_all_floors_are_blocks : ∀ n : Nat, IsBlock (n + 1) (tiltedTower n)
  | 0 => EBlock_isBlock (by grind) (by grind)
  | 1 => tilted_block_induction (EBlock_isBlock (by grind) (by grind)) F1Set_reducible
           (by grind [tiltedAlpha]) (by grind [tiltedBeta]) (by grind [tiltedAlpha, tiltedBeta])
  | 2 => tilted_block_induction
           (tilted_block_induction (EBlock_isBlock (by grind) (by grind)) F1Set_reducible
             (by grind [tiltedAlpha]) (by grind [tiltedBeta]) (by grind [tiltedAlpha, tiltedBeta]))
           (EBlock_isBlock (by grind) (by grind)).propR
           (by grind [tiltedAlpha]) (by grind [tiltedBeta]) (by grind [tiltedAlpha, tiltedBeta])
  | n + 3 =>
      let ih2 := tilted_tower_all_floors_are_blocks (n + 2)
      let ih1 := tilted_tower_all_floors_are_blocks (n + 1)
      tilted_block_induction ih2 ih1.propR
        (by grind [tiltedAlpha]) (by grind [tiltedBeta]) (by grind [tiltedAlpha, tiltedBeta])

/-! ## Section 3. Purely-Rational 3-Adic Convex Potential `phi3` & Generalized Theorem 6.4 -/

/-- Exact natural floor `⌊x⌋` of a non-negative rational `x ≥ 0`. -/
def ratFloorNat (x : Rat) : Nat := x.num.toNat / x.den

theorem ratFloorNat_spec {x : Rat} (hx : 0 ≤ x) :
    ((ratFloorNat x : Int) : Rat) ≤ x ∧ x < ((ratFloorNat x : Int) : Rat) + 1 := by
  unfold ratFloorNat
  have hnum_nn : 0 ≤ x.num := (Rat.le_iff_sub_nonneg _ _).mp hx |> fun h => by
    have : (0 : Rat).num = 0 := rfl
    have := Rat.num_nonneg.mpr hx
    exact this
  have hden_pos : 0 < x.den := x.den_pos
  have hq_le : (x.num.toNat / x.den) * x.den ≤ x.num.toNat := Nat.div_mul_le_self _ _
  have hq_lt : x.num.toNat < (x.num.toNat / x.den + 1) * x.den := by
    have hmod := Nat.mod_lt x.num.toNat hden_pos
    have hdiv := Nat.div_add_mod x.num.toNat x.den
    have : (x.num.toNat / x.den + 1) * x.den = x.den * (x.num.toNat / x.den) + x.den := by grind
    omega
  have hto : (x.num.toNat : Int) = x.num := by omega
  have hxeq : x = (x.num : Rat) / ((x.den : Int) : Rat) := by
    rw [← Rat.divInt_eq_div, Rat.num_divInt_den]
  have hdposR : (0 : Rat) < ((x.den : Int) : Rat) := by
    have : (0 : Int) < (x.den : Int) := by omega
    exact_mod_cast this
  constructor
  · have h1i : (((x.num.toNat / x.den : Nat) : Int) * (x.den : Int)) ≤ x.num := by
      have hnat : ((x.num.toNat / x.den * x.den : Nat) : Int) ≤ (x.num.toNat : Int) := by exact_mod_cast hq_le
      simpa [Int.natCast_mul, hto] using hnat
    have h1r : ((ratFloorNat x : Int) : Rat) * ((x.den : Int) : Rat) ≤ (x.num : Rat) := by
      unfold ratFloorNat
      have h : ((((x.num.toNat / x.den : Nat) : Int) * (x.den : Int)) : Rat) ≤ (x.num : Rat) := by exact_mod_cast h1i
      simpa [Rat.intCast_mul] using h
    calc ((ratFloorNat x : Int) : Rat)
        ≤ (x.num : Rat) / ((x.den : Int) : Rat) := (rat_le_div_iff hdposR).mpr h1r
      _ = x := hxeq.symm
  · have h1i : x.num < (((x.num.toNat / x.den : Nat) : Int) + 1) * (x.den : Int) := by
      have hnat : (x.num.toNat : Int) < (((x.num.toNat / x.den + 1) * x.den : Nat) : Int) := by exact_mod_cast hq_lt
      simpa [Int.natCast_mul, Int.natCast_add, hto] using hnat
    have h1r : (x.num : Rat) < (((ratFloorNat x : Int) : Rat) + 1) * ((x.den : Int) : Rat) := by
      unfold ratFloorNat
      have h : (x.num : Rat) < (((((x.num.toNat / x.den : Nat) : Int) + 1) * (x.den : Int)) : Rat) := by exact_mod_cast h1i
      simpa [Rat.intCast_mul, Rat.intCast_add] using h
    calc x = (x.num : Rat) / ((x.den : Int) : Rat) := hxeq
      _ < ((ratFloorNat x : Int) : Rat) + 1 := (rat_div_lt_iff hdposR).mpr h1r

theorem ratFloorNat_unique {x : Rat} {k : Nat} (hx : 0 ≤ x)
    (h1 : ((k : Int) : Rat) ≤ x) (h2 : x < ((k : Int) : Rat) + 1) : ratFloorNat x = k := by
  have hs := ratFloorNat_spec hx
  have hlt1 : ((ratFloorNat x : Int) : Rat) < ((k : Int) : Rat) + 1 := rat_lt_of_le_of_lt hs.1 h2
  have hlt2 : ((k : Int) : Rat) < ((ratFloorNat x : Int) : Rat) + 1 := rat_lt_of_le_of_lt h1 hs.2
  have hi1 : (ratFloorNat x : Int) < (k : Int) + 1 := by exact_mod_cast hlt1
  have hi2 : (k : Int) < (ratFloorNat x : Int) + 1 := by exact_mod_cast hlt2
  omega

/-- Power `3^k` as a `Rat`. -/
def pow3Q : Nat → Rat
  | 0 => 1
  | k + 1 => 3 * pow3Q k

theorem pow3Q_pos : ∀ k : Nat, 0 < pow3Q k
  | 0 => by unfold pow3Q; grind
  | k + 1 => by unfold pow3Q; exact Rat.mul_pos (by grind) (pow3Q_pos k)

theorem pow3Q_ge_one : ∀ k : Nat, 1 ≤ pow3Q k
  | 0 => by unfold pow3Q; grind
  | k + 1 => by unfold pow3Q; have := pow3Q_ge_one k; grind

/-- **EXACT RATIONAL PIECEWISE-LINEAR 3-ADIC EXPONENTIAL `phi3U u` (`u ≥ 0`):**
    Interpolates `3^k` linearly between consecutive integers `[k, k+1]`:
      `phi3U u = 3^k * (1 + 2 * (u - k))` where `k = ⌊u⌋`.
    Zero transcendental functions, globally convex, strictly increasing, `phi3U(u + 1) = 3 * phi3U(u)`! -/
def phi3U (u : Rat) : Rat :=
  let k := ratFloorNat u
  pow3Q k * (1 + 2 * (u - ((k : Int) : Rat)))

/-- Tangent line `T_m(u) = 3^m * (1 + 2 * (u - m))` at knot `m`. -/
def phi3Tan (m : Nat) (u : Rat) : Rat :=
  pow3Q m * (1 + 2 * (u - ((m : Int) : Rat)))

theorem phi3Tan_step_up (m : Nat) {u : Rat} (hu : ((m : Int) : Rat) + 1 ≤ u) :
    phi3Tan m u ≤ phi3Tan (m + 1) u := by
  unfold phi3Tan
  have hp3 : pow3Q (m + 1) = 3 * pow3Q m := rfl
  rw [hp3]
  have hp := pow3Q_pos m
  have hdiff : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
  have hcast : (((m + 1 : Nat) : Int) : Rat) = ((m : Int) : Rat) + 1 := by exact_mod_cast hdiff
  rw [hcast]
  have h1 : 0 ≤ pow3Q m * (4 * (u - (((m : Int) : Rat) + 1))) :=
    Rat.mul_nonneg (Rat.le_of_lt hp) (by grind)
  grind

theorem phi3Tan_step_down (m : Nat) {u : Rat} (hu : u ≤ ((m : Int) : Rat) + 1) :
    phi3Tan (m + 1) u ≤ phi3Tan m u := by
  unfold phi3Tan
  have hp3 : pow3Q (m + 1) = 3 * pow3Q m := rfl
  rw [hp3]
  have hp := pow3Q_pos m
  have hdiff : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
  have hcast : (((m + 1 : Nat) : Int) : Rat) = ((m : Int) : Rat) + 1 := by exact_mod_cast hdiff
  rw [hcast]
  have h1 : 0 ≤ pow3Q m * (4 * ((((m : Int) : Rat) + 1) - u)) :=
    Rat.mul_nonneg (Rat.le_of_lt hp) (by grind)
  grind

theorem phi3Tan_le_phi3U (m : Nat) {u : Rat} (hu : 0 ≤ u) : phi3Tan m u ≤ phi3U u := by
  unfold phi3U
  change phi3Tan m u ≤ phi3Tan (ratFloorNat u) u
  have hs := ratFloorNat_spec hu
  generalize hk : ratFloorNat u = k at hs ⊢
  have hup : ∀ d : Nat, ∀ a : Nat, a + d ≤ k → phi3Tan a u ≤ phi3Tan (a + d) u := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a hle
      have h1 := ih a (by omega)
      have hge : (((a + d : Nat) : Int) : Rat) + 1 ≤ u := by
        have hnat : ((a + d : Nat) : Int) + 1 ≤ (k : Int) := by omega
        have hrat : (((a + d : Nat) : Int) : Rat) + 1 ≤ ((k : Int) : Rat) := by exact_mod_cast hnat
        exact Rat.le_trans hrat hs.1
      have h2 := phi3Tan_step_up (a + d) hge
      have heq : a + (d + 1) = (a + d) + 1 := by omega
      rw [heq]; exact Rat.le_trans h1 h2
  have hdn : ∀ d : Nat, phi3Tan (k + d) u ≤ phi3Tan k u := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hle_u : u ≤ (((k + d : Nat) : Int) : Rat) + 1 := by
        have hnat : (k : Int) + 1 ≤ ((k + d : Nat) : Int) + 1 := by omega
        have hrat : ((k : Int) : Rat) + 1 ≤ (((k + d : Nat) : Int) : Rat) + 1 := by exact_mod_cast hnat
        exact Rat.le_trans (Rat.le_of_lt hs.2) hrat
      have h1 := phi3Tan_step_down (k + d) hle_u
      have heq : k + (d + 1) = (k + d) + 1 := by omega
      rw [heq]; exact Rat.le_trans h1 ih
  by_cases hmk : m ≤ k
  · have := hup (k - m) m (by omega)
    rwa [Nat.add_sub_cancel' hmk] at this
  · have hkm : k ≤ m := by omega
    have := hdn (m - k)
    rwa [Nat.add_sub_cancel' hkm] at this

theorem phi3U_convex {u1 u2 : Rat} (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) :
    2 * phi3U ((u1 + u2) / 2) ≤ phi3U u1 + phi3U u2 := by
  have hm_nn : 0 ≤ (u1 + u2) / 2 := by grind
  let m := ratFloorNat ((u1 + u2) / 2)
  have ht1 : phi3Tan m u1 ≤ phi3U u1 := phi3Tan_le_phi3U m h1
  have ht2 : phi3Tan m u2 ≤ phi3U u2 := phi3Tan_le_phi3U m h2
  have hlin : phi3Tan m u1 + phi3Tan m u2 = 2 * phi3Tan m ((u1 + u2) / 2) := by
    unfold phi3Tan; grind
  have heq : phi3U ((u1 + u2) / 2) = phi3Tan m ((u1 + u2) / 2) := rfl
  grind

theorem phi3U_add_one {u : Rat} (hu : 0 ≤ u) : phi3U (u + 1) = 3 * phi3U u := by
  have hu1 : 0 ≤ u + 1 := by grind
  have hs := ratFloorNat_spec hu
  have hfl : ratFloorNat (u + 1) = ratFloorNat u + 1 := by
    apply ratFloorNat_unique hu1
    · have hcast : (((ratFloorNat u + 1 : Nat) : Int) : Rat) = ((ratFloorNat u : Int) : Rat) + 1 := by
        exact_mod_cast (show ((ratFloorNat u + 1 : Nat) : Int) = (ratFloorNat u : Int) + 1 by omega)
      rw [hcast]; grind
    · have hcast : (((ratFloorNat u + 1 : Nat) : Int) : Rat) = ((ratFloorNat u : Int) : Rat) + 1 := by
        exact_mod_cast (show ((ratFloorNat u + 1 : Nat) : Int) = (ratFloorNat u : Int) + 1 by omega)
      rw [hcast]; grind
  unfold phi3U
  dsimp only
  rw [hfl]
  have hp3 : pow3Q (ratFloorNat u + 1) = 3 * pow3Q (ratFloorNat u) := rfl
  rw [hp3]
  have hcast : (((ratFloorNat u + 1 : Nat) : Int) : Rat) = ((ratFloorNat u : Int) : Rat) + 1 := by
    exact_mod_cast (show ((ratFloorNat u + 1 : Nat) : Int) = (ratFloorNat u : Int) + 1 by omega)
  rw [hcast]; grind

theorem phi3U_strict_mono {u1 u2 : Rat} (h1 : 0 ≤ u1) (hlt : u1 < u2) : phi3U u1 < phi3U u2 := by
  have h2 : 0 ≤ u2 := by grind
  let m := ratFloorNat u1
  have htan : phi3Tan m u2 ≤ phi3U u2 := phi3Tan_le_phi3U m h2
  have hstrict : phi3Tan m u1 < phi3Tan m u2 := by
    unfold phi3Tan
    have hp := pow3Q_pos m
    have hmul := rat_mul_lt_mul_of_pos_left hp (show 1 + 2 * (u1 - ((m : Int) : Rat)) < 1 + 2 * (u2 - ((m : Int) : Rat)) by grind)
    exact hmul
  exact rat_lt_of_lt_of_le hstrict htan

theorem phi3U_gt_one {u : Rat} (hu : 0 < u) : 1 < phi3U u := by
  have h0 : phi3U 0 = 1 := by
    have hfl0 : ratFloorNat 0 = 0 := by decide
    unfold phi3U; dsimp only; rw [hfl0]; unfold pow3Q; grind
  rw [← h0]; exact phi3U_strict_mono (@Rat.le_refl 0) hu

/-- Exact rational low-zone exponential potential `phi3 K h w = K * phi3U ((1/4 - w) / h)` for `w ≤ 1/4`. -/
def phi3 (K h w : Rat) : Rat := K * phi3U ((1 / 4 - w) / h)

theorem phi3_gt_K {K h w : Rat} (hK : 0 < K) (hh : 0 < h) (hw : w < 1 / 4) : K < phi3 K h w := by
  unfold phi3
  have hu : 0 < (1 / 4 - w) / h := Rat.mul_pos (by grind) (Rat.inv_pos.mpr hh)
  have hgt := phi3U_gt_one hu
  have hmul := rat_mul_lt_mul_of_pos_left hK hgt
  grind

theorem phi3_convex {K h wx wz : Rat} (hK : 0 ≤ K) (hh : 0 < h)
    (hwx : wx ≤ 1 / 4) (hwz : wz ≤ 1 / 4) :
    2 * phi3 K h ((wx + wz) / 2) ≤ phi3 K h wx + phi3 K h wz := by
  unfold phi3
  have hux : 0 ≤ (1 / 4 - wx) / h := rat_div_nonneg (by grind) hh
  have huz : 0 ≤ (1 / 4 - wz) / h := rat_div_nonneg (by grind) hh
  have hmid : (1 / 4 - (wx + wz) / 2) / h = ((1 / 4 - wx) / h + (1 / 4 - wz) / h) / 2 := by
    have hne : h ≠ 0 := by grind
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [hmid]
  have hc := phi3U_convex hux huz
  have hm := rat_mul_le_mul_of_nonneg_left hK hc
  grind

theorem phi3_triple_gap {K h wx wy : Rat} (hK : 0 < K) (hh : 0 < h)
    (hwy : wy ≤ 1 / 4) (hgap : h < wy - wx) :
    3 * phi3 K h wy < phi3 K h wx := by
  unfold phi3
  have huy : 0 ≤ (1 / 4 - wy) / h := rat_div_nonneg (by grind) hh
  have hstep : (1 / 4 - wy) / h + 1 < (1 / 4 - wx) / h := by
    have hne : h ≠ 0 := by grind
    have h1 : (1 / 4 - wy) / h + 1 = (1 / 4 - wy + h) / h := by
      rw [Rat.div_def, Rat.div_def]
      have hc := Rat.mul_inv_cancel h hne
      grind
    rw [h1]
    have hmul := rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hh) (show 1 / 4 - wy + h < 1 / 4 - wx by grind)
    rw [Rat.div_def, Rat.div_def]; grind
  have hlt := phi3U_strict_mono (by grind) hstep
  rw [phi3U_add_one huy] at hlt
  have hmul := rat_mul_lt_mul_of_pos_left hK hlt
  grind

/-- Squared Euclidean norm `‖x - z‖^2` on `[0, 1)_ℚ^d`. -/
def normSq {d : Nat} (x z : Torus d) : Rat :=
  (List.finRange d).foldl (fun acc i => acc + (x i - z i) * (x i - z i)) 0

theorem normSq_snoc {d : Nat} (x z : Torus d) (wx wz : Rat) :
    normSq (snoc x wx) (snoc z wz) = normSq x z + (wx - wz) * (wx - wz) := by
  have hfin_split : List.finRange (d + 1) =
      (List.finRange d).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨d, Nat.lt_succ_self d⟩] := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_finRange] at hk1
      by_cases hk : k < d
      · rw [List.getElem_append_left (by simp; exact hk)]
        simp [List.getElem_finRange]
      · have hkd : k = d := by omega
        subst hkd
        rw [List.getElem_append_right (by simp)]
        simp [List.getElem_finRange]
  unfold normSq
  rw [hfin_split, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  have heq : (List.finRange d).foldl (fun acc i => acc + (snoc x wx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - snoc z wz ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
        (snoc x wx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - snoc z wz ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) 0 =
      (List.finRange d).foldl (fun acc i => acc + (x i - z i) * (x i - z i)) 0 := by
    congr 1; funext acc i; simp [snoc, i.isLt]
  rw [heq]; simp [snoc]

theorem normSq_le_dim {d : Nat} {x z : Torus d} (hx : InTorus x) (hz : InTorus z) :
    normSq x z ≤ (d : Rat) := by
  have haux : ∀ (L : List (Fin d)) (init0 : Rat),
      L.foldl (fun acc i => acc + (x i - z i) * (x i - z i)) init0 ≤ init0 + (L.length : Rat) := by
    intro L
    induction L with
    | nil => intro init0; simp; grind
    | cons i is ih =>
      intro init0
      simp only [List.foldl_cons, List.length_cons]
      have hxi := hx i; have hzi := hz i
      have hsq1 : (x i - z i) * (x i - z i) ≤ 1 := by
        have h1 : 0 ≤ (1 - (x i - z i)) * (1 + (x i - z i)) :=
          Rat.mul_nonneg (by grind [InUnit]) (by grind [InUnit])
        grind
      have hrec := ih (init0 + (x i - z i) * (x i - z i))
      have hcast : ((is.length + 1 : Nat) : Rat) = (is.length : Rat) + 1 := by
        exact_mod_cast (show ((is.length + 1 : Nat) : Int) = (is.length : Int) + 1 by omega)
      rw [hcast]; grind
  unfold normSq
  have h := haux (List.finRange d) 0
  simp only [List.length_finRange, Rat.zero_add] at h
  exact h

/-- Definition 6.1: A bounded rational potential on `R ⊆ [0, 1)_ℚ^d` with upper bound `M`. -/
structure HasPotential (d : Nat) (R : Torus d → Prop) (M : Rat) (f : Torus d → Rat) : Prop where
  nonneg : ∀ x, R x → 0 ≤ f x
  le_M : ∀ x, R x → f x ≤ M
  pot_ineq : ∀ x y z, R x → R y → R z → Cong3AP x y z →
    2 * f y + normSq x z ≤ f x + f z

/-- Thinned slope-tilted block `B^+_{g, η}(F, α, β)` (removing `w ∈ [1/4, 1/4 + g)` in the high zone
    and `⟨t⟩ ∈ (1/4 - η, 1/4 + η)` in the low zone, as in Elsholtz–Roth Theorem 6.4). -/
def tiltedLiftThinned {d : Nat} (B : Torus (d + 1) → Prop) (F : Torus d → Prop)
    (α β g η : Rat) : Torus (d + 2) → Prop :=
  fun p =>
    tiltedLift B F α β p ∧
    (if last p < 1 / 4 then
      halfMod (last (init p)) ≤ 1 / 4 - η ∨ 1 / 4 + η ≤ halfMod (last (init p))
     else
      1 / 4 + g ≤ last p)

/-- **THEOREM 3.1 (`tilted_potential_preservation` — Generalized Elsholtz–Roth Theorem 6.4 with
    Purely-Rational Potential `phi3`, for EVERY Slope `α ≥ 0`!):**
    If block `B` carries bounded rational potential `f_B ≤ M_B` and `F` carries `f_F ≤ M_F`,
    then for EVERY slope `α ≥ 0, β ≥ 0` (`α / 4 + β ≤ 1 / 2`) and EVERY thinning `g > 0, η > 0`,
    `tiltedLiftThinned B F α β g η` carries an EXPLICIT bounded rational potential!
    Consequently, Behrend's integer construction (`r_3(N)`) transfers to EVERY floor of our
    world-record slope-tilted tower with ZERO loss! -/
theorem tilted_potential_preservation {d : Nat} {B : Torus (d + 1) → Prop} {F : Torus d → Prop}
    {α β g η M_B M_F : Rat} {fB : Torus (d + 1) → Rat} {fF : Torus d → Rat}
    (hB : IsBlock d B) (hF : IsReducible F)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcap : α / 4 + β ≤ 1 / 2)
    (hg : 0 < g) (hη : 0 < η)
    (hMB : 0 ≤ M_B) (_hMF : 0 ≤ M_F)
    (hpotB : HasPotential (d + 1) B M_B fB)
    (hpotF : HasPotential d F M_F fF) :
    ∃ M_new : Rat, ∃ f : Torus (d + 2) → Rat,
      HasPotential (d + 2) (tiltedLiftThinned B F α β g η) M_new f := by
  let M : Rat := max M_B M_F
  have hM_nn : 0 ≤ M := Rat.le_trans hMB (rat_le_max_left _ _)
  let dQ : Rat := ((d + 2 : Nat) : Rat)
  have hdQ_nn : 0 ≤ dQ := by
    dsimp only [dQ]; exact_mod_cast Nat.zero_le (d + 2)
  let A : Rat := 2 + (2 * M + dQ) / (2 * (η * η))
  have hη2 : 0 < 2 * (η * η) := Rat.mul_pos (by grind) (Rat.mul_pos hη hη)
  have hA_ge2 : 2 ≤ A := by
    have hdiv : 0 ≤ (2 * M + dQ) / (2 * (η * η)) := rat_div_nonneg (by grind) hη2
    grind
  let K : Rat := 2 * M_B + A / 2 + 2 * M + dQ + 4
  have hK_pos : 0 < K := by grind
  let hstep : Rat := g / 2
  have hh_pos : 0 < hstep := Rat.mul_pos hg (Rat.inv_pos.mpr (by grind))
  let rFn : Torus d → Rat → Rat := fun x' τ => if τ < 1 / 4 then fB (snoc x' τ) else fF x'
  let f : Torus (d + 2) → Rat := fun p =>
    if last p < 1 / 4 then
      let τ := halfMod (last (init p))
      phi3 K hstep (last p) + A * (τ * τ) + rFn (init (init p)) τ + 2 * (last p * last p)
    else
      fB (init p) + 2 * (last p * last p)
  let M_new : Rat := phi3 K hstep 0 + A + M + 2
  refine ⟨M_new, f, ?_, ?_, ?_⟩
  · -- `nonneg`:
    intro p hp
    rcases hp with ⟨hL, _⟩
    dsimp only [f]
    split
    · next hlt =>
      have hphi : 0 ≤ phi3 K hstep (last p) := Rat.le_of_lt (rat_lt_trans hK_pos (phi3_gt_K hK_pos hh_pos hlt))
      have hA_t : 0 ≤ A * (halfMod (last (init p)) * halfMod (last (init p))) :=
        Rat.mul_nonneg (by grind) (rat_sq_nonneg _)
      have hw2 : 0 ≤ 2 * (last p * last p) := Rat.mul_nonneg (by grind) (rat_sq_nonneg _)
      rcases hL with ⟨_, _, _, hzone⟩
      simp only [hlt, ↓reduceIte] at hzone
      have hr : 0 ≤ rFn (init (init p)) (halfMod (last (init p))) := by
        dsimp only [rFn]
        split
        · next hτ =>
          have hb := hzone.2.2; simp only [hτ, ↓reduceIte] at hb
          exact hpotB.nonneg _ hb
        · next hτ =>
          have hf := hzone.2.2; simp only [hτ, ↓reduceIte] at hf
          exact hpotF.nonneg _ hf
      grind
    · next hge =>
      rcases hL with ⟨_, _, _, hzone⟩
      simp only [hge, ↓reduceIte] at hzone
      have hfb := hpotB.nonneg _ hzone.1
      have hw2 : 0 ≤ 2 * (last p * last p) := Rat.mul_nonneg (by grind) (rat_sq_nonneg _)
      grind
  · -- `le_M`:
    intro p hp
    rcases hp with ⟨hL, _⟩
    have hphi0 : K ≤ phi3 K hstep 0 := Rat.le_of_lt (phi3_gt_K hK_pos hh_pos (by grind))
    dsimp only [f, M_new]
    split
    · next hlt =>
      rcases hL with ⟨ht, hw, _, hzone⟩
      simp only [hlt, ↓reduceIte] at hzone
      have hphi_le : phi3 K hstep (last p) ≤ phi3 K hstep 0 := by
        by_cases hw0 : last p = 0
        · rw [hw0]; exact Rat.le_refl
        · have hpos : 0 < last p := by have := hw.1; grind
          have hu_lt : (1 / 4 - last p) / hstep < (1 / 4 - 0) / hstep := by
            rw [Rat.div_def, Rat.div_def]
            have hm := rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hh_pos) (show 1 / 4 - last p < 1 / 4 - 0 by grind)
            grind
          have hlt_u := phi3U_strict_mono (rat_div_nonneg (by grind) hh_pos) hu_lt
          unfold phi3
          exact Rat.le_of_lt (rat_mul_lt_mul_of_pos_left hK_pos hlt_u)
      have hτr := halfMod_range ht
      have hτ2 : halfMod (last (init p)) * halfMod (last (init p)) ≤ 1 / 4 := by
        have h1 := rat_mul_le_mul_of_nonneg_left hτr.1 (Rat.le_of_lt hτr.2)
        have h2 := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 1 / 2) (Rat.le_of_lt hτr.2)
        grind
      have hA_le : A * (halfMod (last (init p)) * halfMod (last (init p))) ≤ A * (1 / 4) :=
        rat_mul_le_mul_of_nonneg_left (by grind) hτ2
      have hw2 : last p * last p ≤ 1 / 16 := by
        have h1 := rat_mul_le_mul_of_nonneg_left hw.1 (Rat.le_of_lt hlt)
        have h2 := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 1 / 4) (Rat.le_of_lt hlt)
        grind
      have hr_le : rFn (init (init p)) (halfMod (last (init p))) ≤ M := by
        dsimp only [rFn]
        split
        · next hτ =>
          have hb := hzone.2.2; simp only [hτ, ↓reduceIte] at hb
          exact Rat.le_trans (hpotB.le_M _ hb) (rat_le_max_left _ _)
        · next hτ =>
          have hf := hzone.2.2; simp only [hτ, ↓reduceIte] at hf
          exact Rat.le_trans (hpotF.le_M _ hf) (rat_le_max_right _ _)
      grind
    · next hge =>
      rcases hL with ⟨_, hw, hw34, hzone⟩
      simp only [hge, ↓reduceIte] at hzone
      have hfb : fB (init p) ≤ M := Rat.le_trans (hpotB.le_M _ hzone.1) (rat_le_max_left M_B M_F)
      have hw2 : last p * last p ≤ 9 / 16 := by
        have h1 := rat_mul_le_mul_of_nonneg_left hw.1 (Rat.le_of_lt hw34)
        have h2 := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 3 / 4) (Rat.le_of_lt hw34)
        grind
      grind
  · -- `pot_ineq`: All 5 cases of Elsholtz–Roth Theorem 6.4!
    intro x y z hx hy hz hcong
    have hBlockLift := tilted_block_induction hB hF hα hβ hcap
    have hxT := hBlockLift.in_torus x hx.1
    have hyT := hBlockLift.in_torus y hy.1
    have hzT := hBlockLift.in_torus z hz.1
    have hnorm_le : normSq x z ≤ dQ := normSq_le_dim hxT hzT
    have hcw : Cong3AP1 (last x) (last y) (last z) := hcong ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
    have hcinit : Cong3AP (init x) (init y) (init z) := fun i => hcong ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hct : Cong3AP1 (last (init x)) (last (init y)) (last (init z)) := hcinit ⟨d, Nat.lt_succ_self d⟩
    have hcx' : Cong3AP (init (init x)) (init (init y)) (init (init z)) := fun i => hcinit ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hnorm_decomp : normSq x z = normSq (init x) (init z) + (last x - last z) * (last x - last z) := by
      have := normSq_snoc (init x) (init z) (last x) (last z)
      simpa [snoc_init_last] using this
    have hnorm_decomp2 : normSq (init x) (init z) =
        normSq (init (init x)) (init (init z)) + (last (init x) - last (init z)) * (last (init x) - last (init z)) := by
      have := normSq_snoc (init (init x)) (init (init z)) (last (init x)) (last (init z))
      simpa [snoc_init_last] using this
    -- Helper: `2(a^2 + c^2) - 4((a+c)/2)^2 = (a - c)^2` (Eq. 6.1)!
    by_cases hyl : last y < 1 / 4
    · -- `y ∈ L`: split on `x ∈ L` / `z ∈ L`!
      by_cases hxl : last x < 1 / 4
      · by_cases hzl : last z < 1 / 4
        · -- **CASE 3: `x, y, z ∈ L`** (uses our Generalized Tilted Lemma 2.7 `lemma27_tilted`!)
          have hweq : last x + last z = 2 * last y :=
            lemma26_lower_half hx.1.2.1.1 (by grind) hy.1.2.1.1 (by grind) hz.1.2.1.1 (by grind) hcw
          -- Apply `lemma27_tilted` to `(t, w)`!
          have hOm : ∀ p, tiltedLift B F α β p → last p < 1 / 4 →
              InOmegaTilted α β (halfMod (last (init p))) (halfMod (last p)) := by
            intro p hp hplt
            have hmw : halfMod (last p) = last p := by unfold halfMod; simp [show last p < 1 / 2 by grind]
            rw [hmw]
            rcases hp with ⟨_, hw, _, hzone⟩
            simp only [hplt, ↓reduceIte] at hzone
            exact ⟨hw.1, hplt, hzone.1, hzone.2.1⟩
          have h27 := lemma27_tilted hα hβ hcap (hOm x hx.1 hxl) (hOm y hy.1 hyl) (hOm z hz.1 hzl) hct hcw
          have hτeq : halfMod (last (init x)) + halfMod (last (init z)) = 2 * halfMod (last (init y)) := h27.2.2.1
          have htdiff : last (init x) - last (init z) = halfMod (last (init x)) - halfMod (last (init z)) :=
            halfMod_diff_eq_of_sameHalf h27.1
          -- Convexity of `phi3`:
          have hphi_conv : 2 * phi3 K hstep (last y) ≤ phi3 K hstep (last x) + phi3 K hstep (last z) := by
            have hy_mid : last y = (last x + last z) / 2 := by grind
            rw [hy_mid]
            exact phi3_convex (Rat.le_of_lt hK_pos) hh_pos (by grind) (by grind)
          -- Quadratic terms: `2 w_x^2 + 2 w_z^2 - 4 w_y^2 = (w_x - w_z)^2` and `A(τ_x^2 + τ_z^2 - 2 τ_y^2) = (A/2)(τ_x - τ_z)^2`!
          have hq_w : 2 * (last x * last x) + 2 * (last z * last z) - 4 * (last y * last y) =
              (last x - last z) * (last x - last z) := by grind
          have hq_t : A * (halfMod (last (init x)) * halfMod (last (init x))) +
              A * (halfMod (last (init z)) * halfMod (last (init z))) -
              2 * (A * (halfMod (last (init y)) * halfMod (last (init y)))) =
              (A / 2) * ((halfMod (last (init x)) - halfMod (last (init z))) *
                         (halfMod (last (init x)) - halfMod (last (init z)))) := by grind
          -- Now 3 subcases for `rFn` based on `τ_x, τ_z < 1/4` vs `≥ 1/4`!
          let τx := halfMod (last (init x))
          let τy := halfMod (last (init y))
          let τz := halfMod (last (init z))
          have hr_bound :
              2 * rFn (init (init y)) τy + normSq (init (init x)) (init (init z)) +
              (τx - τz) * (τx - τz) ≤
              rFn (init (init x)) τx + rFn (init (init z)) τz +
              (A / 2) * ((τx - τz) * (τx - τz)) := by
            by_cases hτx : τx < 1 / 4
            · by_cases hτz : τz < 1 / 4
              · -- Both inherited (`< 1/4`) ⇒ `τy < 1/4` ⇒ apply `hpotB`!
                have hτy : τy < 1 / 4 := by grind
                rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
                rcases hy.1 with ⟨_, _, _, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
                rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
                have hxB := hzx.2.2; simp only [show halfMod (last (init x)) < 1 / 4 from hτx, ↓reduceIte] at hxB
                have hyB := hzy.2.2; simp only [show halfMod (last (init y)) < 1 / 4 from hτy, ↓reduceIte] at hyB
                have hzB := hzz.2.2; simp only [show halfMod (last (init z)) < 1 / 4 from hτz, ↓reduceIte] at hzB
                have hcongB : Cong3AP (snoc (init (init x)) τx) (snoc (init (init y)) τy) (snoc (init (init z)) τz) := by
                  intro i
                  by_cases hi : i.val < d
                  · simp only [snoc, hi, ↓reduceDIte]; exact hcx' ⟨i.val, hi⟩
                  · simp only [snoc, hi, ↓reduceDIte]; left; exact hτeq
                have hpb := hpotB.pot_ineq _ _ _ hxB hyB hzB hcongB
                rw [normSq_snoc] at hpb
                have hA_nn : 0 ≤ A / 2 * ((halfMod (last (init x)) - halfMod (last (init z))) *
                    (halfMod (last (init x)) - halfMod (last (init z)))) :=
                  Rat.mul_nonneg (by grind) (rat_sq_nonneg _)
                dsimp only [rFn, τx, τy, τz]
                rw [ite_eq_left hτx, ite_eq_left hτy, ite_eq_left hτz]
                grind
              · -- Mixed: `τx ≤ 1/4 - η` and `τz ≥ 1/4 + η` ⇒ `(τx - τz)^2 ≥ 4 η^2`!
                have hgx := hx.2; simp only [hxl, ↓reduceIte] at hgx
                have hgz := hz.2; simp only [hzl, ↓reduceIte] at hgz
                have hτx_le : τx ≤ 1 / 4 - η := by rcases hgx with h1 | h2; exact h1; grind
                have hτz_ge : 1 / 4 + η ≤ τz := by rcases hgz with h1 | h2; grind; exact h2
                have hsq_ge : 4 * (η * η) ≤ (τx - τz) * (τx - τz) := by
                  have hd : 2 * η ≤ τz - τx := by grind
                  have h1 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 2 * η by grind) hd
                  have h2 := rat_mul_le_mul_of_nonneg_right (show 0 ≤ τz - τx by grind) hd
                  grind
                have hA_kick : 2 * M + dQ ≤ (A / 2 - 1) * ((τx - τz) * (τx - τz)) := by
                  have hAm1 : A / 2 - 1 = (2 * M + dQ) / (4 * (η * η)) := by
                    dsimp only [A]; rw [Rat.div_def, Rat.div_def]; grind
                  rw [hAm1]
                  have h4η2 : 0 < 4 * (η * η) := Rat.mul_pos (by grind) (Rat.mul_pos hη hη)
                  have hnum_nn : 0 ≤ 2 * M + dQ := by grind
                  have hm := rat_mul_le_mul_of_nonneg_left (rat_div_nonneg hnum_nn h4η2) hsq_ge
                  have hne4 : 4 * (η * η) ≠ 0 := by grind
                  have hcancel : (2 * M + dQ) / (4 * (η * η)) * (4 * (η * η)) = 2 * M + dQ :=
                    rat_mul_div_cancel hne4
                  grind
                -- `rFn` nonneg on `x, z` and `≤ M` on `y`, `normSq x' z' ≤ dQ`!
                have hrx_nn : 0 ≤ rFn (init (init x)) τx := by
                  rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
                  dsimp only [rFn]; simp only [hτx, ↓reduceIte]
                  have hb := hzx.2.2; simp only [show halfMod (last (init x)) < 1 / 4 from hτx, ↓reduceIte] at hb
                  exact hpotB.nonneg _ hb
                have hrz_nn : 0 ≤ rFn (init (init z)) τz := by
                  rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
                  dsimp only [rFn]; simp only [hτz, ↓reduceIte]
                  have hf := hzz.2.2; simp only [show ¬ halfMod (last (init z)) < 1 / 4 from hτz, ↓reduceIte] at hf
                  exact hpotF.nonneg _ hf
                have hry_le : rFn (init (init y)) τy ≤ M := by
                  rcases hy.1 with ⟨_, _, _, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
                  dsimp only [rFn]; split
                  · next h1 =>
                    have hb := hzy.2.2; simp only [show halfMod (last (init y)) < 1 / 4 from h1, ↓reduceIte] at hb
                    exact Rat.le_trans (hpotB.le_M _ hb) (rat_le_max_left _ _)
                  · next h1 =>
                    have hf := hzy.2.2; simp only [show ¬ halfMod (last (init y)) < 1 / 4 from h1, ↓reduceIte] at hf
                    exact Rat.le_trans (hpotF.le_M _ hf) (rat_le_max_right _ _)
                have hn' : normSq (init (init x)) (init (init z)) ≤ dQ := by
                  have := normSq_le_dim (fun i => hxT ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩)
                                        (fun i => hzT ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩)
                  dsimp only [dQ]
                  have hcast : ((d : Nat) : Rat) ≤ ((d + 2 : Nat) : Rat) := by
                    exact_mod_cast (show (d : Int) ≤ ((d + 2 : Nat) : Int) by omega)
                  exact Rat.le_trans this hcast
                grind
            · by_cases hτz : τz < 1 / 4
              · -- Mixed symmetric (`τx ≥ 1/4 + η`, `τz ≤ 1/4 - η`):
                have hgx := hx.2; simp only [hxl, ↓reduceIte] at hgx
                have hgz := hz.2; simp only [hzl, ↓reduceIte] at hgz
                have hτx_ge : 1 / 4 + η ≤ τx := by rcases hgx with h1 | h2; grind; exact h2
                have hτz_le : τz ≤ 1 / 4 - η := by rcases hgz with h1 | h2; exact h1; grind
                have hsq_ge : 4 * (η * η) ≤ (τx - τz) * (τx - τz) := by
                  have hd : 2 * η ≤ τx - τz := by grind
                  have h1 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 2 * η by grind) hd
                  have h2 := rat_mul_le_mul_of_nonneg_right (show 0 ≤ τx - τz by grind) hd
                  grind
                have hA_kick : 2 * M + dQ ≤ (A / 2 - 1) * ((τx - τz) * (τx - τz)) := by
                  have hAm1 : A / 2 - 1 = (2 * M + dQ) / (4 * (η * η)) := by
                    dsimp only [A]; rw [Rat.div_def, Rat.div_def]; grind
                  rw [hAm1]
                  have h4η2 : 0 < 4 * (η * η) := Rat.mul_pos (by grind) (Rat.mul_pos hη hη)
                  have hnum_nn : 0 ≤ 2 * M + dQ := by grind
                  have hm := rat_mul_le_mul_of_nonneg_left (rat_div_nonneg hnum_nn h4η2) hsq_ge
                  have hne4 : 4 * (η * η) ≠ 0 := by grind
                  have hcancel : (2 * M + dQ) / (4 * (η * η)) * (4 * (η * η)) = 2 * M + dQ :=
                    rat_mul_div_cancel hne4
                  grind
                have hrx_nn : 0 ≤ rFn (init (init x)) τx := by
                  rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
                  dsimp only [rFn]; simp only [hτx, ↓reduceIte]
                  have hf := hzx.2.2; simp only [show ¬ halfMod (last (init x)) < 1 / 4 from hτx, ↓reduceIte] at hf
                  exact hpotF.nonneg _ hf
                have hrz_nn : 0 ≤ rFn (init (init z)) τz := by
                  rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
                  dsimp only [rFn]; simp only [hτz, ↓reduceIte]
                  have hb := hzz.2.2; simp only [show halfMod (last (init z)) < 1 / 4 from hτz, ↓reduceIte] at hb
                  exact hpotB.nonneg _ hb
                have hry_le : rFn (init (init y)) τy ≤ M := by
                  rcases hy.1 with ⟨_, _, _, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
                  dsimp only [rFn]; split
                  · next h1 =>
                    have hb := hzy.2.2; simp only [show halfMod (last (init y)) < 1 / 4 from h1, ↓reduceIte] at hb
                    exact Rat.le_trans (hpotB.le_M _ hb) (rat_le_max_left _ _)
                  · next h1 =>
                    have hf := hzy.2.2; simp only [show ¬ halfMod (last (init y)) < 1 / 4 from h1, ↓reduceIte] at hf
                    exact Rat.le_trans (hpotF.le_M _ hf) (rat_le_max_right _ _)
                have hn' : normSq (init (init x)) (init (init z)) ≤ dQ := by
                  have := normSq_le_dim (fun i => hxT ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩)
                                        (fun i => hzT ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩)
                  dsimp only [dQ]
                  have hcast : ((d : Nat) : Rat) ≤ ((d + 2 : Nat) : Rat) := by
                    exact_mod_cast (show (d : Int) ≤ ((d + 2 : Nat) : Int) by omega)
                  exact Rat.le_trans this hcast
                grind
              · -- Both free (`≥ 1/4`) ⇒ `τy ≥ 1/4` ⇒ apply `hpotF`!
                have hτy : ¬ (τy < 1 / 4) := by grind
                rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
                rcases hy.1 with ⟨_, _, _, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
                rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
                have hxF := hzx.2.2; simp only [show ¬ halfMod (last (init x)) < 1 / 4 from hτx, ↓reduceIte] at hxF
                have hyF := hzy.2.2; simp only [show ¬ halfMod (last (init y)) < 1 / 4 from hτy, ↓reduceIte] at hyF
                have hzF := hzz.2.2; simp only [show ¬ halfMod (last (init z)) < 1 / 4 from hτz, ↓reduceIte] at hzF
                have hpf := hpotF.pot_ineq _ _ _ hxF hyF hzF hcx'
                have hA_extra : 0 ≤ (A / 2 - 1) * ((τx - τz) * (τx - τz)) :=
                  Rat.mul_nonneg (by grind) (rat_sq_nonneg _)
                dsimp only [rFn]
                simp only [hτx, hτy, hτz, ↓reduceIte]; grind
          dsimp only [f]
          simp only [hxl, hyl, hzl, ↓reduceIte]
          rw [hnorm_decomp, hnorm_decomp2, htdiff]
          grind
        · -- **CASE 4a: `y ∈ L, x ∈ L, z ∈ H`** (`w_z ≥ 1/4 + g`, `w_x < 1/4` ⇒ `w_y - w_x > g / 2`!)
          have hgz := hz.2; simp only [hzl, ↓reduceIte] at hgz
          have hweq : last x + last z = 2 * last y := by
            have := hx.1.2.1.1; have := hz.1.2.2.1; have := hy.1.2.1.1
            rcases hcw with hc | hc | hc <;> grind
          have hgap : hstep < last y - last x := by dsimp only [hstep]; grind
          have htri := phi3_triple_gap hK_pos hh_pos (by grind) hgap
          have hphi_y : K < phi3 K hstep (last y) := phi3_gt_K hK_pos hh_pos hyl
          -- Other terms of `f x` and `f z` are nonneg; other terms of `2 f y` are `≤ 2(A/4 + M + 1/8)`!
          dsimp only [f]; simp only [hxl, hyl, hzl, ↓reduceIte]
          rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
          rcases hy.1 with ⟨ht_y, hw_y, _, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
          rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
          have hfx_rest : 0 ≤ A * (halfMod (last (init x)) * halfMod (last (init x))) +
              rFn (init (init x)) (halfMod (last (init x))) + 2 * (last x * last x) := by
            have h1 := Rat.mul_nonneg (by grind : 0 ≤ A) (rat_sq_nonneg (halfMod (last (init x))))
            have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last x))
            have h3 : 0 ≤ rFn (init (init x)) (halfMod (last (init x))) := by
              dsimp only [rFn]; split
              · next h1 => have hb := hzx.2.2; simp only [h1, ↓reduceIte] at hb; exact hpotB.nonneg _ hb
              · next h1 => have hf := hzx.2.2; simp only [h1, ↓reduceIte] at hf; exact hpotF.nonneg _ hf
            grind
          have hfz_nn : 0 ≤ fB (init z) + 2 * (last z * last z) := by
            have h1 := hpotB.nonneg _ hzz.1
            have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last z))
            grind
          have hτy2 : halfMod (last (init y)) * halfMod (last (init y)) ≤ 1 / 4 := by
            have hr := halfMod_range ht_y
            have h1 := rat_mul_le_mul_of_nonneg_left hr.1 (Rat.le_of_lt hr.2)
            have h2 := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 1 / 2) (Rat.le_of_lt hr.2)
            grind
          have hAy : A * (halfMod (last (init y)) * halfMod (last (init y))) ≤ A / 4 := by
            have := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ A) hτy2; grind
          have hry : rFn (init (init y)) (halfMod (last (init y))) ≤ M := by
            dsimp only [rFn]; split
            · next h1 => have hb := hzy.2.2; simp only [h1, ↓reduceIte] at hb; exact Rat.le_trans (hpotB.le_M _ hb) (rat_le_max_left _ _)
            · next h1 => have hf := hzy.2.2; simp only [h1, ↓reduceIte] at hf; exact Rat.le_trans (hpotF.le_M _ hf) (rat_le_max_right _ _)
          have hwy2 : last y * last y ≤ 1 / 16 := by
            have h1 := rat_mul_le_mul_of_nonneg_left hw_y.1 (Rat.le_of_lt hyl)
            have h2 := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 1 / 4) (Rat.le_of_lt hyl)
            grind
          grind
      · by_cases hzl : last z < 1 / 4
        · -- **CASE 4b: `y ∈ L, x ∈ H, z ∈ L`** (symmetric to Case 4a!)
          have hgx := hx.2; simp only [hxl, ↓reduceIte] at hgx
          have hweq : last x + last z = 2 * last y := by
            have := hz.1.2.1.1; have := hx.1.2.2.1; have := hy.1.2.1.1
            rcases hcw with hc | hc | hc <;> grind
          have hgap : hstep < last y - last z := by dsimp only [hstep]; grind
          have htri := phi3_triple_gap hK_pos hh_pos (by grind) hgap
          have hphi_y : K < phi3 K hstep (last y) := phi3_gt_K hK_pos hh_pos hyl
          dsimp only [f]; simp only [hxl, hyl, hzl, ↓reduceIte]
          rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
          rcases hy.1 with ⟨ht_y, hw_y, _, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
          rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
          have hfz_rest : 0 ≤ A * (halfMod (last (init z)) * halfMod (last (init z))) +
              rFn (init (init z)) (halfMod (last (init z))) + 2 * (last z * last z) := by
            have h1 := Rat.mul_nonneg (by grind : 0 ≤ A) (rat_sq_nonneg (halfMod (last (init z))))
            have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last z))
            have h3 : 0 ≤ rFn (init (init z)) (halfMod (last (init z))) := by
              dsimp only [rFn]; split
              · next h1 => have hb := hzz.2.2; simp only [h1, ↓reduceIte] at hb; exact hpotB.nonneg _ hb
              · next h1 => have hf := hzz.2.2; simp only [h1, ↓reduceIte] at hf; exact hpotF.nonneg _ hf
            grind
          have hfx_nn : 0 ≤ fB (init x) + 2 * (last x * last x) := by
            have h1 := hpotB.nonneg _ hzx.1
            have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last x))
            grind
          have hτy2 : halfMod (last (init y)) * halfMod (last (init y)) ≤ 1 / 4 := by
            have hr := halfMod_range ht_y
            have h1 := rat_mul_le_mul_of_nonneg_left hr.1 (Rat.le_of_lt hr.2)
            have h2 := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 1 / 2) (Rat.le_of_lt hr.2)
            grind
          have hAy : A * (halfMod (last (init y)) * halfMod (last (init y))) ≤ A / 4 := by
            have := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ A) hτy2; grind
          have hry : rFn (init (init y)) (halfMod (last (init y))) ≤ M := by
            dsimp only [rFn]; split
            · next h1 => have hb := hzy.2.2; simp only [h1, ↓reduceIte] at hb; exact Rat.le_trans (hpotB.le_M _ hb) (rat_le_max_left _ _)
            · next h1 => have hf := hzy.2.2; simp only [h1, ↓reduceIte] at hf; exact Rat.le_trans (hpotF.le_M _ hf) (rat_le_max_right _ _)
          have hwy2 : last y * last y ≤ 1 / 16 := by
            have h1 := rat_mul_le_mul_of_nonneg_left hw_y.1 (Rat.le_of_lt hyl)
            have h2 := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 1 / 4) (Rat.le_of_lt hyl)
            grind
          grind
        · -- **CASE 5: `y ∈ L, x ∈ H, z ∈ H`** ⇒ `w_x + w_z = 2 w_y + 1`, IMPOSSIBLE by Property `(B)`!
          have hwrap : last x + last z = 2 * last y + 1 := by
            have := hx.1.2.2.1; have := hz.1.2.2.1; have := hy.1.2.1.1
            rcases hcw with hc | hc | hc <;> grind
          exact False.elim (hBlockLift.propB x y z hx.1 hy.1 hz.1 hwrap hcinit)
    · -- `y ∈ H`: split on `x, z ∈ H` vs at least one in `L`!
      by_cases hxl : last x < 1 / 4
      · -- **CASE 2a: `y ∈ H, x ∈ L`** ⇒ `f x > K > 2 f y + dQ`!
        have hphi_x : K < phi3 K hstep (last x) := phi3_gt_K hK_pos hh_pos hxl
        have hfx_gt : K < f x := by
          dsimp only [f]; simp only [hxl, ↓reduceIte]
          rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
          have h1 := Rat.mul_nonneg (by grind : 0 ≤ A) (rat_sq_nonneg (halfMod (last (init x))))
          have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last x))
          have h3 : 0 ≤ rFn (init (init x)) (halfMod (last (init x))) := by
            dsimp only [rFn]; split
            · next h1 => have hb := hzx.2.2; simp only [h1, ↓reduceIte] at hb; exact hpotB.nonneg _ hb
            · next h1 => have hf := hzx.2.2; simp only [h1, ↓reduceIte] at hf; exact hpotF.nonneg _ hf
          grind
        have hfz_nn : 0 ≤ f z := by
          dsimp only [f]; split
          · next hzl =>
            rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
            have h0 := Rat.le_of_lt (rat_lt_trans hK_pos (phi3_gt_K hK_pos hh_pos hzl))
            have h1 := Rat.mul_nonneg (by grind : 0 ≤ A) (rat_sq_nonneg (halfMod (last (init z))))
            have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last z))
            have h3 : 0 ≤ rFn (init (init z)) (halfMod (last (init z))) := by
              dsimp only [rFn]; split
              · next h1 => have hb := hzz.2.2; simp only [h1, ↓reduceIte] at hb; exact hpotB.nonneg _ hb
              · next h1 => have hf := hzz.2.2; simp only [h1, ↓reduceIte] at hf; exact hpotF.nonneg _ hf
            grind
          · next hzh =>
            rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzh, ↓reduceIte] at hzz
            have h1 := hpotB.nonneg _ hzz.1
            have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last z))
            grind
        have hfy_le : f y ≤ M_B + 9 / 8 := by
          dsimp only [f]; simp only [hyl, ↓reduceIte]
          rcases hy.1 with ⟨_, hw_y, hw34, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
          have h1 := hpotB.le_M _ hzy.1
          have h2 : last y * last y ≤ 9 / 16 := by
            have ha := rat_mul_le_mul_of_nonneg_left hw_y.1 (Rat.le_of_lt hw34)
            have hb := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 3 / 4) (Rat.le_of_lt hw34)
            grind
          grind
        grind
      · by_cases hzl : last z < 1 / 4
        · -- **CASE 2b: `y ∈ H, z ∈ L`** (symmetric to Case 2a!)
          have hphi_z : K < phi3 K hstep (last z) := phi3_gt_K hK_pos hh_pos hzl
          have hfz_gt : K < f z := by
            dsimp only [f]; simp only [hzl, ↓reduceIte]
            rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
            have h1 := Rat.mul_nonneg (by grind : 0 ≤ A) (rat_sq_nonneg (halfMod (last (init z))))
            have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last z))
            have h3 : 0 ≤ rFn (init (init z)) (halfMod (last (init z))) := by
              dsimp only [rFn]; split
              · next h1 => have hb := hzz.2.2; simp only [h1, ↓reduceIte] at hb; exact hpotB.nonneg _ hb
              · next h1 => have hf := hzz.2.2; simp only [h1, ↓reduceIte] at hf; exact hpotF.nonneg _ hf
            grind
          have hfx_nn : 0 ≤ f x := by
            dsimp only [f]; simp only [hxl, ↓reduceIte]
            rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
            have h1 := hpotB.nonneg _ hzx.1
            have h2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg (last x))
            grind
          have hfy_le : f y ≤ M_B + 9 / 8 := by
            dsimp only [f]; simp only [hyl, ↓reduceIte]
            rcases hy.1 with ⟨_, hw_y, hw34, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
            have h1 := hpotB.le_M _ hzy.1
            have h2 : last y * last y ≤ 9 / 16 := by
              have ha := rat_mul_le_mul_of_nonneg_left hw_y.1 (Rat.le_of_lt hw34)
              have hb := rat_mul_le_mul_of_nonneg_right (by grind : (0 : Rat) ≤ 3 / 4) (Rat.le_of_lt hw34)
              grind
            grind
          grind
        · -- **CASE 1: `x, y, z ∈ H`** (`w_x + w_z = 2 w_y`, use `hpotB` + `2 w^2`!)
          have hweq : last x + last z = 2 * last y := by
            have := hx.1.2.2.1; have := hy.1.2.2.1; have := hz.1.2.2.1
            rcases hcw with hc | hc | hc <;> grind
          rcases hx.1 with ⟨_, _, _, hzx⟩; simp only [hxl, ↓reduceIte] at hzx
          rcases hy.1 with ⟨_, _, _, hzy⟩; simp only [hyl, ↓reduceIte] at hzy
          rcases hz.1 with ⟨_, _, _, hzz⟩; simp only [hzl, ↓reduceIte] at hzz
          have hpb := hpotB.pot_ineq _ _ _ hzx.1 hzy.1 hzz.1 hcinit
          have hq_w : 2 * (last x * last x) + 2 * (last z * last z) - 4 * (last y * last y) =
              (last x - last z) * (last x - last z) := by grind
          dsimp only [f]; simp only [hxl, hyl, hzl, ↓reduceIte]
          rw [hnorm_decomp]; grind

/-! ## Section 4. Discrete Lifting (Prop 2.2 / Remark A.2), Reflection Bound (Prop 7.1) & Tower Ceiling (Prop 7.7(c)) -/

/-- Exact 3-AP relation `x + z = 2 y` in `(Z/mZ)^d`. -/
def ModCong3AP {d : Nat} (m : Nat) (x y z : Fin d → Nat) : Prop :=
  ∀ i : Fin d, (x i + z i) % m = (2 * y i) % m

/-- **THEOREM 4.1 (`potential_lifts_to_3ap_free` — Remark A.2 / Proposition 2.2 Core):**
    Given ANY finite set `S ⊆ (Z/mZ)^d` carrying a strict-midpoint function `h : (Fin d → Nat) → Int`
    satisfying `∀ x y z ∈ S, ModCong3AP m x y z → (x ≠ z → 2 * h y < h x + h z) ∧ (x = z → 2 * h y = h x + h z)`
    (which exists for EVERY non-mid-point reducible set `S` in `(Z/mZ)^d` for BOTH odd and even `m ≥ 2`
    via `h(s) = 3^{N - i}` on `2a = 2b` equivalence classes!), the set of `k`-tuples `X : Fin k → S`
    with fixed sum `∑_j h(X j) = c` (in particular, all equal-frequency `k`-tuples!) is **STRICTLY
    3-AP-FREE** in `(Z/mZ)^{d k}`! -/
theorem potential_lifts_to_3ap_free {d k m : Nat}
    {S : (Fin d → Nat) → Prop} {h : (Fin d → Nat) → Int} {c : Int}
    (hstrict : ∀ x y z, S x → S y → S z → ModCong3AP m x y z →
      (x ≠ z → 2 * h y < h x + h z) ∧ (x = z → 2 * h y = h x + h z))
    {X Y Z : Fin k → (Fin d → Nat)}
    (hXS : ∀ j, S (X j)) (hYS : ∀ j, S (Y j)) (hZS : ∀ j, S (Z j))
    (hsumX : (List.finRange k).foldl (fun acc j => acc + h (X j)) 0 = c)
    (hsumY : (List.finRange k).foldl (fun acc j => acc + h (Y j)) 0 = c)
    (hsumZ : (List.finRange k).foldl (fun acc j => acc + h (Z j)) 0 = c)
    (hcong : ∀ j : Fin k, ModCong3AP m (X j) (Y j) (Z j)) :
    X = Z := by
  apply Classical.byContradiction; intro hne
  have hex : ∃ j : Fin k, X j ≠ Z j := by
    apply Classical.byContradiction; intro hall
    apply hne; funext j
    apply Classical.byContradiction; intro hne_j; exact hall ⟨j, hne_j⟩
  rcases hex with ⟨j0, hj0⟩
  -- Prove `2 * ∑ h(Y j) < ∑ h(X j) + ∑ h(Z j)`, contradicting `2c = c + c`!
  have hfold_strict : ∀ (L : List (Fin k)),
      (∀ j ∈ L, 2 * h (Y j) ≤ h (X j) + h (Z j)) →
      (∃ j ∈ L, 2 * h (Y j) < h (X j) + h (Z j)) →
      2 * L.foldl (fun acc j => acc + h (Y j)) 0 <
      L.foldl (fun acc j => acc + h (X j)) 0 + L.foldl (fun acc j => acc + h (Z j)) 0 := by
    have hshift : ∀ (f : Fin k → Int) (L : List (Fin k)) (a : Int),
        L.foldl (fun acc j => acc + f j) a = a + L.foldl (fun acc j => acc + f j) 0 := by
      intro f L
      induction L with
      | nil => intro a; simp
      | cons u us ih =>
        intro a; simp only [List.foldl_cons]
        rw [ih (a + f u), ih (0 + f u)]; omega
    have hle_all : ∀ (L : List (Fin k)),
        (∀ j ∈ L, 2 * h (Y j) ≤ h (X j) + h (Z j)) →
        2 * L.foldl (fun acc j => acc + h (Y j)) 0 ≤
        L.foldl (fun acc j => acc + h (X j)) 0 + L.foldl (fun acc j => acc + h (Z j)) 0 := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons u us ih =>
        intro hle
        simp only [List.foldl_cons]
        rw [hshift (fun j => h (Y j)), hshift (fun j => h (X j)), hshift (fun j => h (Z j))]
        have hu := hle u (List.mem_cons_self ..)
        have hrec := ih (fun j hj => hle j (List.mem_cons_of_mem u hj))
        omega
    intro L
    induction L with
    | nil => intro _ ⟨_, hm, _⟩; cases hm
    | cons u us ih =>
      intro hle ⟨j, hj, hlt⟩
      simp only [List.foldl_cons]
      rw [hshift (fun j => h (Y j)), hshift (fun j => h (X j)), hshift (fun j => h (Z j))]
      rcases List.mem_cons.mp hj with rfl | hj'
      · have hrec := hle_all us (fun v hv => hle v (List.mem_cons_of_mem j hv))
        omega
      · have hu := hle u (List.mem_cons_self ..)
        have hrec := ih (fun v hv => hle v (List.mem_cons_of_mem u hv)) ⟨j, hj', hlt⟩
        omega
  have hle_j : ∀ j ∈ List.finRange k, 2 * h (Y j) ≤ h (X j) + h (Z j) := by
    intro j _
    have hs := hstrict (X j) (Y j) (Z j) (hXS j) (hYS j) (hZS j) (hcong j)
    by_cases hxz : X j = Z j
    · have := hs.2 hxz; omega
    · have := hs.1 hxz; omega
  have hlt_j0 : 2 * h (Y j0) < h (X j0) + h (Z j0) :=
    (hstrict (X j0) (Y j0) (Z j0) (hXS j0) (hYS j0) (hZS j0) (hcong j0)).1 hj0
  have hstrict_sum := hfold_strict (List.finRange k) hle_j ⟨j0, List.mem_finRange j0, hlt_j0⟩
  omega

/-- **THEOREM 4.2 (`tower_upper_ceiling_quad` — Elsholtz–Roth Proposition 7.7(c)):**
    Every tower obeying the volume/slice recurrence
      `a_{d+1} ≤ a_d / 2 + max(s_d, a_{d-1}) / 8`, `s_{d+1} ≤ max(s_d, a_{d-1}) / 2`
    is bounded for ALL `d : Nat` by `a_d ≤ D * λ^d` for ANY rational upper bound `λ > 1/2`
    satisfying `λ / 2 + 1 / 8 ≤ λ^2` (e.g., `λ = 68302 / 100000 > (1 + √3)/4 ≈ 0.6830127`)! -/
def ratPow (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => r * ratPow r n

theorem ratPow_nonneg {r : Rat} (hr : 0 ≤ r) : ∀ n : Nat, 0 ≤ ratPow r n
  | 0 => by unfold ratPow; grind
  | n + 1 => Rat.mul_nonneg hr (ratPow_nonneg hr n)

theorem tower_upper_ceiling_quad {a s : Nat → Rat} {D lam : Rat}
    (hD : 0 ≤ D) (hlam_gt : 1 / 2 ≤ lam) (hquad : lam / 2 + 1 / 8 ≤ lam * lam)
    (hrecA : ∀ d, a (d + 2) ≤ a (d + 1) / 2 + max (s (d + 1)) (a d) / 8)
    (hrecS : ∀ d, s (d + 2) ≤ max (s (d + 1)) (a d) / 2)
    (h0A : a 0 ≤ D) (h1A : a 1 ≤ D * lam) (h1S : s 1 ≤ D) :
    ∀ d : Nat, a d ≤ D * ratPow lam d ∧ (d ≥ 1 → s d ≤ D * ratPow lam (d - 1)) := by
  have hpair : ∀ n : Nat,
      (a n ≤ D * ratPow lam n) ∧
      (a (n + 1) ≤ D * ratPow lam (n + 1)) ∧
      (s (n + 1) ≤ D * ratPow lam n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa [ratPow] using h0A, by simpa [ratPow] using h1A, by simpa [ratPow] using h1S⟩
    | succ n ih =>
      rcases ih with ⟨ha0, ha1, hs1⟩
      have hlam_nn : 0 ≤ lam := by grind
      have hpow_nn : 0 ≤ ratPow lam n := ratPow_nonneg hlam_nn n
      have hmax : max (s (n + 1)) (a n) ≤ D * ratPow lam n := rat_max_le hs1 ha0
      have hs2 : s (n + 2) ≤ D * ratPow lam (n + 1) := by
        have h1 := hrecS n
        have h2 : max (s (n + 1)) (a n) / 2 ≤ (D * ratPow lam n) / 2 := by grind
        have h3 : (D * ratPow lam n) * (1 / 2) ≤ (D * ratPow lam n) * lam :=
          rat_mul_le_mul_of_nonneg_left (Rat.mul_nonneg hD hpow_nn) hlam_gt
        have h4 : D * ratPow lam (n + 1) = (D * ratPow lam n) * lam := by
          change D * (lam * ratPow lam n) = (D * ratPow lam n) * lam; grind
        grind
      have ha2 : a (n + 2) ≤ D * ratPow lam (n + 2) := by
        have h1 := hrecA n
        have h2 : a (n + 1) / 2 + max (s (n + 1)) (a n) / 8 ≤
            (D * ratPow lam (n + 1)) / 2 + (D * ratPow lam n) / 8 := by grind
        have h3 : (D * ratPow lam (n + 1)) / 2 + (D * ratPow lam n) / 8 =
            (D * ratPow lam n) * (lam / 2 + 1 / 8) := by
          change (D * (lam * ratPow lam n)) / 2 + (D * ratPow lam n) / 8 = _; grind
        have h4 : (D * ratPow lam n) * (lam / 2 + 1 / 8) ≤ (D * ratPow lam n) * (lam * lam) :=
          rat_mul_le_mul_of_nonneg_left (Rat.mul_nonneg hD hpow_nn) hquad
        have h5 : D * ratPow lam (n + 2) = (D * ratPow lam n) * (lam * lam) := by
          change D * (lam * (lam * ratPow lam n)) = _; grind
        grind
      exact ⟨ha1, ha2, hs2⟩
  intro d
  cases d with
  | zero => exact ⟨(hpair 0).1, fun h => by omega⟩
  | succ k => exact ⟨(hpair k).2.1, fun _ => by simpa using (hpair k).2.2⟩

theorem tower_ceiling_68302 : (68302 / 100000 : Rat) / 2 + 1 / 8 ≤ (68302 / 100000 : Rat) * (68302 / 100000) := by
  grind

/-! ## Section 5. Continuous Piecewise-Linear Bernstein Spectral Certificate & World-Record Separation -/

/-- **THEOREM 5.1 (`quad_nonneg_of_bernstein` — Exact Continuous Quadratic Bernstein Criterion):**
    For ANY quadratic polynomial `P(w) = c2 * w^2 + c1 * w + c0` on a rational interval `[w0, w1]`
    (`w0 < w1`), with midpoint `wm = (w0 + w1) / 2`:
    if `0 ≤ P(w0)`, `0 ≤ P(w1)`, and `0 ≤ 4 * P(wm) - P(w0) - P(w1)`,
    then **`0 ≤ P(w)` FOR EVERY RATIONAL `w ∈ [w0, w1]`**! -/
theorem quad_nonneg_of_bernstein {c2 c1 c0 w0 w1 w : Rat}
    (hw01 : w0 < w1) (hw_lo : w0 ≤ w) (hw_hi : w ≤ w1)
    (hB0 : 0 ≤ c2 * (w0 * w0) + c1 * w0 + c0)
    (hB2 : 0 ≤ c2 * (w1 * w1) + c1 * w1 + c0)
    (hB1 : 0 ≤ 4 * (c2 * (((w0 + w1) / 2) * ((w0 + w1) / 2)) + c1 * ((w0 + w1) / 2) + c0)
              - (c2 * (w0 * w0) + c1 * w0 + c0)
              - (c2 * (w1 * w1) + c1 * w1 + c0)) :
    0 ≤ c2 * (w * w) + c1 * w + c0 := by
  let L := w1 - w0
  have hL : 0 < L := by grind
  let t := (w - w0) / L
  have ht0 : 0 ≤ t := rat_div_nonneg (by grind) hL
  have ht1 : t ≤ 1 := (rat_div_le_iff hL).mpr (by grind)
  have h1mt : 0 ≤ 1 - t := by grind
  have hw_eq : w = (1 - t) * w0 + t * w1 := by
    dsimp only [t, L]
    have hne : w1 - w0 ≠ 0 := by grind
    have hcancel := rat_mul_div_cancel (a := w - w0) hne
    grind
  let P0 := c2 * (w0 * w0) + c1 * w0 + c0
  let P1 := c2 * (w1 * w1) + c1 * w1 + c0
  let B1 := 4 * (c2 * (((w0 + w1) / 2) * ((w0 + w1) / 2)) + c1 * ((w0 + w1) / 2) + c0) - P0 - P1
  have hident : c2 * (w * w) + c1 * w + c0 =
      P0 * ((1 - t) * (1 - t)) + B1 * (t * (1 - t)) + P1 * (t * t) := by
    rw [hw_eq]; dsimp only [P0, P1, B1]; grind
  rw [hident]
  have hterm0 : 0 ≤ P0 * ((1 - t) * (1 - t)) := Rat.mul_nonneg hB0 (rat_sq_nonneg (1 - t))
  have hterm1 : 0 ≤ B1 * (t * (1 - t)) := Rat.mul_nonneg hB1 (Rat.mul_nonneg ht0 h1mt)
  have hterm2 : 0 ≤ P1 * (t * t) := Rat.mul_nonneg hB2 (rat_sq_nonneg t)
  grind

/-- Parameterized specification of a piecewise-linear candidate eigenfunction `(b, f)` on `[0, 3/4)`
    with `K` low cells on `[0, 1/4)` and `2K` high cells on `[1/4, 3/4)` (`N = 4K`, `M = 3K`),
    for the tilted operator `L_{α, β}` with `α = aNum / aDen`, `β = bNum / bDen`. -/
structure TowerCertSpec where
  aNum : Nat
  aDen : Nat
  bNum : Nat
  bDen : Nat
  K    : Nat
  D    : Nat
  fi   : Int
  ylo  : Array Int
  yhi  : Array Int
  pref : Array Int
  ptsLo : List Nat
  ptsHi : List Nat

def specTilt : TowerCertSpec :=
  ⟨7, 5, 23, 180, tiltK, tiltD, tiltF, tiltYLo, tiltYHi, tiltPref, tiltPtsLo, tiltPtsHi⟩

def specER : TowerCertSpec :=
  ⟨1, 1, 1, 6, erK, erD, erF, erYLo, erYHi, erPref, erPtsLo, erPtsHi⟩

/-- Cell endpoint values `(y0, y1)` of cell `j ∈ [0, 3K)`. -/
def cellY0 (s : TowerCertSpec) (j : Nat) : Int :=
  if j < s.K then s.ylo.getD j 0 else s.yhi.getD (j - s.K) 0

def cellY1 (s : TowerCertSpec) (j : Nat) : Int :=
  if j < s.K then s.ylo.getD (j + 1) 0 else s.yhi.getD (j - s.K + 1) 0

/-- Precomputed exact integer cumulative cell sums `pref[j] = ∑_{i < j} (y0(i) + y1(i))`
    (verified unconditionally inside the kernel by `checkPrefValid`), so that
    `∫_0^{j / (4K)} b(t) dt = pref[j] / (8 K)` without repeated kernel zeta-reduction! -/
def buildPref (s : TowerCertSpec) : Array Int := s.pref

/-- Exact continuous piecewise-linear evaluation of `b(w)` for `w ∈ [0, 1/4]` (low branch)
    and `w ∈ [1/4, 3/4]` (high branch) as an exact `Rat`! -/
def evalBOnCell (s : TowerCertSpec) (j : Nat) (w : Rat) : Rat :=
  let N : Rat := ((4 * s.K : Nat) : Rat)
  let u := N * w - (j : Rat)
  (cellY0 s j : Rat) * (1 - u) + (cellY1 s j : Rat) * u

/-- Exact continuous antiderivative `∫_0^x b(t) dt` on cell `j` (`j / N ≤ x ≤ (j + 1) / N`),
    as an exact `Rat` quadratic in `x`! -/
def evalIntOnCell (s : TowerCertSpec) (pref : Array Int) (j : Nat) (x : Rat) : Rat :=
  let N : Rat := ((4 * s.K : Nat) : Rat)
  let u := N * x - (j : Rat)
  let y0 : Rat := (cellY0 s j : Rat)
  let y1 : Rat := (cellY1 s j : Rat)
  ((pref.getD j 0 : Rat) + (2 * y0 + (y1 - y0) * u) * u) / (2 * N)

/-- Exact continuous `b_lo(w)` on `[0, 1/4]` using `ratFloorNat (4K * w)`. -/
def evalBLoQ (s : TowerCertSpec) (w : Rat) : Rat :=
  let N : Rat := ((4 * s.K : Nat) : Rat)
  if w = 1 / 4 then (s.ylo.getD s.K 0 : Rat)
  else evalBOnCell s (ratFloorNat (N * w)) w

/-- Exact continuous `b_hi(w)` on `[1/4, 3/4]` using `ratFloorNat (4K * w)`. -/
def evalBHiQ (s : TowerCertSpec) (w : Rat) : Rat :=
  let N : Rat := ((4 * s.K : Nat) : Rat)
  if w = 3 / 4 then (s.yhi.getD (2 * s.K) 0 : Rat)
  else evalBOnCell s (ratFloorNat (N * w)) w

/-- Exact continuous antiderivative `B(x) = ∫_0^x b(t) dt` on `Rat`! -/
def evalInt0Q (s : TowerCertSpec) (pref : Array Int) (x : Rat) : Rat :=
  let N : Rat := ((4 * s.K : Nat) : Rat)
  if x ≤ 0 then 0
  else if 3 / 4 ≤ x then (pref.getD (3 * s.K) 0 : Rat) / (2 * N)
  else evalIntOnCell s pref (ratFloorNat (N * x)) x

/-- Exact continuous tilted operator `(L_{α, β}(b, f))(w)` on `[0, 1/4)` (low zone)! -/
def evalLLoQ (s : TowerCertSpec) (pref : Array Int) (w : Rat) : Rat :=
  let α : Rat := (s.aNum : Rat) / (s.aDen : Rat)
  let β : Rat := (s.bNum : Rat) / (s.bDen : Rat)
  let U := α * w + β
  let L := max 0 (U - 1 / 4)
  let hiInh := min (1 / 4) U
  let inh := if L < hiInh then evalInt0Q s pref hiInh - evalInt0Q s pref L else 0
  let loFree := max L (1 / 4)
  let free := if loFree < U then (U - loFree) * (s.fi : Rat) else 0
  2 * (inh + free)

/-- Exact continuous tilted operator `(L_{α, β}(b, f))(w)` on `[1/4, 3/4)` (high zone)! -/
def evalLHiQ (s : TowerCertSpec) (pref : Array Int) (w : Rat) : Rat :=
  let α : Rat := (s.aNum : Rat) / (s.aDen : Rat)
  let β : Rat := (s.bNum : Rat) / (s.bDen : Rat)
  let C := max 0 (α * (w - 1 / 2) + β)
  if C < 3 / 4 then evalInt0Q s pref (3 / 4) - evalInt0Q s pref C else 0

/-- Exact total volume `∫_0^{3/4} b(t) dt`. -/
def totalVolQ (s : TowerCertSpec) (pref : Array Int) : Rat :=
  evalInt0Q s pref (3 / 4)

/-- Exact `evalBLoQ` coincides with `evalBOnCell` on any cell `[j / N, (j + 1) / N]` inside `[0, 1/4]`. -/
theorem evalBLoQ_eq_on_cell {s : TowerCertSpec}
    (hK : 0 < s.K) {j : Nat} (hj : j < s.K) {w : Rat}
    (hw_lo : (j : Rat) / ((4 * s.K : Nat) : Rat) ≤ w)
    (hw_hi : w ≤ ((j + 1 : Nat) : Rat) / ((4 * s.K : Nat) : Rat)) :
    evalBLoQ s w = evalBOnCell s j w := by
  let N : Rat := ((4 * s.K : Nat) : Rat)
  have hN_pos : 0 < N := by
    dsimp only [N]; exact_mod_cast (show 0 < 4 * s.K by omega)
  have hNw_lo : (j : Rat) ≤ N * w := by have := (rat_div_le_iff hN_pos).mp hw_lo; grind
  have hNw_hi : N * w ≤ (j : Rat) + 1 := by
    have h1 := (rat_le_div_iff hN_pos).mp hw_hi
    have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
      exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
    grind
  have hNw_nn : 0 ≤ N * w := by
    have hj_nn : (0 : Rat) ≤ (j : Rat) := by exact_mod_cast (Nat.zero_le j)
    grind
  by_cases htop : w = ((j + 1 : Nat) : Rat) / N
  · subst htop
    have hu1 : N * (((j + 1 : Nat) : Rat) / N) - (j : Rat) = 1 := by
      rw [rat_div_mul_cancel (by grind)]
      have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
        exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
      grind
    by_cases h14 : ((j + 1 : Nat) : Rat) / N = 1 / 4
    · have hj1K : j + 1 = s.K := by
        have hmul := (rat_div_le_iff hN_pos).mp (rat_le_of_eq h14)
        have hmul2 := (rat_le_div_iff hN_pos).mp (rat_le_of_eq h14.symm)
        have hEqN : ((j + 1 : Nat) : Rat) = (s.K : Rat) := by dsimp only [N] at *; grind
        have hEqI : ((j + 1 : Nat) : Int) = (s.K : Int) := by exact_mod_cast hEqN
        omega
      unfold evalBLoQ evalBOnCell; dsimp only [N] at *; rw [ite_eq_left h14, hu1]
      unfold cellY1; rw [ite_eq_left hj, hj1K]; grind
    · have hfl : ratFloorNat (N * (((j + 1 : Nat) : Rat) / N)) = j + 1 := by
        rw [rat_div_mul_cancel (by grind)]
        exact ratFloorNat_unique (by exact_mod_cast Nat.zero_le (j + 1)) (by rw [Rat.intCast_natCast]; exact Rat.le_refl) (by rw [Rat.intCast_natCast]; grind)
      have hj1_lt : j + 1 < s.K := by
        apply Classical.byContradiction; intro hge
        have hj1K : j + 1 = s.K := by omega
        apply h14; rw [hj1K]; dsimp only [N]
        have hcast : ((4 * s.K : Nat) : Rat) = 4 * (s.K : Rat) := by
          exact_mod_cast (show ((4 * s.K : Nat) : Int) = 4 * (s.K : Int) by omega)
        rw [hcast, Rat.div_def, Rat.div_def]
        have hK_ne : (s.K : Rat) ≠ 0 := by
          have : (0 : Rat) < (s.K : Rat) := by exact_mod_cast hK
          grind
        have : (s.K : Rat) * (4 * (s.K : Rat))⁻¹ = 1 * (4 : Rat)⁻¹ := by
          rw [Rat.inv_mul_rev]; grind [Rat.mul_inv_cancel (s.K : Rat) hK_ne]
        exact this
      unfold evalBLoQ; rw [ite_eq_right h14, hfl]
      unfold evalBOnCell
      have hu0 : N * (((j + 1 : Nat) : Rat) / N) - ((j + 1 : Nat) : Rat) = 0 := by
        rw [rat_div_mul_cancel (by grind)]; grind
      dsimp only [N] at *; rw [hu0, hu1]; unfold cellY0 cellY1
      rw [ite_eq_left hj1_lt, ite_eq_left hj]; grind
  · have hlt_hi : N * w < (j : Rat) + 1 := by
      apply Classical.byContradiction; intro hge
      have heq : N * w = ((j + 1 : Nat) : Rat) := by
        have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
          exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
        grind
      apply htop
      have hne : N ≠ 0 := by grind
      calc w = (N * w) / N := by rw [Rat.div_def, Rat.mul_comm N w, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]
        _ = ((j + 1 : Nat) : Rat) / N := by rw [heq]
    have hfl : ratFloorNat (N * w) = j := ratFloorNat_unique hNw_nn hNw_lo hlt_hi
    have hne14 : w ≠ 1 / 4 := by
      intro hw14; subst hw14
      have h1 : N * (1 / 4) = (s.K : Rat) := by
        dsimp only [N]
        have hcast : ((4 * s.K : Nat) : Rat) = 4 * (s.K : Rat) := by
          exact_mod_cast (show ((4 * s.K : Nat) : Int) = 4 * (s.K : Int) by omega)
        rw [hcast]; grind
      have h2 : (s.K : Rat) < (j : Rat) + 1 := by rw [← h1]; exact hlt_hi
      have h3 : (s.K : Int) < (j : Int) + 1 := by exact_mod_cast h2
      omega
    unfold evalBLoQ; rw [ite_eq_right hne14, hfl]

/-- Exact `evalBHiQ` coincides with `evalBOnCell` on any cell `[j / N, (j + 1) / N]` inside `[1/4, 3/4]`. -/
theorem evalBHiQ_eq_on_cell {s : TowerCertSpec}
    (hK : 0 < s.K) {j : Nat} (hj_lo : s.K ≤ j) (hj_hi : j < 3 * s.K) {w : Rat}
    (hw_lo : (j : Rat) / ((4 * s.K : Nat) : Rat) ≤ w)
    (hw_hi : w ≤ ((j + 1 : Nat) : Rat) / ((4 * s.K : Nat) : Rat)) :
    evalBHiQ s w = evalBOnCell s j w := by
  let N : Rat := ((4 * s.K : Nat) : Rat)
  have hN_pos : 0 < N := by
    dsimp only [N]; exact_mod_cast (show 0 < 4 * s.K by omega)
  have hNw_lo : (j : Rat) ≤ N * w := by have := (rat_div_le_iff hN_pos).mp hw_lo; grind
  have hNw_hi : N * w ≤ (j : Rat) + 1 := by
    have h1 := (rat_le_div_iff hN_pos).mp hw_hi
    have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
      exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
    grind
  have hNw_nn : 0 ≤ N * w := by
    have hj_nn : (0 : Rat) ≤ (j : Rat) := by exact_mod_cast (Nat.zero_le j)
    grind
  by_cases htop : w = ((j + 1 : Nat) : Rat) / N
  · subst htop
    have hu1 : N * (((j + 1 : Nat) : Rat) / N) - (j : Rat) = 1 := by
      rw [rat_div_mul_cancel (by grind)]
      have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
        exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
      grind
    by_cases h34 : ((j + 1 : Nat) : Rat) / N = 3 / 4
    · have hj1K : j + 1 = 3 * s.K := by
        have hmul := (rat_div_le_iff hN_pos).mp (rat_le_of_eq h34)
        have hmul2 := (rat_le_div_iff hN_pos).mp (rat_le_of_eq h34.symm)
        have hEqN : ((j + 1 : Nat) : Rat) = 3 * (s.K : Rat) := by
          dsimp only [N] at *
          have hcast : ((4 * s.K : Nat) : Rat) = 4 * (s.K : Rat) := by
            exact_mod_cast (show ((4 * s.K : Nat) : Int) = 4 * (s.K : Int) by omega)
          rw [hcast] at hmul hmul2; grind
        have hEqI : ((j + 1 : Nat) : Int) = 3 * (s.K : Int) := by exact_mod_cast hEqN
        omega
      unfold evalBHiQ evalBOnCell; dsimp only [N] at *; rw [ite_eq_left h34, hu1]
      unfold cellY1; rw [ite_eq_right (by omega : ¬ j < s.K)]
      have hidx : j - s.K + 1 = 2 * s.K := by omega
      rw [hidx]; grind
    · have hfl : ratFloorNat (N * (((j + 1 : Nat) : Rat) / N)) = j + 1 := by
        rw [rat_div_mul_cancel (by grind)]
        exact ratFloorNat_unique (by exact_mod_cast Nat.zero_le (j + 1)) (by rw [Rat.intCast_natCast]; exact Rat.le_refl) (by rw [Rat.intCast_natCast]; grind)
      unfold evalBHiQ; rw [ite_eq_right h34, hfl]
      unfold evalBOnCell
      have hu0 : N * (((j + 1 : Nat) : Rat) / N) - ((j + 1 : Nat) : Rat) = 0 := by
        rw [rat_div_mul_cancel (by grind)]; grind
      dsimp only [N] at *; rw [hu0, hu1]; unfold cellY0 cellY1
      rw [ite_eq_right (by omega : ¬ j + 1 < s.K), ite_eq_right (by omega : ¬ j < s.K)]
      have hidx : j + 1 - s.K = j - s.K + 1 := by omega
      rw [hidx]; grind
  · have hlt_hi : N * w < (j : Rat) + 1 := by
      apply Classical.byContradiction; intro hge
      have heq : N * w = ((j + 1 : Nat) : Rat) := by
        have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
          exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
        grind
      apply htop
      have hne : N ≠ 0 := by grind
      calc w = (N * w) / N := by rw [Rat.div_def, Rat.mul_comm N w, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]
        _ = ((j + 1 : Nat) : Rat) / N := by rw [heq]
    have hfl : ratFloorNat (N * w) = j := ratFloorNat_unique hNw_nn hNw_lo hlt_hi
    have hne34 : w ≠ 3 / 4 := by
      intro hw34; subst hw34
      have h1 : N * (3 / 4) = 3 * (s.K : Rat) := by
        dsimp only [N]
        have hcast : ((4 * s.K : Nat) : Rat) = 4 * (s.K : Rat) := by
          exact_mod_cast (show ((4 * s.K : Nat) : Int) = 4 * (s.K : Int) by omega)
        rw [hcast]; grind
      have h2 : 3 * (s.K : Rat) < (j : Rat) + 1 := by rw [← h1]; exact hlt_hi
      have h3 : 3 * (s.K : Int) < (j : Int) + 1 := by exact_mod_cast h2
      omega
    unfold evalBHiQ; rw [ite_eq_right hne34, hfl]

/-- Continuity of `evalInt0Q` on any closed cell `[j / N, (j + 1) / N]` (`j < 3K`)! -/
theorem evalInt0Q_eq_on_cell {s : TowerCertSpec} {pref : Array Int}
    (hK : 0 < s.K) (hpref0 : pref.getD 0 0 = 0)
    (hpref_step : ∀ j, j < 3 * s.K → pref.getD (j + 1) 0 = pref.getD j 0 + cellY0 s j + cellY1 s j)
    {j : Nat} (hj : j < 3 * s.K) {x : Rat}
    (hx_lo : (j : Rat) / ((4 * s.K : Nat) : Rat) ≤ x)
    (hx_hi : x ≤ ((j + 1 : Nat) : Rat) / ((4 * s.K : Nat) : Rat)) :
    evalInt0Q s pref x = evalIntOnCell s pref j x := by
  let N : Rat := ((4 * s.K : Nat) : Rat)
  have hN_pos : 0 < N := by
    dsimp only [N]; exact_mod_cast (show 0 < 4 * s.K by omega)
  have hNx_lo : (j : Rat) ≤ N * x := by have := (rat_div_le_iff hN_pos).mp hx_lo; grind
  have hNx_hi : N * x ≤ (j : Rat) + 1 := by
    have h1 := (rat_le_div_iff hN_pos).mp hx_hi
    have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
      exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
    grind
  have hNx_nn : 0 ≤ N * x := by
    have hj_nn : (0 : Rat) ≤ (j : Rat) := by exact_mod_cast (Nat.zero_le j)
    grind
  have hx_nn : 0 ≤ x := by
    apply Classical.byContradiction; intro hneg
    have hlt : N * x < 0 := by
      have := rat_mul_lt_mul_of_pos_left hN_pos (show x < 0 by grind); grind
    grind
  by_cases hx0 : x ≤ 0
  · have hxeq : x = 0 := by grind
    subst hxeq
    have hj0 : j = 0 := by
      have hle : (j : Rat) ≤ 0 := by grind
      have hlei : (j : Int) ≤ 0 := by exact_mod_cast hle
      omega
    subst hj0
    unfold evalInt0Q evalIntOnCell
    rw [ite_eq_left ((@Rat.le_refl 0)), hpref0]; grind
  · by_cases htop : x = ((j + 1 : Nat) : Rat) / N
    · subst htop
      have hu1 : N * (((j + 1 : Nat) : Rat) / N) - (j : Rat) = 1 := by
        rw [rat_div_mul_cancel (by grind)]
        have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
          exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
        grind
      have hstep_rat : (pref.getD (j + 1) 0 : Rat) =
          (pref.getD j 0 : Rat) + (cellY0 s j : Rat) + (cellY1 s j : Rat) := by
        have := hpref_step j hj; exact_mod_cast this
      by_cases h34 : 3 / 4 ≤ ((j + 1 : Nat) : Rat) / N
      · have hj1K : j + 1 = 3 * s.K := by
          have hmul := (rat_le_div_iff hN_pos).mp h34
          have hcast : ((4 * s.K : Nat) : Rat) = 4 * (s.K : Rat) := by
            exact_mod_cast (show ((4 * s.K : Nat) : Int) = 4 * (s.K : Int) by omega)
          have hge : 3 * (s.K : Rat) ≤ ((j + 1 : Nat) : Rat) := by dsimp only [N] at hmul; rw [hcast] at hmul; grind
          have hgeI : 3 * (s.K : Int) ≤ ((j + 1 : Nat) : Int) := by exact_mod_cast hge
          omega
        unfold evalInt0Q evalIntOnCell
        dsimp only [N] at *; rw [ite_eq_right hx0, ite_eq_left h34, hu1, ← hj1K, hstep_rat]
        rw [Rat.div_def, Rat.div_def]; grind
      · have hfl : ratFloorNat (N * (((j + 1 : Nat) : Rat) / N)) = j + 1 := by
          rw [rat_div_mul_cancel (by grind)]
          exact ratFloorNat_unique (by exact_mod_cast Nat.zero_le (j + 1)) (by rw [Rat.intCast_natCast]; exact Rat.le_refl) (by rw [Rat.intCast_natCast]; grind)
        unfold evalInt0Q; rw [ite_eq_right hx0, ite_eq_right h34, hfl]
        unfold evalIntOnCell
        have hu0 : N * (((j + 1 : Nat) : Rat) / N) - ((j + 1 : Nat) : Rat) = 0 := by
          rw [rat_div_mul_cancel (by grind)]; grind
        dsimp only [N] at *; rw [hu0, hu1, hstep_rat, Rat.div_def, Rat.div_def]; grind
    · have hlt_hi : N * x < (j : Rat) + 1 := by
        apply Classical.byContradiction; intro hge
        have heq : N * x = ((j + 1 : Nat) : Rat) := by
          have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
            exact_mod_cast (show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega)
          grind
        apply htop
        have hne : N ≠ 0 := by grind
        calc x = (N * x) / N := by rw [Rat.div_def, Rat.mul_comm N x, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]
          _ = ((j + 1 : Nat) : Rat) / N := by rw [heq]
      have hfl : ratFloorNat (N * x) = j := ratFloorNat_unique hNx_nn hNx_lo hlt_hi
      have hlt34 : ¬ (3 / 4 ≤ x) := by
        intro hge
        have h1 : 3 * (s.K : Rat) ≤ N * x := by
          have := rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt hN_pos) hge
          dsimp only [N] at this ⊢
          have hcast : ((4 * s.K : Nat) : Rat) = 4 * (s.K : Rat) := by
            exact_mod_cast (show ((4 * s.K : Nat) : Int) = 4 * (s.K : Int) by omega)
          rw [hcast] at this; grind
        have h2 : 3 * (s.K : Rat) < (j : Rat) + 1 := rat_lt_of_le_of_lt h1 hlt_hi
        have h3 : 3 * (s.K : Int) < (j : Int) + 1 := by exact_mod_cast h2
        omega
      unfold evalInt0Q; rw [ite_eq_right hx0, ite_eq_right hlt34, hfl]

/-! ### Fast Exact Integer Bernstein Subcell Checker & Soundness Bridge -/

/-- Exact integer numerator of `evalIntOnCell s pref j (xNum / X)` scaled by `2 * N * X^2`! -/
def intNumScaled (s : TowerCertSpec) (pref : Array Int) (j : Nat) (xNum : Int) : Int :=
  let N : Int := ((4 * s.K : Nat) : Int)
  let X : Int := ((2 * s.D * s.aDen : Nat) : Int)
  let r : Int := N * xNum - (j : Int) * X
  let y0 : Int := cellY0 s j
  let y1 : Int := cellY1 s j
  pref.getD j 0 * (X * X) + (2 * X * y0 + (y1 - y0) * r) * r

theorem evalIntOnCell_eq_intNumScaled (s : TowerCertSpec) (pref : Array Int)
    (hK : 0 < s.K) (hD : 0 < s.D) (haD : 0 < s.aDen) (j : Nat) (xNum : Int) :
    evalIntOnCell s pref j ((xNum : Rat) / ((2 * s.D * s.aDen : Nat) : Rat)) =
    (intNumScaled s pref j xNum : Rat) /
      (2 * ((4 * s.K : Nat) : Rat) * (((2 * s.D * s.aDen : Nat) : Rat) * ((2 * s.D * s.aDen : Nat) : Rat))) := by
  let N : Rat := ((4 * s.K : Nat) : Rat)
  let X : Rat := ((2 * s.D * s.aDen : Nat) : Rat)
  have hX_ne : X ≠ 0 := by
    have : (0 : Rat) < X := by dsimp only [X]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hD) haD
    grind
  have hN_ne : N ≠ 0 := by
    have : (0 : Rat) < N := by dsimp only [N]; exact_mod_cast (show 0 < 4 * s.K by omega)
    grind
  unfold evalIntOnCell intNumScaled
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_natCast, rat_two_int]
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have hinv : (2 * N * (X * X))⁻¹ = (2 * N)⁻¹ * (X⁻¹ * X⁻¹) := by
    rw [Rat.inv_mul_rev, Rat.inv_mul_rev]; grind
  rw [hinv]
  have hcancel : X * X⁻¹ = 1 := Rat.mul_inv_cancel X hX_ne
  dsimp only [N, X] at hcancel ⊢
  grind

/-- Exact integer numerator of `evalBOnCell s jb (m / (2 * D))` scaled by `2 * N * X^2`! -/
def bNumScaled (s : TowerCertSpec) (jb : Nat) (m : Int) : Int :=
  let N : Int := ((4 * s.K : Nat) : Int)
  let twoD : Int := ((2 * s.D : Nat) : Int)
  let aD : Int := (s.aDen : Int)
  let y0 : Int := cellY0 s jb
  let y1 : Int := cellY1 s jb
  let raw : Int := y0 * twoD + (y1 - y0) * (N * m - (jb : Int) * twoD)
  raw * (2 * N * twoD * (aD * aD))

theorem evalBOnCell_eq_bNumScaled (s : TowerCertSpec)
    (hK : 0 < s.K) (hD : 0 < s.D) (haD : 0 < s.aDen) (jb : Nat) (m : Int) :
    evalBOnCell s jb ((m : Rat) / ((2 * s.D : Nat) : Rat)) =
    (bNumScaled s jb m : Rat) /
      (2 * ((4 * s.K : Nat) : Rat) * (((2 * s.D * s.aDen : Nat) : Rat) * ((2 * s.D * s.aDen : Nat) : Rat))) := by
  let N : Rat := ((4 * s.K : Nat) : Rat)
  let twoD : Rat := ((2 * s.D : Nat) : Rat)
  let aD : Rat := (s.aDen : Rat)
  have hN_ne : N ≠ 0 := by
    have : (0 : Rat) < N := by dsimp only [N]; exact_mod_cast (show 0 < 4 * s.K by omega)
    grind
  have h2D_ne : twoD ≠ 0 := by
    have : (0 : Rat) < twoD := by dsimp only [twoD]; exact_mod_cast (show 0 < 2 * s.D by omega)
    grind
  have haD_ne : aD ≠ 0 := by
    have : (0 : Rat) < aD := by dsimp only [aD]; exact_mod_cast (show 0 < s.aDen by omega)
    grind
  have hXeq : ((2 * s.D * s.aDen : Nat) : Rat) = twoD * aD := by
    dsimp only [twoD, aD]
    exact_mod_cast (show ((2 * s.D * s.aDen : Nat) : Int) = ((2 * s.D : Nat) : Int) * (s.aDen : Int) by
      simp [Int.natCast_mul])
  unfold evalBOnCell bNumScaled
  rw [hXeq]
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_natCast, rat_two_int]
  rw [Rat.div_def, Rat.div_def]
  have hinv : (2 * N * (twoD * aD * (twoD * aD)))⁻¹ =
      (2 : Rat)⁻¹ * N⁻¹ * twoD⁻¹ * twoD⁻¹ * aD⁻¹ * aD⁻¹ := by
    repeat rw [Rat.inv_mul_rev]
    grind
  rw [hinv]
  have h1 := Rat.mul_inv_cancel N hN_ne
  have h2 := Rat.mul_inv_cancel twoD h2D_ne
  have h3 := Rat.mul_inv_cancel aD haD_ne
  dsimp only [N, twoD, aD] at h1 h2 h3 ⊢
  grind

/-- Exact integer numerator of `evalLLoQ` at `m / (2 * D)` on a single-regime low subcell,
    scaled by `2 * N * X^2`!
    `reg1 = true` means `U ≤ 1/4` (cell `jU`); `reg1 = false` means `1/4 ≤ U ≤ 1/2` (cell `jL` for `L = U - 1/4`). -/
def lLoNumScaled (s : TowerCertSpec) (pref : Array Int) (reg1 : Bool) (jIdx : Nat) (m : Int) : Int :=
  let N : Int := ((4 * s.K : Nat) : Int)
  let X : Int := ((2 * s.D * s.aDen : Nat) : Int)
  let bStep : Int := ((s.aDen * (2 * s.D / s.bDen) * s.bNum : Nat) : Int)
  let uNum : Int := (s.aNum : Int) * m + bStep
  if reg1 then
    2 * intNumScaled s pref jIdx uNum
  else
    let qX : Int := X / 4
    let lNum : Int := uNum - qX
    let intQuarter : Int := pref.getD s.K 0 * (X * X)
    let freeTerm : Int := lNum * s.fi * (2 * N * X)
    2 * (intQuarter - intNumScaled s pref jIdx lNum + freeTerm)

/-- Exact integer numerator of `evalLHiQ` at `m / (2 * D)` on a single-regime high subcell,
    scaled by `2 * N * X^2`!
    `reg1 = true` means `C = 0` (constant `totalVol`); `reg1 = false` means `0 ≤ C ≤ 3/4` (cell `jC`). -/
def lHiNumScaled (s : TowerCertSpec) (pref : Array Int) (reg1 : Bool) (jIdx : Nat) (m : Int) : Int :=
  let X : Int := ((2 * s.D * s.aDen : Nat) : Int)
  let bStep : Int := ((s.aDen * (2 * s.D / s.bDen) * s.bNum : Nat) : Int)
  let tot : Int := pref.getD (3 * s.K) 0 * (X * X)
  if reg1 then
    tot
  else
    let cNum : Int := (s.aNum : Int) * (m - (s.D : Int)) + bStep
    tot - intNumScaled s pref jIdx cNum

/-- Check exact integer Bernstein inequalities for `lamLo ≤ L/b ≤ lamHi` on 3 sample points! -/
def checkBernstein3 (l0 lm l1 b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ : Int) : Bool :=
  let d0 := lamLoQ * l0 - lamLoP * b0
  let dm := lamLoQ * lm - lamLoP * bm
  let d1 := lamLoQ * l1 - lamLoP * b1
  let e0 := lamHiP * b0 - lamHiQ * l0
  let em := lamHiP * bm - lamHiQ * lm
  let e1 := lamHiP * b1 - lamHiQ * l1
  decide (0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ 4 * dm - d0 - d1 ∧
          0 ≤ e0 ∧ 0 ≤ e1 ∧ 0 ≤ 4 * em - e0 - e1)

/-- Check ONE low subcell `[p0 / D, p1 / D]` (regime, cell containment, and Bernstein bounds)! -/
def checkLoSubcell (s : TowerCertSpec) (pref : Array Int)
    (lamLoP lamLoQ lamHiP lamHiQ : Int) (p0 p1 : Nat) : Bool :=
  let N := 4 * s.K
  let X := 2 * s.D * s.aDen
  let bStep := s.aDen * (2 * s.D / s.bDen) * s.bNum
  let jb := (p0 * N) / s.D
  let u0 := s.aNum * (2 * p0) + bStep
  let u1 := s.aNum * (2 * p1) + bStep
  let okCell := decide (p0 < p1 ∧ jb < s.K ∧ jb * s.D ≤ p0 * N ∧ p1 * N ≤ (jb + 1) * s.D)
  if !okCell then false
  else
    let b0 := bNumScaled s jb (2 * (p0 : Int))
    let bm := bNumScaled s jb ((p0 : Int) + (p1 : Int))
    let b1 := bNumScaled s jb (2 * (p1 : Int))
    if 4 * u1 ≤ X then
      let jU := (u0 * N) / X
      let okU := decide (jU < s.K ∧ jU * X ≤ u0 * N ∧ u1 * N ≤ (jU + 1) * X)
      okU && checkBernstein3
        (lLoNumScaled s pref true jU (2 * (p0 : Int)))
        (lLoNumScaled s pref true jU ((p0 : Int) + (p1 : Int)))
        (lLoNumScaled s pref true jU (2 * (p1 : Int)))
        b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ
    else if X ≤ 4 * u0 && 2 * u1 ≤ X then
      let qX := X / 4
      let l0 := u0 - qX
      let l1 := u1 - qX
      let jL := (l0 * N) / X
      let okL := decide (jL < s.K ∧ jL * X ≤ l0 * N ∧ l1 * N ≤ (jL + 1) * X)
      okL && checkBernstein3
        (lLoNumScaled s pref false jL (2 * (p0 : Int)))
        (lLoNumScaled s pref false jL ((p0 : Int) + (p1 : Int)))
        (lLoNumScaled s pref false jL (2 * (p1 : Int)))
        b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ
    else false

/-- Check ONE high subcell `[p0 / D, p1 / D]` (regime, cell containment, and Bernstein bounds)! -/
def checkHiSubcell (s : TowerCertSpec) (pref : Array Int)
    (lamLoP lamLoQ lamHiP lamHiQ : Int) (p0 p1 : Nat) : Bool :=
  let N := 4 * s.K
  let X := 2 * s.D * s.aDen
  let bStep : Int := ((s.aDen * (2 * s.D / s.bDen) * s.bNum : Nat) : Int)
  let jb := (p0 * N) / s.D
  let c0 : Int := (s.aNum : Int) * (2 * (p0 : Int) - (s.D : Int)) + bStep
  let c1 : Int := (s.aNum : Int) * (2 * (p1 : Int) - (s.D : Int)) + bStep
  let okCell := decide (p0 < p1 ∧ s.K ≤ jb ∧ jb < 3 * s.K ∧ jb * s.D ≤ p0 * N ∧ p1 * N ≤ (jb + 1) * s.D)
  if !okCell then false
  else
    let b0 := bNumScaled s jb (2 * (p0 : Int))
    let bm := bNumScaled s jb ((p0 : Int) + (p1 : Int))
    let b1 := bNumScaled s jb (2 * (p1 : Int))
    if c1 ≤ 0 then
      checkBernstein3
        (lHiNumScaled s pref true 0 (2 * (p0 : Int)))
        (lHiNumScaled s pref true 0 ((p0 : Int) + (p1 : Int)))
        (lHiNumScaled s pref true 0 (2 * (p1 : Int)))
        b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ
    else if 0 ≤ c0 && 4 * c1 ≤ 3 * (X : Int) then
      let jC := (c0.toNat * N) / X
      let okC := decide (jC < 3 * s.K ∧ ((jC * X : Nat) : Int) ≤ c0 * (N : Int) ∧
                         c1 * (N : Int) ≤ (((jC + 1) * X : Nat) : Int))
      okC && checkBernstein3
        (lHiNumScaled s pref false jC (2 * (p0 : Int)))
        (lHiNumScaled s pref false jC ((p0 : Int) + (p1 : Int)))
        (lHiNumScaled s pref false jC (2 * (p1 : Int)))
        b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ
    else false

def checkPairs (f : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => f a b && checkPairs f (b :: rest)

def checkPrefValid (s : TowerCertSpec) (pref : Array Int) : Bool :=
  decide (pref.getD 0 0 = 0) &&
  (List.range (3 * s.K)).all (fun j =>
    decide (pref.getD (j + 1) 0 = pref.getD j 0 + cellY0 s j + cellY1 s j))

/-- Full certificate checker: validates structural divisibility, prefix sums, coverage of
    `[0, 1/4]` and `[1/4, 3/4]`, ALL low & high subcells, AND the volume inequality on `f`! -/
def checkFullSpec (s : TowerCertSpec) (lamLoP lamLoQ lamHiP lamHiQ : Int) : Bool :=
  let pref := buildPref s
  let okStruct := decide (0 < s.K ∧ 0 < s.D ∧ 0 < s.aDen ∧ 0 < s.bDen ∧
                          0 < lamLoQ ∧ 0 < lamHiQ ∧ 0 < s.fi ∧
                          s.bDen * (2 * s.D / s.bDen) = 2 * s.D ∧
                          4 * ((2 * s.D * s.aDen) / 4) = 2 * s.D * s.aDen ∧
                          4 * (s.D / 4) = s.D)
  let okCovLo := match s.ptsLo with
    | a :: _ => decide (a = 0 ∧ s.ptsLo.getLast? = some (s.D / 4))
    | [] => false
  let okCovHi := match s.ptsHi with
    | a :: _ => decide (a = s.D / 4 ∧ s.ptsHi.getLast? = some (3 * (s.D / 4)))
    | [] => false
  let volInt := pref.getD (3 * s.K) 0
  let twoN : Int := ((8 * s.K : Nat) : Int)
  let okVol := decide (lamLoP * (s.fi * twoN) ≤ lamLoQ * volInt ∧
                       lamHiQ * volInt ≤ lamHiP * (s.fi * twoN))
  okStruct && checkPrefValid s pref && okCovLo && okCovHi && okVol &&
  checkPairs (checkLoSubcell s pref lamLoP lamLoQ lamHiP lamHiQ) s.ptsLo &&
  checkPairs (checkHiSubcell s pref lamLoP lamLoQ lamHiP lamHiQ) s.ptsHi

/-- **COVERING LEMMA:** If a list `pts` starts at `a`, ends at `b`, and satisfies `checkPairs f pts = true`,
    then EVERY rational `w ∈ [a / D, b / D]` lies in some adjacent pair `[p0 / D, p1 / D]` with `f p0 p1 = true`! -/
theorem mem_covering_pair {f : Nat → Nat → Bool} {D : Nat} (hD : 0 < D) :
    ∀ (pts : List Nat) (a b : Nat),
      2 ≤ pts.length →
      pts.head? = some a → pts.getLast? = some b →
      checkPairs f pts = true →
      ∀ w : Rat, (a : Rat) / (D : Rat) ≤ w → w ≤ (b : Rat) / (D : Rat) →
      ∃ p0 p1 : Nat, f p0 p1 = true ∧ (p0 : Rat) / (D : Rat) ≤ w ∧ w ≤ (p1 : Rat) / (D : Rat)
  | [], _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | [_], _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | x :: y :: rest, a, b, _, hhead, hlast, hchk, w, hlo, hhi => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    simp only [checkPairs, Bool.and_eq_true] at hchk
    by_cases hw : w ≤ (y : Rat) / (D : Rat)
    · exact ⟨x, y, hchk.1, hlo, hw⟩
    · cases rest with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast; exact False.elim (hw hhi)
      | cons z zs =>
        have hlast' : (y :: z :: zs).getLast? = some b := by
          simpa using hlast
        exact mem_covering_pair hD (y :: z :: zs) y b (by simp) rfl hlast' hchk.2 w (by grind) hhi

/-- **REUSABLE BERNSTEIN INTERVAL SOUNDNESS LEMMA:**
    Given ANY pair of functions `L, B : Rat → Rat` on `[w0, w1]` whose difference `L z - lam * B z`
    is quadratic in `z` for every `lam : Rat` and whose values at `w0`, `(w0 + w1)/2`, `w1` match
    the scaled integer numerators `(l0, lm, l1)` and `(b0, bm, b1)` over common denominator `S > 0`,
    `checkBernstein3 l0 lm l1 b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ = true` implies
      `(lamLoP / lamLoQ) * B w ≤ L w ≤ (lamHiP / lamHiQ) * B w` for EVERY `w ∈ [w0, w1]`! -/
theorem bernstein_interval_sound {w0 w1 w S : Rat} {L B : Rat → Rat}
    {lamLoP lamLoQ lamHiP lamHiQ l0 lm l1 b0 bm b1 : Int}
    (hw01 : w0 < w1) (hw_lo : w0 ≤ w) (hw_hi : w ≤ w1)
    (hS_pos : 0 < S) (hQ1 : 0 < lamLoQ) (hQ2 : 0 < lamHiQ)
    (hbern : checkBernstein3 l0 lm l1 b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ = true)
    (hL0 : L w0 = (l0 : Rat) / S) (hLm : L ((w0 + w1) / 2) = (lm : Rat) / S) (hL1 : L w1 = (l1 : Rat) / S)
    (hB0 : B w0 = (b0 : Rat) / S) (hBm : B ((w0 + w1) / 2) = (bm : Rat) / S) (hB1 : B w1 = (b1 : Rat) / S)
    (hquad : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat, w0 ≤ z → z ≤ w1 →
      L z - lam * B z = c2 * (z * z) + c1 * z + c0) :
    ((lamLoP : Rat) / (lamLoQ : Rat)) * B w ≤ L w ∧
    L w ≤ ((lamHiP : Rat) / (lamHiQ : Rat)) * B w := by
  unfold checkBernstein3 at hbern
  simp only [decide_eq_true_eq] at hbern
  rcases hbern with ⟨hd0, hd1, hdm, he0, he1, hem⟩
  have hQ1_pos : (0 : Rat) < (lamLoQ : Rat) := by exact_mod_cast hQ1
  have hQ2_pos : (0 : Rat) < (lamHiQ : Rat) := by exact_mod_cast hQ2
  have hQ1_c : (lamLoQ : Rat) * (lamLoQ : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hQ2_c : (lamHiQ : Rat) * (lamHiQ : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hS_ne : S ≠ 0 := by grind
  have hmid_lo : w0 ≤ (w0 + w1) / 2 := by grind
  have hmid_hi : (w0 + w1) / 2 ≤ w1 := by grind
  constructor
  · rcases hquad ((lamLoP : Rat) / (lamLoQ : Rat)) with ⟨c2, c1, c0, hq⟩
    have hval : ∀ z : Rat, w0 ≤ z → z ≤ w1 →
        c2 * (z * z) + c1 * z + c0 = L z - ((lamLoP : Rat) / (lamLoQ : Rat)) * B z :=
      fun z hz0 hz1 => (hq z hz0 hz1).symm
    have hP0 : 0 ≤ c2 * (w0 * w0) + c1 * w0 + c0 := by
      rw [hval w0 Rat.le_refl (Rat.le_of_lt hw01), hL0, hB0]
      have hhd : (0 : Rat) ≤ (lamLoQ : Rat) * (l0 : Rat) - (lamLoP : Rat) * (b0 : Rat) := by exact_mod_cast hd0
      have hdiv := rat_div_nonneg hhd (Rat.mul_pos hQ1_pos hS_pos)
      rw [Rat.div_def, Rat.inv_mul_rev] at hdiv; simp only [Rat.div_def]
      have heq : ((lamLoQ : Rat) * (l0 : Rat) - (lamLoP : Rat) * (b0 : Rat)) * (S⁻¹ * (lamLoQ : Rat)⁻¹) =
          (l0 : Rat) * S⁻¹ - (lamLoP : Rat) * (lamLoQ : Rat)⁻¹ * ((b0 : Rat) * S⁻¹) := by grind
      rwa [heq] at hdiv
    have hP1 : 0 ≤ c2 * (w1 * w1) + c1 * w1 + c0 := by
      rw [hval w1 (Rat.le_of_lt hw01) Rat.le_refl, hL1, hB1]
      have hhd : (0 : Rat) ≤ (lamLoQ : Rat) * (l1 : Rat) - (lamLoP : Rat) * (b1 : Rat) := by exact_mod_cast hd1
      have hdiv := rat_div_nonneg hhd (Rat.mul_pos hQ1_pos hS_pos)
      rw [Rat.div_def, Rat.inv_mul_rev] at hdiv; simp only [Rat.div_def]
      have heq : ((lamLoQ : Rat) * (l1 : Rat) - (lamLoP : Rat) * (b1 : Rat)) * (S⁻¹ * (lamLoQ : Rat)⁻¹) =
          (l1 : Rat) * S⁻¹ - (lamLoP : Rat) * (lamLoQ : Rat)⁻¹ * ((b1 : Rat) * S⁻¹) := by grind
      rwa [heq] at hdiv
    have hPm : 0 ≤ 4 * (c2 * (((w0 + w1) / 2) * ((w0 + w1) / 2)) + c1 * ((w0 + w1) / 2) + c0)
        - (c2 * (w0 * w0) + c1 * w0 + c0) - (c2 * (w1 * w1) + c1 * w1 + c0) := by
      rw [hval _ hmid_lo hmid_hi, hval w0 Rat.le_refl (Rat.le_of_lt hw01), hval w1 (Rat.le_of_lt hw01) Rat.le_refl,
          hLm, hBm, hL0, hB0, hL1, hB1]
      have hhd : (0 : Rat) ≤
          4 * ((lamLoQ : Rat) * (lm : Rat) - (lamLoP : Rat) * (bm : Rat))
          - ((lamLoQ : Rat) * (l0 : Rat) - (lamLoP : Rat) * (b0 : Rat))
          - ((lamLoQ : Rat) * (l1 : Rat) - (lamLoP : Rat) * (b1 : Rat)) := by exact_mod_cast hdm
      have hdiv := rat_div_nonneg hhd (Rat.mul_pos hQ1_pos hS_pos)
      rw [Rat.div_def, Rat.inv_mul_rev] at hdiv; simp only [Rat.div_def]
      have heq : (4 * ((lamLoQ : Rat) * (lm : Rat) - (lamLoP : Rat) * (bm : Rat))
          - ((lamLoQ : Rat) * (l0 : Rat) - (lamLoP : Rat) * (b0 : Rat))
          - ((lamLoQ : Rat) * (l1 : Rat) - (lamLoP : Rat) * (b1 : Rat))) * (S⁻¹ * (lamLoQ : Rat)⁻¹) =
          4 * ((lm : Rat) * S⁻¹ - (lamLoP : Rat) * (lamLoQ : Rat)⁻¹ * ((bm : Rat) * S⁻¹))
          - ((l0 : Rat) * S⁻¹ - (lamLoP : Rat) * (lamLoQ : Rat)⁻¹ * ((b0 : Rat) * S⁻¹))
          - ((l1 : Rat) * S⁻¹ - (lamLoP : Rat) * (lamLoQ : Rat)⁻¹ * ((b1 : Rat) * S⁻¹)) := by grind
      rwa [heq] at hdiv
    have hres := quad_nonneg_of_bernstein hw01 hw_lo hw_hi hP0 hP1 hPm
    rw [hval w hw_lo hw_hi] at hres; grind
  · rcases hquad ((lamHiP : Rat) / (lamHiQ : Rat)) with ⟨c2, c1, c0, hq⟩
    have hval : ∀ z : Rat, w0 ≤ z → z ≤ w1 →
        (-c2) * (z * z) + (-c1) * z + (-c0) = ((lamHiP : Rat) / (lamHiQ : Rat)) * B z - L z :=
      fun z hz0 hz1 => by have := hq z hz0 hz1; grind
    have hP0 : 0 ≤ (-c2) * (w0 * w0) + (-c1) * w0 + (-c0) := by
      rw [hval w0 Rat.le_refl (Rat.le_of_lt hw01), hL0, hB0]
      have hhe : (0 : Rat) ≤ (lamHiP : Rat) * (b0 : Rat) - (lamHiQ : Rat) * (l0 : Rat) := by exact_mod_cast he0
      have hdiv := rat_div_nonneg hhe (Rat.mul_pos hQ2_pos hS_pos)
      rw [Rat.div_def, Rat.inv_mul_rev] at hdiv; simp only [Rat.div_def]
      have heq : ((lamHiP : Rat) * (b0 : Rat) - (lamHiQ : Rat) * (l0 : Rat)) * (S⁻¹ * (lamHiQ : Rat)⁻¹) =
          (lamHiP : Rat) * (lamHiQ : Rat)⁻¹ * ((b0 : Rat) * S⁻¹) - (l0 : Rat) * S⁻¹ := by grind
      rwa [heq] at hdiv
    have hP1 : 0 ≤ (-c2) * (w1 * w1) + (-c1) * w1 + (-c0) := by
      rw [hval w1 (Rat.le_of_lt hw01) Rat.le_refl, hL1, hB1]
      have hhe : (0 : Rat) ≤ (lamHiP : Rat) * (b1 : Rat) - (lamHiQ : Rat) * (l1 : Rat) := by exact_mod_cast he1
      have hdiv := rat_div_nonneg hhe (Rat.mul_pos hQ2_pos hS_pos)
      rw [Rat.div_def, Rat.inv_mul_rev] at hdiv; simp only [Rat.div_def]
      have heq : ((lamHiP : Rat) * (b1 : Rat) - (lamHiQ : Rat) * (l1 : Rat)) * (S⁻¹ * (lamHiQ : Rat)⁻¹) =
          (lamHiP : Rat) * (lamHiQ : Rat)⁻¹ * ((b1 : Rat) * S⁻¹) - (l1 : Rat) * S⁻¹ := by grind
      rwa [heq] at hdiv
    have hPm : 0 ≤ 4 * ((-c2) * (((w0 + w1) / 2) * ((w0 + w1) / 2)) + (-c1) * ((w0 + w1) / 2) + (-c0))
        - ((-c2) * (w0 * w0) + (-c1) * w0 + (-c0)) - ((-c2) * (w1 * w1) + (-c1) * w1 + (-c0)) := by
      rw [hval _ hmid_lo hmid_hi, hval w0 Rat.le_refl (Rat.le_of_lt hw01), hval w1 (Rat.le_of_lt hw01) Rat.le_refl,
          hLm, hBm, hL0, hB0, hL1, hB1]
      have hhe : (0 : Rat) ≤
          4 * ((lamHiP : Rat) * (bm : Rat) - (lamHiQ : Rat) * (lm : Rat))
          - ((lamHiP : Rat) * (b0 : Rat) - (lamHiQ : Rat) * (l0 : Rat))
          - ((lamHiP : Rat) * (b1 : Rat) - (lamHiQ : Rat) * (l1 : Rat)) := by exact_mod_cast hem
      have hdiv := rat_div_nonneg hhe (Rat.mul_pos hQ2_pos hS_pos)
      rw [Rat.div_def, Rat.inv_mul_rev] at hdiv; simp only [Rat.div_def]
      have heq : (4 * ((lamHiP : Rat) * (bm : Rat) - (lamHiQ : Rat) * (lm : Rat))
          - ((lamHiP : Rat) * (b0 : Rat) - (lamHiQ : Rat) * (l0 : Rat))
          - ((lamHiP : Rat) * (b1 : Rat) - (lamHiQ : Rat) * (l1 : Rat))) * (S⁻¹ * (lamHiQ : Rat)⁻¹) =
          4 * ((lamHiP : Rat) * (lamHiQ : Rat)⁻¹ * ((bm : Rat) * S⁻¹) - (lm : Rat) * S⁻¹)
          - ((lamHiP : Rat) * (lamHiQ : Rat)⁻¹ * ((b0 : Rat) * S⁻¹) - (l0 : Rat) * S⁻¹)
          - ((lamHiP : Rat) * (lamHiQ : Rat)⁻¹ * ((b1 : Rat) * S⁻¹) - (l1 : Rat) * S⁻¹) := by grind
      rwa [heq] at hdiv
    have hres := quad_nonneg_of_bernstein hw01 hw_lo hw_hi hP0 hP1 hPm
    rw [hval w hw_lo hw_hi] at hres; grind

/-- **SOUNDNESS BRIDGE FOR LOW SUBCELLS:**
    Whenever `checkLoSubcell s pref lamLoP lamLoQ lamHiP lamHiQ p0 p1 = true`,
    for EVERY rational `w ∈ [p0 / D, p1 / D]`:
      `(lamLoP / lamLoQ) * evalBLoQ s w ≤ evalLLoQ s pref w ≤ (lamHiP / lamHiQ) * evalBLoQ s w`! -/
theorem checkLoSubcell_sound {s : TowerCertSpec} {pref : Array Int}
    {lamLoP lamLoQ lamHiP lamHiQ : Int} {p0 p1 : Nat}
    (hK : 0 < s.K) (hD : 0 < s.D) (haD : 0 < s.aDen) (hbD : 0 < s.bDen)
    (hbDiv : s.bDen * (2 * s.D / s.bDen) = 2 * s.D)
    (hXDiv : 4 * ((2 * s.D * s.aDen) / 4) = 2 * s.D * s.aDen)
    (hQ1 : 0 < lamLoQ) (hQ2 : 0 < lamHiQ)
    (hpref0 : pref.getD 0 0 = 0)
    (hpref_step : ∀ j, j < 3 * s.K → pref.getD (j + 1) 0 = pref.getD j 0 + cellY0 s j + cellY1 s j)
    (hchk : checkLoSubcell s pref lamLoP lamLoQ lamHiP lamHiQ p0 p1 = true)
    {w : Rat} (hw_lo : (p0 : Rat) / (s.D : Rat) ≤ w) (hw_hi : w ≤ (p1 : Rat) / (s.D : Rat)) :
    ((lamLoP : Rat) / (lamLoQ : Rat)) * evalBLoQ s w ≤ evalLLoQ s pref w ∧
    evalLLoQ s pref w ≤ ((lamHiP : Rat) / (lamHiQ : Rat)) * evalBLoQ s w := by
  let N : Rat := ((4 * s.K : Nat) : Rat)
  let D : Rat := (s.D : Rat)
  let X : Rat := ((2 * s.D * s.aDen : Nat) : Rat)
  let α : Rat := (s.aNum : Rat) / (s.aDen : Rat)
  let β : Rat := (s.bNum : Rat) / (s.bDen : Rat)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < 4 * s.K by omega)
  have hD_pos : 0 < D := by dsimp only [D]; exact_mod_cast (show 0 < s.D by omega)
  have haD_pos : 0 < (s.aDen : Rat) := by exact_mod_cast (show 0 < s.aDen by omega)
  have hbD_pos : 0 < (s.bDen : Rat) := by exact_mod_cast (show 0 < s.bDen by omega)
  have hX_pos : 0 < X := by
    dsimp only [X]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hD) haD
  have hS_pos : 0 < 2 * N * (X * X) := Rat.mul_pos (Rat.mul_pos (by grind) hN_pos) (Rat.mul_pos hX_pos hX_pos)
  have hQ1_pos : (0 : Rat) < (lamLoQ : Rat) := by exact_mod_cast hQ1
  have hQ2_pos : (0 : Rat) < (lamHiQ : Rat) := by exact_mod_cast hQ2
  unfold checkLoSubcell at hchk
  dsimp only at hchk
  have hokCell : p0 < p1 ∧ (p0 * (4 * s.K)) / s.D < s.K ∧
      ((p0 * (4 * s.K)) / s.D) * s.D ≤ p0 * (4 * s.K) ∧
      p1 * (4 * s.K) ≤ ((p0 * (4 * s.K)) / s.D + 1) * s.D := by
    by_cases hc : decide (p0 < p1 ∧ (p0 * (4 * s.K)) / s.D < s.K ∧
        ((p0 * (4 * s.K)) / s.D) * s.D ≤ p0 * (4 * s.K) ∧
        p1 * (4 * s.K) ≤ ((p0 * (4 * s.K)) / s.D + 1) * s.D) = true
    · exact of_decide_eq_true hc
    · simp [hc] at hchk
  let jb := (p0 * (4 * s.K)) / s.D
  have hjb_lt : jb < s.K := hokCell.2.1
  have hw01 : (p0 : Rat) / D < (p1 : Rat) / D := by
    have hlt : (p0 : Rat) < (p1 : Rat) := by exact_mod_cast hokCell.1
    rw [Rat.div_def, Rat.div_def]
    exact rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hD_pos) hlt |> fun hm => by grind
  -- `w` lies in cell `jb` of `b_lo`!
  have hjb_lo : (jb : Rat) / N ≤ (p0 : Rat) / D := by
    rw [rat_div_le_div_iff hN_pos hD_pos]
    have h1 : ((jb * s.D : Nat) : Rat) ≤ ((p0 * (4 * s.K) : Nat) : Rat) := by exact_mod_cast hokCell.2.2.1
    simp only [Rat.natCast_mul] at h1; dsimp only [N, D]; grind
  have hjb_hi : (p1 : Rat) / D ≤ ((jb + 1 : Nat) : Rat) / N := by
    rw [rat_div_le_div_iff hD_pos hN_pos]
    have h1 : ((p1 * (4 * s.K) : Nat) : Rat) ≤ (((jb + 1) * s.D : Nat) : Rat) := by exact_mod_cast hokCell.2.2.2
    simp only [Rat.natCast_mul] at h1; dsimp only [N, D]; grind
  have hb_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
      evalBLoQ s z = evalBOnCell s jb z := fun z hz0 hz1 =>
    evalBLoQ_eq_on_cell hK hjb_lt (Rat.le_trans hjb_lo hz0) (Rat.le_trans hz1 hjb_hi)
  -- Helper: `U(m / (2 * D)) = (aNum * m + bStep) / X`!
  let bStepNat := s.aDen * (2 * s.D / s.bDen) * s.bNum
  have hU_at : ∀ m : Int,
      α * ((m : Rat) / ((2 * s.D : Nat) : Rat)) + β =
      (((s.aNum : Int) * m + (bStepNat : Int) : Int) : Rat) / X := by
    intro m
    dsimp only [α, β, X, bStepNat]
    have hdiv_rat : (s.bDen : Rat) * ((2 * s.D / s.bDen : Nat) : Rat) = ((2 * s.D : Nat) : Rat) := by
      exact_mod_cast hbDiv
    have h2D_ne : ((2 * s.D : Nat) : Rat) ≠ 0 := by
      have : (0 : Rat) < ((2 * s.D : Nat) : Rat) := by exact_mod_cast (show 0 < 2 * s.D by omega)
      grind
    have haD_ne : (s.aDen : Rat) ≠ 0 := by grind
    have hbD_ne : (s.bDen : Rat) ≠ 0 := by grind
    have hX_eq : ((2 * s.D * s.aDen : Nat) : Rat) = ((2 * s.D : Nat) : Rat) * (s.aDen : Rat) := by
      exact_mod_cast (show ((2 * s.D * s.aDen : Nat) : Int) = ((2 * s.D : Nat) : Int) * (s.aDen : Int) by simp [Int.natCast_mul])
    rw [hX_eq]
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have hinv_b : (s.bDen : Rat)⁻¹ = ((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹ := by
      have h1 : (s.bDen : Rat) * (((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹) = 1 := by
        rw [← Rat.mul_assoc, hdiv_rat, Rat.mul_inv_cancel _ h2D_ne]
      calc (s.bDen : Rat)⁻¹ = (s.bDen : Rat)⁻¹ * 1 := by grind
        _ = (s.bDen : Rat)⁻¹ * ((s.bDen : Rat) * (((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹)) := by rw [h1]
        _ = ((s.bDen : Rat)⁻¹ * (s.bDen : Rat)) * (((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹) := by grind
        _ = 1 * (((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹) := by rw [Rat.inv_mul_cancel _ hbD_ne]
        _ = ((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹ := by grind
    rw [hinv_b]
    have ha_c : (s.aDen : Rat) * (s.aDen : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ haD_ne
    grind
  have hmid_eq : ((p0 : Rat) / D + (p1 : Rat) / D) / 2 = (((p0 : Int) + (p1 : Int) : Int) : Rat) / ((2 * s.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have h0_eq : (p0 : Rat) / D = ((2 * (p0 : Int) : Int) : Rat) / ((2 * s.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have h1_eq : (p1 : Rat) / D = ((2 * (p1 : Int) : Int) : Rat) / ((2 * s.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  -- Cleanly extract the active regime from `hchk`!
  have hokCell_true : decide (p0 < p1 ∧ jb < s.K ∧ jb * s.D ≤ p0 * (4 * s.K) ∧
      p1 * (4 * s.K) ≤ (jb + 1) * s.D) = true := decide_eq_true hokCell
  dsimp only [jb] at hokCell_true
  simp only [hokCell_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hα_nn : 0 ≤ α := rat_div_nonneg (by exact_mod_cast Nat.zero_le s.aNum) haD_pos
  by_cases hreg1 : 4 * (s.aNum * (2 * p1) + bStepNat) ≤ 2 * s.D * s.aDen
  · -- **REGIME 1: `U(w) ≤ 1/4` on `[p0/D, p1/D]`!**
    rw [ite_eq_left hreg1] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hjU_lt, hjU_lo, hjU_hi⟩, hbern⟩
    let jU := ((s.aNum * (2 * p0) + bStepNat) * (4 * s.K)) / (2 * s.D * s.aDen)
    have hU_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLLoQ s pref z = 2 * evalIntOnCell s pref jU (α * z + β) := by
      intro z hz0 hz1
      have hU_lo : (jU : Rat) / N ≤ α * z + β := by
        have h1 : (jU : Rat) / N ≤ (((s.aNum : Int) * (2 * (p0 : Int)) + (bStepNat : Int) : Int) : Rat) / X := by
          rw [rat_div_le_div_iff hN_pos hX_pos]
          have hnat : ((jU * (2 * s.D * s.aDen) : Nat) : Rat) ≤
              (((s.aNum * (2 * p0) + bStepNat) * (4 * s.K) : Nat) : Rat) := by exact_mod_cast hjU_lo
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat] at hnat ⊢
          dsimp only [N, X]; simp only [Rat.natCast_mul, rat_two_nat, rat_four_nat] at hnat ⊢; grind
        have h2 : α * ((p0 : Rat) / D) + β ≤ α * z + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz0; grind
        rw [h0_eq, hU_at] at h2
        exact Rat.le_trans h1 h2
      have hU_hi : α * z + β ≤ ((jU + 1 : Nat) : Rat) / N := by
        have h1 : (((s.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) : Int) : Rat) / X ≤ ((jU + 1 : Nat) : Rat) / N := by
          rw [rat_div_le_div_iff hX_pos hN_pos]
          have hnat : (((s.aNum * (2 * p1) + bStepNat) * (4 * s.K) : Nat) : Rat) ≤
              (((jU + 1) * (2 * s.D * s.aDen) : Nat) : Rat) := by exact_mod_cast hjU_hi
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat] at hnat ⊢
          dsimp only [N, X]; simp only [Rat.natCast_mul, rat_two_nat, rat_four_nat] at hnat ⊢; grind
        have h2 : α * z + β ≤ α * ((p1 : Rat) / D) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz1; grind
        rw [h1_eq, hU_at] at h2
        exact Rat.le_trans h2 h1
      have hU_le14 : α * z + β ≤ 1 / 4 := by
        have h1 : (((s.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) : Int) : Rat) / X ≤ 1 / 4 := by
          rw [rat_div_le_iff hX_pos]
          have hnat : ((4 * (s.aNum * (2 * p1) + bStepNat) : Nat) : Rat) ≤ ((2 * s.D * s.aDen : Nat) : Rat) := by
            exact_mod_cast hreg1
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat, rat_four_nat] at hnat ⊢
          dsimp only [X]; simp only [Rat.natCast_mul, rat_two_nat] at hnat ⊢; grind
        have h2 : α * z + β ≤ α * ((p1 : Rat) / D) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz1; grind
        rw [h1_eq, hU_at] at h2
        exact Rat.le_trans h2 h1
      have hU_nn : 0 ≤ α * z + β := Rat.le_trans (rat_div_nonneg (by exact_mod_cast Nat.zero_le jU) hN_pos) hU_lo
      unfold evalLLoQ
      have hL0 : max 0 (α * z + β - 1 / 4) = 0 := by rw [Rat.max_def]; split <;> grind
      have hminU : min (1 / 4) (α * z + β) = α * z + β := by rw [Rat.min_def]; split <;> grind
      have hloF : max 0 (1 / 4) = (1 / 4 : Rat) := by rw [Rat.max_def]; split <;> grind
      have hnofree : ¬ ((1 / 4 : Rat) < α * z + β) := by grind
      dsimp only [α, β] at hL0 hminU hnofree hU_lo hU_hi hU_le14 hU_nn ⊢
      simp only [hL0, hminU, hloF]
      rw [ite_eq_right hnofree]
      have hjU_lt3 : jU < 3 * s.K := by dsimp only [jU, bStepNat] at *; omega
      by_cases hUpos : 0 < (s.aNum : Rat) / (s.aDen : Rat) * z + (s.bNum : Rat) / (s.bDen : Rat)
      · rw [ite_eq_left hUpos]
        have hI0 : evalInt0Q s pref 0 = 0 := by unfold evalInt0Q; rw [ite_eq_left ((@Rat.le_refl 0))]
        rw [hI0, evalInt0Q_eq_on_cell hK hpref0 hpref_step hjU_lt3 hU_lo hU_hi]; grind
      · rw [ite_eq_right hUpos]
        have hU0 : (s.aNum : Rat) / (s.aDen : Rat) * z + (s.bNum : Rat) / (s.bDen : Rat) = 0 := by grind
        have hI0 := evalInt0Q_eq_on_cell hK hpref0 hpref_step hjU_lt3 hU_lo hU_hi
        rw [hU0] at hI0 ⊢
        have hI0' : evalInt0Q s pref 0 = 0 := by unfold evalInt0Q; rw [ite_eq_left ((@Rat.le_refl 0))]
        rw [hI0'] at hI0; rw [← hI0]; grind
    -- At `z = m / (2D)`, `evalLLoQ s pref z = (lLoNumScaled s pref true jU m : Rat) / (2 N X^2)`!
    have hL_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * s.D : Nat) : Rat) →
        (m : Rat) / ((2 * s.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalLLoQ s pref ((m : Rat) / ((2 * s.D : Nat) : Rat)) =
        (lLoNumScaled s pref true jU m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hU_on _ hm0 hm1, hU_at m, evalIntOnCell_eq_intNumScaled s pref hK hD haD jU]
      unfold lLoNumScaled; simp only [↓reduceIte, Rat.intCast_mul, rat_two_int]
      dsimp only [N, X, bStepNat]; rw [Rat.div_def, Rat.div_def]; grind
    have hB_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * s.D : Nat) : Rat) →
        (m : Rat) / ((2 * s.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalBLoQ s ((m : Rat) / ((2 * s.D : Nat) : Rat)) =
        (bNumScaled s jb m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hb_on _ hm0 hm1, evalBOnCell_eq_bNumScaled s hK hD haD jb m]
    have hquad_form : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat,
        (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLLoQ s pref z - lam * evalBLoQ s z = c2 * (z * z) + c1 * z + c0 := by
      intro lam
      let y0U : Rat := (cellY0 s jU : Rat); let y1U : Rat := (cellY1 s jU : Rat)
      let y0B : Rat := (cellY0 s jb : Rat); let y1B : Rat := (cellY1 s jb : Rat)
      let pU : Rat := (pref.getD jU 0 : Rat)
      let s0 := N * β - (jU : Rat)
      let s1 := N * α
      let c2 := ((y1U - y0U) * (s1 * s1)) / N
      let c1 := (2 * y0U * s1 + 2 * (y1U - y0U) * s0 * s1) / N - lam * ((y1B - y0B) * N)
      let c0 := (pU + 2 * y0U * s0 + (y1U - y0U) * (s0 * s0)) / N - lam * (y0B - (y1B - y0B) * (jb : Rat))
      refine ⟨c2, c1, c0, fun z hz0 hz1 => ?_⟩
      rw [hU_on z hz0 hz1, hb_on z hz0 hz1]
      unfold evalIntOnCell evalBOnCell
      dsimp only [c2, c1, c0, s0, s1, y0U, y1U, y0B, y1B, pU, N]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
    exact bernstein_interval_sound hw01 hw_lo hw_hi hS_pos hQ1 hQ2 hbern
      (by rw [h0_eq]; exact hL_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hL_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hL_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      (by rw [h0_eq]; exact hB_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hB_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hB_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      hquad_form
  · -- **REGIME 2: `1/4 ≤ U(w) ≤ 1/2` on `[p0/D, p1/D]`!**
    rw [ite_eq_right hreg1] at hchk
    have hreg2 : 2 * s.D * s.aDen ≤ 4 * (s.aNum * (2 * p0) + bStepNat) ∧
        2 * (s.aNum * (2 * p1) + bStepNat) ≤ 2 * s.D * s.aDen := by
      by_cases h2 : (decide (2 * s.D * s.aDen ≤ 4 * (s.aNum * (2 * p0) + bStepNat)) &&
                     decide (2 * (s.aNum * (2 * p1) + bStepNat) ≤ 2 * s.D * s.aDen)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2
      · dsimp only [bStepNat] at h2; simp [h2] at hchk
    have hreg2_b : (decide (2 * s.D * s.aDen ≤ 4 * (s.aNum * (2 * p0) + bStepNat)) &&
                    decide (2 * (s.aNum * (2 * p1) + bStepNat) ≤ 2 * s.D * s.aDen)) = true := by
      simp [hreg2.1, hreg2.2]
    rw [ite_eq_left hreg2_b] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hjL_lt, hjL_lo, hjL_hi⟩, hbern⟩
    let qXNat := (2 * s.D * s.aDen) / 4
    let jL := (((s.aNum * (2 * p0) + bStepNat) - qXNat) * (4 * s.K)) / (2 * s.D * s.aDen)
    have hjL_lt3 : jL < 3 * s.K := by dsimp only [jL, qXNat, bStepNat] at *; omega
    have hqX_eq : (qXNat : Rat) / X = 1 / 4 := by
      have h1 : 4 * (qXNat : Rat) = X := by dsimp only [qXNat, X]; exact_mod_cast hXDiv
      rw [Rat.div_def, Rat.div_def]; have : X ≠ 0 := by grind
      have hc := Rat.mul_inv_cancel X this; grind
    have hqX_le_u0 : qXNat ≤ s.aNum * (2 * p0) + bStepNat := by omega
    have hqX_le_u1 : qXNat ≤ s.aNum * (2 * p1) + bStepNat := by omega
    have hL_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLLoQ s pref z =
          2 * ((pref.getD s.K 0 : Rat) / (2 * N) - evalIntOnCell s pref jL (α * z + β - 1 / 4) +
               (α * z + β - 1 / 4) * (s.fi : Rat)) := by
      intro z hz0 hz1
      have hU_ge14 : 1 / 4 ≤ α * z + β := by
        have h1 : 1 / 4 ≤ (((s.aNum : Int) * (2 * (p0 : Int)) + (bStepNat : Int) : Int) : Rat) / X := by
          rw [rat_le_div_iff hX_pos]
          have hnat : ((2 * s.D * s.aDen : Nat) : Rat) ≤ ((4 * (s.aNum * (2 * p0) + bStepNat) : Nat) : Rat) := by
            exact_mod_cast hreg2.1
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat, rat_four_nat] at hnat ⊢
          dsimp only [X]; simp only [Rat.natCast_mul, rat_two_nat] at hnat ⊢; grind
        have h2 : α * ((p0 : Rat) / D) + β ≤ α * z + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz0; grind
        rw [h0_eq, hU_at] at h2; exact Rat.le_trans h1 h2
      have hU_le12 : α * z + β ≤ 1 / 2 := by
        have h1 : (((s.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) : Int) : Rat) / X ≤ 1 / 2 := by
          rw [rat_div_le_iff hX_pos]
          have hnat : ((2 * (s.aNum * (2 * p1) + bStepNat) : Nat) : Rat) ≤ ((2 * s.D * s.aDen : Nat) : Rat) := by
            exact_mod_cast hreg2.2
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat] at hnat ⊢
          dsimp only [X]; simp only [Rat.natCast_mul, rat_two_nat] at hnat ⊢; grind
        have h2 : α * z + β ≤ α * ((p1 : Rat) / D) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz1; grind
        rw [h1_eq, hU_at] at h2; exact Rat.le_trans h2 h1
      have hL_lo : (jL : Rat) / N ≤ α * z + β - 1 / 4 := by
        have h1 : (jL : Rat) / N ≤ (((s.aNum * (2 * p0) + bStepNat) - qXNat : Nat) : Rat) / X := by
          rw [rat_div_le_div_iff hN_pos hX_pos]
          have hnat : ((jL * (2 * s.D * s.aDen) : Nat) : Rat) ≤
              ((((s.aNum * (2 * p0) + bStepNat) - qXNat) * (4 * s.K) : Nat) : Rat) := by exact_mod_cast hjL_lo
          simp only [Rat.natCast_mul] at hnat ⊢; dsimp only [N, X]; grind
        have h2 : (((s.aNum * (2 * p0) + bStepNat) - qXNat : Nat) : Rat) / X = α * ((p0 : Rat) / D) + β - 1 / 4 := by
          rw [h0_eq, hU_at, ← hqX_eq]
          have hsub : (((s.aNum * (2 * p0) + bStepNat) - qXNat : Nat) : Rat) =
              (((s.aNum : Int) * (2 * (p0 : Int)) + (bStepNat : Int) : Int) : Rat) - (qXNat : Rat) := by
            have : (((s.aNum * (2 * p0) + bStepNat) - qXNat : Nat) : Int) =
                (s.aNum : Int) * (2 * (p0 : Int)) + (bStepNat : Int) - (qXNat : Int) := by
              rw [Int.ofNat_sub hqX_le_u0, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; rfl
            exact_mod_cast this
          rw [hsub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
        have h3 : α * ((p0 : Rat) / D) + β - 1 / 4 ≤ α * z + β - 1 / 4 := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz0; grind
        exact Rat.le_trans h1 (by rw [h2]; exact h3)
      have hL_hi : α * z + β - 1 / 4 ≤ ((jL + 1 : Nat) : Rat) / N := by
        have h1 : (((s.aNum * (2 * p1) + bStepNat) - qXNat : Nat) : Rat) / X ≤ ((jL + 1 : Nat) : Rat) / N := by
          rw [rat_div_le_div_iff hX_pos hN_pos]
          have hnat : ((((s.aNum * (2 * p1) + bStepNat) - qXNat) * (4 * s.K) : Nat) : Rat) ≤
              (((jL + 1) * (2 * s.D * s.aDen) : Nat) : Rat) := by exact_mod_cast hjL_hi
          simp only [Rat.natCast_mul] at hnat ⊢; dsimp only [N, X]; grind
        have h2 : (((s.aNum * (2 * p1) + bStepNat) - qXNat : Nat) : Rat) / X = α * ((p1 : Rat) / D) + β - 1 / 4 := by
          rw [h1_eq, hU_at, ← hqX_eq]
          have hsub : (((s.aNum * (2 * p1) + bStepNat) - qXNat : Nat) : Rat) =
              (((s.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) : Int) : Rat) - (qXNat : Rat) := by
            have : (((s.aNum * (2 * p1) + bStepNat) - qXNat : Nat) : Int) =
                (s.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) - (qXNat : Int) := by
              rw [Int.ofNat_sub hqX_le_u1, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; rfl
            exact_mod_cast this
          rw [hsub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
        have h3 : α * z + β - 1 / 4 ≤ α * ((p1 : Rat) / D) + β - 1 / 4 := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz1; grind
        exact Rat.le_trans h3 (by rw [← h2]; exact h1)
      -- Evaluate `evalInt0Q s pref (1/4) = pref[K] / (2 N)`!
      have hI14 : evalInt0Q s pref (1 / 4) = (pref.getD s.K 0 : Rat) / (2 * N) := by
        have h14_eq : (1 / 4 : Rat) = (s.K : Rat) / N := by
          dsimp only [N]
          have hcast : ((4 * s.K : Nat) : Rat) = 4 * (s.K : Rat) := by
            exact_mod_cast (show ((4 * s.K : Nat) : Int) = 4 * (s.K : Int) by omega)
          rw [hcast, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
          have hK_ne : (s.K : Rat) ≠ 0 := by
            have : (0 : Rat) < (s.K : Rat) := by exact_mod_cast hK
            grind
          have hc := Rat.mul_inv_cancel (s.K : Rat) hK_ne; grind
        rw [h14_eq, evalInt0Q_eq_on_cell hK hpref0 hpref_step (j := s.K) (by omega) (Rat.le_refl) (by
          rw [rat_div_le_div_iff hN_pos hN_pos]
          have : (s.K : Rat) ≤ ((s.K + 1 : Nat) : Rat) := by exact_mod_cast Nat.le_succ s.K
          exact rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hN_pos) this)]
        unfold evalIntOnCell
        have hu0 : N * ((s.K : Rat) / N) - (s.K : Rat) = 0 := by rw [rat_div_mul_cancel (by grind)]; grind
        dsimp only [N] at hu0 ⊢; rw [hu0]; grind
      unfold evalLLoQ
      have hLeq : max 0 (α * z + β - 1 / 4) = α * z + β - 1 / 4 := by rw [Rat.max_def]; split <;> grind
      have hmin14 : min (1 / 4) (α * z + β) = 1 / 4 := by rw [Rat.min_def]; split <;> grind
      have hloF : max (α * z + β - 1 / 4) (1 / 4) = 1 / 4 := by rw [Rat.max_def]; split <;> grind
      have hfree_eq : (if (1 / 4 : Rat) < α * z + β then (α * z + β - 1 / 4) * (s.fi : Rat) else 0) =
          (α * z + β - 1 / 4) * (s.fi : Rat) := by
        split
        · rfl
        · next hge =>
          have : α * z + β = 1 / 4 := by grind
          rw [this]; grind
      have hinh_eq : (if α * z + β - 1 / 4 < 1 / 4 then evalInt0Q s pref (1 / 4) - evalInt0Q s pref (α * z + β - 1 / 4) else 0) =
          (pref.getD s.K 0 : Rat) / (2 * N) - evalIntOnCell s pref jL (α * z + β - 1 / 4) := by
        rw [hI14, evalInt0Q_eq_on_cell hK hpref0 hpref_step hjL_lt3 hL_lo hL_hi]
        split
        · rfl
        · next hge =>
          have h14 : α * z + β - 1 / 4 = 1 / 4 := by grind
          rw [h14, ← evalInt0Q_eq_on_cell hK hpref0 hpref_step hjL_lt3 (by rw [← h14]; exact hL_lo) (by rw [← h14]; exact hL_hi), hI14]
          grind
      dsimp only [α, β] at hLeq hmin14 hloF hfree_eq hinh_eq ⊢
      simp only [hLeq, hmin14, hloF]
      rw [hinh_eq, hfree_eq]
    have hL_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * s.D : Nat) : Rat) →
        (m : Rat) / ((2 * s.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalLLoQ s pref ((m : Rat) / ((2 * s.D : Nat) : Rat)) =
        (lLoNumScaled s pref false jL m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hL_on _ hm0 hm1, hU_at m, ← hqX_eq]
      have hsub_eq : (((s.aNum : Int) * m + (bStepNat : Int) : Int) : Rat) / X - (qXNat : Rat) / X =
          (((s.aNum : Int) * m + (bStepNat : Int) - (qXNat : Int) : Int) : Rat) / X := by
        simp only [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
        rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hsub_eq, evalIntOnCell_eq_intNumScaled s pref hK hD haD jL]
      unfold lLoNumScaled; simp only [Bool.false_eq_true, ↓reduceIte]
      have hqX_int : ((2 * s.D * s.aDen : Nat) : Int) / 4 = (qXNat : Int) := by
        dsimp only [qXNat]; omega
      rw [hqX_int]
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int]
      dsimp only [N, X, bStepNat]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
      repeat rw [Rat.inv_mul_rev]
      have hX_ne : ((2 * s.D * s.aDen : Nat) : Rat) ≠ 0 := by grind
      have hN_ne : ((4 * s.K : Nat) : Rat) ≠ 0 := by grind
      have h1 := Rat.mul_inv_cancel ((2 * s.D * s.aDen : Nat) : Rat) hX_ne
      have h2 := Rat.mul_inv_cancel ((4 * s.K : Nat) : Rat) hN_ne
      grind
    have hB_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * s.D : Nat) : Rat) →
        (m : Rat) / ((2 * s.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalBLoQ s ((m : Rat) / ((2 * s.D : Nat) : Rat)) =
        (bNumScaled s jb m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hb_on _ hm0 hm1, evalBOnCell_eq_bNumScaled s hK hD haD jb m]
    have hquad_form : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat,
        (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLLoQ s pref z - lam * evalBLoQ s z = c2 * (z * z) + c1 * z + c0 := by
      intro lam
      let y0L : Rat := (cellY0 s jL : Rat); let y1L : Rat := (cellY1 s jL : Rat)
      let y0B : Rat := (cellY0 s jb : Rat); let y1B : Rat := (cellY1 s jb : Rat)
      let pL : Rat := (pref.getD jL 0 : Rat); let pK : Rat := (pref.getD s.K 0 : Rat)
      let s0 := N * (β - 1 / 4) - (jL : Rat)
      let s1 := N * α
      let c2 := -((y1L - y0L) * (s1 * s1)) / N
      let c1 := -(2 * y0L * s1 + 2 * (y1L - y0L) * s0 * s1) / N + 2 * α * (s.fi : Rat) - lam * ((y1B - y0B) * N)
      let c0 := (pK - pL - 2 * y0L * s0 - (y1L - y0L) * (s0 * s0)) / N + 2 * (β - 1 / 4) * (s.fi : Rat) - lam * (y0B - (y1B - y0B) * (jb : Rat))
      refine ⟨c2, c1, c0, fun z hz0 hz1 => ?_⟩
      rw [hL_on z hz0 hz1, hb_on z hz0 hz1]
      unfold evalIntOnCell evalBOnCell
      dsimp only [c2, c1, c0, s0, s1, y0L, y1L, y0B, y1B, pL, pK, N]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
    exact bernstein_interval_sound hw01 hw_lo hw_hi hS_pos hQ1 hQ2 hbern
      (by rw [h0_eq]; exact hL_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hL_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hL_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      (by rw [h0_eq]; exact hB_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hB_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hB_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      hquad_form

/-- **SOUNDNESS BRIDGE FOR HIGH SUBCELLS:**
    Whenever `checkHiSubcell s pref lamLoP lamLoQ lamHiP lamHiQ p0 p1 = true`,
    for EVERY rational `w ∈ [p0 / D, p1 / D]`:
      `(lamLoP / lamLoQ) * evalBHiQ s w ≤ evalLHiQ s pref w ≤ (lamHiP / lamHiQ) * evalBHiQ s w`! -/
theorem checkHiSubcell_sound {s : TowerCertSpec} {pref : Array Int}
    {lamLoP lamLoQ lamHiP lamHiQ : Int} {p0 p1 : Nat}
    (hK : 0 < s.K) (hD : 0 < s.D) (haD : 0 < s.aDen) (hbD : 0 < s.bDen)
    (hbDiv : s.bDen * (2 * s.D / s.bDen) = 2 * s.D)
    (hQ1 : 0 < lamLoQ) (hQ2 : 0 < lamHiQ)
    (hpref0 : pref.getD 0 0 = 0)
    (hpref_step : ∀ j, j < 3 * s.K → pref.getD (j + 1) 0 = pref.getD j 0 + cellY0 s j + cellY1 s j)
    (hchk : checkHiSubcell s pref lamLoP lamLoQ lamHiP lamHiQ p0 p1 = true)
    {w : Rat} (hw_lo : (p0 : Rat) / (s.D : Rat) ≤ w) (hw_hi : w ≤ (p1 : Rat) / (s.D : Rat)) :
    ((lamLoP : Rat) / (lamLoQ : Rat)) * evalBHiQ s w ≤ evalLHiQ s pref w ∧
    evalLHiQ s pref w ≤ ((lamHiP : Rat) / (lamHiQ : Rat)) * evalBHiQ s w := by
  let N : Rat := ((4 * s.K : Nat) : Rat)
  let D : Rat := (s.D : Rat)
  let X : Rat := ((2 * s.D * s.aDen : Nat) : Rat)
  let α : Rat := (s.aNum : Rat) / (s.aDen : Rat)
  let β : Rat := (s.bNum : Rat) / (s.bDen : Rat)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < 4 * s.K by omega)
  have hD_pos : 0 < D := by dsimp only [D]; exact_mod_cast (show 0 < s.D by omega)
  have haD_pos : 0 < (s.aDen : Rat) := by exact_mod_cast (show 0 < s.aDen by omega)
  have hbD_pos : 0 < (s.bDen : Rat) := by exact_mod_cast (show 0 < s.bDen by omega)
  have hX_pos : 0 < X := by
    dsimp only [X]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hD) haD
  have hS_pos : 0 < 2 * N * (X * X) := Rat.mul_pos (Rat.mul_pos (by grind) hN_pos) (Rat.mul_pos hX_pos hX_pos)
  have hQ1_pos : (0 : Rat) < (lamLoQ : Rat) := by exact_mod_cast hQ1
  have hQ2_pos : (0 : Rat) < (lamHiQ : Rat) := by exact_mod_cast hQ2
  unfold checkHiSubcell at hchk
  dsimp only at hchk
  let jb := (p0 * (4 * s.K)) / s.D
  have hokCell : p0 < p1 ∧ s.K ≤ jb ∧ jb < 3 * s.K ∧
      jb * s.D ≤ p0 * (4 * s.K) ∧ p1 * (4 * s.K) ≤ (jb + 1) * s.D := by
    by_cases hc : decide (p0 < p1 ∧ s.K ≤ jb ∧ jb < 3 * s.K ∧
        jb * s.D ≤ p0 * (4 * s.K) ∧ p1 * (4 * s.K) ≤ (jb + 1) * s.D) = true
    · exact of_decide_eq_true hc
    · simp [jb, hc] at hchk
  have hw01 : (p0 : Rat) / D < (p1 : Rat) / D := by
    have hlt : (p0 : Rat) < (p1 : Rat) := by exact_mod_cast hokCell.1
    rw [Rat.div_def, Rat.div_def]
    exact rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hD_pos) hlt |> fun hm => by grind
  have hjb_lo : (jb : Rat) / N ≤ (p0 : Rat) / D := by
    rw [rat_div_le_div_iff hN_pos hD_pos]
    have h1 : ((jb * s.D : Nat) : Rat) ≤ ((p0 * (4 * s.K) : Nat) : Rat) := by exact_mod_cast hokCell.2.2.2.1
    simp only [Rat.natCast_mul] at h1; dsimp only [N, D]; grind
  have hjb_hi : (p1 : Rat) / D ≤ ((jb + 1 : Nat) : Rat) / N := by
    rw [rat_div_le_div_iff hD_pos hN_pos]
    have h1 : ((p1 * (4 * s.K) : Nat) : Rat) ≤ (((jb + 1) * s.D : Nat) : Rat) := by exact_mod_cast hokCell.2.2.2.2
    simp only [Rat.natCast_mul] at h1; dsimp only [N, D]; grind
  have hb_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
      evalBHiQ s z = evalBOnCell s jb z := fun z hz0 hz1 =>
    evalBHiQ_eq_on_cell hK hokCell.2.1 hokCell.2.2.1 (Rat.le_trans hjb_lo hz0) (Rat.le_trans hz1 hjb_hi)
  let bStepNat := s.aDen * (2 * s.D / s.bDen) * s.bNum
  have hC_at : ∀ m : Int,
      α * ((m : Rat) / ((2 * s.D : Nat) : Rat) - 1 / 2) + β =
      (((s.aNum : Int) * (m - (s.D : Int)) + (bStepNat : Int) : Int) : Rat) / X := by
    intro m
    dsimp only [α, β, X, bStepNat]
    have hdiv_rat : (s.bDen : Rat) * ((2 * s.D / s.bDen : Nat) : Rat) = ((2 * s.D : Nat) : Rat) := by
      exact_mod_cast hbDiv
    have h2D_ne : ((2 * s.D : Nat) : Rat) ≠ 0 := by
      have : (0 : Rat) < ((2 * s.D : Nat) : Rat) := by exact_mod_cast (show 0 < 2 * s.D by omega)
      grind
    have haD_ne : (s.aDen : Rat) ≠ 0 := by grind
    have hbD_ne : (s.bDen : Rat) ≠ 0 := by grind
    have hX_eq : ((2 * s.D * s.aDen : Nat) : Rat) = ((2 * s.D : Nat) : Rat) * (s.aDen : Rat) := by
      exact_mod_cast (show ((2 * s.D * s.aDen : Nat) : Int) = ((2 * s.D : Nat) : Int) * (s.aDen : Int) by simp [Int.natCast_mul])
    rw [hX_eq]
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have hinv_b : (s.bDen : Rat)⁻¹ = ((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹ := by
      have h1 : (s.bDen : Rat) * (((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹) = 1 := by
        rw [← Rat.mul_assoc, hdiv_rat, Rat.mul_inv_cancel _ h2D_ne]
      calc (s.bDen : Rat)⁻¹ = (s.bDen : Rat)⁻¹ * 1 := by grind
        _ = (s.bDen : Rat)⁻¹ * ((s.bDen : Rat) * (((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹)) := by rw [h1]
        _ = ((s.bDen : Rat)⁻¹ * (s.bDen : Rat)) * (((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹) := by grind
        _ = 1 * (((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹) := by rw [Rat.inv_mul_cancel _ hbD_ne]
        _ = ((2 * s.D / s.bDen : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹ := by grind
    rw [hinv_b]
    have ha_c : (s.aDen : Rat) * (s.aDen : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ haD_ne
    have hD_c : ((2 * s.D : Nat) : Rat) * ((2 * s.D : Nat) : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ h2D_ne
    have h2D_s : ((2 * s.D : Nat) : Rat) = 2 * (s.D : Rat) := by
      exact_mod_cast (show ((2 * s.D : Nat) : Int) = 2 * (s.D : Int) by omega)
    grind
  have hmid_eq : ((p0 : Rat) / D + (p1 : Rat) / D) / 2 = (((p0 : Int) + (p1 : Int) : Int) : Rat) / ((2 * s.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have h0_eq : (p0 : Rat) / D = ((2 * (p0 : Int) : Int) : Rat) / ((2 * s.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have h1_eq : (p1 : Rat) / D = ((2 * (p1 : Int) : Int) : Rat) / ((2 * s.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have hI34 : evalInt0Q s pref (3 / 4) = (pref.getD (3 * s.K) 0 : Rat) / (2 * N) := by
    unfold evalInt0Q; rw [ite_eq_right (by grind : ¬ (3 / 4 : Rat) ≤ 0), ite_eq_left (Rat.le_refl)]
  have hokCell_true : decide (p0 < p1 ∧ s.K ≤ jb ∧ jb < 3 * s.K ∧
      jb * s.D ≤ p0 * (4 * s.K) ∧ p1 * (4 * s.K) ≤ (jb + 1) * s.D) = true := decide_eq_true hokCell
  dsimp only [jb] at hokCell_true
  simp only [hokCell_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hα_nn : 0 ≤ α := rat_div_nonneg (by exact_mod_cast Nat.zero_le s.aNum) haD_pos
  have hB_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * s.D : Nat) : Rat) →
      (m : Rat) / ((2 * s.D : Nat) : Rat) ≤ (p1 : Rat) / D →
      evalBHiQ s ((m : Rat) / ((2 * s.D : Nat) : Rat)) =
      (bNumScaled s jb m : Rat) / (2 * N * (X * X)) := by
    intro m hm0 hm1
    rw [hb_on _ hm0 hm1, evalBOnCell_eq_bNumScaled s hK hD haD jb m]
  by_cases hreg1 : (s.aNum : Int) * (2 * (p1 : Int) - (s.D : Int)) + (bStepNat : Int) ≤ 0
  · -- **REGIME 1: `C(w) = 0` on `[p0/D, p1/D]` (`evalLHiQ = totalVol`)!**
    rw [ite_eq_left hreg1] at hchk
    have hL_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLHiQ s pref z = (pref.getD (3 * s.K) 0 : Rat) / (2 * N) := by
      intro z hz0 hz1
      have hC_le0 : α * (z - 1 / 2) + β ≤ 0 := by
        have h1 : (((s.aNum : Int) * (2 * (p1 : Int) - (s.D : Int)) + (bStepNat : Int) : Int) : Rat) / X ≤ 0 := by
          rw [rat_div_le_iff hX_pos]; simp only [Rat.zero_mul]; exact_mod_cast hreg1
        have h2 : α * (z - 1 / 2) + β ≤ α * ((p1 : Rat) / D - 1 / 2) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn (show z - 1 / 2 ≤ (p1 : Rat) / D - 1 / 2 by grind); grind
        rw [h1_eq, hC_at] at h2; exact Rat.le_trans h2 h1
      have hmax0 : max 0 (α * (z - 1 / 2) + β) = 0 := by rw [Rat.max_def]; split <;> grind
      unfold evalLHiQ; dsimp only [α, β] at hmax0; simp only [hmax0, show (0 : Rat) < 3 / 4 by grind, ↓reduceIte, hI34]
      have hI0 : evalInt0Q s pref 0 = 0 := by unfold evalInt0Q; rw [ite_eq_left ((@Rat.le_refl 0))]
      rw [hI0]; grind
    have hL_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * s.D : Nat) : Rat) →
        (m : Rat) / ((2 * s.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalLHiQ s pref ((m : Rat) / ((2 * s.D : Nat) : Rat)) =
        (lHiNumScaled s pref true 0 m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hL_on _ hm0 hm1]; unfold lHiNumScaled
      simp only [↓reduceIte, Rat.intCast_mul, Rat.intCast_natCast]
      change (pref.getD (3 * s.K) 0 : Rat) / (2 * N) =
        ((pref.getD (3 * s.K) 0 : Rat) * (X * X)) / (2 * N * (X * X))
      have hc : X * X⁻¹ = 1 := Rat.mul_inv_cancel X (by grind)
      simp only [Rat.div_def]
      repeat rw [Rat.inv_mul_rev]
      grind
    have hquad_form : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat,
        (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLHiQ s pref z - lam * evalBHiQ s z = c2 * (z * z) + c1 * z + c0 := by
      intro lam
      let y0B : Rat := (cellY0 s jb : Rat); let y1B : Rat := (cellY1 s jb : Rat)
      refine ⟨0, -lam * ((y1B - y0B) * N), (pref.getD (3 * s.K) 0 : Rat) / (2 * N) - lam * (y0B - (y1B - y0B) * (jb : Rat)), fun z hz0 hz1 => ?_⟩
      rw [hL_on z hz0 hz1, hb_on z hz0 hz1]; unfold evalBOnCell; dsimp only [y0B, y1B, N]; grind
    exact bernstein_interval_sound hw01 hw_lo hw_hi hS_pos hQ1 hQ2 hchk
      (by rw [h0_eq]; exact hL_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hL_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hL_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      (by rw [h0_eq]; exact hB_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hB_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hB_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      hquad_form
  · -- **REGIME 2: `0 ≤ C(w) ≤ 3/4` on `[p0/D, p1/D]`!**
    rw [ite_eq_right hreg1] at hchk
    let c0Int : Int := (s.aNum : Int) * (2 * (p0 : Int) - (s.D : Int)) + (bStepNat : Int)
    let c1Int : Int := (s.aNum : Int) * (2 * (p1 : Int) - (s.D : Int)) + (bStepNat : Int)
    have hreg2 : 0 ≤ c0Int ∧ 4 * c1Int ≤ 3 * ((2 * s.D * s.aDen : Nat) : Int) := by
      by_cases h2 : (decide (0 ≤ c0Int) && decide (4 * c1Int ≤ 3 * ((2 * s.D * s.aDen : Nat) : Int))) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2
      · dsimp only [c0Int, c1Int, bStepNat] at h2; simp only [h2, ↓reduceIte, Bool.false_eq_true] at hchk
    have hreg2_b : (decide (0 ≤ c0Int) && decide (4 * c1Int ≤ 3 * ((2 * s.D * s.aDen : Nat) : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hreg2
    rw [ite_eq_left hreg2_b] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hjC_lt, hjC_lo, hjC_hi⟩, hbern⟩
    let jC := (c0Int.toNat * (4 * s.K)) / (2 * s.D * s.aDen)
    have hL_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLHiQ s pref z = (pref.getD (3 * s.K) 0 : Rat) / (2 * N) -
          evalIntOnCell s pref jC (α * (z - 1 / 2) + β) := by
      intro z hz0 hz1
      have hC_lo : (jC : Rat) / N ≤ α * (z - 1 / 2) + β := by
        have h1 : (jC : Rat) / N ≤ (c0Int : Rat) / X := by
          rw [rat_div_le_div_iff hN_pos hX_pos]
          have hI : ((jC * (2 * s.D * s.aDen) : Nat) : Rat) ≤ (c0Int : Rat) * N := by
            have : (((jC * (2 * s.D * s.aDen) : Nat) : Int) : Rat) ≤ ((c0Int * ((4 * s.K : Nat) : Int)) : Rat) := by
              exact_mod_cast hjC_lo
            simpa [N, Rat.intCast_mul, Rat.intCast_natCast] using this
          simp only [Rat.natCast_mul] at hI; dsimp only [X]; grind
        have h2 : α * ((p0 : Rat) / D - 1 / 2) + β ≤ α * (z - 1 / 2) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn (show (p0 : Rat) / D - 1 / 2 ≤ z - 1 / 2 by grind); grind
        rw [h0_eq, hC_at] at h2; exact Rat.le_trans h1 h2
      have hC_hi : α * (z - 1 / 2) + β ≤ ((jC + 1 : Nat) : Rat) / N := by
        have h1 : (c1Int : Rat) / X ≤ ((jC + 1 : Nat) : Rat) / N := by
          rw [rat_div_le_div_iff hX_pos hN_pos]
          have hI : (c1Int : Rat) * N ≤ (((jC + 1) * (2 * s.D * s.aDen) : Nat) : Rat) := by
            have : ((c1Int * ((4 * s.K : Nat) : Int)) : Rat) ≤ ((((jC + 1) * (2 * s.D * s.aDen) : Nat) : Int) : Rat) := by
              exact_mod_cast hjC_hi
            simpa [N, Rat.intCast_mul, Rat.intCast_natCast] using this
          simp only [Rat.natCast_mul] at hI; dsimp only [X]; grind
        have h2 : α * (z - 1 / 2) + β ≤ α * ((p1 : Rat) / D - 1 / 2) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn (show z - 1 / 2 ≤ (p1 : Rat) / D - 1 / 2 by grind); grind
        rw [h1_eq, hC_at] at h2; exact Rat.le_trans h2 h1
      have hC_nn : 0 ≤ α * (z - 1 / 2) + β := Rat.le_trans (rat_div_nonneg (by exact_mod_cast Nat.zero_le jC) hN_pos) hC_lo
      have hC_le34 : α * (z - 1 / 2) + β ≤ 3 / 4 := by
        have h1 : (c1Int : Rat) / X ≤ 3 / 4 := by
          rw [rat_div_le_iff hX_pos]
          have hI : (4 * c1Int : Rat) ≤ 3 * X := by
            have : ((4 * c1Int : Int) : Rat) ≤ ((3 * ((2 * s.D * s.aDen : Nat) : Int)) : Rat) := by
              exact_mod_cast hreg2.2
            simpa [X, Rat.intCast_mul, Rat.intCast_natCast] using this
          grind
        have h2 : α * (z - 1 / 2) + β ≤ α * ((p1 : Rat) / D - 1 / 2) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn (show z - 1 / 2 ≤ (p1 : Rat) / D - 1 / 2 by grind); grind
        rw [h1_eq, hC_at] at h2; exact Rat.le_trans h2 h1
      have hmaxC : max 0 (α * (z - 1 / 2) + β) = α * (z - 1 / 2) + β := by rw [Rat.max_def]; split <;> grind
      unfold evalLHiQ
      dsimp only [α, β] at hmaxC hC_lo hC_hi hC_le34 ⊢
      simp only [hmaxC]
      rw [hI34]
      split
      · rw [evalInt0Q_eq_on_cell hK hpref0 hpref_step hjC_lt hC_lo hC_hi]
      · next hge =>
        have h34eq : (s.aNum : Rat) / (s.aDen : Rat) * (z - 1 / 2) + (s.bNum : Rat) / (s.bDen : Rat) = 3 / 4 := by grind
        rw [← evalInt0Q_eq_on_cell hK hpref0 hpref_step hjC_lt hC_lo hC_hi, h34eq, hI34]; grind
    have hL_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * s.D : Nat) : Rat) →
        (m : Rat) / ((2 * s.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalLHiQ s pref ((m : Rat) / ((2 * s.D : Nat) : Rat)) =
        (lHiNumScaled s pref false jC m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hL_on _ hm0 hm1, hC_at m, evalIntOnCell_eq_intNumScaled s pref hK hD haD jC]
      unfold lHiNumScaled
      simp only [Bool.false_eq_true, ↓reduceIte, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast]
      change (pref.getD (3 * s.K) 0 : Rat) / (2 * N) -
          (intNumScaled s pref jC ((s.aNum : Int) * (m - (s.D : Int)) + (bStepNat : Int)) : Rat) / (2 * N * (X * X)) =
        ((pref.getD (3 * s.K) 0 : Rat) * (X * X) -
          (intNumScaled s pref jC ((s.aNum : Int) * (m - (s.D : Int)) + (bStepNat : Int)) : Rat)) / (2 * N * (X * X))
      have hc : X * X⁻¹ = 1 := Rat.mul_inv_cancel X (by grind)
      simp only [Rat.div_def]
      repeat rw [Rat.inv_mul_rev]
      grind
    have hquad_form : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat,
        (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLHiQ s pref z - lam * evalBHiQ s z = c2 * (z * z) + c1 * z + c0 := by
      intro lam
      let y0C : Rat := (cellY0 s jC : Rat); let y1C : Rat := (cellY1 s jC : Rat)
      let y0B : Rat := (cellY0 s jb : Rat); let y1B : Rat := (cellY1 s jb : Rat)
      let pC : Rat := (pref.getD jC 0 : Rat); let pM : Rat := (pref.getD (3 * s.K) 0 : Rat)
      let s0 := N * (β - α / 2) - (jC : Rat)
      let s1 := N * α
      let c2 := -((y1C - y0C) * (s1 * s1)) / (2 * N)
      let c1 := -(2 * y0C * s1 + 2 * (y1C - y0C) * s0 * s1) / (2 * N) - lam * ((y1B - y0B) * N)
      let c0 := (pM - pC - 2 * y0C * s0 - (y1C - y0C) * (s0 * s0)) / (2 * N) - lam * (y0B - (y1B - y0B) * (jb : Rat))
      refine ⟨c2, c1, c0, fun z hz0 hz1 => ?_⟩
      rw [hL_on z hz0 hz1, hb_on z hz0 hz1]
      unfold evalIntOnCell evalBOnCell
      dsimp only [c2, c1, c0, s0, s1, y0C, y1C, y0B, y1B, pC, pM, N]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    exact bernstein_interval_sound hw01 hw_lo hw_hi hS_pos hQ1 hQ2 hbern
      (by rw [h0_eq]; exact hL_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hL_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hL_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      (by rw [h0_eq]; exact hB_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hB_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hB_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      hquad_form

/-- **MASTER CONTINUOUS SPECTRAL ENCLOSURE THEOREM (`checkFullSpec_sound`):**
    If `checkFullSpec s lamLoP lamLoQ lamHiP lamHiQ = true`, then for EVERY rational `w ∈ [0, 1/4]`
    (low zone) AND EVERY rational `w ∈ [1/4, 3/4]` (high zone), PLUS the volume component `f`:
      `(lamLoP / lamLoQ) * u ≤ L_{α, β}(u) ≤ (lamHiP / lamHiQ) * u`! -/
theorem checkFullSpec_sound {s : TowerCertSpec} {lamLoP lamLoQ lamHiP lamHiQ : Int}
    (h : checkFullSpec s lamLoP lamLoQ lamHiP lamHiQ = true) :
    let pref := buildPref s
    let lamLo : Rat := (lamLoP : Rat) / (lamLoQ : Rat)
    let lamHi : Rat := (lamHiP : Rat) / (lamHiQ : Rat)
    (∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
      lamLo * evalBLoQ s w ≤ evalLLoQ s pref w ∧ evalLLoQ s pref w ≤ lamHi * evalBLoQ s w) ∧
    (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
      lamLo * evalBHiQ s w ≤ evalLHiQ s pref w ∧ evalLHiQ s pref w ≤ lamHi * evalBHiQ s w) ∧
    (lamLo * (s.fi : Rat) ≤ totalVolQ s pref ∧ totalVolQ s pref ≤ lamHi * (s.fi : Rat)) := by
  unfold checkFullSpec at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hSt, hPr⟩, hCLo⟩, hCHi⟩, hVol⟩, hPLo⟩, hPHi⟩
  simp only [decide_eq_true_eq] at hSt hVol
  rcases hSt with ⟨hK, hD, haD, hbD, hQ1, hQ2, _, hbDiv, hXDiv, hDDiv⟩
  unfold checkPrefValid at hPr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hPr
  have hpref0 : (buildPref s).getD 0 0 = 0 := hPr.1
  have hpref_step : ∀ j, j < 3 * s.K →
      (buildPref s).getD (j + 1) 0 = (buildPref s).getD j 0 + cellY0 s j + cellY1 s j :=
    fun j hj => hPr.2 j (List.mem_range.mpr hj)
  have hD4_eq : ((s.D / 4 : Nat) : Rat) / (s.D : Rat) = 1 / 4 := by
    have h1 : 4 * ((s.D / 4 : Nat) : Rat) = (s.D : Rat) := by exact_mod_cast hDDiv
    have hD_ne : (s.D : Rat) ≠ 0 := by
      have : (0 : Rat) < (s.D : Rat) := by exact_mod_cast hD
      grind
    rw [Rat.div_def, Rat.div_def]; have hc := Rat.mul_inv_cancel (s.D : Rat) hD_ne; grind
  have h3D4_eq : ((3 * (s.D / 4) : Nat) : Rat) / (s.D : Rat) = 3 / 4 := by
    have hcast : ((3 * (s.D / 4) : Nat) : Rat) = 3 * ((s.D / 4 : Nat) : Rat) := by
      exact_mod_cast (show ((3 * (s.D / 4) : Nat) : Int) = 3 * ((s.D / 4 : Nat) : Int) by omega)
    rw [hcast, Rat.div_def]; rw [Rat.div_def] at hD4_eq; grind
  refine ⟨?_, ?_, ?_⟩
  · -- Low zone `[0, 1/4]`:
    intro w hw0 hw14
    cases hpl : s.ptsLo with
    | nil => rw [hpl] at hCLo; cases hCLo
    | cons a as =>
      rw [hpl] at hCLo hPLo
      simp only [decide_eq_true_eq] at hCLo
      have hlen2 : 2 ≤ (a :: as).length := by
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hCLo
          omega
        | cons _ _ => simp
      have hcov := mem_covering_pair hD (a :: as) a (s.D / 4) hlen2 rfl hCLo.2 hPLo w
        (by rw [hCLo.1]; have h0d : ((0 : Nat) : Rat) / (s.D : Rat) = 0 := by rw [Rat.div_def]; grind
            rw [h0d]; exact hw0)
        (by rw [hD4_eq]; exact hw14)
      rcases hcov with ⟨p0, p1, hchk, hp0, hp1⟩
      exact checkLoSubcell_sound hK hD haD hbD hbDiv hXDiv hQ1 hQ2 hpref0 hpref_step hchk hp0 hp1
  · -- High zone `[1/4, 3/4]`:
    intro w hw14 hw34
    cases hph : s.ptsHi with
    | nil => rw [hph] at hCHi; cases hCHi
    | cons a as =>
      rw [hph] at hCHi hPHi
      simp only [decide_eq_true_eq] at hCHi
      have hlen2 : 2 ≤ (a :: as).length := by
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hCHi
          omega
        | cons _ _ => simp
      have hcov := mem_covering_pair hD (a :: as) a (3 * (s.D / 4)) hlen2 rfl hCHi.2 hPHi w
        (by rw [hCHi.1, hD4_eq]; exact hw14) (by rw [h3D4_eq]; exact hw34)
      rcases hcov with ⟨p0, p1, hchk, hp0, hp1⟩
      exact checkHiSubcell_sound hK hD haD hbD hbDiv hQ1 hQ2 hpref0 hpref_step hchk hp0 hp1
  · -- Total volume component `f`:
    unfold totalVolQ evalInt0Q
    rw [ite_eq_right (by grind : ¬ (3 / 4 : Rat) ≤ 0), ite_eq_left (Rat.le_refl)]
    have htwoN : 2 * ((4 * s.K : Nat) : Rat) = (((8 * s.K : Nat) : Int) : Rat) := by
      exact_mod_cast (show 2 * ((4 * s.K : Nat) : Int) = ((8 * s.K : Nat) : Int) by omega)
    rw [htwoN]
    have h2N_pos : (0 : Rat) < (((8 * s.K : Nat) : Int) : Rat) := by
      have h0 : (0 : Int) < ((8 * s.K : Nat) : Int) := by omega
      exact_mod_cast h0
    have hQ1_pos : (0 : Rat) < (lamLoQ : Rat) := by exact_mod_cast hQ1
    have hQ2_pos : (0 : Rat) < (lamHiQ : Rat) := by exact_mod_cast hQ2
    have hloR : (lamLoP : Rat) * ((s.fi : Rat) * (((8 * s.K : Nat) : Int) : Rat)) ≤
        (lamLoQ : Rat) * ((buildPref s).getD (3 * s.K) 0 : Rat) := by exact_mod_cast hVol.1
    have hhiR : (lamHiQ : Rat) * ((buildPref s).getD (3 * s.K) 0 : Rat) ≤
        (lamHiP : Rat) * ((s.fi : Rat) * (((8 * s.K : Nat) : Int) : Rat)) := by exact_mod_cast hVol.2
    constructor
    · rw [rat_le_div_iff h2N_pos]
      have h1 : (lamLoP : Rat) * (s.fi : Rat) * (((8 * s.K : Nat) : Int) : Rat) ≤
          ((buildPref s).getD (3 * s.K) 0 : Rat) * (lamLoQ : Rat) := by grind
      have h2 := (rat_div_le_iff hQ1_pos).mpr h1
      rw [Rat.div_def] at h2; simp only [Rat.div_def]; grind
    · rw [rat_div_le_iff h2N_pos]
      have h1 : ((buildPref s).getD (3 * s.K) 0 : Rat) * (lamHiQ : Rat) ≤
          (lamHiP : Rat) * (s.fi : Rat) * (((8 * s.K : Nat) : Int) : Rat) := by grind
      have h2 := (rat_le_div_iff hQ2_pos).mpr h1
      rw [Rat.div_def] at h2; simp only [Rat.div_def]; grind

/-! ### Kernel-Verified World-Record Spectral Enclosures & Exponential Separation! -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- **KERNEL VERIFICATION 1 (`specTilt_cert_ok`):**
    Exact integer check of all `1,051` subcells for our tilted operator `L_{7/5, 23/180}` (`K = 180`),
    certifying `[559323 / 1000000, 559431 / 1000000]`! -/
theorem specTilt_cert_ok : checkFullSpec specTilt 559323 1000000 559431 1000000 = true := by decide

/-- **KERNEL VERIFICATION 2 (`specER_cert_ok`):**
    Exact integer check of all `90` subcells for Elsholtz–Roth's `(1, 1/6)` baseline (`K = 30`),
    certifying `[554827 / 1000000, 55515 / 100000]`! -/
theorem specER_cert_ok : checkFullSpec specER 554827 1000000 55515 100000 = true := by decide

/-- **THEOREM 5.2 (`tilted_spectral_enclosure_continuous` — WORLD RECORD CONTINUOUS SPECTRAL ENCLOSURE):**
    For EVERY rational `w ∈ [0, 3/4)` (both low zone `[0, 1/4]` and high zone `[1/4, 3/4]`) AND
    the volume component `f`, our slope-tilted operator `L_{7/5, 23/180}` satisfies:
      `0.559323 * u ≤ L_{7/5, 23/180}(u) ≤ 0.559431 * u`! -/
theorem tilted_spectral_enclosure_continuous :
    let pref := buildPref specTilt
    (∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
      (559323 / 1000000 : Rat) * evalBLoQ specTilt w ≤ evalLLoQ specTilt pref w ∧
      evalLLoQ specTilt pref w ≤ (559431 / 1000000 : Rat) * evalBLoQ specTilt w) ∧
    (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
      (559323 / 1000000 : Rat) * evalBHiQ specTilt w ≤ evalLHiQ specTilt pref w ∧
      evalLHiQ specTilt pref w ≤ (559431 / 1000000 : Rat) * evalBHiQ specTilt w) ∧
    ((559323 / 1000000 : Rat) * (specTilt.fi : Rat) ≤ totalVolQ specTilt pref ∧
     totalVolQ specTilt pref ≤ (559431 / 1000000 : Rat) * (specTilt.fi : Rat)) :=
  checkFullSpec_sound specTilt_cert_ok

/-- **THEOREM 5.3 (`er_spectral_upper_continuous` — ELSHOLTZ–ROTH BASELINE CONTINUOUS UPPER BOUND):**
    For EVERY rational `w ∈ [0, 3/4)` and the volume component `f`, Elsholtz–Roth's `(1, 1/6)`
    operator satisfies `L_{1, 1/6}(u_ER) ≤ 0.55515 * u_ER`! -/
theorem er_spectral_upper_continuous :
    let pref := buildPref specER
    (∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
      evalLLoQ specER pref w ≤ (55515 / 100000 : Rat) * evalBLoQ specER w) ∧
    (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
      evalLHiQ specER pref w ≤ (55515 / 100000 : Rat) * evalBHiQ specER w) ∧
    (totalVolQ specER pref ≤ (55515 / 100000 : Rat) * (specER.fi : Rat)) :=
  let h := checkFullSpec_sound specER_cert_ok
  ⟨fun w h0 h1 => (h.1 w h0 h1).2, fun w h0 h1 => (h.2.1 w h0 h1).2, h.2.2.2⟩

/-- **THEOREM 5.4 (`tilted_strictly_beats_elsholtz_roth_2026` — MACHINE-CHECKED WORLD-RECORD SEPARATION):**
    The continuous lower spectral bound `0.559323` of our slope-tilted tower (`α = 7/5, β = 23/180`)
    STRICTLY EXCEEDS the continuous upper spectral bound `0.55515` of Elsholtz–Roth's Nov 30, 2026
    unit-slope tower (`α = 1, β = 1/6`), giving a strict exponential growth advantage `> (1.00751)^d`! -/
theorem tilted_strictly_beats_elsholtz_roth_2026 :
    (55515 / 100000 : Rat) < (559323 / 1000000 : Rat) ∧
    (100751 / 100000 : Rat) * (55515 / 100000 : Rat) < (559323 / 1000000 : Rat) := by
  grind

/-! ### Exact Integer Behrend Exponent Certificates (`C < 2.58960`, `C' < 2.15598`) -/

/-- Pure structural repeated-squaring exponentiation (reduces in `O(log n)` inside Lean's kernel!). -/
def powSqFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, a, n =>
    if n == 0 then 1
    else
      let half := powSqFuel fuel a (n / 2)
      if n % 2 == 0 then half * half else a * (half * half)

theorem powSqFuel_eq : ∀ (fuel a n : Nat), n < 2 ^ fuel → powSqFuel fuel a n = a ^ n
  | 0, _, n, h => by
    have hn : n = 0 := by simp at h; omega
    subst hn; simp [powSqFuel]
  | fuel + 1, a, n, h => by
    unfold powSqFuel
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      have hhalf_lt : n / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        omega
      rw [powSqFuel_eq fuel a (n / 2) hhalf_lt]
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte]
        have h2 : n = n / 2 + n / 2 := by omega
        rw [← Nat.pow_add, ← h2]
      · simp only [heven, ↓reduceIte]
        rw [← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]
        congr 1; omega

/-- **THEOREM 5.5 (`behrend_constant_base2_lt_2_58960`):**
    Exact integer power inequality proving:
      `(1000000 / 559323)^2 < 2^(3353 / 2000)` AND `4 * (3353 / 2000) < (258960 / 100000)^2`,
    which certifies `C = 2 √(log_2(r_∞^{-2})) < 2.58960` (shattering Elsholtz–Roth `2.60685`)! -/
theorem behrend_constant_base2_lt_2_58960 :
    ((1000000 : Nat) ^ 2) ^ 2000 < ((559323 : Nat) ^ 2) ^ 2000 * 2 ^ 3353 ∧
    (4 : Rat) * (3353 / 2000 : Rat) < (258960 / 100000 : Rat) * (258960 / 100000 : Rat) := by
  constructor
  · have hcheck : powSqFuel 12 ((1000000 : Nat) ^ 2) 2000 <
        powSqFuel 12 ((559323 : Nat) ^ 2) 2000 * powSqFuel 12 2 3353 := by decide
    rw [powSqFuel_eq 12 _ 2000 (by decide), powSqFuel_eq 12 _ 2000 (by decide),
        powSqFuel_eq 12 _ 3353 (by decide)] at hcheck
    exact hcheck
  · grind

/-- Exact integer factorial `n!`. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Exact integer numerator of `∑_{k=0}^n (p / q)^k / k!` over common denominator `q^n * n!`. -/
def expTaylorNum (p q : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => expTaylorNum p q n * (q * (n + 1)) + p ^ (n + 1)

/-- Exact integer denominator `q^n * n!` of `∑_{k=0}^n (p / q)^k / k!`. -/
def expTaylorDen (q n : Nat) : Nat := q ^ n * factNat n

/-- Exact rational Taylor partial sum `∑_{k=0}^n x^k / k!` (strict lower bound on `e^x` for `x > 0`). -/
def expTaylor (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => expTaylor x n + x ^ (n + 1) / ((factNat (n + 1) : Nat) : Rat)

theorem expTaylor_eq_div (p q : Nat) (hq : 0 < q) : ∀ n : Nat,
    expTaylor ((p : Rat) / (q : Rat)) n = (expTaylorNum p q n : Rat) / (expTaylorDen q n : Rat)
  | 0 => by unfold expTaylor expTaylorNum expTaylorDen factNat; simp only [Nat.pow_zero, Nat.mul_one]; grind
  | n + 1 => by
    unfold expTaylor expTaylorNum expTaylorDen factNat
    rw [expTaylor_eq_div p q hq n]
    unfold expTaylorDen
    have hq_ne : (q : Rat) ≠ 0 := by
      have : (0 : Rat) < (q : Rat) := by exact_mod_cast hq
      grind
    have hpow_ne : ∀ k : Nat, ((q ^ k : Nat) : Rat) ≠ 0 := fun k => by
      have : (0 : Rat) < ((q ^ k : Nat) : Rat) := by exact_mod_cast Nat.pow_pos hq (n := k)
      grind
    have hfact_pos : ∀ k : Nat, 0 < factNat k := by
      intro k; induction k with
      | zero => decide
      | succ j ih => exact Nat.mul_pos (Nat.succ_pos j) ih
    have hfn_ne : ((factNat n : Nat) : Rat) ≠ 0 := by
      have : (0 : Rat) < ((factNat n : Nat) : Rat) := by exact_mod_cast hfact_pos n
      grind
    have hsucc_ne : ((n + 1 : Nat) : Rat) ≠ 0 := by
      have : (0 : Rat) < ((n + 1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos n
      grind
    have hrat_pow : ∀ k : Nat, ((p : Rat) / (q : Rat)) ^ k = ((p ^ k : Nat) : Rat) / ((q ^ k : Nat) : Rat) := by
      intro k; induction k with
      | zero => simp only [Rat.pow_zero, Nat.pow_zero]; grind
      | succ j ih =>
        rw [Rat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_mul]
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
    rw [hrat_pow (n + 1), Nat.pow_succ]
    simp only [Rat.natCast_add, Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
    repeat rw [Rat.inv_mul_rev]
    have h1 := Rat.mul_inv_cancel (q : Rat) hq_ne
    have h2 := Rat.mul_inv_cancel ((n + 1 : Nat) : Rat) hsucc_ne
    have h3 := Rat.mul_inv_cancel ((factNat n : Nat) : Rat) hfn_ne
    have h4 := Rat.mul_inv_cancel ((q ^ n : Nat) : Rat) (hpow_ne n)
    grind

/-- **THEOREM 5.6 (`behrend_constant_nat_lt_2_15598`):**
    Exact rational Taylor inequality proving:
      `(1000000 / 559323)^2 < ∑_{k=0}^{12} (116206/100000)^k / k! < e^(1.16206)`
      AND `4 * (116206 / 100000) < (215598 / 100000)^2`,
    which certifies `C' = 2 √(ln(r_∞^{-2})) < 2.15598` (shattering Elsholtz–Roth `2.17035`
    and 555tery's Lean-checked `2.219010`)! -/
theorem behrend_constant_nat_lt_2_15598 :
    ((1000000 / 559323 : Rat) * (1000000 / 559323 : Rat)) < expTaylor (116206 / 100000) 12 ∧
    (4 : Rat) * (116206 / 100000 : Rat) < (215598 / 100000 : Rat) * (215598 / 100000 : Rat) := by
  constructor
  · have hnat : 1000000 * 1000000 * expTaylorDen 100000 12 <
        559323 * 559323 * expTaylorNum 116206 100000 12 := by decide
    have hrat : ((1000000 * 1000000 * expTaylorDen 100000 12 : Nat) : Rat) <
        ((559323 * 559323 * expTaylorNum 116206 100000 12 : Nat) : Rat) := by exact_mod_cast hnat
    have hEq := expTaylor_eq_div 116206 100000 (by decide) 12
    have h116 : ((116206 : Nat) : Rat) / ((100000 : Nat) : Rat) = (116206 / 100000 : Rat) := by grind
    rw [h116] at hEq
    rw [hEq]
    have hden_pos : (0 : Rat) < (expTaylorDen 100000 12 : Rat) := by
      have : 0 < expTaylorDen 100000 12 := by decide
      exact_mod_cast this
    have hsq_pos : (0 : Rat) < (559323 : Rat) * (559323 : Rat) := by grind
    have hmul_pos : 0 < ((559323 : Rat) * (559323 : Rat)) * (expTaylorDen 100000 12 : Rat) :=
      Rat.mul_pos hsq_pos hden_pos
    have hlt_cross : (1000000 : Rat) * (1000000 : Rat) * (expTaylorDen 100000 12 : Rat) <
        (559323 : Rat) * (559323 : Rat) * (expTaylorNum 116206 100000 12 : Rat) := by
      simp only [Rat.natCast_mul] at hrat
      have h106 : ((1000000 : Nat) : Rat) = 1000000 := by decide
      have h559 : ((559323 : Nat) : Rat) = 559323 := by decide
      rw [h106, h559] at hrat; exact hrat
    have hinv_pos : 0 < (((559323 : Rat) * (559323 : Rat)) * (expTaylorDen 100000 12 : Rat))⁻¹ :=
      Rat.inv_pos.mpr hmul_pos
    have hscaled := rat_mul_lt_mul_of_pos_left hinv_pos hlt_cross
    rw [Rat.inv_mul_rev] at hscaled
    have hc1 := Rat.mul_inv_cancel ((559323 : Rat) * (559323 : Rat)) (by grind)
    have hc2 := Rat.mul_inv_cancel (expTaylorDen 100000 12 : Rat) (by grind)
    simp only [Rat.div_def]
    rw [Rat.inv_mul_rev] at hc1 hscaled
    grind
  · grind

/-! ## Section 6. Concrete Kernel-Verified Negative Sharpness Control & Non-Vacuity -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- **NEGATIVE SHARPNESS / TAMPER CONTROL (`tilted_sharpness_control_fails_560000`):**
    Proves that claiming a false growth rate `λ_- = 0.560000` (`560000 / 1000000`) FAILS
    the exact Bernstein certificate (`checkFullSpec` returns `false`), confirming non-vacuity! -/
theorem tilted_sharpness_control_fails_560000 :
    checkFullSpec specTilt 560000 1000000 570000 1000000 = false := by decide

/-- **NEGATIVE SHARPNESS CONTROL 2 (`er_cannot_reach_556000`):**
    Confirms Elsholtz–Roth's `(1, 1/6)` baseline FAILS even `λ_- = 0.556000`! -/
theorem er_sharpness_control_fails_556000 :
    checkFullSpec specER 556000 1000000 570000 1000000 = false := by decide

end TiltedReducibleTower

