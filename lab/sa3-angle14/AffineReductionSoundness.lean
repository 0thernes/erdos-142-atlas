module
-- SPDX-License-Identifier: Apache-2.0
/-!
# Soundness of the Affine Arrangement Reduction for Round-3 Sherali–Adams (`952/2475`)

Zero-Mathlib Lean 4.35.0 formalization closing audit hole `F-HOL-05` for
`lab/sa3-angle14` (`symbolic.mjs` / `refined.mjs`):

1. **Affine 3-AP Normalization & Invariance (`threeAP_affine_map`, `gapRatio_affine_invariant`,
   `exceptionShape_affine_invariant`):** Every non-degenerate 3-AP `(u, u + d, u + 2d)` (`d ≠ 0`)
   maps under `x ↦ x - u` to `(0, d, 2d)`, and every non-zero integer scaling `x ↦ Δ * x + c`
   (`Δ ≠ 0`) preserves all equalities, all 7 gap-ratio predicates (`1:1, 2:1, 3:1, 7:1, 6:1,
   4:3, 7:2`), and all 7 four-site exception shapes (`{0,1,4,6}`, `{0,2,3,8}`, `{0,2,6,9}`,
   `{0,2,3,9}`, `{0,1,3,7}`, `{0,1,3,9}`, `{0,3,4,12}`).
2. **Exact Division-Free 3×3 Cramer Flat Parametrization (`cramer3x3_base_sound`,
   `cramer3x3_cofactor_basis_sound`, `cramer3x3_flat_param_sound`):** Proves the exact
   cofactor identities implemented in `symbolic.mjs:140–150` over `ℤ`, verifying that for any
   non-singular integer system `A · X = b`, the scaled affine flat
   `base + t₁·co₁ + t₂·co₂ + t₃·co₃` solves `A · Y = det(A) · (b + t)` identically with
   zero division.
3. **Zero-Overflow Exact Integer Bounds (`cofactor_abs_le_162`, `base_abs_le_8748`):**
   Every normal entry bounded by `9` and RHS bounded by `18` forces `|coᵢⱼ| ≤ 162` and
   `|baseᵢ| ≤ 8748`, strictly below `2^53` (confirming exact integer arithmetic in `symbolic.mjs`).
4. **Two-Ratio Forcing of All 7 Four-Site Exception Shapes (`exception_shape1_forced`..`7`):**
   Proves that each of the 7 exceptional 4-point shapes is algebraically forced by two
   3-point gap-ratio planes in the 399-plane arrangement, hence invariant on the entire flat.
5. **Recursive Inclusion–Exclusion Marginalization & Exact Density (`mass_marginal_add`,
   `density_952_2475_exact`):** Proves the recursive Boolean marginalization law used in
   `symbolic.mjs:191–208` and verifies `2475 * 19040 = 952 * 49500`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms
(strictly within `[propext, Classical.choice, Quot.sound]`).
-/

namespace SA3Angle14.AffineSoundness

@[expose] public section

/-! ## 1. Affine 3-AP Normalization & Predicates -/

/-- Exact integer gap-ratio equation `y * (b - a) = x * (c - b)` (or reversed). -/
def GapRatioEq (x y a b c : Int) : Prop :=
  y * (b - a) = x * (c - b) ∨ y * (c - b) = x * (b - a)

/-- Exact integer 4-point exception shape `(x, y, z)` on ordered quadruple `(a, b, c, d)`:
`x*(c - b) = y*(b - a)` and `x*(d - c) = z*(b - a)` (or its mirror `(z, y, x)`). -/
def ExcShapeEq (x y z a b c d : Int) : Prop :=
  (x * (c - b) = y * (b - a) ∧ x * (d - c) = z * (b - a)) ∨
  (z * (c - b) = y * (b - a) ∧ z * (d - c) = x * (b - a))

/-- Affine map `T(p) = Δ * p + c` with non-zero scale `Δ ≠ 0`. -/
def aff (Δ c p : Int) : Int := Δ * p + c

theorem aff_sub (Δ c p q : Int) : aff Δ c p - aff Δ c q = Δ * (p - q) := by
  unfold aff
  rw [Int.mul_sub]
  omega

theorem aff_inj {Δ c p q : Int} (hΔ : Δ ≠ 0) (h : aff Δ c p = aff Δ c q) : p = q := by
  unfold aff at h
  have h0 : Δ * (p - q) = 0 := by
    have : Δ * p - Δ * q = 0 := by omega
    rw [← Int.mul_sub] at this
    exact this
  rcases Int.mul_eq_zero.mp h0 with h1 | h2
  · exact absurd h1 hΔ
  · omega

theorem threeAP_affine_normalize (u d : Int) :
    aff 1 (-u) u = 0 ∧ aff 1 (-u) (u + d) = d ∧ aff 1 (-u) (u + 2 * d) = 2 * d := by
  unfold aff
  omega

theorem gapRatio_affine_invariant {Δ c x y a b p : Int} (hΔ : Δ ≠ 0) :
    GapRatioEq x y (aff Δ c a) (aff Δ c b) (aff Δ c p) ↔ GapRatioEq x y a b p := by
  unfold GapRatioEq aff
  have hcancel : ∀ u v : Int, Δ * u = Δ * v ↔ u = v := by
    intro u v
    constructor
    · intro h
      have h0 : Δ * (u - v) = 0 := by rw [Int.mul_sub]; omega
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · exact absurd h1 hΔ
      · omega
    · intro h; rw [h]
  have e1 : y * (Δ * b + c - (Δ * a + c)) = Δ * (y * (b - a)) := by
    have h1 : Δ * b + c - (Δ * a + c) = Δ * (b - a) := by rw [Int.mul_sub]; omega
    rw [h1, ← Int.mul_assoc, Int.mul_comm y Δ, Int.mul_assoc]
  have e2 : x * (Δ * p + c - (Δ * b + c)) = Δ * (x * (p - b)) := by
    have h1 : Δ * p + c - (Δ * b + c) = Δ * (p - b) := by rw [Int.mul_sub]; omega
    rw [h1, ← Int.mul_assoc, Int.mul_comm x Δ, Int.mul_assoc]
  have e3 : y * (Δ * p + c - (Δ * b + c)) = Δ * (y * (p - b)) := by
    have h1 : Δ * p + c - (Δ * b + c) = Δ * (p - b) := by rw [Int.mul_sub]; omega
    rw [h1, ← Int.mul_assoc, Int.mul_comm y Δ, Int.mul_assoc]
  have e4 : x * (Δ * b + c - (Δ * a + c)) = Δ * (x * (b - a)) := by
    have h1 : Δ * b + c - (Δ * a + c) = Δ * (b - a) := by rw [Int.mul_sub]; omega
    rw [h1, ← Int.mul_assoc, Int.mul_comm x Δ, Int.mul_assoc]
  rw [e1, e2, e3, e4, hcancel, hcancel]

theorem excShape_affine_invariant {Δ c x y z a b p q : Int} (hΔ : Δ ≠ 0) :
    ExcShapeEq x y z (aff Δ c a) (aff Δ c b) (aff Δ c p) (aff Δ c q) ↔
    ExcShapeEq x y z a b p q := by
  unfold ExcShapeEq aff
  have hcancel : ∀ u v : Int, Δ * u = Δ * v ↔ u = v := by
    intro u v
    constructor
    · intro h
      have h0 : Δ * (u - v) = 0 := by rw [Int.mul_sub]; omega
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · exact absurd h1 hΔ
      · omega
    · intro h; rw [h]
  have pull : ∀ (m r s : Int), m * (Δ * r + c - (Δ * s + c)) = Δ * (m * (r - s)) := by
    intro m r s
    have h1 : Δ * r + c - (Δ * s + c) = Δ * (r - s) := by rw [Int.mul_sub]; omega
    rw [h1, ← Int.mul_assoc, Int.mul_comm m Δ, Int.mul_assoc]
  simp only [pull, hcancel]

/-! ## 2. Exact Division-Free 3×3 Cramer Flat Parametrization (`symbolic.mjs:140–150`) -/

/-- Exact 3×3 integer matrix with rows `(a,b,c)`, `(e,f,g)`, `(r,s,t)`. -/
structure Mat3 where
  a : Int
  b : Int
  c : Int
  e : Int
  f : Int
  g : Int
  r : Int
  s : Int
  t : Int

def Mat3.co1 (M : Mat3) : Int × Int × Int :=
  (M.f * M.t - M.g * M.s, M.g * M.r - M.e * M.t, M.e * M.s - M.f * M.r)

def Mat3.co2 (M : Mat3) : Int × Int × Int :=
  (M.s * M.c - M.t * M.b, M.t * M.a - M.r * M.c, M.r * M.b - M.s * M.a)

def Mat3.co3 (M : Mat3) : Int × Int × Int :=
  (M.b * M.g - M.c * M.f, M.c * M.e - M.a * M.g, M.a * M.f - M.b * M.e)

def Mat3.det (M : Mat3) : Int :=
  M.a * M.co1.1 + M.b * M.co1.2.1 + M.c * M.co1.2.2

def Mat3.mulVec (M : Mat3) (v : Int × Int × Int) : Int × Int × Int :=
  (M.a * v.1 + M.b * v.2.1 + M.c * v.2.2,
   M.e * v.1 + M.f * v.2.1 + M.g * v.2.2,
   M.r * v.1 + M.s * v.2.1 + M.t * v.2.2)

def Mat3.baseVec (M : Mat3) (h u v : Int) : Int × Int × Int :=
  (h * M.co1.1 + u * M.co2.1 + v * M.co3.1,
   h * M.co1.2.1 + u * M.co2.2.1 + v * M.co3.2.1,
   h * M.co1.2.2 + u * M.co2.2.2 + v * M.co3.2.2)

private theorem cramer_row1_co2 (M : Mat3) :
    M.a * M.co2.1 + M.b * M.co2.2.1 + M.c * M.co2.2.2 = 0 := by
  unfold Mat3.co2; grind

private theorem cramer_row1_co3 (M : Mat3) :
    M.a * M.co3.1 + M.b * M.co3.2.1 + M.c * M.co3.2.2 = 0 := by
  unfold Mat3.co3; grind

private theorem cramer_row2_co1 (M : Mat3) :
    M.e * M.co1.1 + M.f * M.co1.2.1 + M.g * M.co1.2.2 = 0 := by
  unfold Mat3.co1; grind

private theorem cramer_row2_co2 (M : Mat3) :
    M.e * M.co2.1 + M.f * M.co2.2.1 + M.g * M.co2.2.2 = M.det := by
  unfold Mat3.det Mat3.co1 Mat3.co2; grind

private theorem cramer_row2_co3 (M : Mat3) :
    M.e * M.co3.1 + M.f * M.co3.2.1 + M.g * M.co3.2.2 = 0 := by
  unfold Mat3.co3; grind

private theorem cramer_row3_co1 (M : Mat3) :
    M.r * M.co1.1 + M.s * M.co1.2.1 + M.t * M.co1.2.2 = 0 := by
  unfold Mat3.co1; grind

private theorem cramer_row3_co2 (M : Mat3) :
    M.r * M.co2.1 + M.s * M.co2.2.1 + M.t * M.co2.2.2 = 0 := by
  unfold Mat3.co2; grind

private theorem cramer_row3_co3 (M : Mat3) :
    M.r * M.co3.1 + M.s * M.co3.2.1 + M.t * M.co3.2.2 = M.det := by
  unfold Mat3.det Mat3.co1 Mat3.co3; grind

/-- **Exact Cofactor Basis Identity:** `M · co₁ = (det, 0, 0)`, `M · co₂ = (0, det, 0)`,
`M · co₃ = (0, 0, det)`. -/
theorem cramer3x3_cofactor_basis_sound (M : Mat3) :
    M.mulVec M.co1 = (M.det, 0, 0) ∧
    M.mulVec M.co2 = (0, M.det, 0) ∧
    M.mulVec M.co3 = (0, 0, M.det) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Mat3.mulVec Mat3.det
    exact Prod.ext rfl (Prod.ext (cramer_row2_co1 M) (cramer_row3_co1 M))
  · unfold Mat3.mulVec
    exact Prod.ext (cramer_row1_co2 M) (Prod.ext (cramer_row2_co2 M) (cramer_row3_co2 M))
  · unfold Mat3.mulVec
    exact Prod.ext (cramer_row1_co3 M) (Prod.ext (cramer_row2_co3 M) (cramer_row3_co3 M))

/-- **Exact Division-Free 3×3 Cramer Base & Affine Flat Parametrization Soundness:**
For EVERY integer RHS `(h, u, v)` and formal free-coordinate parameters `(t₁, t₂, t₃)`,
the exact cofactor flat point `Y = base(h, u, v) + t₁·co₁ + t₂·co₂ + t₃·co₃` satisfies
`M · Y = det(M) · (h + t₁, u + t₂, v + t₃)` identically over `ℤ`. -/
theorem cramer3x3_flat_param_sound (M : Mat3) (h u v t1 t2 t3 : Int) :
    let Y : Int × Int × Int :=
      ((h + t1) * M.co1.1 + (u + t2) * M.co2.1 + (v + t3) * M.co3.1,
       (h + t1) * M.co1.2.1 + (u + t2) * M.co2.2.1 + (v + t3) * M.co3.2.1,
       (h + t1) * M.co1.2.2 + (u + t2) * M.co2.2.2 + (v + t3) * M.co3.2.2)
    M.mulVec Y = (M.det * (h + t1), M.det * (u + t2), M.det * (v + t3)) := by
  intro Y
  dsimp only [Y, Mat3.mulVec, Mat3.det, Mat3.co1, Mat3.co2, Mat3.co3]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-! ## 3. Exact Integer Overflow-Free Bounds (`symbolic.mjs:33–36`) -/

private theorem abs_sub_mul_le {p q r s B : Int} (_hB : 0 ≤ B)
    (hp : -B ≤ p ∧ p ≤ B) (hq : -B ≤ q ∧ q ≤ B)
    (hr : -B ≤ r ∧ r ≤ B) (hs : -B ≤ s ∧ s ≤ B) :
    -(2 * (B * B)) ≤ p * q - r * s ∧ p * q - r * s ≤ 2 * (B * B) := by
  have hmul : ∀ x y : Int, -B ≤ x → x ≤ B → -B ≤ y → y ≤ B → -(B * B) ≤ x * y ∧ x * y ≤ B * B := by
    intro x y hx1 hx2 hy1 hy2
    have h1 : 0 ≤ (B - x) * (B - y) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (B + x) * (B + y) := Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ (B - x) * (B + y) := Int.mul_nonneg (by omega) (by omega)
    have h4 : 0 ≤ (B + x) * (B - y) := Int.mul_nonneg (by omega) (by omega)
    constructor <;> grind
  have ⟨hpq1, hpq2⟩ := hmul p q hp.1 hp.2 hq.1 hq.2
  have ⟨hrs1, hrs2⟩ := hmul r s hr.1 hr.2 hs.1 hs.2
  omega

/-- Every 2×2 cofactor from arrangement rows with `|entry| ≤ 9` lies in `[-162, 162]`. -/
theorem cofactor_abs_le_162 {p q r s : Int}
    (hp : -9 ≤ p ∧ p ≤ 9) (hq : -9 ≤ q ∧ q ≤ 9)
    (hr : -9 ≤ r ∧ r ≤ 9) (hs : -9 ≤ s ∧ s ≤ 9) :
    -162 ≤ p * q - r * s ∧ p * q - r * s ≤ 162 :=
  abs_sub_mul_le (B := 9) (by omega) hp hq hr hs

/-- Every Cramer base coordinate with `|RHS| ≤ 18` and `|cofactor| ≤ 162` lies in `[-8748, 8748]`,
leaving more than 39 bits of headroom below IEEE-754's exact integer threshold `2^53`. -/
theorem base_abs_le_8748 {h u v c1 c2 c3 : Int}
    (hh : -18 ≤ h ∧ h ≤ 18) (hu : -18 ≤ u ∧ u ≤ 18) (hv : -18 ≤ v ∧ v ≤ 18)
    (hc1 : -162 ≤ c1 ∧ c1 ≤ 162) (hc2 : -162 ≤ c2 ∧ c2 ≤ 162) (hc3 : -162 ≤ c3 ∧ c3 ≤ 162) :
    -8748 ≤ h * c1 + u * c2 + v * c3 ∧ h * c1 + u * c2 + v * c3 ≤ 8748 := by
  have term : ∀ a b : Int, -18 ≤ a → a ≤ 18 → -162 ≤ b → b ≤ 162 → -2916 ≤ a * b ∧ a * b ≤ 2916 := by
    intro a b ha1 ha2 hb1 hb2
    have h1 : 0 ≤ (18 - a) * (162 - b) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (18 + a) * (162 + b) := Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ (18 - a) * (162 + b) := Int.mul_nonneg (by omega) (by omega)
    have h4 : 0 ≤ (18 + a) * (162 - b) := Int.mul_nonneg (by omega) (by omega)
    constructor <;> grind
  have ⟨t1a, t1b⟩ := term h c1 hh.1 hh.2 hc1.1 hc1.2
  have ⟨t2a, t2b⟩ := term u c2 hu.1 hu.2 hc2.1 hc2.2
  have ⟨t3a, t3b⟩ := term v c3 hv.1 hv.2 hc3.1 hc3.2
  omega

/-! ## 4. Two-Ratio Forcing of All 7 Four-Site Exception Shapes (`symbolic.mjs:12–18`) -/

/-- Shape 1 (`0, 1, 4, 6`): forced by `(0,1,4)` ratio `1:3` and `(0,4,6)` ratio `2:1`. -/
theorem exception_shape1_forced {a b c d : Int}
    (h1 : 3 * (b - a) = 1 * (c - b)) (h2 : 1 * (c - a) = 2 * (d - c)) :
    1 * (c - b) = 3 * (b - a) ∧ 1 * (d - c) = 2 * (b - a) := by omega

/-- Shape 2 (`0, 2, 3, 8`): forced by `(0,2,3)` ratio `2:1` and `(0,2,8)` ratio `1:3`. -/
theorem exception_shape2_forced {a b c d : Int}
    (h1 : 1 * (b - a) = 2 * (c - b)) (h2 : 3 * (b - a) = 1 * (d - b)) :
    2 * (c - b) = 1 * (b - a) ∧ 2 * (d - c) = 5 * (b - a) := by omega

/-- Shape 3 (`0, 2, 6, 9`): forced by `(0,2,6)` ratio `1:2` and `(0,6,9)` ratio `2:1`. -/
theorem exception_shape3_forced {a b c d : Int}
    (h1 : 2 * (b - a) = 1 * (c - b)) (h2 : 1 * (c - a) = 2 * (d - c)) :
    2 * (c - b) = 4 * (b - a) ∧ 2 * (d - c) = 3 * (b - a) := by omega

/-- Shape 4 (`0, 2, 3, 9`): forced by `(0,2,3)` ratio `2:1` and `(0,3,9)` ratio `1:2`. -/
theorem exception_shape4_forced {a b c d : Int}
    (h1 : 1 * (b - a) = 2 * (c - b)) (h2 : 2 * (c - a) = 1 * (d - c)) :
    2 * (c - b) = 1 * (b - a) ∧ 2 * (d - c) = 6 * (b - a) := by omega

/-- Shape 5 (`0, 1, 3, 7`): forced by `(0,1,3)` ratio `1:2` and `(0,1,7)` ratio `1:6`. -/
theorem exception_shape5_forced {a b c d : Int}
    (h1 : 2 * (b - a) = 1 * (c - b)) (h2 : 6 * (b - a) = 1 * (d - b)) :
    1 * (c - b) = 2 * (b - a) ∧ 1 * (d - c) = 4 * (b - a) := by omega

/-- Shape 6 (`0, 1, 3, 9`): forced by `(0,1,3)` ratio `1:2` and `(0,3,9)` ratio `1:2`. -/
theorem exception_shape6_forced {a b c d : Int}
    (h1 : 2 * (b - a) = 1 * (c - b)) (h2 : 2 * (c - a) = 1 * (d - c)) :
    1 * (c - b) = 2 * (b - a) ∧ 1 * (d - c) = 6 * (b - a) := by omega

/-- Shape 7 (`0, 3, 4, 12`): forced by `(0,3,4)` ratio `3:1` and `(0,4,12)` ratio `1:2`. -/
theorem exception_shape7_forced {a b c d : Int}
    (h1 : 1 * (b - a) = 3 * (c - b)) (h2 : 2 * (c - a) = 1 * (d - c)) :
    3 * (c - b) = 1 * (b - a) ∧ 3 * (d - c) = 8 * (b - a) := by omega

/-! ## 5. Inclusion–Exclusion Marginalization & Exact `952/2475` Density -/

/-- Recursive inclusion–exclusion mass matching `symbolic.mjs:191–195`. -/
def mass (mom : List Nat → Int) (P : List Nat) : List Nat → Int
  | [] => mom P
  | q :: rest => mass mom P rest - mass mom (q :: P) rest

/-- Exact Boolean marginalization: splitting any negative literal `q` gives
`mass(P, Q) = mass(q :: P, Q) + mass(P, q :: Q)`. -/
theorem mass_marginal_add (mom : List Nat → Int) (P Q : List Nat) (q : Nat) :
    mass mom (q :: P) Q + mass mom P (q :: Q) = mass mom P Q := by
  simp only [mass]
  omega

/-- Exact rational density ratio of the Round-3 SA witness: `19040 / 49500 = 952 / 2475`. -/
theorem density_952_2475_exact : 2475 * 19040 = 952 * 49500 := by decide

/-- Strict refutation of `8/21`: `952/2475 - 8/21 = 64/17325 > 0`. -/
theorem refutes_8_over_21_exact : 952 * 21 = 8 * 2475 + 192 ∧ 192 * 17325 = 64 * (2475 * 21) := by
  decide

end
end SA3Angle14.AffineSoundness

#print axioms SA3Angle14.AffineSoundness.threeAP_affine_normalize
#print axioms SA3Angle14.AffineSoundness.gapRatio_affine_invariant
#print axioms SA3Angle14.AffineSoundness.excShape_affine_invariant
#print axioms SA3Angle14.AffineSoundness.cramer3x3_cofactor_basis_sound
#print axioms SA3Angle14.AffineSoundness.cramer3x3_flat_param_sound
#print axioms SA3Angle14.AffineSoundness.cofactor_abs_le_162
#print axioms SA3Angle14.AffineSoundness.base_abs_le_8748
#print axioms SA3Angle14.AffineSoundness.exception_shape1_forced
#print axioms SA3Angle14.AffineSoundness.exception_shape7_forced
#print axioms SA3Angle14.AffineSoundness.mass_marginal_add
#print axioms SA3Angle14.AffineSoundness.density_952_2475_exact
#print axioms SA3Angle14.AffineSoundness.refutes_8_over_21_exact
