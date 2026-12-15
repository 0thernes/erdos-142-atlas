-- SPDX-License-Identifier: Apache-2.0
import PlanarNotch.UniformGap
import PlanarNotch.MeasureBridge

/-!
# Theorems 3 & 4: All-β ∈ (1/12, 1/8] Finite Dyadic Grid Obstruction & Arbitrary-Deletion
# Exponential Lower Bound via 2D Lebesgue Measure

Modular top-level construction of the explicit finite witness set `F : Finset Pt` in `Dℤ²`
(`η = 2^(-L0)`, `d = L0 + 4`, `ρ = 2^(-d) = η / 16`, `D = ρ / 24 = η / 384`) for EVERY
real `β ∈ (1/12, 1/8]` and EVERY integer scale `L0` with `η ≤ (12β - 1) / 5120`.
-/

namespace PlanarNotch.FiniteGrid

open PlanarNotch.Palomar
open PlanarNotch.Core
open PlanarNotch.UniformGap
open PlanarNotch.MeasureBridge
open MeasureTheory

noncomputable section

/-! ## 1. Purely Algebraic Notch Lipschitz & Grid Disjointness Lemmas -/

theorem G_lip {β τ q : ℝ} (hβ : β ≤ 1 / 8) (hτ : 0 ≤ τ) (hq : 0 ≤ q) :
    G β τ - G β (τ + q) ≤ 3 * q := by
  unfold G
  have hd1 : 0 < 1 + 8 * τ := by linarith
  have hd2 : 0 < 1 + 8 * (τ + q) := by linarith
  have hd : 0 < (1 + 8 * τ) * (1 + 8 * (τ + q)) := mul_pos hd1 hd2
  have hdiff :
      (β - τ) * (1 - 8 * τ) / (1 + 8 * τ) - (β - (τ + q)) * (1 - 8 * (τ + q)) / (1 + 8 * (τ + q)) =
        q * (1 + 16 * β - 16 * τ - 8 * q - 64 * τ ^ 2 - 64 * τ * q) /
          ((1 + 8 * τ) * (1 + 8 * (τ + q))) := by
    field_simp [hd1.ne', hd2.ne']; ring
  rw [hdiff, div_le_iff₀ hd]
  have hnum : 1 + 16 * β - 16 * τ - 8 * q - 64 * τ ^ 2 - 64 * τ * q ≤ 3 := by
    nlinarith only [hβ, hτ, hq]
  have hden : 1 ≤ (1 + 8 * τ) * (1 + 8 * (τ + q)) := by nlinarith only [hτ, hq]
  nlinarith only [hq, hnum, hden]

theorem onGrid_disjoint_transTri {D η : ℝ} (hη : 0 < η) (hD : η / 1024 < D)
    {v w : Pt} (hv : OnGrid D v) (hw : OnGrid D w) (hne : v ≠ w) :
    Disjoint ((fun u : Pt => addPt v u) '' TransTri η)
             ((fun u : Pt => addPt w u) '' TransTri η) := by
  rw [Set.disjoint_left]
  rintro p ⟨u1, hu1, rfl⟩ ⟨u2, hu2, heq⟩
  obtain ⟨vx, vy, hvx, hvy⟩ := hv
  obtain ⟨wx, wy, hwx, hwy⟩ := hw
  have hD_pos : 0 < D := by linarith
  have h1 : v.1 - w.1 = u2.1 - u1.1 := by
    have := congrArg Prod.fst heq; simp only [addPt] at this; linarith
  have h2 : v.2 - w.2 = u2.2 - u1.2 := by
    have := congrArg Prod.snd heq; simp only [addPt] at this; linarith
  have hbound : ∀ (a b : ℤ) (x y : ℝ), 0 ≤ x → x ≤ η / 1024 → 0 ≤ y → y ≤ η / 1024 →
      (a : ℝ) * D - (b : ℝ) * D = y - x → a = b := by
    intro a b x y hx0 hx1 hy0 hy1 hab
    have hlt1 : ((a - b : ℤ) : ℝ) * D < 1 * D := by push_cast; linarith
    have hlt2 : (-1 : ℝ) * D < ((a - b : ℤ) : ℝ) * D := by push_cast; linarith
    have ha1 : ((a - b : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      have := lt_of_mul_lt_mul_right hlt1 hD_pos.le; norm_num at this ⊢; exact this
    have ha2 : ((-1 : ℤ) : ℝ) < ((a - b : ℤ) : ℝ) := by
      have := lt_of_mul_lt_mul_right hlt2 hD_pos.le; norm_num at this ⊢; exact this
    have hz1 : a - b < 1 := by exact_mod_cast ha1
    have hz2 : -1 < a - b := by exact_mod_cast ha2
    omega
  have hx_eq : vx = wx := hbound vx wx u1.1 u2.1 (le_trans hu1.1 hu1.2.1) hu1.2.2
    (le_trans hu2.1 hu2.2.1) hu2.2.2 (by linarith)
  have hy_eq : vy = wy := hbound vy wy u1.2 u2.2 hu1.1 (le_trans hu1.2.1 hu1.2.2)
    hu2.1 (le_trans hu2.2.1 hu2.2.2) (by linarith)
  apply hne
  ext <;> simp [hvx, hvy, hwx, hwy, hx_eq, hy_eq]

theorem onGrid_rho_24 {d : ℕ} {ρ D : ℝ} (hρ : ρ = 1 / (2 : ℝ) ^ d) (hD : D = ρ / 24)
    {p : Pt} (kx ky cx cy : ℤ)
    (hx : p.1 = (kx : ℝ) * ρ + (cx : ℝ) / 24)
    (hy : p.2 = (ky : ℝ) * ρ + (cy : ℝ) / 24) :
    OnGrid D p := by
  have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
  refine ⟨24 * kx + cx * (2 : ℤ) ^ d, 24 * ky + cy * (2 : ℤ) ^ d, ?_, ?_⟩
  · rw [hx, hD, hρ]; push_cast; field_simp [hpos]
  · rw [hy, hD, hρ]; push_cast; field_simp [hpos]

theorem onGrid_of_rho {ρ D : ℝ} (hD : D = ρ / 24) {p : Pt} (hp : OnGrid ρ p) : OnGrid D p := by
  obtain ⟨kx, ky, hkx, hky⟩ := hp
  refine ⟨24 * kx, 24 * ky, ?_, ?_⟩
  · rw [hkx, hD]; push_cast; ring
  · rw [hky, hD]; push_cast; ring

theorem baryTreeList_onGrid {d : ℕ} {D : ℝ} (hD : D = 1 / (24 * (2 : ℝ) ^ d))
    {v0 v1 v2 : Pt} (hv0 : OnGrid D v0)
    (c1x c1y c2x c2y : ℤ)
    (h1x : v1.1 - v0.1 = (c1x : ℝ) / 24) (h1y : v1.2 - v0.2 = (c1y : ℝ) / 24)
    (h2x : v2.1 - v0.1 = (c2x : ℝ) / 24) (h2y : v2.2 - v0.2 = (c2y : ℝ) / 24)
    {n0 n1 n2 : ℕ} (hsum : n0 + n1 + n2 = 2 ^ d) :
    ∀ w ∈ baryTreeList v0 v1 v2 d n0 n1 n2, OnGrid D w := by
  intro w hw
  obtain ⟨m0, m1, m2, hm, rfl⟩ := baryTreeList_spec v0 v1 v2 d n0 n1 n2 hsum w hw
  obtain ⟨kx, ky, hkx, hky⟩ := hv0
  have hmR : (m0 : ℝ) + (m1 : ℝ) + (m2 : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hm
  have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
  refine ⟨kx + (m1 : ℤ) * c1x + (m2 : ℤ) * c2x, ky + (m1 : ℤ) * c1y + (m2 : ℤ) * c2y, ?_, ?_⟩
  · simp only [baryPt]
    have hstep : ((m0 : ℝ) * v0.1 + (m1 : ℝ) * v1.1 + (m2 : ℝ) * v2.1) / (2 : ℝ) ^ d =
        v0.1 + (m1 : ℝ) * (v1.1 - v0.1) / (2 : ℝ) ^ d + (m2 : ℝ) * (v2.1 - v0.1) / (2 : ℝ) ^ d := by
      field_simp [hpos]
      have : (m0 : ℝ) * v0.1 = ((2 : ℝ) ^ d - (m1 : ℝ) - (m2 : ℝ)) * v0.1 := by congr 1; linarith
      rw [this]; ring
    rw [hstep, h1x, h2x, hkx, hD]; push_cast; field_simp [hpos]
  · simp only [baryPt]
    have hstep : ((m0 : ℝ) * v0.2 + (m1 : ℝ) * v1.2 + (m2 : ℝ) * v2.2) / (2 : ℝ) ^ d =
        v0.2 + (m1 : ℝ) * (v1.2 - v0.2) / (2 : ℝ) ^ d + (m2 : ℝ) * (v2.2 - v0.2) / (2 : ℝ) ^ d := by
      field_simp [hpos]
      have : (m0 : ℝ) * v0.2 = ((2 : ℝ) ^ d - (m1 : ℝ) - (m2 : ℝ)) * v0.2 := by congr 1; linarith
      rw [this]; ring
    rw [hstep, h1y, h2y, hky, hD]; push_cast; field_simp [hpos]

theorem baryTreeList_convex {P : Pt → Prop}
    (hconv : ∀ p0 p1 p2 : Pt, P p0 → P p1 → P p2 →
      ∀ c1 c2 : ℝ, 0 ≤ c1 → 0 ≤ c2 → c1 + c2 ≤ 1 →
        P ((1 - c1 - c2) * p0.1 + c1 * p1.1 + c2 * p2.1,
           (1 - c1 - c2) * p0.2 + c1 * p1.2 + c2 * p2.2))
    {v0 v1 v2 u : Pt}
    (h0 : P (addPt v0 u)) (h1 : P (addPt v1 u)) (h2 : P (addPt v2 u))
    {d n0 n1 n2 : ℕ} (hsum : n0 + n1 + n2 = 2 ^ d) :
    ∀ w ∈ baryTreeList v0 v1 v2 d n0 n1 n2, P (addPt w u) := by
  intro w hw
  obtain ⟨m0, m1, m2, hm, rfl⟩ := baryTreeList_spec v0 v1 v2 d n0 n1 n2 hsum w hw
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hmR : (m0 : ℝ) + (m1 : ℝ) + (m2 : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hm
  have hc1 : 0 ≤ (m1 : ℝ) / (2 : ℝ) ^ d := by positivity
  have hc2 : 0 ≤ (m2 : ℝ) / (2 : ℝ) ^ d := by positivity
  have hc12 : (m1 : ℝ) / (2 : ℝ) ^ d + (m2 : ℝ) / (2 : ℝ) ^ d ≤ 1 := by
    rw [← add_div, div_le_one hpos]; linarith
  have hP := hconv (addPt v0 u) (addPt v1 u) (addPt v2 u) h0 h1 h2
    ((m1 : ℝ) / (2 : ℝ) ^ d) ((m2 : ℝ) / (2 : ℝ) ^ d) hc1 hc2 hc12
  have heq :
      ((1 - (m1 : ℝ) / (2 : ℝ) ^ d - (m2 : ℝ) / (2 : ℝ) ^ d) * (addPt v0 u).1 +
          (m1 : ℝ) / (2 : ℝ) ^ d * (addPt v1 u).1 + (m2 : ℝ) / (2 : ℝ) ^ d * (addPt v2 u).1,
       (1 - (m1 : ℝ) / (2 : ℝ) ^ d - (m2 : ℝ) / (2 : ℝ) ^ d) * (addPt v0 u).2 +
          (m1 : ℝ) / (2 : ℝ) ^ d * (addPt v1 u).2 + (m2 : ℝ) / (2 : ℝ) ^ d * (addPt v2 u).2) =
      addPt (baryPt v0 v1 v2 d m0 m1 m2) u := by
    have hm0 : 1 - (m1 : ℝ) / (2 : ℝ) ^ d - (m2 : ℝ) / (2 : ℝ) ^ d = (m0 : ℝ) / (2 : ℝ) ^ d := by
      field_simp [hpos.ne']; linarith
    ext
    · simp only [addPt, baryPt, hm0]; field_simp [hpos.ne']; linear_combination u.1 * hmR
    · simp only [addPt, baryPt, hm0]; field_simp [hpos.ne']; linear_combination u.2 * hmR
  rwa [heq] at hP

/-! ## 2. Top-Level Grid Configuration & Site Lists -/

def gEta (L0 : ℕ) : ℝ := (2 : ℝ) ^ (-(L0 : ℤ))
def gRho (L0 : ℕ) : ℝ := 1 / (2 : ℝ) ^ (L0 + 4)
def gStepD (L0 : ℕ) : ℝ := gRho L0 / 24
def gKStart (β : ℝ) (L0 : ℕ) : ℕ := Nat.ceil (((9 / 10 : ℝ) * anchorM β) / gRho L0)
def gKAnchor (β : ℝ) (L0 i bIdx : ℕ) : ℕ := gKStart β L0 + 16 * i + bIdx
def gAVal (β : ℝ) (L0 i bIdx : ℕ) : ℝ := (gKAnchor β L0 i bIdx : ℝ) * gRho L0
def gTauStar (β : ℝ) (L0 i : ℕ) : ℝ := (β - gAVal β L0 i 0 - 2 * gEta L0) / (1 + 8 * gAVal β L0 i 0)
def gKTau (β : ℝ) (L0 i : ℕ) : ℕ := 1 + Nat.ceil (gTauStar β L0 i / gRho L0)
def gTauVal (β : ℝ) (L0 i : ℕ) : ℝ := (gKTau β L0 i : ℝ) * gRho L0
def gKU (β : ℝ) (L0 i : ℕ) : ℕ := Nat.ceil ((1 - 8 * gTauVal β L0 i) * gAVal β L0 i 0 / gRho L0)
def gUVal (β : ℝ) (L0 i : ℕ) : ℝ := (gKU β L0 i : ℝ) * gRho L0
def gEVal (β : ℝ) (L0 i : ℕ) : ℝ := gUVal β L0 i - (1 - 8 * gTauVal β L0 i) * gAVal β L0 i 0
def gKZ (β : ℝ) (L0 i bIdx : ℕ) : ℤ := 2 * (gKAnchor β L0 (i + 1) bIdx : ℤ) - (gKU β L0 i : ℤ)
def gZVal (β : ℝ) (L0 i bIdx : ℕ) : ℝ := (gKZ β L0 i bIdx : ℝ) * gRho L0
def gCBits (β : ℝ) (L0 i : ℕ) : ℕ := 8 * gKTau β L0 i
def gBBits (β : ℝ) (L0 i : ℕ) : ℕ :=
  Int.toNat (((gKU β L0 i : ℤ) - (gKAnchor β L0 i 0 : ℤ)) * (2 : ℤ) ^ (L0 + 4) +
    8 * (gKTau β L0 i : ℤ) * (gKAnchor β L0 i 0 : ℤ))
def gNT0 (β : ℝ) (L0 i bA bP : ℕ) : ℕ := 16 * (gKAnchor β L0 i bA - bP)
def gNT1 (β : ℝ) (L0 i bA bP : ℕ) : ℕ := 2 ^ (L0 + 4) - gNT0 β L0 i bA bP
def gNX0 (β : ℝ) (L0 j : ℕ) : ℕ := 12 * gKTau β L0 j - 2 ^ (L0 + 4)
def gNX2 (β : ℝ) (L0 j bZ i bA : ℕ) : ℕ :=
  Int.toNat (8 * (2 * gKZ β L0 j bZ - 2 * (gKAnchor β L0 i bA : ℤ) + (gKTau β L0 j : ℤ)))
def gNX1 (β : ℝ) (L0 j bZ i bA : ℕ) : ℕ := 2 ^ (L0 + 4) - gNX0 β L0 j - gNX2 β L0 j bZ i bA

def gCommonLow (L0 : ℕ) : List Pt :=
  [(0, 1 / 8), (gRho L0, 1 / 8), (1 / 2, 1 / 8), (gRho L0 + 1 / 2, 1 / 8)]

def gAnchorPts (β : ℝ) (L0 i bA : ℕ) : List Pt :=
  let α := gAVal β L0 i bA
  [ptH α, ptHbar α, ptA α, ptA' α, ptB α, ptD1 α, ptD1bar α, ptD2 α] ++
  (([0, 1] : List ℕ).flatMap fun (bP : ℕ) =>
    (1 / 2 - α + 2 * ((bP : ℝ) * gRho L0), 1 / 4) ::
    baryTreeList (ptA α) (ptA' α) (ptA' α) (L0 + 4) (gNT0 β L0 i bA bP) (gNT1 β L0 i bA bP) 0)

def gStagePts (β : ℝ) (L0 j : ℕ) : List Pt :=
  let n := chainLen β (gEta L0)
  [(gUVal β L0 j, 1 / 2 + gTauVal β L0 j), (gUVal β L0 j, gTauVal β L0 j)] ++
  ((List.range (L0 + 5)).map fun m => binWalkPt (gAVal β L0 j 0) (gRho L0) (gCBits β L0 j) (gBBits β L0 j) m) ++
  (([0, 1] : List ℕ).flatMap fun (bZ : ℕ) =>
    (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) ::
    ((List.range (n + 1)).flatMap fun i =>
      ([0, 1] : List ℕ).flatMap fun (bA : ℕ) =>
        let α := gAVal β L0 i bA
        (2 * gZVal β L0 j bZ + 1 / 6 - α + 1 / 2, 1 / 3 - 2 * gTauVal β L0 j) ::
        baryTreeList (ptH α) (ptD1 α) (ptD2 α) (L0 + 4)
          (gNX0 β L0 j) (gNX1 β L0 j bZ i bA) (gNX2 β L0 j bZ i bA)))

def gAllPts (β : ℝ) (L0 : ℕ) : List Pt :=
  let n := chainLen β (gEta L0)
  gCommonLow L0 ++
  ((List.range (n + 1)).flatMap fun i => ([0, 1] : List ℕ).flatMap fun (bA : ℕ) => gAnchorPts β L0 i bA) ++
  ((List.range n).flatMap fun j => gStagePts β L0 j)

/-! ## 3. Modular Parameter & Geometry Lemmas -/

private lemma gScale_basics {β : ℝ} {L0 : ℕ}
    (_hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120) :
    0 < gEta L0 ∧ gEta L0 = 16 * gRho L0 ∧ 0 < gRho L0 ∧
    gEta L0 ≤ anchorM β / 256 ∧ gEta L0 ≤ 1 / 10240 ∧
    gEta L0 / 1024 < gStepD L0 ∧ 3 ≤ L0 := by
  have hη_eq : gEta L0 = 1 / (2 : ℝ) ^ L0 := by simp only [gEta, zpow_neg, zpow_natCast, one_div]
  have hη_pos : 0 < gEta L0 := by rw [hη_eq]; positivity
  have hρ_pos : 0 < gRho L0 := by simp only [gRho]; positivity
  have h16 : gEta L0 = 16 * gRho L0 := by
    rw [hη_eq]; simp only [gRho, pow_add]; norm_num; field_simp
  have hη_M : gEta L0 ≤ anchorM β / 256 := by simp only [anchorM]; linarith
  have hη_small : gEta L0 ≤ 1 / 10240 := by linarith
  have hD_gt : gEta L0 / 1024 < gStepD L0 := by simp only [gStepD]; linarith
  have hL0 : 3 ≤ L0 := by
    by_contra hlt; push Not at hlt
    have hpow : (2 : ℝ) ^ L0 ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hη_eq] at hη_small
    have : (1 : ℝ) / 4 ≤ 1 / (2 : ℝ) ^ L0 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  exact ⟨hη_pos, h16, hρ_pos, hη_M, hη_small, hD_gt, hL0⟩

private lemma gAVal_bounds {β : ℝ} {L0 i bIdx : ℕ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120)
    (hi : i ≤ chainLen β (gEta L0)) (hb : bIdx ≤ 1) :
    (9 / 10) * anchorM β ≤ gAVal β L0 i bIdx ∧ gAVal β L0 i bIdx ≤ (19 / 20) * anchorM β := by
  obtain ⟨hη_pos, h16, hρ_pos, hη_M, _, _, _⟩ := gScale_basics hβ_lo hβ_hi hη_le
  set M := anchorM β
  set a_lo : ℝ := (9 / 10) * M
  have hkLo : a_lo ≤ (gKStart β L0 : ℝ) * gRho L0 :=
    (div_le_iff₀ hρ_pos).mp (Nat.le_ceil (a_lo / gRho L0))
  have hkHi : (gKStart β L0 : ℝ) * gRho L0 < a_lo + gRho L0 := by
    have hM_pos : 0 < M := by simp only [M, anchorM]; linarith
    have h := Nat.ceil_lt_add_one (show 0 ≤ a_lo / gRho L0 by positivity)
    have hsub : (gKStart β L0 : ℝ) - 1 < a_lo / gRho L0 := by simp only [gKStart, a_lo, M] at h ⊢; linarith
    have hmul := (lt_div_iff₀ hρ_pos).mp hsub
    linarith
  have hiR : (i : ℝ) ≤ (chainLen β (gEta L0) : ℝ) := by exact_mod_cast hi
  have hbR : (bIdx : ℝ) ≤ 1 := by exact_mod_cast hb
  have hn_le : (chainLen β (gEta L0) : ℝ) ≤ (12 * β - 1) / (800 * gEta L0) :=
    Nat.floor_le (div_nonneg (by linarith) (by linarith))
  have hnη : (chainLen β (gEta L0) : ℝ) * gEta L0 ≤ M / 40 := by
    have h1 := mul_le_mul_of_nonneg_right hn_le hη_pos.le
    have h2 : ((12 * β - 1) / (800 * gEta L0)) * gEta L0 = M / 40 := by
      simp only [M, anchorM]; field_simp [hη_pos.ne']; ring
    linarith
  have hiη : (i : ℝ) * gEta L0 ≤ M / 40 := le_trans (mul_le_mul_of_nonneg_right hiR hη_pos.le) hnη
  have ha_eq : gAVal β L0 i bIdx = (gKStart β L0 : ℝ) * gRho L0 + (i : ℝ) * gEta L0 + (bIdx : ℝ) * gRho L0 := by
    simp only [gAVal, gKAnchor]; push_cast; rw [h16]; ring
  rw [ha_eq]
  refine ⟨by nlinarith only [hkLo, hη_pos, hρ_pos, Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) bIdx], ?_⟩
  have hρ_le : (bIdx : ℝ) * gRho L0 ≤ gRho L0 := by nlinarith only [hbR, hρ_pos]
  have hM_pos' : 0 < anchorM β := by simp only [anchorM]; linarith
  simp only [a_lo, M] at hkHi hiη ⊢
  linarith only [hkHi, hiη, hρ_le, h16, hη_M, hM_pos']

private lemma gStage_props {β : ℝ} {L0 j : ℕ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120)
    (hj : j < chainLen β (gEta L0)) :
    1 / 12 < gTauStar β L0 j ∧
    gRho L0 ≤ gTauVal β L0 j - gTauStar β L0 j ∧ gTauVal β L0 j - gTauStar β L0 j < 2 * gRho L0 ∧
    1 / 12 < gTauVal β L0 j ∧ gTauVal β L0 j < β ∧ 1 / 4 < 1 - 8 * gTauVal β L0 j ∧
    0 ≤ gEVal β L0 j ∧ gEVal β L0 j < gRho L0 ∧
    (∀ bIdx ≤ 1, 0 < gZVal β L0 j bIdx - (β - gTauVal β L0 j) ∧
                 gZVal β L0 j bIdx - (β - gTauVal β L0 j) < 5 * gRho L0) ∧
    (∀ u ∈ TransTri (gEta L0),
      inN β (addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u) ∧
      inL β (addPt (gUVal β L0 j, gTauVal β L0 j) u) ∧
      (∀ bIdx ≤ 1, inH β (addPt (gZVal β L0 j bIdx, 1 / 2 - gTauVal β L0 j) u))) ∧
    gCBits β L0 j < 2 ^ (L0 + 4) ∧
    ((gBBits β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) = gEVal β L0 j / gRho L0 ∧ gBBits β L0 j < 2 ^ (L0 + 4)) ∧
    binWalkPt (gAVal β L0 j 0) (gRho L0) (gCBits β L0 j) (gBBits β L0 j) (L0 + 4) =
      (gUVal β L0 j, gTauVal β L0 j) := by
  obtain ⟨hη_pos, h16, hρ_pos, hη_M, hη_small, _, _⟩ := gScale_basics hβ_lo hβ_hi hη_le
  set M := anchorM β
  set a_lo : ℝ := (9 / 10) * M
  have hM_pos : 0 < M := by simp only [M, anchorM]; linarith
  have hM_le : M ≤ 1 / 40 := by simp only [M, anchorM]; linarith
  have haj := gAVal_bounds (i := j) (bIdx := 0) hβ_lo hβ_hi hη_le hj.le (by omega)
  have ha0 : 0 < gAVal β L0 j 0 := by linarith only [haj.1, hM_pos]
  have ha40 : gAVal β L0 j 0 ≤ 1 / 40 := by linarith only [haj.2, hM_le]
  have hden_pos : 0 < 1 + 8 * gAVal β L0 j 0 := by linarith
  have hts_gt : 1 / 12 < gTauStar β L0 j := by
    simp only [gTauStar]; rw [lt_div_iff₀ hden_pos]
    have h12 : 12 * (β - gAVal β L0 j 0 - 2 * gEta L0) - (1 + 8 * gAVal β L0 j 0) =
        20 * M - 20 * gAVal β L0 j 0 - 24 * gEta L0 := by simp only [M, anchorM]; ring
    linarith only [h12, haj.2, hη_M, hM_pos]
  have htau_lo : gRho L0 ≤ gTauVal β L0 j - gTauStar β L0 j := by
    have h1 := (div_le_iff₀ hρ_pos).mp (Nat.le_ceil (gTauStar β L0 j / gRho L0))
    simp only [gTauVal, gKTau]; push_cast; linarith
  have htau_hi : gTauVal β L0 j - gTauStar β L0 j < 2 * gRho L0 := by
    have h1 := (lt_div_iff₀ hρ_pos).mp (by linarith [Nat.ceil_lt_add_one (show 0 ≤ gTauStar β L0 j / gRho L0 by positivity)] :
      (Nat.ceil (gTauStar β L0 j / gRho L0) : ℝ) - 1 < gTauStar β L0 j / gRho L0)
    simp only [gTauVal, gKTau]; push_cast; linarith
  have htau_gt12 : 1 / 12 < gTauVal β L0 j := by linarith
  have hts_ub1 : gTauStar β L0 j ≤ (β - a_lo) / (1 + 8 * a_lo) := by
    have h18_pos : 0 < 1 + 8 * a_lo := by simp only [a_lo]; linarith
    simp only [gTauStar]; rw [div_le_div_iff₀ hden_pos h18_pos]
    have ha_lo : a_lo ≤ gAVal β L0 j 0 := haj.1
    nlinarith only [ha_lo, hη_pos, hβ_lo, h18_pos]
  have htau_ub_32 : gTauVal β L0 j < 3 / 32 := by
    have h18_pos : 0 < 1 + 8 * a_lo := by simp only [a_lo]; linarith
    have hρ_tiny : gRho L0 ≤ 1 / 163840 := by linarith
    have hlin : (β - a_lo) / (1 + 8 * a_lo) < 3 / 32 - 2 * gRho L0 := by
      rw [div_lt_iff₀ h18_pos]
      have h1 : 1 + 8 * a_lo ≤ 6 / 5 := by simp only [a_lo]; linarith
      have h2 : β - a_lo + 2 * (1 / 163840) * (6 / 5) < (3 / 32) * (1 + 8 * a_lo) := by
        simp only [a_lo, M, anchorM]; linarith
      nlinarith only [hρ_tiny, h1, h2, h18_pos]
    linarith
  have hν_gt : 1 / 4 < 1 - 8 * gTauVal β L0 j := by linarith
  have htau_lt_β_gap : gTauVal β L0 j < β - (1 / 2) * M := by
    have hts_lt : gTauStar β L0 j < β - gAVal β L0 j 0 := by
      simp only [gTauStar]; rw [div_lt_iff₀ hden_pos]
      have hβa : 0 < β - gAVal β L0 j 0 := by linarith
      nlinarith only [ha0, hβa, hη_pos]
    have ha_lo : (9 / 10) * M ≤ gAVal β L0 j 0 := haj.1
    have hη_M' : gEta L0 ≤ M / 256 := hη_M
    linarith only [hts_lt, htau_hi, ha_lo, h16, hη_M', hM_pos]
  have htau_lt_β : gTauVal β L0 j < β := by linarith
  have hua_pos : 0 < (1 - 8 * gTauVal β L0 j) * gAVal β L0 j 0 := mul_pos (by linarith) ha0
  have he_lo : 0 ≤ gEVal β L0 j := by
    have h1 := (div_le_iff₀ hρ_pos).mp (Nat.le_ceil ((1 - 8 * gTauVal β L0 j) * gAVal β L0 j 0 / gRho L0))
    simp only [gEVal, gUVal, gKU]; linarith
  have he_hi : gEVal β L0 j < gRho L0 := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (1 - 8 * gTauVal β L0 j) * gAVal β L0 j 0 / gRho L0 by positivity)
    have hsub : (gKU β L0 j : ℝ) - 1 < (1 - 8 * gTauVal β L0 j) * gAVal β L0 j 0 / gRho L0 := by
      simp only [gKU]; linarith
    have h1 := (lt_div_iff₀ hρ_pos).mp hsub
    simp only [gEVal, gUVal]; linarith
  have hz_props : ∀ bIdx ≤ 1, 0 < gZVal β L0 j bIdx - (β - gTauVal β L0 j) ∧
      gZVal β L0 j bIdx - (β - gTauVal β L0 j) < 5 * gRho L0 := by
    intro bIdx hb
    have hbR : (bIdx : ℝ) ≤ 1 := by exact_mod_cast hb
    have hb0 : (0 : ℝ) ≤ (bIdx : ℝ) := by positivity
    have hz_eq : gZVal β L0 j bIdx = 2 * (gAVal β L0 j 0 + gEta L0 + (bIdx : ℝ) * gRho L0) - gUVal β L0 j := by
      simp only [gZVal, gKZ, gAVal, gKAnchor, gUVal]; push_cast; linarith
    have hts_mul : gTauStar β L0 j * (1 + 8 * gAVal β L0 j 0) = β - gAVal β L0 j 0 - 2 * gEta L0 :=
      div_mul_cancel₀ _ hden_pos.ne'
    have hdiff_id : gZVal β L0 j bIdx - (β - gTauVal β L0 j) =
        (1 + 8 * gAVal β L0 j 0) * (gTauVal β L0 j - gTauStar β L0 j) - gEVal β L0 j + 2 * ((bIdx : ℝ) * gRho L0) := by
      rw [hz_eq]; simp only [gEVal]; linarith
    rw [hdiff_id]
    refine ⟨by nlinarith only [ha0, htau_lo, he_hi, hb0, hρ_pos],
            by nlinarith only [ha0, ha40, htau_lo, htau_hi, he_lo, hbR, hρ_pos]⟩
  have hTrans : ∀ u ∈ TransTri (gEta L0),
      inN β (addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u) ∧
      inL β (addPt (gUVal β L0 j, gTauVal β L0 j) u) ∧
      (∀ bIdx ≤ 1, inH β (addPt (gZVal β L0 j bIdx, 1 / 2 - gTauVal β L0 j) u)) := by
    intro u ⟨hq0, hqp, hp_ub⟩
    have hq_ub : u.2 ≤ gEta L0 / 1024 := le_trans hqp hp_ub
    have hp0 : 0 ≤ u.1 := le_trans hq0 hqp
    have hX_inN : inN β (addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u) := by
      refine ⟨by simp only [addPt]; linarith, by simp only [addPt]; linarith,
              by simp only [addPt]; simp only [gEVal] at he_lo; linarith, ?_⟩
      simp only [addPt]
      have hsub : 1 / 2 + gTauVal β L0 j + u.2 - 1 / 2 = gTauVal β L0 j + u.2 := by ring
      rw [hsub]
      have hlip := G_lip hβ_hi (by linarith : 0 ≤ gTauVal β L0 j) hq0
      have hts_mul : gTauStar β L0 j * (1 + 8 * gAVal β L0 j 0) = β - gAVal β L0 j 0 - 2 * gEta L0 :=
        div_mul_cancel₀ _ hden_pos.ne'
      have h18t_pos : 0 < 1 + 8 * gTauVal β L0 j := by linarith
      have hG_id : G β (gTauVal β L0 j) - gUVal β L0 j =
          ((1 - 8 * gTauVal β L0 j) / (1 + 8 * gTauVal β L0 j)) *
            (2 * gEta L0 - (1 + 8 * gAVal β L0 j 0) * (gTauVal β L0 j - gTauStar β L0 j)) - gEVal β L0 j := by
        unfold G; simp only [gEVal]; field_simp [h18t_pos.ne']
        linear_combination -(1 - 8 * gTauVal β L0 j) * hts_mul
      have hfrac_gt : 1 / 8 < (1 - 8 * gTauVal β L0 j) / (1 + 8 * gTauVal β L0 j) := by
        rw [lt_div_iff₀ h18t_pos]; linarith
      have hbr_gt : (17 / 10) * gEta L0 < 2 * gEta L0 - (1 + 8 * gAVal β L0 j 0) * (gTauVal β L0 j - gTauStar β L0 j) := by
        have : (1 + 8 * gAVal β L0 j 0) * (gTauVal β L0 j - gTauStar β L0 j) ≤ (6 / 5) * (2 * gRho L0) := by
          nlinarith only [ha0, ha40, htau_lo, htau_hi, hρ_pos]
        linarith
      have hG_margin : gEta L0 / 8 < G β (gTauVal β L0 j) - gUVal β L0 j := by
        rw [hG_id]
        have h1 : (1 / 8) * ((17 / 10) * gEta L0) <
            ((1 - 8 * gTauVal β L0 j) / (1 + 8 * gTauVal β L0 j)) *
              (2 * gEta L0 - (1 + 8 * gAVal β L0 j 0) * (gTauVal β L0 j - gTauStar β L0 j)) := by
          nlinarith only [hfrac_gt, hbr_gt, hη_pos]
        linarith
      linarith
    have hu_le : gUVal β L0 j < gAVal β L0 j 0 + gRho L0 := by
      have : (1 - 8 * gTauVal β L0 j) * gAVal β L0 j 0 ≤ gAVal β L0 j 0 := by nlinarith only [ha0, htau_gt12]
      simp only [gEVal] at he_hi; linarith
    have hY_inL : inL β (addPt (gUVal β L0 j, gTauVal β L0 j) u) := by
      simp only [addPt]
      apply inL_left
      · linarith
      · linarith
      · simp only [gEVal] at he_lo; linarith
      · linarith
      · simp only [gEVal] at he_lo; linarith
      · linarith
    have hZ_inH : ∀ bIdx ≤ 1, inH β (addPt (gZVal β L0 j bIdx, 1 / 2 - gTauVal β L0 j) u) := by
      intro bIdx hb
      have hz := hz_props bIdx hb
      simp only [addPt]
      refine ⟨by linarith, by linarith, max_le (by linarith) (by linarith), by linarith⟩
    exact ⟨hX_inN, hY_inL, hZ_inH⟩
  have hcBits_lt : gCBits β L0 j < 2 ^ (L0 + 4) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (L0 + 4) := by positivity
    have h1 : ((8 * gKTau β L0 j : ℕ) : ℝ) < ((2 ^ (L0 + 4) : ℕ) : ℝ) := by
      have hlt : 8 * gTauVal β L0 j < 1 := by linarith
      simp only [gTauVal, gRho] at hlt
      have hdiv : 8 * (gKTau β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) < 1 := by
        have : 8 * ((gKTau β L0 j : ℝ) * (1 / (2 : ℝ) ^ (L0 + 4))) = 8 * (gKTau β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) := by ring
        linarith
      have := (div_lt_iff₀ hpos).mp hdiv
      push_cast; linarith
    exact_mod_cast h1
  have hbBits_props : (gBBits β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) = gEVal β L0 j / gRho L0 ∧ gBBits β L0 j < 2 ^ (L0 + 4) := by
    let zInt : ℤ := ((gKU β L0 j : ℤ) - (gKAnchor β L0 j 0 : ℤ)) * (2 : ℤ) ^ (L0 + 4) +
      8 * (gKTau β L0 j : ℤ) * (gKAnchor β L0 j 0 : ℤ)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (L0 + 4) := by positivity
    have hzInt_eq : (zInt : ℝ) / (2 : ℝ) ^ (L0 + 4) = gEVal β L0 j / gRho L0 := by
      simp only [zInt, gEVal, gUVal, gTauVal, gAVal, gRho]; push_cast; field_simp [hpos.ne']; ring
    have hzInt_nn : 0 ≤ zInt := by
      have hR : (0 : ℝ) ≤ (zInt : ℝ) := by
        have h1 : 0 ≤ gEVal β L0 j / gRho L0 := div_nonneg he_lo hρ_pos.le
        rw [← hzInt_eq, div_nonneg_iff] at h1
        rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha
        · linarith
      exact_mod_cast hR
    have htoNat : ((gBBits β L0 j : ℕ) : ℝ) = (zInt : ℝ) := by
      have h1 : (gBBits β L0 j : ℤ) = zInt := Int.toNat_of_nonneg hzInt_nn
      exact_mod_cast h1
    have hlt : gBBits β L0 j < 2 ^ (L0 + 4) := by
      have hR : ((gBBits β L0 j : ℕ) : ℝ) < ((2 ^ (L0 + 4) : ℕ) : ℝ) := by
        have h1 : gEVal β L0 j / gRho L0 < 1 := (div_lt_one hρ_pos).mpr he_hi
        rw [← hzInt_eq, ← htoNat, div_lt_one hpos] at h1
        exact_mod_cast h1
      exact_mod_cast hR
    exact ⟨by rw [htoNat, hzInt_eq], hlt⟩
  have hWalk_end : binWalkPt (gAVal β L0 j 0) (gRho L0) (gCBits β L0 j) (gBBits β L0 j) (L0 + 4) =
      (gUVal β L0 j, gTauVal β L0 j) := by
    rw [binWalkPt_formula, Nat.mod_eq_of_lt hcBits_lt, Nat.mod_eq_of_lt hbBits_props.2, hbBits_props.1]
    have hpos : (2 : ℝ) ^ (L0 + 4) ≠ 0 := by positivity
    ext
    · simp only [gCBits, gTauVal, gEVal, gRho]; push_cast; field_simp [hpos]; ring
    · simp only [gCBits, gTauVal, gRho]; push_cast; field_simp [hpos]
  exact ⟨hts_gt, htau_lo, htau_hi, htau_gt12, htau_lt_β, hν_gt, he_lo, he_hi, hz_props, hTrans,
         hcBits_lt, hbBits_props, hWalk_end⟩

private lemma gT_weights_valid {β : ℝ} {L0 i bA bP : ℕ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120)
    (hi : i ≤ chainLen β (gEta L0)) (hbA : bA ≤ 1) (hbP : bP ≤ 1) :
    gNT0 β L0 i bA bP + gNT1 β L0 i bA bP = 2 ^ (L0 + 4) ∧
    baryPt (ptA (gAVal β L0 i bA)) (ptA' (gAVal β L0 i bA)) (ptA' (gAVal β L0 i bA)) (L0 + 4)
      (gNT0 β L0 i bA bP) (gNT1 β L0 i bA bP) 0 =
      (5 / 12 - 3 * gAVal β L0 i bA + 4 * ((bP : ℝ) * gRho L0), 1 / 3) := by
  obtain ⟨_, h16, hρ_pos, hη_M, _, _, _⟩ := gScale_basics hβ_lo hβ_hi hη_le
  have ha := gAVal_bounds hβ_lo hβ_hi hη_le hi hbA
  have hM_le : anchorM β ≤ 1 / 40 := by simp only [anchorM]; linarith
  have hk_ge : bP ≤ gKAnchor β L0 i bA := by
    have hbR : (bP : ℝ) ≤ 1 := by exact_mod_cast hbP
    have h1 : ((bP : ℕ) : ℝ) * gRho L0 ≤ (gKAnchor β L0 i bA : ℝ) * gRho L0 := by
      have : gRho L0 ≤ gAVal β L0 i bA := by linarith [ha.1]
      simp only [gAVal] at this; nlinarith only [hbR, hρ_pos, this]
    have h2 : ((bP : ℕ) : ℝ) ≤ (gKAnchor β L0 i bA : ℝ) := le_of_mul_le_mul_right h1 hρ_pos
    exact_mod_cast h2
  have hnT0_le : gNT0 β L0 i bA bP ≤ 2 ^ (L0 + 4) := by
    have hR : ((gNT0 β L0 i bA bP : ℕ) : ℝ) ≤ ((2 ^ (L0 + 4) : ℕ) : ℝ) := by
      have h16a : 16 * gAVal β L0 i bA ≤ 1 := by linarith [ha.2]
      have hsub : ((gKAnchor β L0 i bA - bP : ℕ) : ℝ) = (gKAnchor β L0 i bA : ℝ) - (bP : ℝ) := Nat.cast_sub hk_ge
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (L0 + 4) := by positivity
      simp only [gAVal, gRho] at h16a
      have hmul : 16 * (gKAnchor β L0 i bA : ℝ) ≤ (2 : ℝ) ^ (L0 + 4) := by
        have hdiv : 16 * (gKAnchor β L0 i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) ≤ 1 := by
          have : 16 * ((gKAnchor β L0 i bA : ℝ) * (1 / (2 : ℝ) ^ (L0 + 4))) =
              16 * (gKAnchor β L0 i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) := by ring
          linarith
        have := (div_le_iff₀ hpos).mp hdiv
        linarith
      simp only [gNT0]; push_cast; rw [hsub]; linarith
    exact_mod_cast hR
  refine ⟨by simp only [gNT1]; omega, ?_⟩
  have hpos : (2 : ℝ) ^ (L0 + 4) ≠ 0 := by positivity
  have hsub : ((gKAnchor β L0 i bA - bP : ℕ) : ℝ) = (gKAnchor β L0 i bA : ℝ) - (bP : ℝ) := Nat.cast_sub hk_ge
  have hnT1R : (gNT1 β L0 i bA bP : ℝ) = (2 : ℝ) ^ (L0 + 4) - (gNT0 β L0 i bA bP : ℝ) := by
    have := Nat.cast_sub hnT0_le (R := ℝ); simpa [gNT1] using this
  ext
  · simp only [baryPt, ptA, ptA', hnT1R, gNT0, gAVal, gRho]
    push_cast; rw [hsub]; field_simp [hpos]; ring
  · simp only [baryPt, ptA, ptA', hnT1R]
    field_simp [hpos]; ring

private lemma gx_weights_valid {β : ℝ} {L0 j bZ i bA : ℕ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120)
    (hj : j < chainLen β (gEta L0)) (hbZ : bZ ≤ 1)
    (hi : i ≤ chainLen β (gEta L0)) (hbA : bA ≤ 1) :
    gNX0 β L0 j + gNX1 β L0 j bZ i bA + gNX2 β L0 j bZ i bA = 2 ^ (L0 + 4) ∧
    baryPt (ptH (gAVal β L0 i bA)) (ptD1 (gAVal β L0 i bA)) (ptD2 (gAVal β L0 i bA)) (L0 + 4)
      (gNX0 β L0 j) (gNX1 β L0 j bZ i bA) (gNX2 β L0 j bZ i bA) =
      (2 * gZVal β L0 j bZ + 1 / 6 - gAVal β L0 i bA, 1 / 3 - 2 * gTauVal β L0 j) := by
  obtain ⟨hη_pos, h16, hρ_pos, _, hη_small, _, _⟩ := gScale_basics hβ_lo hβ_hi hη_le
  obtain ⟨_, _, htau_hi, htau_gt12, htau_lt_β, _, _, _, hz_props, _, _, _, _⟩ := gStage_props hβ_lo hβ_hi hη_le hj
  have hz := hz_props bZ hbZ
  have hai := gAVal_bounds hβ_lo hβ_hi hη_le hi hbA
  have haj := gAVal_bounds (i := j) (bIdx := 0) hβ_lo hβ_hi hη_le hj.le (by omega)
  set a_lo : ℝ := (9 / 10) * anchorM β
  have hM_pos : 0 < anchorM β := by simp only [anchorM]; linarith
  have hM_le : anchorM β ≤ 1 / 40 := by simp only [anchorM]; linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (L0 + 4) := by positivity
  have h2d_le_12kt : 2 ^ (L0 + 4) ≤ 12 * gKTau β L0 j := by
    have hR : ((2 ^ (L0 + 4) : ℕ) : ℝ) ≤ ((12 * gKTau β L0 j : ℕ) : ℝ) := by
      simp only [gTauVal, gRho] at htau_gt12
      have hdiv : (1 : ℝ) / 12 < (gKTau β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) := by
        have : (gKTau β L0 j : ℝ) * (1 / (2 : ℝ) ^ (L0 + 4)) = (gKTau β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) := by ring
        linarith
      have := (lt_div_iff₀ hpos).mp hdiv
      push_cast; linarith
    exact_mod_cast hR
  have hnx0R : (gNX0 β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) = 12 * gTauVal β L0 j - 1 := by
    have hsub : ((12 * gKTau β L0 j - 2 ^ (L0 + 4) : ℕ) : ℝ) = (12 * gKTau β L0 j : ℝ) - (2 : ℝ) ^ (L0 + 4) := by
      exact_mod_cast Nat.cast_sub h2d_le_12kt (R := ℝ)
    simp only [gNX0, gTauVal, gRho]; rw [hsub]; field_simp [hpos.ne']
  let c2Int : ℤ := 8 * (2 * gKZ β L0 j bZ - 2 * (gKAnchor β L0 i bA : ℤ) + (gKTau β L0 j : ℤ))
  have hc2_eq : (c2Int : ℝ) / (2 : ℝ) ^ (L0 + 4) = 8 * (2 * gZVal β L0 j bZ - 2 * gAVal β L0 i bA + gTauVal β L0 j) := by
    simp only [c2Int, gZVal, gAVal, gTauVal, gRho]; push_cast; field_simp [hpos.ne']
  have hc2_pos : 0 < 8 * (2 * gZVal β L0 j bZ - 2 * gAVal β L0 i bA + gTauVal β L0 j) := by
    linarith [hz.1, hai.2]
  have hc2Int_nn : 0 ≤ c2Int := by
    have hR : (0 : ℝ) ≤ (c2Int : ℝ) := by
      have := (div_pos_iff_of_pos_right hpos).mp (hc2_eq.symm ▸ hc2_pos); linarith
    exact_mod_cast hR
  have hnx2R : (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) =
      8 * (2 * gZVal β L0 j bZ - 2 * gAVal β L0 i bA + gTauVal β L0 j) := by
    have h1 : (gNX2 β L0 j bZ i bA : ℤ) = c2Int := Int.toNat_of_nonneg hc2Int_nn
    have h2 : (gNX2 β L0 j bZ i bA : ℝ) = (c2Int : ℝ) := by exact_mod_cast h1
    rw [h2, hc2_eq]
  have hc1_nn : 0 ≤ 1 - (12 * gTauVal β L0 j - 1) - 8 * (2 * gZVal β L0 j bZ - 2 * gAVal β L0 i bA + gTauVal β L0 j) := by
    have h18_pos : 0 < 1 + 8 * a_lo := by simp only [a_lo]; linarith
    have h18_ub : 1 + 8 * a_lo ≤ 2 := by simp only [a_lo]; linarith
    have hts_ub : gTauStar β L0 j ≤ (β - a_lo) / (1 + 8 * a_lo) := by
      have hden_pos : 0 < 1 + 8 * gAVal β L0 j 0 := by linarith [haj.1]
      simp only [gTauStar]; rw [div_le_div_iff₀ hden_pos h18_pos]
      have ha_lo : a_lo ≤ gAVal β L0 j 0 := haj.1
      nlinarith only [ha_lo, hη_pos, hβ_lo, h18_pos]
    have hpoly : 1 / 100 ≤ (1 + 8 * a_lo) * (2 - 16 * β + 16 * a_lo) - 4 * (β - a_lo) :=
      c1_poly_pos β hβ_lo hβ_hi
    have hmain : 1 / 200 ≤ 2 - 16 * β - 4 * ((β - a_lo) / (1 + 8 * a_lo)) + 16 * a_lo := by
      have hfrac : (1 + 8 * a_lo) * (2 - 16 * β - 4 * ((β - a_lo) / (1 + 8 * a_lo)) + 16 * a_lo) =
          (1 + 8 * a_lo) * (2 - 16 * β + 16 * a_lo) - 4 * (β - a_lo) := by
        field_simp [h18_pos.ne']; ring
      nlinarith only [hpoly, h18_pos, h18_ub, hfrac]
    have hρ_tiny : gRho L0 ≤ 1 / 163840 := by linarith
    have hrewrite :
        1 - (12 * gTauVal β L0 j - 1) - 8 * (2 * gZVal β L0 j bZ - 2 * gAVal β L0 i bA + gTauVal β L0 j) =
          2 - 16 * β - 4 * gTauVal β L0 j + 16 * gAVal β L0 i bA - 16 * (gZVal β L0 j bZ - (β - gTauVal β L0 j)) := by
      ring
    rw [hrewrite]
    linarith only [hai.1, hz.2, htau_hi, hts_ub, hmain, hρ_tiny]
  have hsum_le : gNX0 β L0 j + gNX2 β L0 j bZ i bA ≤ 2 ^ (L0 + 4) := by
    have hR : ((gNX0 β L0 j + gNX2 β L0 j bZ i bA : ℕ) : ℝ) ≤ ((2 ^ (L0 + 4) : ℕ) : ℝ) := by
      have hdiv : ((gNX0 β L0 j : ℝ) + (gNX2 β L0 j bZ i bA : ℝ)) / (2 : ℝ) ^ (L0 + 4) ≤ 1 := by
        rw [add_div, hnx0R, hnx2R]; linarith
      have := (div_le_one hpos).mp hdiv
      push_cast; linarith
    exact_mod_cast hR
  refine ⟨by simp only [gNX1]; omega, ?_⟩
  have hnx1R : (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) =
      1 - (12 * gTauVal β L0 j - 1) - 8 * (2 * gZVal β L0 j bZ - 2 * gAVal β L0 i bA + gTauVal β L0 j) := by
    have hsub : ((2 ^ (L0 + 4) - gNX0 β L0 j - gNX2 β L0 j bZ i bA : ℕ) : ℝ) =
        (2 : ℝ) ^ (L0 + 4) - (gNX0 β L0 j : ℝ) - (gNX2 β L0 j bZ i bA : ℝ) := by
      have h1 : gNX0 β L0 j ≤ 2 ^ (L0 + 4) := by omega
      have h2 : gNX2 β L0 j bZ i bA ≤ 2 ^ (L0 + 4) - gNX0 β L0 j := by omega
      have hc1 := Nat.cast_sub h1 (R := ℝ)
      have hc2 := Nat.cast_sub h2 (R := ℝ)
      push_cast at hc1 hc2 ⊢; linarith
    simp only [gNX1]; rw [hsub, sub_div, sub_div, div_self hpos.ne', hnx0R, hnx2R]
  ext
  · simp only [baryPt, ptH, ptD1, ptD2]
    have hs : ((gNX0 β L0 j : ℝ) * gAVal β L0 i bA + (gNX1 β L0 j bZ i bA : ℝ) * (gAVal β L0 i bA + 1 / 12) +
        (gNX2 β L0 j bZ i bA : ℝ) * (gAVal β L0 i bA + 5 / 24)) / (2 : ℝ) ^ (L0 + 4) =
        ((gNX0 β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4)) * gAVal β L0 i bA +
        ((gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4)) * (gAVal β L0 i bA + 1 / 12) +
        ((gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4)) * (gAVal β L0 i bA + 5 / 24) := by ring
    rw [hs, hnx0R, hnx1R, hnx2R]; ring
  · simp only [baryPt, ptH, ptD1, ptD2]
    have ht : ((gNX0 β L0 j : ℝ) * 0 + (gNX1 β L0 j bZ i bA : ℝ) * (1 / 6) +
        (gNX2 β L0 j bZ i bA : ℝ) * (1 / 6)) / (2 : ℝ) ^ (L0 + 4) =
        ((gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4)) * (1 / 6) +
        ((gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4)) * (1 / 6) := by ring
    rw [ht, hnx1R, hnx2R]; ring

/-! ## 4. Grid & Chart Membership Lemmas for All Three Site Families -/

private lemma gAnchorPts_props {β : ℝ} {L0 i bA : ℕ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120)
    (hi : i ≤ chainLen β (gEta L0)) (hbA : bA ≤ 1) :
    ∀ w ∈ gAnchorPts β L0 i bA, OnGrid (gStepD L0) w ∧ (∀ u ∈ TransTri (gEta L0), addPt w u ∈ R β) := by
  obtain ⟨_, h16, hρ_pos, hη_M, hη_small, _, _⟩ := gScale_basics hβ_lo hβ_hi hη_le
  have ha := gAVal_bounds hβ_lo hβ_hi hη_le hi hbA
  have hM_le : anchorM β ≤ 1 / 40 := by simp only [anchorM]; linarith
  have hα0 : 0 < gAVal β L0 i bA := by simp only [anchorM] at ha; linarith
  have hα40 : gAVal β L0 i bA ≤ 1 / 40 := by linarith [ha.2]
  have hαD2 : gAVal β L0 i bA < β - 1 / 24 := by simp only [anchorM] at ha; linarith
  have hD_eq : gStepD L0 = 1 / (24 * (2 : ℝ) ^ (L0 + 4)) := by simp only [gStepD, gRho]; ring
  have hA_H : ∀ u ∈ TransTri (gEta L0), inH β (addPt (ptA (gAVal β L0 i bA)) u) := by
    intro u ⟨hq0, hqp, hp_ub⟩
    simp only [addPt, ptA]
    exact ⟨by linarith, by linarith, max_le (by linarith) (by linarith), by linarith⟩
  have hA'_H : ∀ u ∈ TransTri (gEta L0), inH β (addPt (ptA' (gAVal β L0 i bA)) u) := by
    intro u ⟨hq0, hqp, hp_ub⟩
    simp only [addPt, ptA']
    exact ⟨by linarith, by linarith, max_le (by linarith) (by linarith), by linarith⟩
  intro w hw
  rcases List.mem_append.mp hw with hw1 | hw2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
    rcases hw1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 0 0
          (by dsimp only [ptH, gAVal]; push_cast; ring) (by dsimp only [ptH]; norm_num), ?_⟩
      intro u ⟨hq0, hqp, hp_ub⟩
      left; simp only [addPt, ptH]
      exact inL_left (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 12 0
          (by dsimp only [ptHbar, gAVal]; push_cast; ring) (by dsimp only [ptHbar]; norm_num), ?_⟩
      intro u ⟨hq0, hqp, hp_ub⟩
      left
      have h1 : addPt (ptHbar (gAVal β L0 i bA)) u = (gAVal β L0 i bA + u.1 + 1 / 2, u.2) := by
        ext <;> simp only [addPt, ptHbar] <;> ring
      rw [h1]; exact inL_right hq0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 4 8
          (by dsimp only [ptA, gAVal]; push_cast; ring) (by dsimp only [ptA]; norm_num),
        fun u hu => Or.inr (Or.inl (hA_H u hu))⟩
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 10 8
          (by dsimp only [ptA', gAVal]; push_cast; ring) (by dsimp only [ptA']; norm_num),
        fun u hu => Or.inr (Or.inl (hA'_H u hu))⟩
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 8 16
          (by dsimp only [ptB, gAVal]; push_cast; ring) (by dsimp only [ptB]; norm_num), ?_⟩
      intro u ⟨hq0, hqp, hp_ub⟩
      right; left; simp only [addPt, ptB]
      exact ⟨by linarith, by linarith, max_le (by linarith) (by linarith), by linarith⟩
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 2 4
          (by dsimp only [ptD1, gAVal]; push_cast; ring) (by dsimp only [ptD1]; norm_num), ?_⟩
      intro u ⟨hq0, hqp, hp_ub⟩
      left; simp only [addPt, ptD1]
      exact inL_left (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 14 4
          (by dsimp only [ptD1bar, gAVal]; push_cast; ring) (by dsimp only [ptD1bar]; norm_num), ?_⟩
      intro u ⟨hq0, hqp, hp_ub⟩
      left
      have h1 : addPt (ptD1bar (gAVal β L0 i bA)) u = (gAVal β L0 i bA + 1 / 12 + u.1 + 1 / 2, 1 / 6 + u.2) := by
        ext <;> simp only [addPt, ptD1bar] <;> ring
      rw [h1]; exact inL_right (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 5 4
          (by dsimp only [ptD2, gAVal]; push_cast; ring) (by dsimp only [ptD2]; norm_num), ?_⟩
      intro u ⟨hq0, hqp, hp_ub⟩
      left; simp only [addPt, ptD2]
      exact inL_left (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · obtain ⟨bP, hbP_mem, hw_bP⟩ := List.mem_flatMap.mp hw2
    have hbP : bP ≤ 1 := by simp at hbP_mem; omega
    have hbPR : (bP : ℝ) ≤ 1 := by exact_mod_cast hbP
    have hbP0 : (0 : ℝ) ≤ (bP : ℝ) := Nat.cast_nonneg bP
    rcases List.mem_cons.mp hw_bP with rfl | hw_T
    · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (2 * (bP : ℤ) - (gKAnchor β L0 i bA : ℤ)) 0 12 6
        (by dsimp only [gAVal]; push_cast; ring) (by dsimp only; norm_num), ?_⟩
      intro u ⟨hq0, hqp, hp_ub⟩
      right; left
      have h1 : 2 * ((bP : ℝ) * gRho L0) + u.1 < gAVal β L0 i bA := by
        have hbp_le : (bP : ℝ) * gRho L0 ≤ gRho L0 := by nlinarith only [hbPR, hρ_pos]
        linarith [ha.1]
      have h2 : 0 ≤ (bP : ℝ) * gRho L0 := mul_nonneg hbP0 hρ_pos.le
      simp only [addPt]
      exact ⟨by linarith, by linarith, max_le (by linarith) (by linarith), by linarith⟩
    · have hTW := gT_weights_valid hβ_lo hβ_hi hη_le hi hbA hbP
      refine ⟨baryTreeList_onGrid hD_eq
        (onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 4 8
          (by dsimp only [ptA, gAVal]; push_cast; ring) (by dsimp only [ptA]; norm_num))
        6 0 6 0 (by dsimp only [ptA, ptA']; ring) (by dsimp only [ptA, ptA']; norm_num)
        (by dsimp only [ptA, ptA']; ring) (by dsimp only [ptA, ptA']; norm_num) hTW.1 w hw_T, ?_⟩
      intro u hu
      right; left
      apply baryTreeList_convex (P := inH β) _ (hA_H u hu) (hA'_H u hu) (hA'_H u hu) hTW.1 w hw_T
      intro p0 p1 p2 hp0 hp1 hp2 c1 c2 hc1 hc2 hc12
      exact (inH_gap_tri (g := 0) ⟨hp0, by linarith [hp0.1]⟩ ⟨hp1, by linarith [hp1.1]⟩
        ⟨hp2, by linarith [hp2.1]⟩ hc1 hc2 hc12).1

private lemma gStagePts_props {β : ℝ} {L0 j : ℕ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120)
    (hj : j < chainLen β (gEta L0)) :
    ∀ w ∈ gStagePts β L0 j, OnGrid (gStepD L0) w ∧ (∀ u ∈ TransTri (gEta L0), addPt w u ∈ R β) := by
  obtain ⟨_, h16, hρ_pos, _, hη_small, _, hL0⟩ := gScale_basics hβ_lo hβ_hi hη_le
  obtain ⟨_, _, _, _, _, _, _, _, _, hTrans, _, _, hWalk_end⟩ := gStage_props hβ_lo hβ_hi hη_le hj
  have haj0 := gAVal_bounds (i := j) (bIdx := 0) hβ_lo hβ_hi hη_le hj.le (by omega)
  have hM_le : anchorM β ≤ 1 / 40 := by simp only [anchorM]; linarith
  have hD_eq : gStepD L0 = 1 / (24 * (2 : ℝ) ^ (L0 + 4)) := by simp only [gStepD, gRho]; ring
  have hP0_rho : OnGrid (gRho L0) (0, 1 / 8) := by
    refine ⟨0, (2 : ℤ) ^ (L0 + 1), by simp, ?_⟩
    have hpow : (2 : ℝ) ^ (L0 + 4) = (2 : ℝ) ^ (L0 + 1) * 8 := by
      have : L0 + 4 = (L0 + 1) + 3 := by omega
      rw [this, pow_add]; norm_num
    simp only [gRho, hpow]; push_cast; field_simp
  intro w hw
  rcases List.mem_append.mp hw with hw12 | hw3
  · rcases List.mem_append.mp hw12 with hw1 | hw2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
      rcases hw1 with rfl | rfl
      · exact ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKU β L0 j) (gKTau β L0 j) 0 12
            (by dsimp only [gUVal]; push_cast; ring) (by dsimp only [gTauVal]; push_cast; ring),
          fun u hu => Or.inr (Or.inr (hTrans u hu).1)⟩
      · exact ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKU β L0 j) (gKTau β L0 j) 0 0
            (by dsimp only [gUVal]; push_cast; ring) (by dsimp only [gTauVal]; push_cast; ring),
          fun u hu => Or.inl (hTrans u hu).2.1⟩
    · obtain ⟨m, hm_mem, rfl⟩ := List.mem_map.mp hw2
      have hm : m ≤ L0 + 4 := Nat.lt_succ_iff.mp (List.mem_range.mp hm_mem)
      have hGrid_m : OnGrid (gStepD L0) (binWalkPt (gAVal β L0 j 0) (gRho L0) (gCBits β L0 j) (gBBits β L0 j) m) := by
        apply onGrid_of_rho (ρ := gRho L0) rfl
        exact binWalkPt_onGrid (gAVal β L0 j 0) (gRho L0) (gCBits β L0 j) (gBBits β L0 j) (L0 + 4)
          ⟨gKAnchor β L0 j 0, 0, by simp [gAVal], by simp⟩ hP0_rho
          (by rw [hWalk_end]; exact ⟨gKU β L0 j, gKTau β L0 j, by simp [gUVal], by simp [gTauVal]⟩) m hm
      refine ⟨hGrid_m, fun u ⟨hq0, hqp, hp_ub⟩ => Or.inl ?_⟩
      rw [binWalkPt_formula]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hc_le : ((gCBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
        rw [div_le_one hpow_pos]; exact_mod_cast (Nat.mod_lt (gCBits β L0 j) (by positivity)).le
      have hb_le : ((gBBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
        rw [div_le_one hpow_pos]; exact_mod_cast (Nat.mod_lt (gBBits β L0 j) (by positivity)).le
      have hc0 : 0 ≤ ((gCBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m := by positivity
      have hb0 : 0 ≤ ((gBBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m := by positivity
      have ha0 : 0 ≤ gAVal β L0 j 0 := by simp only [anchorM] at haj0; linarith
      have ha40 : gAVal β L0 j 0 ≤ 1 / 40 := by linarith [haj0.2]
      have h1a : 0 ≤ (1 - ((gCBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m) * gAVal β L0 j 0 :=
        mul_nonneg (by linarith) ha0
      have h1b : (1 - ((gCBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m) * gAVal β L0 j 0 ≤ gAVal β L0 j 0 := by
        nlinarith only [hc0, ha0]
      have h2a : 0 ≤ ((gBBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m * gRho L0 := mul_nonneg hb0 hρ_pos.le
      have h2b : ((gBBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m * gRho L0 ≤ gRho L0 := by
        nlinarith only [hb_le, hρ_pos]
      have h3a : 0 ≤ ((gCBits β L0 j % 2 ^ m : ℕ) : ℝ) / (8 * (2 : ℝ) ^ m) := by positivity
      have h3b : ((gCBits β L0 j % 2 ^ m : ℕ) : ℝ) / (8 * (2 : ℝ) ^ m) ≤ 1 / 8 := by
        have : ((gCBits β L0 j % 2 ^ m : ℕ) : ℝ) / (8 * (2 : ℝ) ^ m) =
            (((gCBits β L0 j % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m) / 8 := by ring
        linarith
      simp only [addPt]
      apply inL_left <;> linarith
  · obtain ⟨bZ, hbZ_mem, hw_bZ⟩ := List.mem_flatMap.mp hw3
    have hbZ : bZ ≤ 1 := by simp at hbZ_mem; omega
    rcases List.mem_cons.mp hw_bZ with rfl | hw_xall
    · exact ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKZ β L0 j bZ) (-(gKTau β L0 j : ℤ)) 0 12
        (by dsimp only [gZVal]; push_cast; ring) (by dsimp only [gTauVal]; push_cast; ring),
        fun u hu => Or.inr (Or.inl ((hTrans u hu).2.2 bZ hbZ))⟩
    · obtain ⟨i, hi_mem, hw_i⟩ := List.mem_flatMap.mp hw_xall
      obtain ⟨bA, hbA_mem, hw_bA⟩ := List.mem_flatMap.mp hw_i
      have hi : i ≤ chainLen β (gEta L0) := Nat.lt_succ_iff.mp (List.mem_range.mp hi_mem)
      have hbA : bA ≤ 1 := by simp at hbA_mem; omega
      have hai := gAVal_bounds hβ_lo hβ_hi hη_le hi hbA
      have hxW := gx_weights_valid hβ_lo hβ_hi hη_le hj hbZ hi hbA
      have hα0 : 0 < gAVal β L0 i bA := by simp only [anchorM] at hai; linarith
      have hα40 : gAVal β L0 i bA ≤ 1 / 40 := by linarith [hai.2]
      have hαD2 : gAVal β L0 i bA < β - 1 / 24 := by simp only [anchorM] at hai; linarith
      have hL_verts : ∀ u ∈ TransTri (gEta L0),
          (0 ≤ (addPt (ptH (gAVal β L0 i bA)) u).2 ∧ (addPt (ptH (gAVal β L0 i bA)) u).2 < 1 / 4 ∧
           0 ≤ (addPt (ptH (gAVal β L0 i bA)) u).1 ∧ (addPt (ptH (gAVal β L0 i bA)) u).1 < 1 / 2 ∧
           (addPt (ptH (gAVal β L0 i bA)) u).2 - 1 / 4 + β ≤ (addPt (ptH (gAVal β L0 i bA)) u).1 ∧
           (addPt (ptH (gAVal β L0 i bA)) u).1 < (addPt (ptH (gAVal β L0 i bA)) u).2 + β) ∧
          (0 ≤ (addPt (ptD1 (gAVal β L0 i bA)) u).2 ∧ (addPt (ptD1 (gAVal β L0 i bA)) u).2 < 1 / 4 ∧
           0 ≤ (addPt (ptD1 (gAVal β L0 i bA)) u).1 ∧ (addPt (ptD1 (gAVal β L0 i bA)) u).1 < 1 / 2 ∧
           (addPt (ptD1 (gAVal β L0 i bA)) u).2 - 1 / 4 + β ≤ (addPt (ptD1 (gAVal β L0 i bA)) u).1 ∧
           (addPt (ptD1 (gAVal β L0 i bA)) u).1 < (addPt (ptD1 (gAVal β L0 i bA)) u).2 + β) ∧
          (0 ≤ (addPt (ptD2 (gAVal β L0 i bA)) u).2 ∧ (addPt (ptD2 (gAVal β L0 i bA)) u).2 < 1 / 4 ∧
           0 ≤ (addPt (ptD2 (gAVal β L0 i bA)) u).1 ∧ (addPt (ptD2 (gAVal β L0 i bA)) u).1 < 1 / 2 ∧
           (addPt (ptD2 (gAVal β L0 i bA)) u).2 - 1 / 4 + β ≤ (addPt (ptD2 (gAVal β L0 i bA)) u).1 ∧
           (addPt (ptD2 (gAVal β L0 i bA)) u).1 < (addPt (ptD2 (gAVal β L0 i bA)) u).2 + β) := by
        intro u ⟨hq0, hqp, hp_ub⟩
        refine ⟨by simp only [addPt, ptH]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
                by simp only [addPt, ptD1]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
                by simp only [addPt, ptD2]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
      rcases List.mem_cons.mp hw_bA with rfl | hw_xtree
      · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl (2 * gKZ β L0 j bZ - (gKAnchor β L0 i bA : ℤ)) (-2 * (gKTau β L0 j : ℤ)) 16 8
          (by dsimp only [gZVal, gAVal]; push_cast; ring) (by dsimp only [gTauVal]; push_cast; ring), ?_⟩
        intro u hu
        left
        obtain ⟨hv0, hv1, hv2⟩ := hL_verts u hu
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (L0 + 4) := by positivity
        have hsumR : (gNX0 β L0 j : ℝ) + (gNX1 β L0 j bZ i bA : ℝ) + (gNX2 β L0 j bZ i bA : ℝ) = (2 : ℝ) ^ (L0 + 4) := by
          exact_mod_cast hxW.1
        have hc1 : 0 ≤ (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) := by positivity
        have hc2 : 0 ≤ (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) := by positivity
        have hc12 : (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) + (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) ≤ 1 := by
          rw [← add_div, div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) (gNX0 β L0 j)]
        have hRtri := inL_right_tri hv0 hv1 hv2 hc1 hc2 hc12
        have hTarget :
            ((1 - (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) - (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4)) *
                (addPt (ptH (gAVal β L0 i bA)) u).1 +
              (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) * (addPt (ptD1 (gAVal β L0 i bA)) u).1 +
              (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) * (addPt (ptD2 (gAVal β L0 i bA)) u).1 + 1 / 2,
             (1 - (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) - (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4)) *
                (addPt (ptH (gAVal β L0 i bA)) u).2 +
              (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) * (addPt (ptD1 (gAVal β L0 i bA)) u).2 +
              (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) * (addPt (ptD2 (gAVal β L0 i bA)) u).2) =
            addPt (2 * gZVal β L0 j bZ + 1 / 6 - gAVal β L0 i bA + 1 / 2, 1 / 3 - 2 * gTauVal β L0 j) u := by
          have h0eq : 1 - (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) - (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) =
              (gNX0 β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) := by field_simp [hpos.ne']; linarith
          have hx_c1 := congrArg Prod.fst hxW.2
          have hx_c2 := congrArg Prod.snd hxW.2
          simp only [baryPt] at hx_c1 hx_c2
          ext
          · simp only [addPt, h0eq]
            have hsplit : (gNX0 β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) * ((ptH (gAVal β L0 i bA)).1 + u.1) +
                (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) * ((ptD1 (gAVal β L0 i bA)).1 + u.1) +
                (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) * ((ptD2 (gAVal β L0 i bA)).1 + u.1) + 1 / 2 =
                ((gNX0 β L0 j : ℝ) * (ptH (gAVal β L0 i bA)).1 + (gNX1 β L0 j bZ i bA : ℝ) * (ptD1 (gAVal β L0 i bA)).1 +
                  (gNX2 β L0 j bZ i bA : ℝ) * (ptD2 (gAVal β L0 i bA)).1) / (2 : ℝ) ^ (L0 + 4) +
                ((gNX0 β L0 j : ℝ) + (gNX1 β L0 j bZ i bA : ℝ) + (gNX2 β L0 j bZ i bA : ℝ)) / (2 : ℝ) ^ (L0 + 4) * u.1 + 1 / 2 := by ring
            rw [hsplit, hx_c1, hsumR, div_self hpos.ne']; ring
          · simp only [addPt, h0eq]
            have hsplit : (gNX0 β L0 j : ℝ) / (2 : ℝ) ^ (L0 + 4) * ((ptH (gAVal β L0 i bA)).2 + u.2) +
                (gNX1 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) * ((ptD1 (gAVal β L0 i bA)).2 + u.2) +
                (gNX2 β L0 j bZ i bA : ℝ) / (2 : ℝ) ^ (L0 + 4) * ((ptD2 (gAVal β L0 i bA)).2 + u.2) =
                ((gNX0 β L0 j : ℝ) * (ptH (gAVal β L0 i bA)).2 + (gNX1 β L0 j bZ i bA : ℝ) * (ptD1 (gAVal β L0 i bA)).2 +
                  (gNX2 β L0 j bZ i bA : ℝ) * (ptD2 (gAVal β L0 i bA)).2) / (2 : ℝ) ^ (L0 + 4) +
                ((gNX0 β L0 j : ℝ) + (gNX1 β L0 j bZ i bA : ℝ) + (gNX2 β L0 j bZ i bA : ℝ)) / (2 : ℝ) ^ (L0 + 4) * u.2 := by ring
            rw [hsplit, hx_c2, hsumR, div_self hpos.ne']; ring
        rwa [hTarget] at hRtri
      · refine ⟨baryTreeList_onGrid hD_eq
          (onGrid_rho_24 (ρ := gRho L0) rfl rfl (gKAnchor β L0 i bA) 0 0 0
            (by dsimp only [ptH, gAVal]; push_cast; ring) (by dsimp only [ptH]; norm_num))
          2 4 5 4 (by dsimp only [ptH, ptD1]; ring) (by dsimp only [ptH, ptD1]; norm_num)
          (by dsimp only [ptH, ptD2]; ring) (by dsimp only [ptH, ptD2]; norm_num) hxW.1 w hw_xtree, ?_⟩
        intro u hu
        left
        obtain ⟨hv0, hv1, hv2⟩ := hL_verts u hu
        let Q : Pt → Prop := fun p =>
          0 ≤ p.2 ∧ p.2 < 1 / 4 ∧ 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ p.2 - 1 / 4 + β ≤ p.1 ∧ p.1 < p.2 + β
        have hQ : Q (addPt w u) := by
          apply baryTreeList_convex (P := Q) _ hv0 hv1 hv2 hxW.1 w hw_xtree
          intro p0 p1 p2 hp0 hp1 hp2 c1 c2 hc1 hc2 hc12
          have hc0 : 0 ≤ 1 - c1 - c2 := by linarith
          exact ⟨by nlinarith only [hc0, hc1, hc2, hp0.1, hp1.1, hp2.1],
                 by have h := convex3_lt hp0.2.1 hp1.2.1 hp2.2.1 hc1 hc2 hc12; linarith,
                 by nlinarith only [hc0, hc1, hc2, hp0.2.2.1, hp1.2.2.1, hp2.2.2.1],
                 by have h := convex3_lt hp0.2.2.2.1 hp1.2.2.2.1 hp2.2.2.2.1 hc1 hc2 hc12; linarith,
                 by nlinarith only [hc0, hc1, hc2, hp0.2.2.2.2.1, hp1.2.2.2.2.1, hp2.2.2.2.2.1],
                 by have h := convex3_lt hp0.2.2.2.2.2 hp1.2.2.2.2.2 hp2.2.2.2.2.2 hc1 hc2 hc12; linarith⟩
        exact inL_left hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hQ.2.2.2.2.1 hQ.2.2.2.2.2

private lemma gAllPts_props {β : ℝ} {L0 : ℕ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120) :
    ∀ v ∈ gAllPts β L0, OnGrid (gStepD L0) v ∧ (∀ u ∈ TransTri (gEta L0), addPt v u ∈ R β) := by
  obtain ⟨_, h16, hρ_pos, _, hη_small, _, _⟩ := gScale_basics hβ_lo hβ_hi hη_le
  intro v hv
  rcases List.mem_append.mp hv with hv12 | hv3
  · rcases List.mem_append.mp hv12 with hv1 | hv2
    · simp only [gCommonLow, List.mem_cons, List.not_mem_nil, or_false] at hv1
      rcases hv1 with rfl | rfl | rfl | rfl
      · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl 0 0 0 3 (by dsimp only; norm_num) (by dsimp only; norm_num), ?_⟩
        intro u ⟨hq0, hqp, hp_ub⟩
        left; simp only [addPt]
        exact inL_left (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl 1 0 0 3 (by dsimp only; push_cast; ring) (by dsimp only; norm_num), ?_⟩
        intro u ⟨hq0, hqp, hp_ub⟩
        left; simp only [addPt]
        exact inL_left (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl 0 0 12 3 (by dsimp only; norm_num) (by dsimp only; norm_num), ?_⟩
        intro u ⟨hq0, hqp, hp_ub⟩
        left
        have h1 : addPt (1 / 2, 1 / 8) u = (u.1 + 1 / 2, 1 / 8 + u.2) := by
          ext
          · simp only [addPt]; ring
          · simp only [addPt]
        rw [h1]; exact inL_right (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · refine ⟨onGrid_rho_24 (ρ := gRho L0) rfl rfl 1 0 12 3 (by dsimp only; push_cast; ring) (by dsimp only; norm_num), ?_⟩
        intro u ⟨hq0, hqp, hp_ub⟩
        left
        have h1 : addPt (gRho L0 + 1 / 2, 1 / 8) u = (gRho L0 + u.1 + 1 / 2, 1 / 8 + u.2) := by
          ext
          · simp only [addPt]; ring
          · simp only [addPt]
        rw [h1]; exact inL_right (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · obtain ⟨i, hi_mem, hv_i⟩ := List.mem_flatMap.mp hv2
      obtain ⟨bA, hbA_mem, hv_bA⟩ := List.mem_flatMap.mp hv_i
      exact gAnchorPts_props hβ_lo hβ_hi hη_le (Nat.lt_succ_iff.mp (List.mem_range.mp hi_mem))
        (by simp at hbA_mem; omega) v hv_bA
  · obtain ⟨j, hj_mem, hv_j⟩ := List.mem_flatMap.mp hv3
    exact gStagePts_props hβ_lo hβ_hi hη_le (List.mem_range.mp hj_mem) v hv_j

/-! ## 5. Surviving Translate Recurrence Lemmas -/

private lemma gSurviving_P_le {β : ℝ} {L0 i bA bP : ℕ} {S : Set Pt} {f : Pt → ℝ} {u : Pt}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120)
    (hi : i ≤ chainLen β (gEta L0)) (hbA : bA ≤ 1) (hbP : bP ≤ 1)
    (hmemS : ∀ v ∈ gAllPts β L0, addPt v u ∈ S)
    (hLaw : MidpointLaw S f) :
    f (addPt ((bP : ℝ) * gRho L0, 1 / 8) u) ≤ f (addPt (ptH (gAVal β L0 i bA)) u) := by
  have hP_S : addPt ((bP : ℝ) * gRho L0, 1 / 8) u ∈ S := by
    have : bP = 0 ∨ bP = 1 := by omega
    rcases this with rfl | rfl
    · simpa using hmemS (0, 1 / 8) (by simp [gAllPts, gCommonLow])
    · simpa using hmemS (gRho L0, 1 / 8) (by simp [gAllPts, gCommonLow])
  have hAS : ∀ w ∈ gAnchorPts β L0 i bA, addPt w u ∈ S := fun w hw =>
    hmemS w (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
        List.mem_flatMap.mpr ⟨bA, by simp; omega, hw⟩⟩)))
  let α := gAVal β L0 i bA
  have hh : addPt (ptH α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hhb : addPt (ptHbar α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hA : addPt (ptA α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hA' : addPt (ptA' α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hB : addPt (ptB α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hD1 : addPt (ptD1 α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hD1b : addPt (ptD1bar α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hD2 : addPt (ptD2 α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hcyc := cyclic_anchor_bound hLaw α u hh hhb hA hA' hB hD1 hD2
  have heq_D1b : f (addPt (ptD1bar α) u) = f (addPt (ptD1 α) u) := by
    have h1 : addPt (ptD1bar α) u = ((addPt (ptD1 α) u).1 + 1 / 2, (addPt (ptD1 α) u).2) := by
      ext
      · simp only [addPt, ptD1, ptD1bar]; ring
      · simp only [addPt, ptD1, ptD1bar]
    rw [h1]; exact half_period_eq_s hLaw hD1 (h1 ▸ hD1b)
  have hTW := gT_weights_valid hβ_lo hβ_hi hη_le hi hbA hbP
  let T : Pt := (5 / 12 - 3 * α + 4 * ((bP : ℝ) * gRho L0), 1 / 3)
  let W : Pt := (1 / 2 - α + 2 * ((bP : ℝ) * gRho L0), 1 / 4)
  have hT_nodes_S : ∀ w ∈ baryTreeList (ptA α) (ptA' α) (ptA' α) (L0 + 4)
      (gNT0 β L0 i bA bP) (gNT1 β L0 i bA bP) 0, addPt w u ∈ S := fun w hw =>
    hAS w (List.mem_append_right _ (List.mem_flatMap.mpr ⟨bP, by simp; omega, List.mem_cons_of_mem _ hw⟩))
  have hfT : f (addPt T u) ≤ f (addPt (ptH α) u) := by
    have hT_eq : T = baryPt (ptA α) (ptA' α) (ptA' α) (L0 + 4) (gNT0 β L0 i bA bP) (gNT1 β L0 i bA bP) 0 :=
      hTW.2.symm
    rw [hT_eq]
    exact baryTree_le hLaw hcyc.2.1 hcyc.2.2.2.1 hcyc.2.2.2.1 (L0 + 4) _ _ _ hTW.1 hT_nodes_S
  have hT_S : addPt T u ∈ S := by
    have hT_eq : T = baryPt (ptA α) (ptA' α) (ptA' α) (L0 + 4) (gNT0 β L0 i bA bP) (gNT1 β L0 i bA bP) 0 :=
      hTW.2.symm
    rw [hT_eq]
    exact hT_nodes_S _ (baryPt_mem_baryTreeList _ _ _ (L0 + 4) _ _ _ hTW.1)
  have hW_S : addPt W u ∈ S :=
    hAS W (List.mem_append_right _ (List.mem_flatMap.mpr ⟨bP, by simp; omega, List.mem_cons_self ..⟩))
  have hfW : f (addPt W u) ≤ f (addPt (ptH α) u) :=
    midpoint_le_bound hLaw hD1b hW_S hT_S 0 0
      (by simp only [addPt, ptD1bar, T, W, Int.cast_zero, add_zero]; ring)
      (by simp only [addPt, ptD1bar, T, W, Int.cast_zero, add_zero]; ring)
      (by linarith only [heq_D1b, hcyc.2.2.2.2.1]) hfT
  exact midpoint_le_bound hLaw hhb hP_S hW_S 1 0
    (by simp only [addPt, ptHbar, W, Int.cast_one]; ring)
    (by simp only [addPt, ptHbar, W, Int.cast_zero, add_zero]; ring)
    (by linarith only [hcyc.1]) hfW

private lemma gSurviving_Z_le {β : ℝ} {L0 j bZ i bA : ℕ} {S : Set Pt} {f : Pt → ℝ} {u : Pt}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : gEta L0 ≤ (12 * β - 1) / 5120)
    (hj : j < chainLen β (gEta L0)) (hbZ : bZ ≤ 1)
    (hi : i ≤ chainLen β (gEta L0)) (hbA : bA ≤ 1)
    (hmemS : ∀ v ∈ gAllPts β L0, addPt v u ∈ S)
    (hLaw : MidpointLaw S f) :
    f (addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u) ≤ f (addPt (ptH (gAVal β L0 i bA)) u) := by
  have hAS : ∀ w ∈ gAnchorPts β L0 i bA, addPt w u ∈ S := fun w hw =>
    hmemS w (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
        List.mem_flatMap.mpr ⟨bA, by simp; omega, hw⟩⟩)))
  have hSS : ∀ w ∈ gStagePts β L0 j, addPt w u ∈ S := fun w hw =>
    hmemS w (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hw⟩))
  let α := gAVal β L0 i bA
  have hcyc := cyclic_anchor_bound hLaw α u (hAS _ (by dsimp only [α]; simp [gAnchorPts]))
    (hAS _ (by dsimp only [α]; simp [gAnchorPts])) (hAS _ (by dsimp only [α]; simp [gAnchorPts]))
    (hAS _ (by dsimp only [α]; simp [gAnchorPts])) (hAS _ (by dsimp only [α]; simp [gAnchorPts]))
    (hAS _ (by dsimp only [α]; simp [gAnchorPts])) (hAS _ (by dsimp only [α]; simp [gAnchorPts]))
  have hB : addPt (ptB α) u ∈ S := hAS _ (by dsimp only [α]; simp [gAnchorPts])
  have hZ_S : addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u ∈ S :=
    hSS _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨bZ, by simp; omega, List.mem_cons_self ..⟩))
  have hxW := gx_weights_valid hβ_lo hβ_hi hη_le hj hbZ hi hbA
  let x : Pt := (2 * gZVal β L0 j bZ + 1 / 6 - α, 1 / 3 - 2 * gTauVal β L0 j)
  let xbar : Pt := (2 * gZVal β L0 j bZ + 1 / 6 - α + 1 / 2, 1 / 3 - 2 * gTauVal β L0 j)
  have hx_nodes_S : ∀ w ∈ baryTreeList (ptH α) (ptD1 α) (ptD2 α) (L0 + 4)
      (gNX0 β L0 j) (gNX1 β L0 j bZ i bA) (gNX2 β L0 j bZ i bA), addPt w u ∈ S := fun w hw =>
    hSS w (List.mem_append_right _ (List.mem_flatMap.mpr ⟨bZ, by simp; omega, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
        List.mem_flatMap.mpr ⟨bA, by simp; omega, List.mem_cons_of_mem _ hw⟩⟩)⟩))
  have hx_eq : x = baryPt (ptH α) (ptD1 α) (ptD2 α) (L0 + 4)
      (gNX0 β L0 j) (gNX1 β L0 j bZ i bA) (gNX2 β L0 j bZ i bA) := hxW.2.symm
  have hx_S : addPt x u ∈ S := by
    rw [hx_eq]
    exact hx_nodes_S _ (baryPt_mem_baryTreeList _ _ _ (L0 + 4) _ _ _ hxW.1)
  have hxbar_S : addPt xbar u ∈ S :=
    hSS xbar (List.mem_append_right _ (List.mem_flatMap.mpr ⟨bZ, by simp; omega, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
        List.mem_flatMap.mpr ⟨bA, by simp; omega, List.mem_cons_self ..⟩⟩)⟩))
  have hfx : f (addPt x u) ≤ f (addPt (ptH α) u) := by
    rw [hx_eq]
    exact baryTree_le hLaw le_rfl hcyc.2.2.2.2.1 hcyc.2.2.2.2.2 (L0 + 4) _ _ _ hxW.1 hx_nodes_S
  have hfxbar : f (addPt xbar u) = f (addPt x u) := by
    have h1 : addPt xbar u = ((addPt x u).1 + 1 / 2, (addPt x u).2) := by
      ext
      · simp only [addPt, x, xbar]; ring
      · simp only [addPt, x, xbar]
    rw [h1]; exact half_period_eq_s hLaw hx_S (h1 ▸ hxbar_S)
  exact midpoint_le_bound hLaw hxbar_S hZ_S hB 1 0
    (by simp only [addPt, xbar, ptB, Int.cast_one]; ring)
    (by simp only [addPt, xbar, ptB, Int.cast_zero, add_zero]; ring)
    (by linarith only [hfxbar, hfx]) hcyc.2.2.1

/-! ## 6. Main Proofs of Theorems 3 & 4 -/

/-- **Theorem 3 Proof (All-`β ∈ (1/12, 1/8]` Finite Dyadic Grid Obstruction):** -/
theorem all_beta_finite_grid_obstruction_proof
    (β : ℝ) (L0 : ℕ)
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : (2 : ℝ) ^ (-(L0 : ℤ)) ≤ (12 * β - 1) / 5120) :
    let η : ℝ := (2 : ℝ) ^ (-(L0 : ℤ))
    ∃ F : Finset Pt,
      (∀ v ∈ F, ∀ u ∈ TransTri η, (v.1 + u.1, v.2 + u.2) ∈ R β) ∧
      (∀ v ∈ F, ∀ w ∈ F, v ≠ w →
        Disjoint ((fun u : Pt => (v.1 + u.1, v.2 + u.2)) '' TransTri η)
                 ((fun u : Pt => (w.1 + u.1, w.2 + u.2)) '' TransTri η)) ∧
      (∀ S : Set Pt, S ⊆ R β →
        (∃ u ∈ TransTri η, ∀ v ∈ F, (v.1 + u.1, v.2 + u.2) ∈ S) →
        ∀ (f : Pt → ℝ) (K : ℝ), MidpointLaw S f → OscBounded S f K →
          ((2 : ℝ) ^ chainLen β η - 1) / 36 ≤ K) := by
  dsimp only
  have hη_le' : gEta L0 ≤ (12 * β - 1) / 5120 := hη_le
  obtain ⟨hη_pos, _, _, _, _, hD_gt, _⟩ := gScale_basics hβ_lo hβ_hi hη_le'
  let F : Finset Pt := (gAllPts β L0).toFinset
  have hF_props : ∀ v ∈ F, OnGrid (gStepD L0) v ∧ (∀ u ∈ TransTri (gEta L0), addPt v u ∈ R β) :=
    fun v hv => gAllPts_props hβ_lo hβ_hi hη_le' v (List.mem_toFinset.mp hv)
  refine ⟨F, fun v hv u hu => (hF_props v hv).2 u hu,
          fun v hv w hw hne => onGrid_disjoint_transTri hη_pos hD_gt (hF_props v hv).1 (hF_props w hw).1 hne,
          ?_⟩
  rintro S _ ⟨u, _, huS⟩ f K hLaw hOsc
  have hmemS : ∀ v ∈ gAllPts β L0, addPt v u ∈ S := fun v hv => huS v (List.mem_toFinset.mpr hv)
  set n := chainLen β (gEta L0)
  let pairs : Finset (ℕ × ℕ) := (Finset.range (n + 1)).product (Finset.range 2)
  have hpairs_ne : pairs.Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), Finset.mem_range.mpr (by decide)⟩⟩
  obtain ⟨⟨i0, b0⟩, hmin_mem, hmin_le⟩ :=
    Finset.exists_min_image pairs (fun p => f (addPt (ptH (gAVal β L0 p.1 p.2)) u)) hpairs_ne
  have hi0 : i0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmin_mem).1)
  have hb0 : b0 ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmin_mem).2)
  let m : ℝ := f (addPt (ptH (gAVal β L0 i0 b0)) u)
  have hm_le : ∀ i ≤ n, ∀ bA ≤ 1, m ≤ f (addPt (ptH (gAVal β L0 i bA)) u) := fun i hi bA hbA =>
    hmin_le (i, bA) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_range.mpr (by omega)⟩)
  have hAS : ∀ i ≤ n, ∀ bA ≤ 1, addPt (ptH (gAVal β L0 i bA)) u ∈ S := fun i hi bA hbA =>
    hmemS _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
        List.mem_flatMap.mpr ⟨bA, by simp; omega, by simp [gAnchorPts]⟩⟩)))
  have hfP0_m : f (addPt (0, 1 / 8) u) ≤ m := by
    simpa using gSurviving_P_le hβ_lo hβ_hi hη_le' hi0 hb0 (show 0 ≤ 1 by omega) hmemS hLaw
  have hfP1_m : f (addPt (gRho L0, 1 / 8) u) ≤ m := by
    simpa using gSurviving_P_le hβ_lo hβ_hi hη_le' hi0 hb0 le_rfl hmemS hLaw
  let Mval : ℕ → ℝ := fun j => max (f (addPt (ptH (gAVal β L0 j 0)) u)) (f (addPt (ptH (gAVal β L0 j 1)) u))
  have hstep : ∀ j < n, 2 * (Mval (j + 1) - m) + 1 / 36 ≤ Mval j - m := by
    intro j hj
    obtain ⟨_, _, _, htau_gt12, _, _, _, _, _, _, _, _, hWalk_end⟩ := gStage_props hβ_lo hβ_hi hη_le' hj
    have hSS : ∀ w ∈ gStagePts β L0 j, addPt w u ∈ S := fun w hw =>
      hmemS w (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hw⟩))
    have hX_S : addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u ∈ S := hSS _ (by simp [gStagePts])
    have hY_S : addPt (gUVal β L0 j, gTauVal β L0 j) u ∈ S := hSS _ (by simp [gStagePts])
    have ha1_eq : (gAVal β L0 j 0 + gRho L0, (0 : ℝ)) = ptH (gAVal β L0 j 1) := by
      ext
      · simp only [ptH, gAVal, gKAnchor]; push_cast; ring
      · simp only [ptH]
    have hfY_le : f (addPt (gUVal β L0 j, gTauVal β L0 j) u) ≤ Mval j := by
      rw [← hWalk_end]
      apply binWalk_le hLaw (le_max_left _ _) (by rw [ha1_eq]; exact le_max_right _ _)
        (le_trans hfP0_m (le_trans (hm_le j (by omega) 0 (by omega)) (le_max_left _ _)))
        (le_trans hfP1_m (le_trans (hm_le j (by omega) 0 (by omega)) (le_max_left _ _)))
      · exact ⟨hAS j (by omega) 0 (by omega), by rw [ha1_eq]; exact hAS j (by omega) 1 (by omega),
               hmemS (0, 1 / 8) (by simp [gAllPts, gCommonLow]),
               hmemS (gRho L0, 1 / 8) (by simp [gAllPts, gCommonLow])⟩
      · intro mm hmm
        exact hSS _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨mm, List.mem_range.mpr (Nat.lt_succ_of_le hmm), rfl⟩)))
    have hfX_le : f (addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u) ≤ Mval j := by
      have h1 : addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u =
          ((addPt (gUVal β L0 j, gTauVal β L0 j) u).1, (addPt (gUVal β L0 j, gTauVal β L0 j) u).2 + 1 / 2) := by
        ext
        · simp only [addPt]
        · simp only [addPt]; ring
      have heq := half_period_eq_t hLaw hY_S (h1 ▸ hX_S)
      rw [h1]
      change f ((gUVal β L0 j, gTauVal β L0 j).1 + u.1, (gUVal β L0 j, gTauVal β L0 j).2 + u.2 + 1 / 2) ≤ Mval j
      rw [heq]
      exact hfY_le
    have hSide : ∀ bZ ≤ 1, 2 * (f (addPt (ptH (gAVal β L0 (j + 1) bZ)) u) - m) + 1 / 36 ≤ Mval j - m := by
      intro bZ hbZ
      have hZ_S : addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u ∈ S :=
        hSS _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨bZ, by simp; omega, List.mem_cons_self ..⟩))
      have hfZ_m : f (addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u) ≤ m :=
        gSurviving_Z_le hβ_lo hβ_hi hη_le' hj hbZ hi0 hb0 hmemS hLaw
      have hlaw := hLaw (addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u)
        (addPt (ptH (gAVal β L0 (j + 1) bZ)) u)
        (addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u)
        hX_S (hAS (j + 1) (by omega) bZ hbZ) hZ_S 0 1
        (by simp only [addPt, ptH, gUVal, gZVal, gKZ, gAVal, Int.cast_zero, add_zero]; push_cast; ring)
        (by simp only [addPt, ptH, Int.cast_one]; ring)
      have hdist : 1 / 36 ≤
          ((addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u).1 - (addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u).1) ^ 2 +
          ((addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u).2 - (addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u).2) ^ 2 := by
        have h2 : (addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u).2 -
            (addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u).2 = 2 * gTauVal β L0 j := by
          simp only [addPt]; ring
        rw [h2]
        have hsq1 : 0 ≤ ((addPt (gUVal β L0 j, 1 / 2 + gTauVal β L0 j) u).1 -
            (addPt (gZVal β L0 j bZ, 1 / 2 - gTauVal β L0 j) u).1) ^ 2 := sq_nonneg _
        nlinarith only [hsq1, htau_gt12]
      linarith only [hlaw, hdist, hfX_le, hfZ_m]
    have hs0 := hSide 0 (by omega)
    have hs1 := hSide 1 (by omega)
    simp only [Mval]
    rcases le_total (f (addPt (ptH (gAVal β L0 (j + 1) 0)) u)) (f (addPt (ptH (gAVal β L0 (j + 1) 1)) u)) with h | h
    · rw [max_eq_right h]; exact hs1
    · rw [max_eq_left h]; exact hs0
  have htel := telescoping_exp n Mval m hstep (by
    simp only [Mval]; linarith only [hm_le n le_rfl 0 (by omega),
      le_max_left (f (addPt (ptH (gAVal β L0 n 0)) u)) (f (addPt (ptH (gAVal β L0 n 1)) u))])
  have hosc0 := hOsc (addPt (ptH (gAVal β L0 0 0)) u) (addPt (ptH (gAVal β L0 i0 b0)) u)
    (hAS 0 (Nat.zero_le n) 0 (by omega)) (hAS i0 hi0 b0 hb0)
  have hosc1 := hOsc (addPt (ptH (gAVal β L0 0 1)) u) (addPt (ptH (gAVal β L0 i0 b0)) u)
    (hAS 0 (Nat.zero_le n) 1 (by omega)) (hAS i0 hi0 b0 hb0)
  have hM0 : Mval 0 - m ≤ K := by
    simp only [Mval]
    rcases le_total (f (addPt (ptH (gAVal β L0 0 0)) u)) (f (addPt (ptH (gAVal β L0 0 1)) u)) with h | h
    · rw [max_eq_right h]; exact hosc1
    · rw [max_eq_left h]; exact hosc0
  change ((2 : ℝ) ^ n - 1) / 36 ≤ K
  linarith only [htel, hM0]

/-- **Theorem 4 Proof (All-`β ∈ (1/12, 1/8]` Arbitrary-Deletion Exponential Lower Bound via 2D Lebesgue Measure):** -/
theorem all_beta_arbitrary_measurable_deletion_exponential_proof
    (β : ℝ) (L0 : ℕ) (S : Set Pt) (f : Pt → ℝ) (K : ℝ)
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hη_le : (2 : ℝ) ^ (-(L0 : ℤ)) ≤ (12 * β - 1) / 5120)
    (hS : S ⊆ R β)
    (hDel : volume (R β \ S) < ENNReal.ofReal (((2 : ℝ) ^ (-(L0 : ℤ))) ^ 2 / (2 * 1024 ^ 2)))
    (hLaw : MidpointLaw S f)
    (hOsc : OscBounded S f K) :
    ((2 : ℝ) ^ chainLen β ((2 : ℝ) ^ (-(L0 : ℤ))) - 1) / 36 ≤ K := by
  set η : ℝ := (2 : ℝ) ^ (-(L0 : ℤ))
  have hη_pos : 0 ≤ η := by simp only [η, zpow_neg, zpow_natCast]; positivity
  obtain ⟨F, hR, hDisj, hBlow⟩ := all_beta_finite_grid_obstruction_proof β L0 hβ_lo hβ_hi hη_le
  have hVol : volume (TransTri η) = ENNReal.ofReal (η ^ 2 / (2 * 1024 ^ 2)) :=
    volume_transTri hη_pos
  have hSurv := disjoint_translate_exists F (TransTri η) (R β) S (transTri_measurable η)
    hR hDisj (hVol.symm ▸ hDel)
  exact hBlow S hS hSurv f K hLaw hOsc

end

end PlanarNotch.FiniteGrid
