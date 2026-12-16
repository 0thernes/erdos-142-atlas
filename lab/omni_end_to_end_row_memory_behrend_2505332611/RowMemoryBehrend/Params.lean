import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Rational Parameters and Geometry Inequalities (`RowMemoryBehrend.Params`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Fixes the exact rational parameters for the `n = 24,576`, `j0 = 9,058`, `j1 = 10,352`
(`den = 13,587`, `last = 32,768 = 2^15`) one-row-memory Behrend `4c` torus tower,
proving all algebraic identities and rational geometry bounds via `norm_num`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

/-- Grid resolution `n = 24,576 = 3 * 2^13`. -/
def nGrid : ℕ := 24576
/-- Breakpoint index `j0 = 9,058 = 2 * 7 * 647`. -/
def j0Grid : ℕ := 9058
/-- Ordinary cutoff index `j1 = 10,352 = 16 * 647`. -/
def j1Grid : ℕ := 10352
/-- Number of mark subintervals. -/
def nPieces : ℕ := 20
/-- Grid cells per mark piece. -/
def nStep : ℕ := 11
/-- Total mark cells `q = 220`. -/
def qGrid : ℕ := 220
/-- First mark grid index `n/2 + j1 = 22,640`. -/
def firstIdx : ℕ := 22640
/-- Total grid intervals `4n/3 = 32,768 = 2^15`. -/
def lastIdx : ℕ := 32768
/-- Common rational locator denominator `lcm(3, 647, 4529) = 13,587`. -/
def denLoc : ℕ := 13587
/-- Integer witness scaling unit `11 * 10^11` (41-bit). -/
def wUnit : ℕ := 1100000000000

/-- Exact real tower constants. -/
noncomputable def aC : ℝ := (3072 : ℝ) / 4529
noncomputable def BC : ℝ := (768 : ℝ) / 647
noncomputable def gC : ℝ := -(768 : ℝ) / 4529
noncomputable def TC : ℝ := (55 : ℝ) / 5176
noncomputable def κC : ℝ := (67 : ℝ) / 10000
noncomputable def rC : ℝ := (4529 : ℝ) / 12288
noncomputable def LC : ℝ := -(1 : ℝ) / 2
noncomputable def RC : ℝ := (5 : ℝ) / 6
noncomputable def loC : ℝ := -(1 : ℝ) / 3
noncomputable def hiC : ℝ := (2 : ℝ) / 3

/-- Certified spectral radius `lam = 116103669 / 200000000 = 0.580518345`. -/
noncomputable def lamC : ℝ := (116103669 : ℝ) / 200000000
/-- Auxiliary fixed-point target `aux = 580518351 / 10^9 = 0.580518351`. -/
noncomputable def auxC : ℝ := (580518351 : ℝ) / 1000000000

/-- Analytic tightening constants for Proposition 2 (one-dimensional reduction). -/
noncomputable def b0C : ℝ := (130 : ℝ) / 100
noncomputable def b1C : ℝ := (85 : ℝ) / 100
noncomputable def α0C : ℝ := (26764 : ℝ) / 100000
noncomputable def α1C : ℝ := -(15179 : ℝ) / 100000
noncomputable def εmC : ℝ := (19 : ℝ) / 10000
noncomputable def cχC : ℝ := (225 : ℝ) / 1000
noncomputable def χNegC : ℝ := (4147 : ℝ) / 100000
noncomputable def χPosC : ℝ := (311 : ℝ) / 2500
noncomputable def mMixC : ℝ := (301 : ℝ) / 1000000
noncomputable def curvUBC : ℝ := (250 : ℝ) / 100

noncomputable def γ0C : ℝ := (b0C + b1C * (κC - 1 / 3)) / (4 * lamC)
noncomputable def γ1C : ℝ := (b1C * gC) / (4 * lamC)
noncomputable def ch2MaxC : ℝ := γ0C + γ1C * LC
noncomputable def p1C : ℝ := α0C - α1C * (1 / 3)
noncomputable def p2C : ℝ := α1C * gC

/-- Dynamic slope `b(t) = B * (1 - 3 t)`. -/
noncomputable def bFun (t : ℝ) : ℝ := BC * (1 - 3 * t)

/-- Angular shift `q_shift(σ, t) = -g σ t / 2`. -/
noncomputable def qShift (σ : ℤ) (t : ℝ) : ℝ := -(gC * (σ : ℝ) * t) / 2

/-- Upper window slope `u(x, t) = ((b(t) - g) / 2) * x`. -/
noncomputable def uFun (x t : ℝ) : ℝ := ((bFun t - gC) / 2) * x

/-- Next mark parameter `t'(x, t) = max 0 (min T (b(t) x - 1/2))`. -/
noncomputable def tNext (x t : ℝ) : ℝ := max 0 (min TC (bFun t * x - 1 / 2))

/-- Next memory parameter `h'(x, t, σ')`. -/
noncomputable def hNext (x t : ℝ) (σ' : ℤ) : ℝ :=
  if tNext x t = 0 then -(κC * (σ' : ℝ) * x) else 0

/-- Lower window endpoint `p(x, t, h) = max (h/2) (min (u(x,t) - 1/4) ((t'(x,t) - g x)/2))`. -/
noncomputable def pFun (x t h : ℝ) : ℝ :=
  max (h / 2) (min (uFun x t - 1 / 4) ((tNext x t - gC * x) / 2))

/-- Non-grid smooth breakpoints of `R_B^* W`: `x_* = (r - 2/3)/B` and `x_** = (2/3 - r)/(2B)`. -/
noncomputable def xStarC : ℝ := -(263329 : ℝ) / 1048576
noncomputable def xDStarC : ℝ := (263329 : ℝ) / 2097152

/-- Exact parameter identities. -/
theorem aC_eq : aC = (nGrid : ℝ) / (4 * (j0Grid : ℝ)) := by
  unfold aC nGrid j0Grid; norm_num

theorem BC_eq : BC = (nGrid : ℝ) / (2 * (j1Grid : ℝ)) := by
  unfold BC nGrid j1Grid; norm_num

theorem gC_eq : gC = BC - 2 * aC := by
  unfold gC BC aC; norm_num

theorem TC_eq : TC = (qGrid : ℝ) * BC / (nGrid : ℝ) := by
  unfold TC qGrid BC nGrid; norm_num

theorem rC_eq : rC = 1 / (2 * (BC - gC)) := by
  unfold rC BC gC; norm_num

theorem rC_grid_eq : rC = (j0Grid : ℝ) / (nGrid : ℝ) := by
  unfold rC j0Grid nGrid; norm_num

theorem xStarC_eq : xStarC = (rC - hiC) / BC := by
  unfold xStarC rC hiC BC; norm_num

theorem xDStarC_eq : xDStarC = (hiC - rC) / (2 * BC) := by
  unfold xDStarC hiC rC BC; norm_num

theorem BC_sub_gC_eq : BC - gC = 2 * aC := by
  unfold BC gC aC; norm_num

/-- Exact rational geometry & analytic inequalities. -/
theorem aC_bounds : (2 : ℝ) / 3 < aC ∧ aC < 7 / 10 := by unfold aC; norm_num
theorem gC_bounds : -(17 : ℝ) / 100 < gC ∧ gC < -(4 : ℝ) / 25 := by unfold gC; norm_num
theorem TC_bounds : (0 : ℝ) < TC ∧ TC < 11 / 1000 := by unfold TC; norm_num
theorem BC_bounds : (229 : ℝ) / 200 < BC * (1 - 3 * TC) ∧ BC * (1 - 3 * TC) < BC ∧ BC < 6 / 5 := by
  unfold BC TC; norm_num
theorem high_branch_in_J : ((1 : ℝ) / 2 + TC) / (BC * (1 - 3 * TC)) < hiC := by
  unfold TC BC hiC; norm_num
theorem rC_bounds : (9 : ℝ) / 25 < rC ∧ rC < 37 / 100 := by unfold rC; norm_num
theorem κC_pos : (0 : ℝ) < κC := by unfold κC; norm_num
theorem κC_lt_neg_g_div_2B : κC < -gC / (2 * BC) := by unfold κC gC BC; norm_num
theorem Ah_gt_neg_5_12 : -gC * (1 / (2 * BC)) + κC < (1 : ℝ) / 12 := by unfold gC BC κC; norm_num
theorem lamC_pos : (0 : ℝ) < lamC := by unfold lamC; norm_num
theorem auxC_gt_lamC : lamC < auxC := by unfold lamC auxC; norm_num
theorem χNegC_bound : cχC / (4 * (BC - gC)) ≤ χNegC := by unfold cχC BC gC χNegC; norm_num
theorem χPosC_bound : 3 * cχC / (4 * (BC - gC)) ≤ χPosC := by unfold cχC BC gC χPosC; norm_num
theorem mMixC_bound : εmC * ((13 : ℝ) / 144 + rC * rC / 2) ≤ mMixC := by
  unfold εmC rC mMixC; norm_num
theorem chord_allowance_bound :
    curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ (3 : ℝ) / 20 * (auxC - lamC) := by
  unfold curvUBC nGrid auxC lamC; norm_num
theorem curvUBC_bound :
    (108 : ℝ) / 100 * (3 / 2) * BC ^ 2 + (3 : ℝ) / 1000 * (3 / 2) * BC ^ 2 + 20 / 100 ≤ curvUBC := by
  unfold BC curvUBC; norm_num
theorem mark_concavity_params :
    (1 / (2 * (BC * (1 - 3 * TC) - gC)) < (2 : ℝ) / 5) ∧
    (hiC - BC / 3 > (1 : ℝ) / 4) ∧
    (-(4 : ℝ) / 5 / 18 + (17 : ℝ) / 100 * ((2 : ℝ) / 5) ^ 3 < -(1 : ℝ) / 32) ∧
    ((3 : ℝ) / 4 * 9 * BC ^ 2 * ((1 : ℝ) / 32 - 1 / 200) / lamC > 6 * lamC * BC / 16) := by
  unfold BC TC gC hiC lamC; norm_num

/-- For any `t ∈ [0, T]`, `b(t) ∈ [229/200, 6/5]` and `b(t) > 1`. -/
theorem bFun_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ TC) :
    (229 : ℝ) / 200 < bFun t ∧ bFun t ≤ BC ∧ BC < 6 / 5 := by
  unfold bFun
  have hB : (0 : ℝ) < BC := by unfold BC; norm_num
  have h1 : BC * (1 - 3 * TC) ≤ BC * (1 - 3 * t) := by nlinarith
  have h2 : BC * (1 - 3 * t) ≤ BC := by nlinarith
  have h3 := BC_bounds
  exact ⟨by linarith, h2, h3.2.2⟩

/-- Core algebraic surplus identity for Lemma 1:
`2 a z - (2 q_shift + 2 u) = B * t * (σ + 3 x)`. -/
theorem lemma1_surplus_real (σ : ℤ) (x t : ℝ) :
    2 * aC * (x + (σ : ℝ) * t) - (2 * qShift σ t + 2 * uFun x t) =
      BC * t * ((σ : ℝ) + 3 * x) := by
  unfold qShift uFun bFun
  have hg : gC = BC - 2 * aC := gC_eq
  rw [hg]
  ring

end RowMemoryBehrend
