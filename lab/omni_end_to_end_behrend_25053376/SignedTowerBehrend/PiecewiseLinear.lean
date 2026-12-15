import Mathlib
import SignedTowerBehrend.TowerGeom

/-!
# Piecewise-Linear Sub-Eigenvector Engine & Derivative-Free Integral Chord-Error Theorem
(`SignedTowerBehrend.PiecewiseLinear`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Provides:
1. Balanced depth-13 binary tree `NTree` (`M = 8192 = 2^13`) for `O(log M)` pure-kernel lookup
   with zero `native_decide` and zero `Nat.gcd`.
2. Continuous piecewise-linear interpolant `pwLin` and exact piecewise-quadratic primitive `pwPrim`,
   with FTC proof `∫ t in Ioo a b, pwLin r t = pwPrim r b - pwPrim r a`.
3. Derivative-free integral chord-error theorem: for any `L`-Lipschitz function `g` and affine
   endpoint `φ(z) = α z + β`, `|F(φ(z)) - ((1-θ)F(φ(z₀)) + θ F(φ(z₁)))| ≤ (L/8) α² (z₁ - z₀)²`.
4. Exact `4/5 * L / 8192²` uniform curvature bound across all 4 affine regimes of `towerOp`.
5. Pure-`Int` cross-multiplied verifier (`checkInactRat`, `checkActNode`) and full reduction to
   `∀ i z ∈ [-3/8, 5/8], (5805171 / 10000000 : ℝ) * f i z ≤ towerOp f i z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SignedTowerBehrend

open MeasureTheory Set

/-! ## Section 1. Balanced Binary Tree `NTree` & Pure-Kernel Divide-and-Conquer Checker -/

inductive NTree where
  | leaf (v : ℕ)
  | node (l r : NTree)

def NTree.getAux : NTree → ℕ → ℕ → ℕ
  | .leaf v, _, _ => v
  | .node l _, 0, _ => l.getAux 0 0
  | .node l r, d + 1, idx =>
      let half := Nat.shiftLeft 1 d
      if idx < half then l.getAux d idx else r.getAux d (idx - half)

/-- Divide-and-conquer boolean checker over `[lo, lo + 2^d)`, avoiding recursion depth limits. -/
def checkAllPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => checkAllPow2 d lo p && checkAllPow2 d (lo + Nat.shiftLeft 1 d) p

theorem checkAllPow2_sound :
    ∀ (d lo : ℕ) (p : ℕ → Bool),
      checkAllPow2 d lo p = true →
      ∀ j : ℕ, lo ≤ j → j < lo + 2 ^ d → p j = true
  | 0, lo, p, h, j, hlo, hhi => by
      have hj : j = lo := by omega
      subst hj; exact h
  | d + 1, lo, p, h, j, hlo, hhi => by
      simp only [checkAllPow2, Bool.and_eq_true] at h
      have hsh : Nat.shiftLeft 1 d = 2 ^ d := by
        simp [Nat.shiftLeft_eq]
      rw [hsh] at h
      by_cases hlt : j < lo + 2 ^ d
      · exact checkAllPow2_sound d lo p h.1 j hlo hlt
      · have hge : lo + 2 ^ d ≤ j := not_lt.mp hlt
        have hhi' : j < (lo + 2 ^ d) + 2 ^ d := by
          rw [pow_succ] at hhi; omega
        exact checkAllPow2_sound d (lo + 2 ^ d) p h.2 j hge hhi'

/-- Row data for `M = 8192` uniform subintervals on `[-3/8, 5/8]`. -/
structure RowData where
  vals : NTree
  valLast : ℕ
  pref : NTree
  prefLast : ℕ

def RowData.getVal (r : RowData) (j : ℕ) : ℕ :=
  if j < 8192 then r.vals.getAux 13 j else r.valLast

def RowData.getPref (r : RowData) (j : ℕ) : ℕ :=
  if j < 8192 then r.pref.getAux 13 j else r.prefLast

/-- Structural validity of a `RowData` table with step difference bound `dmax` and upper bound `umax`. -/
def RowData.Valid (r : RowData) (dmax umax : ℕ) : Prop :=
  r.getPref 0 = 0 ∧
  (∀ j < 8192, r.getPref (j + 1) = r.getPref j + r.getVal j + r.getVal (j + 1)) ∧
  (∀ j ≤ 8192, 0 < r.getVal j ∧ r.getVal j ≤ umax) ∧
  (∀ j < 8192, Int.natAbs ((r.getVal (j + 1) : ℤ) - (r.getVal j : ℤ)) ≤ dmax)

def RowData.checkValidCell (r : RowData) (dmax umax j : ℕ) : Bool :=
  decide (r.getPref (j + 1) = r.getPref j + r.getVal j + r.getVal (j + 1)) &&
  decide (0 < r.getVal j) &&
  decide (r.getVal j ≤ umax) &&
  decide (Int.natAbs ((r.getVal (j + 1) : ℤ) - (r.getVal j : ℤ)) ≤ dmax)

theorem RowData.valid_of_checks (r : RowData) (dmax umax : ℕ)
    (h0 : r.getPref 0 = 0)
    (hlast : 0 < r.valLast ∧ r.valLast ≤ umax)
    (hcells : checkAllPow2 13 0 (r.checkValidCell dmax umax) = true) :
    r.Valid dmax umax := by
  have hall := checkAllPow2_sound 13 0 (r.checkValidCell dmax umax) hcells
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro j hj
    have h := hall j (Nat.zero_le _) (by simpa using hj)
    simp only [RowData.checkValidCell, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  · intro j hj
    by_cases hlt : j < 8192
    · have h := hall j (Nat.zero_le _) (by simpa using hlt)
      simp only [RowData.checkValidCell, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.2, h.1.2⟩
    · have heq : j = 8192 := by omega
      subst heq; simpa [RowData.getVal] using hlast
  · intro j hj
    have h := hall j (Nat.zero_le _) (by simpa using hj)
    simp only [RowData.checkValidCell, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

/-! ## Section 2. Grid Nodes, Piecewise-Linear Interpolant & Exact Primitive -/

def M_grid : ℕ := 8192
def cutIdx (i : Bool) : ℕ := if i then 5532 else 5456

noncomputable def gridNode (j : ℕ) : ℝ := -(3 / 8 : ℝ) + (j : ℝ) / 8192

lemma gridNode_zero : gridNode 0 = -(3 / 8 : ℝ) := by unfold gridNode; norm_num
lemma gridNode_M : gridNode 8192 = 5 / 8 := by unfold gridNode; norm_num
lemma gridNode_cut (i : Bool) : gridNode (cutIdx i) = cutOf i := by
  cases i <;> unfold gridNode cutIdx cutOf <;> norm_num

lemma gridNode_succ (j : ℕ) : gridNode (j + 1) = gridNode j + 1 / 8192 := by
  unfold gridNode; push_cast; ring

lemma gridNode_mono {a b : ℕ} (h : a ≤ b) : gridNode a ≤ gridNode b := by
  unfold gridNode
  have h' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  linarith

noncomputable def cellIdx (z : ℝ) : ℕ :=
  min 8191 ⌊(z + 3 / 8) * 8192⌋₊

noncomputable def pwLin (r : RowData) (z : ℝ) : ℝ :=
  let j := cellIdx z
  let α := (z + 3 / 8) * 8192 - (j : ℝ)
  (r.getVal j : ℝ) + α * ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))

noncomputable def pwPrim (r : RowData) (z : ℝ) : ℝ :=
  let j := cellIdx z
  let α := (z + 3 / 8) * 8192 - (j : ℝ)
  ((r.getPref j : ℝ) + 2 * α * (r.getVal j : ℝ) +
    α ^ 2 * ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))) / 16384

lemma cellIdx_eq_of_Ico {j : ℕ} (hj : j < 8192) {z : ℝ}
    (hlo : gridNode j ≤ z) (hhi : z < gridNode (j + 1)) :
    cellIdx z = j := by
  unfold cellIdx
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hfl : ⌊(z + 3 / 8) * 8192⌋₊ = j := by
    rw [Nat.floor_eq_iff (by unfold gridNode at hlo; linarith)]
    unfold gridNode at hlo hhi; push_cast at hlo hhi ⊢; constructor <;> linarith
  rw [hfl]; exact min_eq_right (by omega)

lemma cellIdx_eq_of_right {z : ℝ} (hz : z = 5 / 8) : cellIdx z = 8191 := by
  subst hz; unfold cellIdx
  have hfl : ⌊((5 / 8 : ℝ) + 3 / 8) * 8192⌋₊ = 8192 := by
    rw [show ((5 / 8 : ℝ) + 3 / 8) * 8192 = (8192 : ℕ) by norm_num, Nat.floor_natCast]
  rw [hfl]; decide

/-- Exact affine formula for `pwLin` on every closed cell `[gridNode j, gridNode (j + 1)]`. -/
theorem pwLin_on_cell (r : RowData) {j : ℕ} (hj : j < 8192) {z : ℝ}
    (hlo : gridNode j ≤ z) (hhi : z ≤ gridNode (j + 1)) :
    pwLin r z = (r.getVal j : ℝ) + ((z - gridNode j) * 8192) *
      ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ)) := by
  have hα : (z + 3 / 8) * 8192 - (j : ℝ) = (z - gridNode j) * 8192 := by
    unfold gridNode; ring
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · unfold pwLin; dsimp only; rw [cellIdx_eq_of_Ico hj hlo hlt, hα]
  · have hstep : (gridNode (j + 1) - gridNode j) * 8192 = 1 := by
      rw [gridNode_succ]; ring
    rw [hstep, one_mul]
    by_cases hj1 : j + 1 < 8192
    · have hci : cellIdx (gridNode (j + 1)) = j + 1 :=
        cellIdx_eq_of_Ico hj1 (le_refl _) (by rw [gridNode_succ (j + 1)]; linarith)
      unfold pwLin; dsimp only; rw [hci]
      have h0 : (gridNode (j + 1) + 3 / 8) * 8192 - ((j + 1 : ℕ) : ℝ) = 0 := by
        unfold gridNode; push_cast; ring
      rw [h0]; ring
    · have hj8191 : j = 8191 := by omega
      subst hj8191
      have hgn : gridNode (8191 + 1) = 5 / 8 := gridNode_M
      unfold pwLin; dsimp only; rw [hgn, cellIdx_eq_of_right rfl]
      norm_num

/-- Exact quadratic formula for `pwPrim` on every closed cell `[gridNode j, gridNode (j + 1)]`. -/
theorem pwPrim_on_cell {r : RowData} {dmax umax : ℕ} (hr : r.Valid dmax umax)
    {j : ℕ} (hj : j < 8192) {z : ℝ}
    (hlo : gridNode j ≤ z) (hhi : z ≤ gridNode (j + 1)) :
    pwPrim r z = ((r.getPref j : ℝ) + 2 * ((z - gridNode j) * 8192) * (r.getVal j : ℝ) +
      ((z - gridNode j) * 8192) ^ 2 * ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))) / 16384 := by
  have hα : (z + 3 / 8) * 8192 - (j : ℝ) = (z - gridNode j) * 8192 := by
    unfold gridNode; ring
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · unfold pwPrim; dsimp only; rw [cellIdx_eq_of_Ico hj hlo hlt, hα]
  · have hstep : (gridNode (j + 1) - gridNode j) * 8192 = 1 := by
      rw [gridNode_succ]; ring
    rw [hstep]
    by_cases hj1 : j + 1 < 8192
    · have hci : cellIdx (gridNode (j + 1)) = j + 1 :=
        cellIdx_eq_of_Ico hj1 (le_refl _) (by rw [gridNode_succ (j + 1)]; linarith)
      unfold pwPrim; dsimp only; rw [hci]
      have h0 : (gridNode (j + 1) + 3 / 8) * 8192 - ((j + 1 : ℕ) : ℝ) = 0 := by
        unfold gridNode; push_cast; ring
      rw [h0]
      have hpref : (r.getPref (j + 1) : ℝ) = (r.getPref j : ℝ) + (r.getVal j : ℝ) + (r.getVal (j + 1) : ℝ) := by
        exact_mod_cast hr.2.1 j hj
      rw [hpref]; ring
    · have hj8191 : j = 8191 := by omega
      subst hj8191
      have hgn : gridNode (8191 + 1) = 5 / 8 := gridNode_M
      unfold pwPrim; dsimp only; rw [hgn, cellIdx_eq_of_right rfl]
      norm_num

/-- Exact linearity of `pwLin` on any subinterval `[z₀, z₁]` contained in a single cell. -/
theorem pwLin_linear_on_cell (r : RowData) {j : ℕ} (hj : j < 8192) {z₀ z₁ θ : ℝ}
    (hz0 : gridNode j ≤ z₀ ∧ z₀ ≤ gridNode (j + 1))
    (hz1 : gridNode j ≤ z₁ ∧ z₁ ≤ gridNode (j + 1))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    pwLin r ((1 - θ) * z₀ + θ * z₁) = (1 - θ) * pwLin r z₀ + θ * pwLin r z₁ := by
  have hz_lo : gridNode j ≤ (1 - θ) * z₀ + θ * z₁ := by nlinarith
  have hz_hi : (1 - θ) * z₀ + θ * z₁ ≤ gridNode (j + 1) := by nlinarith
  rw [pwLin_on_cell r hj hz_lo hz_hi, pwLin_on_cell r hj hz0.1 hz0.2, pwLin_on_cell r hj hz1.1 hz1.2]
  ring

theorem pwLin_continuousOn_Icc (r : RowData) :
    ContinuousOn (pwLin r) (Icc (-(3 / 8 : ℝ)) (5 / 8)) := by
  have hprefix : ∀ k : ℕ, k ≤ 8192 → ContinuousOn (pwLin r) (Icc (-(3 / 8 : ℝ)) (gridNode k)) := by
    intro k
    induction k with
    | zero =>
        intro _; rw [gridNode_zero, Set.Icc_self]
        exact continuousOn_singleton _ _
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hcell : ContinuousOn (pwLin r) (Icc (gridNode k) (gridNode (k + 1))) := by
          have hlin : Continuous (fun z : ℝ => (r.getVal k : ℝ) + ((z - gridNode k) * 8192) *
              ((r.getVal (k + 1) : ℝ) - (r.getVal k : ℝ))) := by fun_prop
          exact hlin.continuousOn.congr fun z hz => pwLin_on_cell r (by omega) hz.1 hz.2
        have hunion : Icc (-(3 / 8 : ℝ)) (gridNode (k + 1)) =
            Icc (-(3 / 8 : ℝ)) (gridNode k) ∪ Icc (gridNode k) (gridNode (k + 1)) := by
          rw [Set.Icc_union_Icc_eq_Icc (by rw [← gridNode_zero]; exact gridNode_mono (Nat.zero_le k))
            (gridNode_mono (Nat.le_succ k))]
        rw [hunion]
        exact ContinuousOn.union_of_isClosed hprev hcell isClosed_Icc isClosed_Icc
  rw [← gridNode_M]; exact hprefix 8192 (le_refl _)

theorem pwLin_integrableOn (r : RowData) :
    IntegrableOn (pwLin r) (Icc (-(3 / 8 : ℝ)) (5 / 8)) volume :=
  (pwLin_continuousOn_Icc r).integrableOn_Icc

theorem pwLin_pos_le {r : RowData} {dmax umax : ℕ} (hr : r.Valid dmax umax)
    {z : ℝ} (hzl : -(3 / 8 : ℝ) ≤ z) (hzh : z ≤ 5 / 8) :
    0 < pwLin r z ∧ pwLin r z ≤ (umax : ℝ) := by
  have hj : cellIdx z < 8192 := by unfold cellIdx; omega
  have hlo : gridNode (cellIdx z) ≤ z := by
    unfold gridNode cellIdx
    have hpos : 0 ≤ (z + 3 / 8) * 8192 := by linarith
    have hle : ((min 8191 ⌊(z + 3 / 8) * 8192⌋₊ : ℕ) : ℝ) ≤ (z + 3 / 8) * 8192 := by
      have : min 8191 ⌊(z + 3 / 8) * 8192⌋₊ ≤ ⌊(z + 3 / 8) * 8192⌋₊ := min_le_right _ _
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hpos)
    linarith
  have hhi : z ≤ gridNode (cellIdx z + 1) := by
    unfold gridNode cellIdx
    by_cases h8191 : ⌊(z + 3 / 8) * 8192⌋₊ ≤ 8191
    · rw [min_eq_right h8191]
      have hlt : (z + 3 / 8) * 8192 < (⌊(z + 3 / 8) * 8192⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast; linarith
    · rw [min_eq_left (by omega : 8191 ≤ ⌊(z + 3 / 8) * 8192⌋₊)]
      push_cast; linarith
  rw [pwLin_on_cell r hj hlo hhi]
  set t := (z - gridNode (cellIdx z)) * 8192
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; rw [gridNode_succ] at hhi; linarith
  have hv0 := hr.2.2.1 (cellIdx z) (by omega)
  have hv1 := hr.2.2.1 (cellIdx z + 1) (by omega)
  have h0pos : (0 : ℝ) < (r.getVal (cellIdx z) : ℝ) := by exact_mod_cast hv0.1
  have h1pos : (0 : ℝ) < (r.getVal (cellIdx z + 1) : ℝ) := by exact_mod_cast hv1.1
  have h0le : (r.getVal (cellIdx z) : ℝ) ≤ (umax : ℝ) := by exact_mod_cast hv0.2
  have h1le : (r.getVal (cellIdx z + 1) : ℝ) ≤ (umax : ℝ) := by exact_mod_cast hv1.2
  have hcomb : (r.getVal (cellIdx z) : ℝ) + t * ((r.getVal (cellIdx z + 1) : ℝ) - (r.getVal (cellIdx z) : ℝ)) =
      (1 - t) * (r.getVal (cellIdx z) : ℝ) + t * (r.getVal (cellIdx z + 1) : ℝ) := by ring
  rw [hcomb]
  constructor
  · by_cases ht : t = 0
    · rw [ht]; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  · nlinarith

/-- Global Lipschitz bound `8192 * dmax` for `pwLin r` on `[-3/8, 5/8]`. -/
theorem pwLin_lipschitz {r : RowData} {dmax umax : ℕ} (hr : r.Valid dmax umax)
    {x y : ℝ} (hx : -(3 / 8 : ℝ) ≤ x ∧ x ≤ 5 / 8) (hy : -(3 / 8 : ℝ) ≤ y ∧ y ≤ 5 / 8) :
    |pwLin r x - pwLin r y| ≤ (8192 * (dmax : ℝ)) * |x - y| := by
  have hcell : ∀ {j : ℕ}, j < 8192 → ∀ {a b : ℝ},
      gridNode j ≤ a → a ≤ b → b ≤ gridNode (j + 1) →
      |pwLin r b - pwLin r a| ≤ (8192 * (dmax : ℝ)) * (b - a) := by
    intro j hj a b ha hab hb
    rw [pwLin_on_cell r hj (le_trans ha hab) hb, pwLin_on_cell r hj ha (le_trans hab hb)]
    have hdiff : ((r.getVal j : ℝ) + (b - gridNode j) * 8192 * ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))) -
        ((r.getVal j : ℝ) + (a - gridNode j) * 8192 * ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))) =
        ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ)) * (8192 * (b - a)) := by ring
    have hnn : 0 ≤ 8192 * (b - a) := by linarith
    rw [hdiff, abs_mul, abs_of_nonneg hnn]
    have hd : |(r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ)| ≤ (dmax : ℝ) := by
      have hnat := hr.2.2.2 j hj
      have hcast : ((Int.natAbs ((r.getVal (j + 1) : ℤ) - (r.getVal j : ℤ)) : ℕ) : ℝ) ≤ (dmax : ℝ) := by
        exact_mod_cast hnat
      have habs : |(r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ)| =
          ((Int.natAbs ((r.getVal (j + 1) : ℤ) - (r.getVal j : ℤ)) : ℕ) : ℝ) := by
        have h1 : (((r.getVal (j + 1) : ℤ) - (r.getVal j : ℤ) : ℤ) : ℝ) =
            (r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ) := by push_cast; ring
        rw [← h1, ← Int.cast_abs, ← Int.natCast_natAbs]
        simp
      linarith
    calc |(r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ)| * (8192 * (b - a))
        ≤ (dmax : ℝ) * (8192 * (b - a)) := mul_le_mul_of_nonneg_right hd hnn
      _ = (8192 * (dmax : ℝ)) * (b - a) := by ring
  have hord : ∀ {a b : ℝ}, -(3 / 8 : ℝ) ≤ a → a ≤ b → b ≤ 5 / 8 →
      |pwLin r b - pwLin r a| ≤ (8192 * (dmax : ℝ)) * (b - a) := by
    intro a b ha hab hb
    have hstep : ∀ (n : ℕ) (ja jb : ℕ), jb - ja = n → ja < 8192 → jb < 8192 → ja ≤ jb →
        ∀ a b : ℝ, gridNode ja ≤ a → a ≤ gridNode (ja + 1) →
        gridNode jb ≤ b → b ≤ gridNode (jb + 1) → a ≤ b →
        |pwLin r b - pwLin r a| ≤ (8192 * (dmax : ℝ)) * (b - a) := by
      intro n
      induction n with
      | zero =>
          intro ja jb hdiff hja hjb hle a b ha1 ha2 hb1 hb2 hab'
          have heq : ja = jb := by omega
          subst heq; exact hcell hja ha1 hab' hb2
      | succ n ih =>
          intro ja jb hdiff hja hjb hle a b ha1 ha2 hb1 hb2 hab'
          have hjb1 : ja + 1 ≤ jb := by omega
          have hmid1 := hcell hja ha1 ha2 (le_refl _)
          have hmid2 := ih (ja + 1) jb (by omega) (by omega) hjb hjb1 (gridNode (ja + 1)) b
            (le_refl _) (gridNode_mono (Nat.le_succ _)) hb1 hb2 (le_trans (gridNode_mono hjb1) hb1)
          have htri := abs_sub_le (pwLin r b) (pwLin r (gridNode (ja + 1))) (pwLin r a)
          linarith
    have hja : cellIdx a < 8192 := by unfold cellIdx; omega
    have hjb : cellIdx b < 8192 := by unfold cellIdx; omega
    have hle_idx : cellIdx a ≤ cellIdx b := by
      unfold cellIdx
      apply min_le_min_left 8191
      exact Nat.floor_mono (by linarith)
    have hcell_bounds : ∀ z : ℝ, -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 →
        gridNode (cellIdx z) ≤ z ∧ z ≤ gridNode (cellIdx z + 1) := by
      intro z hzl hzh; constructor
      · unfold gridNode cellIdx
        have hle : ((min 8191 ⌊(z + 3 / 8) * 8192⌋₊ : ℕ) : ℝ) ≤ (z + 3 / 8) * 8192 := by
          exact le_trans (by exact_mod_cast min_le_right 8191 _) (Nat.floor_le (by linarith))
        linarith
      · unfold gridNode cellIdx
        by_cases h8 : ⌊(z + 3 / 8) * 8192⌋₊ ≤ 8191
        · rw [min_eq_right h8]; push_cast; linarith [Nat.lt_floor_add_one ((z + 3 / 8) * 8192)]
        · rw [min_eq_left (by omega)]; push_cast; linarith
    obtain ⟨ha1, ha2⟩ := hcell_bounds a ha (le_trans hab hb)
    obtain ⟨hb1, hb2⟩ := hcell_bounds b (le_trans ha hab) hb
    exact hstep (cellIdx b - cellIdx a) (cellIdx a) (cellIdx b) rfl hja hjb hle_idx a b ha1 ha2 hb1 hb2 hab
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (pwLin r x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hord hx.1 hxy hy.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord hy.1 hyx hx.2

/-- Exact FTC identity: `∫ t in Ioo a b, pwLin r t = pwPrim r b - pwPrim r a`. -/
theorem integral_pwLin_eq_sub_pwPrim {r : RowData} {dmax umax : ℕ} (hr : r.Valid dmax umax)
    {a b : ℝ} (ha : -(3 / 8 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 5 / 8) :
    ∫ t in Ioo a b, pwLin r t = pwPrim r b - pwPrim r a := by
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  have hcell : ∀ {j : ℕ}, j < 8192 → ∀ {u v : ℝ},
      gridNode j ≤ u → u ≤ v → v ≤ gridNode (j + 1) →
      ∫ t in u..v, pwLin r t = pwPrim r v - pwPrim r u := by
    intro j hj u v hu huv hv
    let Lf : ℝ → ℝ := fun z => (r.getVal j : ℝ) + ((z - gridNode j) * 8192) *
      ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))
    let Pf : ℝ → ℝ := fun z => ((r.getPref j : ℝ) + 2 * ((z - gridNode j) * 8192) * (r.getVal j : ℝ) +
      ((z - gridNode j) * 8192) ^ 2 * ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))) / 16384
    have hderiv : ∀ x : ℝ, HasDerivAt Pf (Lf x) x := by
      intro x
      have hα : HasDerivAt (fun z : ℝ => (z - gridNode j) * 8192) 8192 x := by
        simpa using ((hasDerivAt_id x).sub_const (gridNode j)).mul_const (8192 : ℝ)
      have h1 : HasDerivAt (fun z : ℝ => 2 * ((z - gridNode j) * 8192) * (r.getVal j : ℝ))
          (2 * 8192 * (r.getVal j : ℝ)) x := by
        simpa [mul_assoc] using (hα.const_mul 2).mul_const (r.getVal j : ℝ)
      have h2 : HasDerivAt (fun z : ℝ => ((z - gridNode j) * 8192) ^ 2 *
            ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ)))
          (2 * ((x - gridNode j) * 8192) * 8192 * ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))) x := by
        have hsq := hα.pow 2
        simpa [pow_one, mul_assoc] using hsq.mul_const ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))
      have hnum := ((hasDerivAt_const x (r.getPref j : ℝ)).add h1).add h2
      have hfull := hnum.div_const 16384
      have heq : (0 + 2 * 8192 * (r.getVal j : ℝ) +
          2 * ((x - gridNode j) * 8192) * 8192 * ((r.getVal (j + 1) : ℝ) - (r.getVal j : ℝ))) / 16384 = Lf x := by
        dsimp only [Lf]; ring
      rwa [heq] at hfull
    have hcongr : ∫ t in u..v, pwLin r t = ∫ t in u..v, Lf t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le huv] at ht
      exact pwLin_on_cell r hj (le_trans hu ht.1) (le_trans ht.2 hv)
    have hcont : Continuous Lf := by dsimp only [Lf]; fun_prop
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont.intervalIntegrable u v),
      pwPrim_on_cell hr hj (le_trans hu huv) hv, pwPrim_on_cell hr hj hu (le_trans huv hv)]
  have hstep : ∀ (n : ℕ) (ja jb : ℕ), jb - ja = n → ja < 8192 → jb < 8192 → ja ≤ jb →
      ∀ u v : ℝ, gridNode ja ≤ u → u ≤ gridNode (ja + 1) →
      gridNode jb ≤ v → v ≤ gridNode (jb + 1) → u ≤ v →
      ∫ t in u..v, pwLin r t = pwPrim r v - pwPrim r u := by
    intro n
    induction n with
    | zero =>
        intro ja jb hdiff hja hjb _ u v hu1 hu2 hv1 hv2 huv
        have heq : ja = jb := by omega
        subst heq; exact hcell hja hu1 huv hv2
    | succ n ih =>
        intro ja jb hdiff hja hjb _ u v hu1 hu2 hv1 hv2 huv
        have hjb1 : ja + 1 ≤ jb := by omega
        have hint1 : IntervalIntegrable (pwLin r) volume u (gridNode (ja + 1)) :=
          ((pwLin_continuousOn_Icc r).mono (by
            rw [Set.uIcc_of_le hu2]; intro z hz
            exact ⟨le_trans (by rw [← gridNode_zero]; exact gridNode_mono (Nat.zero_le _)) (le_trans hu1 hz.1),
              le_trans hz.2 (by rw [← gridNode_M]; exact gridNode_mono (by omega))⟩)).intervalIntegrable
        have hint2 : IntervalIntegrable (pwLin r) volume (gridNode (ja + 1)) v :=
          ((pwLin_continuousOn_Icc r).mono (by
            rw [Set.uIcc_of_le (le_trans (gridNode_mono hjb1) hv1)]; intro z hz
            exact ⟨le_trans (by rw [← gridNode_zero]; exact gridNode_mono (Nat.zero_le _)) hz.1,
              le_trans hz.2 (le_trans hv2 (by rw [← gridNode_M]; exact gridNode_mono (by omega)))⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
          hcell hja hu1 hu2 (le_refl _),
          ih (ja + 1) jb (by omega) (by omega) hjb hjb1 (gridNode (ja + 1)) v
            (le_refl _) (gridNode_mono (Nat.le_succ _)) hv1 hv2 (le_trans (gridNode_mono hjb1) hv1)]
        ring
  have hcell_bounds : ∀ z : ℝ, -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 →
      gridNode (cellIdx z) ≤ z ∧ z ≤ gridNode (cellIdx z + 1) := by
    intro z hzl hzh; constructor
    · unfold gridNode cellIdx
      have hle : ((min 8191 ⌊(z + 3 / 8) * 8192⌋₊ : ℕ) : ℝ) ≤ (z + 3 / 8) * 8192 :=
        le_trans (by exact_mod_cast min_le_right 8191 _) (Nat.floor_le (by linarith))
      linarith
    · unfold gridNode cellIdx
      by_cases h8 : ⌊(z + 3 / 8) * 8192⌋₊ ≤ 8191
      · rw [min_eq_right h8]; push_cast; linarith [Nat.lt_floor_add_one ((z + 3 / 8) * 8192)]
      · rw [min_eq_left (by omega)]; push_cast; linarith
  obtain ⟨ha1, ha2⟩ := hcell_bounds a ha (le_trans hab hb)
  obtain ⟨hb1, hb2⟩ := hcell_bounds b (le_trans ha hab) hb
  exact hstep (cellIdx b - cellIdx a) (cellIdx a) (cellIdx b) rfl (by unfold cellIdx; omega)
    (by unfold cellIdx; omega) (by unfold cellIdx; exact min_le_min_left _ (Nat.floor_mono (by linarith)))
    a b ha1 ha2 hb1 hb2 hab

/-! ## Section 3. Derivative-Free Integral Chord-Error Theorem -/

/-- **Derivative-Free Chord Error Theorem:**
For any `L`-Lipschitz function `g` on `[a, b]` (`a ≤ b`) and any `x = (1 - θ) a + θ b` (`0 ≤ θ ≤ 1`):
`|(1 - θ) * 0 + θ * (∫ t in a..b, g t) - ∫ t in a..x, g t| ≤ (L / 8) * (b - a) ^ 2`.
In terms of any primitive `F` satisfying `F v - F u = ∫ t in u..v, g t`, this yields
`|F x - ((1 - θ) * F a + θ * F b)| ≤ (L / 8) * (b - a) ^ 2` with ZERO derivatives! -/
theorem prim_chord_error {g F : ℝ → ℝ} {L a b θ : ℝ} (hL : 0 ≤ L)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hcont : ContinuousOn g (Icc (min a b) (max a b)))
    (hlip : ∀ u ∈ Icc (min a b) (max a b), ∀ v ∈ Icc (min a b) (max a b), |g u - g v| ≤ L * |u - v|)
    (hF : ∀ u ∈ Icc (min a b) (max a b), ∀ v ∈ Icc (min a b) (max a b), u ≤ v →
      F v - F u = ∫ t in u..v, g t) :
    |F ((1 - θ) * a + θ * b) - ((1 - θ) * F a + θ * F b)| ≤ (L / 8) * (b - a) ^ 2 := by
  have hord : ∀ {p q τ : ℝ}, p ≤ q → 0 ≤ τ → τ ≤ 1 →
      ContinuousOn g (Icc p q) →
      (∀ u ∈ Icc p q, ∀ v ∈ Icc p q, |g u - g v| ≤ L * |u - v|) →
      (∀ u ∈ Icc p q, ∀ v ∈ Icc p q, u ≤ v → F v - F u = ∫ t in u..v, g t) →
      |F ((1 - τ) * p + τ * q) - ((1 - τ) * F p + τ * F q)| ≤ (L / 8) * (q - p) ^ 2 := by
    intro p q τ hpq hτ0 hτ1 hcg hlg hFg
    set x := (1 - τ) * p + τ * q
    have hpx : p ≤ x := by dsimp only [x]; nlinarith
    have hxq : x ≤ q := by dsimp only [x]; nlinarith
    have hFp : F x - F p = ∫ t in p..x, g t := hFg p ⟨le_refl _, hpq⟩ x ⟨hpx, hxq⟩ hpx
    have hFq : F q - F x = ∫ t in x..q, g t := hFg x ⟨hpx, hxq⟩ q ⟨hpq, le_refl _⟩ hxq
    have hid : F x - ((1 - τ) * F p + τ * F q) = (1 - τ) * (F x - F p) - τ * (F q - F x) := by ring
    have hint1 : IntervalIntegrable g volume p x :=
      (hcg.mono (by rw [Set.uIcc_of_le hpx]; exact Set.Icc_subset_Icc_right hxq)).intervalIntegrable
    have hint2 : IntervalIntegrable g volume x q :=
      (hcg.mono (by rw [Set.uIcc_of_le hxq]; exact Set.Icc_subset_Icc_left hpx)).intervalIntegrable
    have hsub1 : ∫ t in p..x, (g t - g x) = (∫ t in p..x, g t) - (x - p) * g x := by
      rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hsub2 : ∫ t in x..q, (g t - g x) = (∫ t in x..q, g t) - (q - x) * g x := by
      rw [intervalIntegral.integral_sub hint2 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hcancel : (1 - τ) * (x - p) = τ * (q - x) := by dsimp only [x]; ring
    have hrew : F x - ((1 - τ) * F p + τ * F q) =
        (1 - τ) * (∫ t in p..x, (g t - g x)) - τ * (∫ t in x..q, (g t - g x)) := by
      rw [hid, hFp, hFq, hsub1, hsub2]; linear_combination -g x * hcancel
    -- Bound each integral using Lipschitz!
    have hb1 : |∫ t in p..x, (g t - g x)| ≤ L / 2 * (x - p) ^ 2 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (g := fun t => L * (x - t)) hpx
        (by
          filter_upwards with t ht
          have ht' : t ∈ Icc p x := ⟨ht.1.le, ht.2⟩
          have h1 := hlg t ⟨ht'.1, le_trans ht'.2 hxq⟩ x ⟨hpx, hxq⟩
          rw [abs_sub_comm t x, abs_of_nonneg (sub_nonneg.mpr ht'.2)] at h1
          rw [Real.norm_eq_abs]; exact h1)
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable p x)
      have heval : ∫ t in p..x, L * (x - t) = L / 2 * (x - p) ^ 2 := by
        have hd : ∀ t : ℝ, HasDerivAt (fun s => -(L / 2) * (x - s) ^ 2) (L * (x - t)) t := by
          intro t
          have h1 : HasDerivAt (fun s => x - s) (-1) t := by
            have h0 : HasDerivAt (fun s : ℝ => x - s) (0 - 1) t :=
              (hasDerivAt_const t x).sub (hasDerivAt_id t)
            rwa [zero_sub] at h0
          have h2 := (h1.pow 2).const_mul (-(L / 2))
          convert h2 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable p x)]
        ring
      rw [Real.norm_eq_abs, heval] at hnorm; exact hnorm
    have hb2 : |∫ t in x..q, (g t - g x)| ≤ L / 2 * (q - x) ^ 2 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (g := fun t => L * (t - x)) hxq
        (by
          filter_upwards with t ht
          have ht' : t ∈ Icc x q := ⟨ht.1.le, ht.2⟩
          have h1 := hlg t ⟨le_trans hpx ht'.1, ht'.2⟩ x ⟨hpx, hxq⟩
          rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)] at h1
          rw [Real.norm_eq_abs]; exact h1)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable x q)
      have heval : ∫ t in x..q, L * (t - x) = L / 2 * (q - x) ^ 2 := by
        have hd : ∀ t : ℝ, HasDerivAt (fun s => (L / 2) * (s - x) ^ 2) (L * (t - x)) t := by
          intro t
          have h1 : HasDerivAt (fun s => s - x) 1 t := (hasDerivAt_id t).sub_const x
          have h2 := (h1.pow 2).const_mul (L / 2)
          convert h2 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable x q)]
        ring
      rw [Real.norm_eq_abs, heval] at hnorm; exact hnorm
    rw [hrew]
    have htri := abs_sub ((1 - τ) * ∫ t in p..x, (g t - g x)) (τ * ∫ t in x..q, (g t - g x))
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ), abs_of_nonneg hτ0] at htri
    have hcomb : (1 - τ) * (L / 2 * (x - p) ^ 2) + τ * (L / 2 * (q - x) ^ 2) =
        L / 2 * (q - p) ^ 2 * (τ * (1 - τ)) := by dsimp only [x]; ring
    have htau : τ * (1 - τ) ≤ 1 / 4 := by nlinarith [sq_nonneg (τ - 1 / 2)]
    have hmul : (1 - τ) * |∫ t in p..x, (g t - g x)| + τ * |∫ t in x..q, (g t - g x)| ≤
        (1 - τ) * (L / 2 * (x - p) ^ 2) + τ * (L / 2 * (q - x) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hb1 (by linarith)) (mul_le_mul_of_nonneg_left hb2 hτ0)
    have hfin : L / 2 * (q - p) ^ 2 * (τ * (1 - τ)) ≤ L / 8 * (q - p) ^ 2 := by
      have hnn : 0 ≤ L / 2 * (q - p) ^ 2 := by positivity
      calc L / 2 * (q - p) ^ 2 * (τ * (1 - τ))
          ≤ L / 2 * (q - p) ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left htau hnn
        _ = L / 8 * (q - p) ^ 2 := by ring
    linarith only [htri, hmul, hcomb, hfin]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at hcont hlip hF
    exact hord hab hθ0 hθ1 hcont hlip hF
  · rw [min_eq_right hba, max_eq_left hba] at hcont hlip hF
    have hsym := hord hba (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ ≤ 1) hcont hlip hF
    have h1 : (1 - (1 - θ)) * b + (1 - θ) * a = (1 - θ) * a + θ * b := by ring
    have h2 : (1 - (1 - θ)) * F b + (1 - θ) * F a = (1 - θ) * F a + θ * F b := by ring
    have h3 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
    rwa [h1, h2, h3] at hsym

/-- Specialization of `prim_chord_error` to `pwPrim r` composed with an affine map `z ↦ α * z + β`. -/
theorem pwPrim_affine_chord_error {r : RowData} {dmax umax : ℕ} (hr : r.Valid dmax umax)
    {α β z₀ z₁ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h0 : -(3 / 8 : ℝ) ≤ α * z₀ + β ∧ α * z₀ + β ≤ 5 / 8)
    (h1 : -(3 / 8 : ℝ) ≤ α * z₁ + β ∧ α * z₁ + β ≤ 5 / 8) :
    |pwPrim r (α * ((1 - θ) * z₀ + θ * z₁) + β) -
      ((1 - θ) * pwPrim r (α * z₀ + β) + θ * pwPrim r (α * z₁ + β))|
    ≤ ((8192 * (dmax : ℝ)) / 8) * α ^ 2 * (z₁ - z₀) ^ 2 := by
  have heq : α * ((1 - θ) * z₀ + θ * z₁) + β = (1 - θ) * (α * z₀ + β) + θ * (α * z₁ + β) := by ring
  rw [heq]
  have hsub : Icc (min (α * z₀ + β) (α * z₁ + β)) (max (α * z₀ + β) (α * z₁ + β)) ⊆
      Icc (-(3 / 8 : ℝ)) (5 / 8) := by
    intro u hu
    exact ⟨le_trans (le_min h0.1 h1.1) hu.1, le_trans hu.2 (max_le h0.2 h1.2)⟩
  have h := prim_chord_error (g := pwLin r) (F := pwPrim r) (L := 8192 * (dmax : ℝ))
    (a := α * z₀ + β) (b := α * z₁ + β) (θ := θ) (by positivity) hθ0 hθ1
    ((pwLin_continuousOn_Icc r).mono hsub)
    (fun u hu v hv => pwLin_lipschitz hr (hsub hu) (hsub hv))
    (fun u hu v hv huv => by
      have hi := integral_pwLin_eq_sub_pwPrim hr (hsub hu).1 huv (hsub hv).2
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le huv] at hi
      exact hi.symm)
  have hsq : ((α * z₁ + β) - (α * z₀ + β)) ^ 2 = α ^ 2 * (z₁ - z₀) ^ 2 := by ring
  rw [hsq] at h
  linarith

/-! ## Section 4. Exact Inactive-Regime Chord Bound (`≤ (4/5) * L * h²`) -/

/-- The four inactive affine regimes on `[-3/8, cutOf i]`:
`bp1 = 0`, `bp2 = 1 / (4 * slopeOf i)`, `bp3 = 1 / (4 * (slopeOf i + G / (2 * W)))`. -/
noncomputable def bp1 : ℝ := 0
noncomputable def bp2 (i : Bool) : ℝ := 1 / (4 * slopeOf i)
noncomputable def bp3 (i : Bool) : ℝ := 1 / (4 * (slopeOf i + G / (2 * W)))

lemma bp_ordering (i : Bool) :
    -(3 / 8 : ℝ) < bp1 ∧ bp1 < bp2 i ∧ bp2 i < bp3 i ∧ bp3 i < cutOf i := by
  cases i <;> unfold bp1 bp2 bp3 slopeOf cutOf W G R_param <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

set_option maxHeartbeats 600000 in
/-- On ANY subinterval `[z₀, z₁] ⊆ [-3/8, cutOf i]` contained within ONE of the 4 breakpoint
regimes (determined by `bp1 = 0`, `bp2 i`, `bp3 i`) of width `z₁ - z₀ ≤ 1 / 8192`,
`towerOp` satisfies the exact chord inequality with allowance `(4 / 5) * (8192 * dmax) / 8192²`! -/
theorem towerOp_inactive_chord {r0 r1 : RowData} {dmax umax : ℕ}
    (hr0 : r0.Valid dmax umax) (i : Bool) {z₀ z₁ θ : ℝ}
    (hz01 : z₀ ≤ z₁) (hwidth : z₁ - z₀ ≤ 1 / 8192) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hregime :
      (-(3 / 8 : ℝ) ≤ z₀ ∧ z₁ ≤ bp1) ∨
      (bp1 ≤ z₀ ∧ z₁ ≤ bp2 i) ∨
      (bp2 i ≤ z₀ ∧ z₁ ≤ bp3 i) ∨
      (bp3 i ≤ z₀ ∧ z₁ ≤ cutOf i)) :
    let f : Bool → ℝ → ℝ := fun b => if b then pwLin r1 else pwLin r0
    let z := (1 - θ) * z₀ + θ * z₁
    (1 - θ) * towerOp f i z₀ + θ * towerOp f i z₁ - (4 / 5 : ℝ) * (dmax : ℝ) / 8192
      ≤ towerOp f i z := by
  intro f z
  have hord := bp_ordering i
  have hcut_hi := (cutOf_bounds i).2
  have hz_ge : z₀ ≤ z := by dsimp only [z]; nlinarith
  have hz_le : z ≤ z₁ := by dsimp only [z]; nlinarith
  have h2W : 0 < 2 * W := by unfold W; norm_num
  have h4W : 0 < 4 * W := by unfold W; norm_num
  have hallow_sq : (8192 * (dmax : ℝ)) * (z₁ - z₀) ^ 2 ≤ (dmax : ℝ) / 8192 := by
    have hsq : (z₁ - z₀) ^ 2 ≤ (1 / 8192 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hwidth 2
    nlinarith [Nat.cast_nonneg (α := ℝ) dmax]
  -- Helper expressing `towerOp f i u` via `pwPrim r0` for any `u ∈ [-3/8, cutOf i]`:
  have hEval : ∀ u : ℝ, -(3 / 8 : ℝ) ≤ u → u ≤ cutOf i →
      let s := slopeOf i * u
      let p := max 0 (min (s - 1 / 4) (-G * u / (2 * W)))
      let A := G * u + 2 * W * p - W / 3
      let B := A + W + 2 * W * min 0 s
      let E := -2 * A
      let D := E - 4 * W * max 0 (min (1 / 4) s)
      (-(3 / 8 : ℝ) ≤ A ∧ A ≤ B ∧ B ≤ 5 / 8) ∧
      (-(3 / 8 : ℝ) ≤ D ∧ D ≤ E ∧ E ≤ 5 / 8) ∧
      towerOp f i u = (1 / (2 * W)) * (pwPrim r0 B - pwPrim r0 A) +
        (1 / (4 * W)) * (pwPrim r0 E - pwPrim r0 D) := by
    intro u hul huh s p A B E D
    have hp0 : 0 ≤ p := le_max_left _ _
    have h2Wp_le : 2 * W * p + G * u ≤ 1 / 16 := by
      rcases le_total 0 (min (s - 1 / 4) (-G * u / (2 * W))) with hm | hm
      · dsimp only [p]; rw [max_eq_right hm]
        have h1 := mul_le_mul_of_nonneg_left (min_le_right (s - 1 / 4) (-G * u / (2 * W))) h2W.le
        have hc : 2 * W * (-G * u / (2 * W)) = -G * u := mul_div_cancel₀ _ h2W.ne'
        linarith
      · dsimp only [p]; rw [max_eq_left hm, mul_zero, zero_add]
        unfold G at *; linarith
    have hs_ge : -(3 / 8 : ℝ) ≤ s := by have := slopeOf_bounds i; dsimp only [s]; nlinarith
    have hA_lo : -(3 / 8 : ℝ) ≤ A := by dsimp only [A]; unfold W G at *; nlinarith
    have hAB : A ≤ B := by
      dsimp only [B]; unfold W at *; linarith [le_min (by norm_num : -(3 / 8 : ℝ) ≤ 0) hs_ge]
    have hB_hi : B ≤ 5 / 8 := by dsimp only [B, A]; unfold W at *; linarith [min_le_left (0 : ℝ) s]
    have hD_lo : -(3 / 8 : ℝ) ≤ D := by
      have hm := max_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (min_le_left (1 / 4) s)
      dsimp only [D, E, A]; unfold W at *; nlinarith
    have hDE : D ≤ E := by
      dsimp only [D]; have := le_max_left (0 : ℝ) (min (1 / 4) s); nlinarith
    have hE_hi : E ≤ 5 / 8 := by dsimp only [E, A]; unfold W G at *; nlinarith
    refine ⟨⟨hA_lo, hAB, hB_hi⟩, ⟨hD_lo, hDE, hE_hi⟩, ?_⟩
    unfold towerOp
    rw [if_pos ⟨hul, by linarith⟩, if_neg (not_lt.mpr huh)]
    dsimp only [f]; simp only [Bool.false_eq_true, ite_false]
    rw [integral_pwLin_eq_sub_pwPrim hr0 hA_lo hAB hB_hi,
      integral_pwLin_eq_sub_pwPrim hr0 hD_lo hDE hE_hi]
  -- Helper combining 4 affine chord bounds:
  have h4comb : ∀ {αA βA αB βB αD βD αE βE : ℝ},
      (∀ u ∈ ({z₀, z₁, z} : Set ℝ),
        (-(3 / 8 : ℝ) ≤ αA * u + βA ∧ αA * u + βA ≤ 5 / 8) ∧
        (-(3 / 8 : ℝ) ≤ αB * u + βB ∧ αB * u + βB ≤ 5 / 8) ∧
        (-(3 / 8 : ℝ) ≤ αD * u + βD ∧ αD * u + βD ≤ 5 / 8) ∧
        (-(3 / 8 : ℝ) ≤ αE * u + βE ∧ αE * u + βE ≤ 5 / 8) ∧
        towerOp f i u = (1 / (2 * W)) * (pwPrim r0 (αB * u + βB) - pwPrim r0 (αA * u + βA)) +
          (1 / (4 * W)) * (pwPrim r0 (αE * u + βE) - pwPrim r0 (αD * u + βD))) →
      (αA ^ 2 + αB ^ 2) / (16 * W) + (αD ^ 2 + αE ^ 2) / (32 * W) ≤ 4 / 5 →
      (1 - θ) * towerOp f i z₀ + θ * towerOp f i z₁ - (4 / 5 : ℝ) * (dmax : ℝ) / 8192
        ≤ towerOp f i z := by
    intro αA βA αB βB αD βD αE βE hrep hfac
    obtain ⟨hA0, hB0, hD0, hE0, hT0⟩ := hrep z₀ (by simp)
    obtain ⟨hA1, hB1, hD1, hE1, hT1⟩ := hrep z₁ (by simp)
    obtain ⟨_, _, _, _, hTz⟩ := hrep z (by simp)
    have eA := (abs_le.mp (pwPrim_affine_chord_error hr0 hθ0 hθ1 hA0 hA1)).2
    have eB := (abs_le.mp (pwPrim_affine_chord_error hr0 hθ0 hθ1 hB0 hB1)).1
    have eD := (abs_le.mp (pwPrim_affine_chord_error hr0 hθ0 hθ1 hD0 hD1)).2
    have eE := (abs_le.mp (pwPrim_affine_chord_error hr0 hθ0 hθ1 hE0 hE1)).1
    rw [hT0, hT1, hTz]
    have hcoeff : ((8192 * (dmax : ℝ)) * (z₁ - z₀) ^ 2) *
        ((αA ^ 2 + αB ^ 2) / (16 * W) + (αD ^ 2 + αE ^ 2) / (32 * W))
        ≤ (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by
      have hnn : 0 ≤ (8192 * (dmax : ℝ)) * (z₁ - z₀) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hfac hnn
      calc ((8192 * (dmax : ℝ)) * (z₁ - z₀) ^ 2) *
            ((αA ^ 2 + αB ^ 2) / (16 * W) + (αD ^ 2 + αE ^ 2) / (32 * W))
          ≤ ((8192 * (dmax : ℝ)) * (z₁ - z₀) ^ 2) * (4 / 5) := h1
        _ ≤ ((dmax : ℝ) / 8192) * (4 / 5) := mul_le_mul_of_nonneg_right hallow_sq (by norm_num)
        _ = (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by ring
    have h1W : 0 < 1 / (2 * W) := by positivity
    have h2W' : 0 < 1 / (4 * W) := by positivity
    have hWne : W ≠ 0 := by unfold W; norm_num
    have hd1 := mul_le_mul_of_nonneg_left (sub_le_sub eB eA) h1W.le
    have hd2 := mul_le_mul_of_nonneg_left (sub_le_sub eE eD) h2W'.le
    have hsum := add_le_add hd1 hd2
    have hrew : (1 / (2 * W)) * (-(((8192 * (dmax : ℝ)) / 8) * αB ^ 2 * (z₁ - z₀) ^ 2) -
          ((8192 * (dmax : ℝ)) / 8) * αA ^ 2 * (z₁ - z₀) ^ 2) +
        (1 / (4 * W)) * (-(((8192 * (dmax : ℝ)) / 8) * αE ^ 2 * (z₁ - z₀) ^ 2) -
          ((8192 * (dmax : ℝ)) / 8) * αD ^ 2 * (z₁ - z₀) ^ 2) =
        -((8192 * (dmax : ℝ)) * (z₁ - z₀) ^ 2 *
          ((αA ^ 2 + αB ^ 2) / (16 * W) + (αD ^ 2 + αE ^ 2) / (32 * W))) := by
      field_simp [hWne]; ring
    linarith only [hsum, hrew, hcoeff]
  -- Now verify each of the 4 regimes!
  rcases hregime with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · -- Regime 1: [-3/8, 0]: s ≤ 0, p = 0, A = G u - W/3, B = (G + 2 W a) u + 2W/3, D = E = -2 A
    apply h4comb (αA := G) (βA := -W / 3) (αB := G + 2 * W * slopeOf i) (βB := 2 * W / 3)
      (αD := -2 * G) (βD := 2 * W / 3) (αE := -2 * G) (βE := 2 * W / 3)
    · intro u hu
      have hu_lo : -(3 / 8 : ℝ) ≤ u := by rcases hu with rfl | rfl | rfl <;> linarith
      have hu_hi : u ≤ 0 := by rcases hu with rfl | rfl | rfl <;> unfold bp1 at hhi <;> linarith
      have hcut_pos : (0 : ℝ) < cutOf i := by unfold bp1 at hord; linarith
      obtain ⟨hAB, hDE, hT⟩ := hEval u hu_lo (by linarith)
      have hs0 : slopeOf i * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (slopeOf_bounds i).1.le hu_hi
      have hp0 : max 0 (min (slopeOf i * u - 1 / 4) (-G * u / (2 * W))) = 0 := by
        apply max_eq_left; exact le_trans (min_le_left _ _) (by linarith)
      have hmin0 : min (0 : ℝ) (slopeOf i * u) = slopeOf i * u := min_eq_right hs0
      have hmax0 : max (0 : ℝ) (min (1 / 4) (slopeOf i * u)) = 0 := by
        rw [min_eq_right (by linarith), max_eq_left hs0]
      simp only [hp0, hmin0, hmax0] at hAB hDE hT
      have hAeq : G * u + 2 * W * 0 - W / 3 = G * u + -W / 3 := by ring
      have hBeq : G * u + 2 * W * 0 - W / 3 + W + 2 * W * (slopeOf i * u) =
          (G + 2 * W * slopeOf i) * u + 2 * W / 3 := by ring
      have hEeq : -2 * (G * u + 2 * W * 0 - W / 3) = -2 * G * u + 2 * W / 3 := by ring
      have hDeq : -2 * (G * u + 2 * W * 0 - W / 3) - 4 * W * 0 = -2 * G * u + 2 * W / 3 := by ring
      refine ⟨⟨by linarith [hAB.1, hAeq], by linarith [hAB.2.1, hAB.2.2, hAeq]⟩,
        ⟨by linarith [hAB.1, hAB.2.1, hBeq], by linarith [hAB.2.2, hBeq]⟩,
        ⟨by linarith [hDE.1, hDeq], by linarith [hDE.2.1, hDE.2.2, hDeq]⟩,
        ⟨by linarith [hDE.1, hDE.2.1, hEeq], by linarith [hDE.2.2, hEeq]⟩, ?_⟩
      rw [hT, hDeq, hBeq, hEeq, hAeq]
    · cases i <;> unfold slopeOf W G R_param <;> norm_num
  · -- Regime 2: [0, 1/(4a)]: 0 ≤ s ≤ 1/4, p = 0, A = G u - W/3, B = G u + 2W/3, E = -2Gu + 2W/3, D = (-2G - 4Wa)u + 2W/3
    apply h4comb (αA := G) (βA := -W / 3) (αB := G) (βB := 2 * W / 3)
      (αD := -2 * G - 4 * W * slopeOf i) (βD := 2 * W / 3) (αE := -2 * G) (βE := 2 * W / 3)
    · intro u hu
      have hu_lo : 0 ≤ u := by rcases hu with rfl | rfl | rfl <;> unfold bp1 at hlo <;> linarith
      have hu_hi : u ≤ bp2 i := by rcases hu with rfl | rfl | rfl <;> linarith
      obtain ⟨hAB, hDE, hT⟩ := hEval u (by linarith) (by linarith)
      have hs0 : 0 ≤ slopeOf i * u := mul_nonneg (slopeOf_bounds i).1.le hu_lo
      have hs14 : slopeOf i * u ≤ 1 / 4 := by
        have hpos : 0 < 4 * slopeOf i := by linarith [(slopeOf_bounds i).1]
        have hmul := mul_le_mul_of_nonneg_left hu_hi hpos.le
        unfold bp2 at hmul; rw [mul_one_div_cancel hpos.ne'] at hmul; linarith
      have hp0 : max 0 (min (slopeOf i * u - 1 / 4) (-G * u / (2 * W))) = 0 := by
        apply max_eq_left; exact le_trans (min_le_left _ _) (by linarith)
      have hmin0 : min (0 : ℝ) (slopeOf i * u) = 0 := min_eq_left hs0
      have hmax0 : max (0 : ℝ) (min (1 / 4) (slopeOf i * u)) = slopeOf i * u := by
        rw [min_eq_right hs14, max_eq_right hs0]
      simp only [hp0, hmin0, hmax0] at hAB hDE hT
      have hAeq : G * u + 2 * W * 0 - W / 3 = G * u + -W / 3 := by ring
      have hBeq : G * u + 2 * W * 0 - W / 3 + W + 2 * W * 0 = G * u + 2 * W / 3 := by ring
      have hEeq : -2 * (G * u + 2 * W * 0 - W / 3) = -2 * G * u + 2 * W / 3 := by ring
      have hDeq : -2 * (G * u + 2 * W * 0 - W / 3) - 4 * W * (slopeOf i * u) =
          (-2 * G - 4 * W * slopeOf i) * u + 2 * W / 3 := by ring
      refine ⟨⟨by linarith [hAB.1, hAeq], by linarith [hAB.2.1, hAB.2.2, hAeq]⟩,
        ⟨by linarith [hAB.1, hAB.2.1, hBeq], by linarith [hAB.2.2, hBeq]⟩,
        ⟨by linarith [hDE.1, hDeq], by linarith [hDE.2.1, hDE.2.2, hDeq]⟩,
        ⟨by linarith [hDE.1, hDE.2.1, hEeq], by linarith [hDE.2.2, hEeq]⟩, ?_⟩
      rw [hT, hDeq, hBeq, hEeq, hAeq]
    · cases i <;> unfold slopeOf W G R_param <;> norm_num
  · -- Regime 3: [bp2 i, bp3 i]: s ≥ 1/4, p = s - 1/4, A = (G + 2Wa)u - 5W/6, B = A + W, E = -2A, D = E - W
    apply h4comb (αA := G + 2 * W * slopeOf i) (βA := -5 * W / 6)
      (αB := G + 2 * W * slopeOf i) (βB := W / 6)
      (αD := -2 * (G + 2 * W * slopeOf i)) (βD := 2 * W / 3)
      (αE := -2 * (G + 2 * W * slopeOf i)) (βE := 5 * W / 3)
    · intro u hu
      have hu_lo : bp2 i ≤ u := by rcases hu with rfl | rfl | rfl <;> linarith
      have hu_hi : u ≤ bp3 i := by rcases hu with rfl | rfl | rfl <;> linarith
      obtain ⟨hAB, hDE, hT⟩ := hEval u (by linarith) (by linarith)
      have hs14 : 1 / 4 ≤ slopeOf i * u := by
        have hpos : 0 < 4 * slopeOf i := by linarith [(slopeOf_bounds i).1]
        have hmul := mul_le_mul_of_nonneg_left hu_lo hpos.le
        unfold bp2 at hmul; rw [mul_one_div_cancel hpos.ne'] at hmul; linarith
      have hple : slopeOf i * u - 1 / 4 ≤ -G * u / (2 * W) := by
        have hsl : 0 < slopeOf i + G / (2 * W) := by
          cases i <;> unfold slopeOf W G R_param <;> norm_num
        have hpos : 0 < 4 * (slopeOf i + G / (2 * W)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hu_hi hpos.le
        unfold bp3 at hmul; rw [mul_one_div_cancel hpos.ne'] at hmul
        have heq : 4 * (slopeOf i + G / (2 * W)) * u = 4 * (slopeOf i * u - -G * u / (2 * W)) := by ring
        rw [heq] at hmul; linarith
      have hp_eq : max 0 (min (slopeOf i * u - 1 / 4) (-G * u / (2 * W))) = slopeOf i * u - 1 / 4 := by
        rw [min_eq_left hple, max_eq_right (by linarith)]
      have hmin0 : min (0 : ℝ) (slopeOf i * u) = 0 := min_eq_left (by linarith)
      have hmax0 : max (0 : ℝ) (min (1 / 4) (slopeOf i * u)) = 1 / 4 := by
        rw [min_eq_left hs14, max_eq_right (by norm_num)]
      simp only [hp_eq, hmin0, hmax0] at hAB hDE hT
      have hAeq : G * u + 2 * W * (slopeOf i * u - 1 / 4) - W / 3 =
          (G + 2 * W * slopeOf i) * u + -5 * W / 6 := by ring
      have hBeq : G * u + 2 * W * (slopeOf i * u - 1 / 4) - W / 3 + W + 2 * W * 0 =
          (G + 2 * W * slopeOf i) * u + W / 6 := by ring
      have hEeq : -2 * (G * u + 2 * W * (slopeOf i * u - 1 / 4) - W / 3) =
          -2 * (G + 2 * W * slopeOf i) * u + 5 * W / 3 := by ring
      have hDeq : -2 * (G * u + 2 * W * (slopeOf i * u - 1 / 4) - W / 3) - 4 * W * (1 / 4) =
          -2 * (G + 2 * W * slopeOf i) * u + 2 * W / 3 := by ring
      refine ⟨⟨by linarith [hAB.1, hAeq], by linarith [hAB.2.1, hAB.2.2, hAeq]⟩,
        ⟨by linarith [hAB.1, hAB.2.1, hBeq], by linarith [hAB.2.2, hBeq]⟩,
        ⟨by linarith [hDE.1, hDeq], by linarith [hDE.2.1, hDE.2.2, hDeq]⟩,
        ⟨by linarith [hDE.1, hDE.2.1, hEeq], by linarith [hDE.2.2, hEeq]⟩, ?_⟩
      rw [hT, hDeq, hBeq, hEeq, hAeq]
    · cases i <;> unfold slopeOf W G R_param <;> norm_num
  · -- Regime 4: [bp3 i, cutOf i]: p = -G u / (2 W), A = -W/3, B = 2W/3, D = -W/3, E = 2W/3 (CONSTANT!)
    apply h4comb (αA := 0) (βA := -W / 3) (αB := 0) (βB := 2 * W / 3)
      (αD := 0) (βD := -W / 3) (αE := 0) (βE := 2 * W / 3)
    · intro u hu
      have hu_lo : bp3 i ≤ u := by rcases hu with rfl | rfl | rfl <;> linarith
      have hu_hi : u ≤ cutOf i := by rcases hu with rfl | rfl | rfl <;> linarith
      obtain ⟨hAB, hDE, hT⟩ := hEval u (by linarith) hu_hi
      have hs14 : 1 / 4 ≤ slopeOf i * u := by
        have hpos : 0 < 4 * slopeOf i := by linarith [(slopeOf_bounds i).1]
        have hmul := mul_le_mul_of_nonneg_left (le_trans hord.2.2.1.le hu_lo) hpos.le
        unfold bp2 at hmul; rw [mul_one_div_cancel hpos.ne'] at hmul; linarith
      have hpge : -G * u / (2 * W) ≤ slopeOf i * u - 1 / 4 := by
        have hsl : 0 < slopeOf i + G / (2 * W) := by
          cases i <;> unfold slopeOf W G R_param <;> norm_num
        have hpos : 0 < 4 * (slopeOf i + G / (2 * W)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hu_lo hpos.le
        unfold bp3 at hmul; rw [mul_one_div_cancel hpos.ne'] at hmul
        have heq : 4 * (slopeOf i + G / (2 * W)) * u = 4 * (slopeOf i * u - -G * u / (2 * W)) := by ring
        rw [heq] at hmul; linarith
      have hGu_nn : 0 ≤ -G * u / (2 * W) := by
        have hu0 : 0 ≤ u := by unfold bp1 at hord; linarith
        exact div_nonneg (by unfold G; linarith) h2W.le
      have hp_eq : max 0 (min (slopeOf i * u - 1 / 4) (-G * u / (2 * W))) = -G * u / (2 * W) := by
        rw [min_eq_right hpge, max_eq_right hGu_nn]
      have hmin0 : min (0 : ℝ) (slopeOf i * u) = 0 := min_eq_left (by linarith)
      have hmax0 : max (0 : ℝ) (min (1 / 4) (slopeOf i * u)) = 1 / 4 := by
        rw [min_eq_left hs14, max_eq_right (by norm_num)]
      have hcancel : G * u + 2 * W * (-G * u / (2 * W)) = 0 := by
        rw [mul_div_cancel₀ _ h2W.ne']; ring
      simp only [hp_eq, hmin0, hmax0] at hAB hDE hT
      have hAeq : G * u + 2 * W * (-G * u / (2 * W)) - W / 3 = -W / 3 := by linarith
      have hBeq : G * u + 2 * W * (-G * u / (2 * W)) - W / 3 + W + 2 * W * 0 = 2 * W / 3 := by linarith
      have hEeq : -2 * (G * u + 2 * W * (-G * u / (2 * W)) - W / 3) = 2 * W / 3 := by linarith
      have hDeq : -2 * (G * u + 2 * W * (-G * u / (2 * W)) - W / 3) - 4 * W * (1 / 4) = -W / 3 := by linarith
      refine ⟨⟨by linarith [hAB.1, hAeq], by linarith [hAB.2.1, hAB.2.2, hAeq]⟩,
        ⟨by linarith [hAB.1, hAB.2.1, hBeq], by linarith [hAB.2.2, hBeq]⟩,
        ⟨by linarith [hDE.1, hDeq], by linarith [hDE.2.1, hDE.2.2, hDeq]⟩,
        ⟨by linarith [hDE.1, hDE.2.1, hEeq], by linarith [hDE.2.2, hEeq]⟩, ?_⟩
      rw [hT, hDeq, hBeq, hEeq, hAeq]; simp only [zero_mul, zero_add]
    · unfold W; norm_num

/-! ## Section 5. Exact Zero-GCD `Int` Evaluators & Soundness Lemmas -/

/-- Exact `Int` numerator of `pwPrim r (xn / xd)` over denominator `16384 * xd ^ 2`.
Requires `-3/8 ≤ xn / xd ≤ 5/8` and `xd > 0`. ZERO `Rat`, ZERO `Nat.gcd`! -/
def pwPrimNumInt (r : RowData) (xn xd : ℤ) : ℤ :=
  let posNum : ℤ := 8192 * xn + 3072 * xd
  let jInt : ℤ := min 8191 (posNum / xd)
  let j : ℕ := jInt.toNat
  let rem : ℤ := posNum - (j : ℤ) * xd
  let u0 : ℤ := (r.getVal j : ℤ)
  let u1 : ℤ := (r.getVal (j + 1) : ℤ)
  let p0 : ℤ := (r.getPref j : ℤ)
  p0 * xd * xd + 2 * rem * xd * u0 + rem * rem * (u1 - u0)

/-- Exact `Int` numerator of `pwLin r (xn / xd)` over denominator `xd`. -/
def pwLinNumInt (r : RowData) (xn xd : ℤ) : ℤ :=
  let posNum : ℤ := 8192 * xn + 3072 * xd
  let jInt : ℤ := min 8191 (posNum / xd)
  let j : ℕ := jInt.toNat
  let rem : ℤ := posNum - (j : ℤ) * xd
  let u0 : ℤ := (r.getVal j : ℤ)
  let u1 : ℤ := (r.getVal (j + 1) : ℤ)
  u0 * xd + rem * (u1 - u0)

lemma pwPrimNumInt_eq (r : RowData) {xn xd : ℤ} (hxd : 0 < xd)
    (hlo : -(3 / 8 : ℝ) ≤ (xn : ℝ) / (xd : ℝ)) (hhi : (xn : ℝ) / (xd : ℝ) ≤ 5 / 8) :
    (pwPrimNumInt r xn xd : ℝ) / (16384 * (xd : ℝ) ^ 2) = pwPrim r ((xn : ℝ) / (xd : ℝ)) := by
  have hxdR : (0 : ℝ) < (xd : ℝ) := by exact_mod_cast hxd
  have hpos_nn : 0 ≤ 8192 * xn + 3072 * xd := by
    have : (0 : ℝ) ≤ (8192 * xn + 3072 * xd : ℤ) := by
      push_cast; have := (le_div_iff₀ hxdR).mp hlo; linarith
    exact_mod_cast this
  have hfl_eq : ⌊((xn : ℝ) / (xd : ℝ) + 3 / 8) * 8192⌋₊ = ((8192 * xn + 3072 * xd) / xd).toNat := by
    have hdiv_nn : 0 ≤ (8192 * xn + 3072 * xd) / xd := Int.ediv_nonneg hpos_nn hxd.le
    rw [Nat.floor_eq_iff (by linarith)]
    have hcast : ((((8192 * xn + 3072 * xd) / xd).toNat : ℕ) : ℝ) =
        (((8192 * xn + 3072 * xd) / xd : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdiv_nn
    rw [hcast]
    have hq_lo : ((8192 * xn + 3072 * xd) / xd) * xd ≤ 8192 * xn + 3072 * xd := by
      have := Int.mul_ediv_add_emod (8192 * xn + 3072 * xd) xd
      have hmod := Int.emod_nonneg (8192 * xn + 3072 * xd) hxd.ne'
      rw [mul_comm] at this; linarith
    have hq_hi : 8192 * xn + 3072 * xd < ((8192 * xn + 3072 * xd) / xd + 1) * xd := by
      have := Int.mul_ediv_add_emod (8192 * xn + 3072 * xd) xd
      have hmod := Int.emod_lt_of_pos (8192 * xn + 3072 * xd) hxd
      rw [mul_comm] at this; linarith
    have hq_loR : (((8192 * xn + 3072 * xd) / xd : ℤ) : ℝ) * (xd : ℝ) ≤ 8192 * (xn : ℝ) + 3072 * (xd : ℝ) := by
      exact_mod_cast hq_lo
    have hq_hiR : 8192 * (xn : ℝ) + 3072 * (xd : ℝ) < ((((8192 * xn + 3072 * xd) / xd : ℤ) : ℝ) + 1) * (xd : ℝ) := by
      exact_mod_cast hq_hi
    have heq : ((xn : ℝ) / (xd : ℝ) + 3 / 8) * 8192 = (8192 * (xn : ℝ) + 3072 * (xd : ℝ)) / (xd : ℝ) := by
      field_simp [hxdR.ne']; ring
    rw [heq, le_div_iff₀ hxdR, div_lt_iff₀ hxdR]; exact ⟨hq_loR, hq_hiR⟩
  have hcell_eq : cellIdx ((xn : ℝ) / (xd : ℝ)) = (min (8191 : ℤ) ((8192 * xn + 3072 * xd) / xd)).toNat := by
    unfold cellIdx; rw [hfl_eq]
    have hdiv_nn : 0 ≤ (8192 * xn + 3072 * xd) / xd := Int.ediv_nonneg hpos_nn hxd.le
    omega
  unfold pwPrim pwPrimNumInt; dsimp only
  rw [hcell_eq]
  set j : ℕ := (min (8191 : ℤ) ((8192 * xn + 3072 * xd) / xd)).toNat
  have hrem : ((((8192 * xn + 3072 * xd) - (j : ℤ) * xd : ℤ) : ℝ)) / (xd : ℝ) =
      ((xn : ℝ) / (xd : ℝ) + 3 / 8) * 8192 - (j : ℝ) := by
    push_cast; field_simp [hxdR.ne']; ring
  rw [← hrem]
  push_cast; field_simp [hxdR.ne']

lemma pwLinNumInt_eq (r : RowData) {xn xd : ℤ} (hxd : 0 < xd)
    (hlo : -(3 / 8 : ℝ) ≤ (xn : ℝ) / (xd : ℝ)) (hhi : (xn : ℝ) / (xd : ℝ) ≤ 5 / 8) :
    (pwLinNumInt r xn xd : ℝ) / (xd : ℝ) = pwLin r ((xn : ℝ) / (xd : ℝ)) := by
  have hxdR : (0 : ℝ) < (xd : ℝ) := by exact_mod_cast hxd
  have hpos_nn : 0 ≤ 8192 * xn + 3072 * xd := by
    have : (0 : ℝ) ≤ (8192 * xn + 3072 * xd : ℤ) := by
      push_cast; have := (le_div_iff₀ hxdR).mp hlo; linarith
    exact_mod_cast this
  have hfl_eq : ⌊((xn : ℝ) / (xd : ℝ) + 3 / 8) * 8192⌋₊ = ((8192 * xn + 3072 * xd) / xd).toNat := by
    have hdiv_nn : 0 ≤ (8192 * xn + 3072 * xd) / xd := Int.ediv_nonneg hpos_nn hxd.le
    rw [Nat.floor_eq_iff (by linarith)]
    have hcast : ((((8192 * xn + 3072 * xd) / xd).toNat : ℕ) : ℝ) =
        (((8192 * xn + 3072 * xd) / xd : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdiv_nn
    rw [hcast]
    have hq_lo : ((8192 * xn + 3072 * xd) / xd) * xd ≤ 8192 * xn + 3072 * xd := by
      have := Int.mul_ediv_add_emod (8192 * xn + 3072 * xd) xd
      have hmod := Int.emod_nonneg (8192 * xn + 3072 * xd) hxd.ne'
      rw [mul_comm] at this; linarith
    have hq_hi : 8192 * xn + 3072 * xd < ((8192 * xn + 3072 * xd) / xd + 1) * xd := by
      have := Int.mul_ediv_add_emod (8192 * xn + 3072 * xd) xd
      have hmod := Int.emod_lt_of_pos (8192 * xn + 3072 * xd) hxd
      rw [mul_comm] at this; linarith
    have hq_loR : (((8192 * xn + 3072 * xd) / xd : ℤ) : ℝ) * (xd : ℝ) ≤ 8192 * (xn : ℝ) + 3072 * (xd : ℝ) := by
      exact_mod_cast hq_lo
    have hq_hiR : 8192 * (xn : ℝ) + 3072 * (xd : ℝ) < ((((8192 * xn + 3072 * xd) / xd : ℤ) : ℝ) + 1) * (xd : ℝ) := by
      exact_mod_cast hq_hi
    have heq : ((xn : ℝ) / (xd : ℝ) + 3 / 8) * 8192 = (8192 * (xn : ℝ) + 3072 * (xd : ℝ)) / (xd : ℝ) := by
      field_simp [hxdR.ne']; ring
    rw [heq, le_div_iff₀ hxdR, div_lt_iff₀ hxdR]; exact ⟨hq_loR, hq_hiR⟩
  have hcell_eq : cellIdx ((xn : ℝ) / (xd : ℝ)) = (min (8191 : ℤ) ((8192 * xn + 3072 * xd) / xd)).toNat := by
    unfold cellIdx; rw [hfl_eq]
    have hdiv_nn : 0 ≤ (8192 * xn + 3072 * xd) / xd := Int.ediv_nonneg hpos_nn hxd.le
    omega
  unfold pwLin pwLinNumInt; dsimp only
  rw [hcell_eq]
  set j : ℕ := (min (8191 : ℤ) ((8192 * xn + 3072 * xd) / xd)).toNat
  have hrem : ((((8192 * xn + 3072 * xd) - (j : ℤ) * xd : ℤ) : ℝ)) / (xd : ℝ) =
      ((xn : ℝ) / (xd : ℝ) + 3 / 8) * 8192 - (j : ℝ) := by
    push_cast; field_simp [hxdR.ne']; ring
  rw [← hrem]
  push_cast; field_simp [hxdR.ne']

/-- Certified rate numerator/denominator: `RATE = 5805171 / 10000000 = 0.5805171`. -/
def RATE_NUM : ℤ := 5805171
def RATE_DEN : ℤ := 10000000
noncomputable def certRate : ℝ := 5805171 / 10000000

/-- Exact `Int` check for an inactive rational point `z = zn / zd` (with `zd > 0`, `-3/8 ≤ z ≤ cutOf i`).
Uses common denominator `Q_DEN = 25000 * 3051 * zd` for `A, B, D, E` (since `slopeOf i = aN/25000`,
`W = 339/500`, `G = -1/6`, `-G/(2W) = 125/1017`, `W/3 = 113/500`, `2*3051 = 6102`, `25000*1017*6 = ...`).
Simpler: exact common denominator `D_ep = 152550000 * zd` (`= 6 * 1017 * 25000 * zd`) makes EVERY
quantity `s, p, A, B, D, E` an exact integer over `D_ep`! -/
def checkInactRat (r0 ri : RowData) (i : Bool) (zn zd : ℤ) (dmax : ℕ) : Bool :=
  let aN : ℤ := if i then 24321 else 25000 -- slopeOf i = aN / 25000
  -- Common denominator for s, p, A, B, D, E: D = 152550000 * zd (note 152550000 = 6 * 1017 * 25000 = 300 * 508500)
  -- Let's use the smallest exact multiple of 25000, 1017, 6, 4, 500:
  -- lcm(25000, 1017, 6, 4, 500) = 25000 * 1017 * 3 = 76275000? Wait: 1017 = 9 * 113, so 3 | 1017!
  -- Check: 25000 * 1017 = 25425000!
  -- 25425000 / 25000 = 1017; / 4 = 6356250; / 6 = 4237500; / 500 = 50850; / 1017 = 25000!
  -- And 2*W = 678/500 = 339/250; 4*W = 678/250 = 339/125; W/3 = 113/500!
  -- Check 25425000 * (s - 1/4) = 1017 * aN * zn - 6356250 * zd
  -- Check 25425000 * (-G*z/(2*W)) = 25425000 * (125/1017) * (zn/zd) = 3125000 * zn!
  -- WAIT: To multiply p by 2*W = 339/250 and 4*W = 678/250 cleanly, multiply denominator by 250:
  -- Let D0 = 25425000 * zd (for s and p), and D1 = 250 * D0 = 6356250000 * zd (for A, B, D, E)!
  -- Even simpler: D = 25425000 * zd works DIRECTLY for A, B, D, E too if we check 250 | 25425000 -> YES! 25425000 / 250 = 101700!
  -- Wait: for 2*W * p = (339/250) * (pN / D0) we need 250 | pN, which isn't guaranteed unless we scale by 250!
  -- So use D_s = 25425000 * zd, and D_ep = 250 * D_s = 6356250000 * zd!
  let D_s : ℤ := 25425000 * zd
  let sN : ℤ := 1017 * aN * zn                       -- s = sN / D_s
  let pN : ℤ := max 0 (min (sN - 6356250 * zd) (3125000 * zn)) -- p = pN / D_s
  let D_ep : ℤ := 250 * D_s                          -- = 6356250000 * zd
  -- A = G*z + 2*W*p - W/3 = (-1/6)(zn/zd) + (339/250)(pN/D_s) - 113/500
  -- A * D_ep = (-1059375000) * zn + 339 * pN - 1436512500 * zd
  let AN : ℤ := -1059375000 * zn + 339 * pN - 1436512500 * zd
  -- B = A + W + 2*W*min(0, s) = A + (339/500) + (339/250)*min(0, sN)/D_s
  let BN : ℤ := AN + 4309537500 * zd + 339 * min 0 sN
  -- E = -2 * A
  let EN : ℤ := -2 * AN
  -- D = E - 4*W*max(0, min(1/4, s)) = E - (678/250)*max(0, min(6356250*zd, sN))/D_s
  let DN : ℤ := EN - 678 * max 0 (min (6356250 * zd) sN)
  -- Now op(z) = (1/(2W)) * (F(B) - F(A)) + (1/(4W)) * (F(E) - F(D))
  --           = (250/339) * (primN(B) - primN(A)) / (16384 * D_ep^2)
  --           + (125/339) * (primN(E) - primN(D)) / (16384 * D_ep^2)
  --           = 125 * (2*(primN(B) - primN(A)) + (primN(E) - primN(D))) / (339 * 16384 * D_ep^2)
  let pA := pwPrimNumInt r0 AN D_ep
  let pB := pwPrimNumInt r0 BN D_ep
  let pD := pwPrimNumInt r0 DN D_ep
  let pE := pwPrimNumInt r0 EN D_ep
  let opNum : ℤ := 125 * (2 * (pB - pA) + (pE - pD))
  -- We need: opNum / (339 * 16384 * D_ep^2) - (4 * dmax) / (5 * 8192) ≥ (RATE_NUM / RATE_DEN) * (vNum / zd)
  -- Multiply both sides by 5 * RATE_DEN * 339 * 16384 * D_ep^2 * zd (> 0):
  -- Note 5 * 8192 = 40960, and 5 * 16384 = 81920 = 2 * 40960!
  -- Even simpler: multiply both sides by 5 * 10000000 * 339 * 16384 * D_ep^2 * zd:
  -- Cancel 5*10000000 -> wait: 5 | 10000000, so multiply by 10000000 * 339 * 16384 * D_ep^2 * zd!
  -- Check: (4 * dmax) / (5 * 8192) * (10000000 * 339 * 16384 * D_ep^2 * zd)
  --      = 4 * dmax * 2000000 * 339 * 2 * D_ep^2 * zd = 5424000000 * dmax * D_ep^2 * zd!
  let vNum : ℤ := pwLinNumInt ri zn zd
  let D2 : ℤ := D_ep * D_ep
  let lhs : ℤ := 10000000 * opNum * zd - 5424000000 * (dmax : ℤ) * D2 * zd
  let rhs : ℤ := RATE_NUM * 339 * 16384 * D2 * vNum
  decide (rhs ≤ lhs)

/-- Exact `Int` check for active branch at grid node `j`:
`activeConst = (3 / (4W)) * (pwPrim r1 (2W/3) - pwPrim r1 (-W/3)) ≥ RATE * r_i(j)`.
Note `-W/3 = -113/500`, `2W/3 = 226/500`, `3/(4W) = 375/339 = 125/113`. -/
def activeNumInt (r1 : RowData) : ℤ :=
  125 * (pwPrimNumInt r1 226 500 - pwPrimNumInt r1 (-113) 500)

/-- `activeConst = activeNumInt r1 / (113 * 16384 * 500^2) = activeNumInt r1 / 462848000000`. -/
def checkActNode (r1 ri : RowData) (j : ℕ) : Bool :=
  decide (RATE_NUM * 462848000000 * (ri.getVal j : ℤ) ≤ RATE_DEN * activeNumInt r1)

theorem checkActNode_sound {r1 ri : RowData} {dmax umax : ℕ} (hr1 : r1.Valid dmax umax)
    {j : ℕ} (hcheck : checkActNode r1 ri j = true) :
    certRate * (ri.getVal j : ℝ) ≤ (3 / (4 * W)) * ∫ u in Ioo (-W / 3) (2 * W / 3), pwLin r1 u := by
  have hle : (RATE_NUM * 462848000000 * (ri.getVal j : ℤ) : ℝ) ≤ (RATE_DEN * activeNumInt r1 : ℝ) := by
    exact_mod_cast of_decide_eq_true hcheck
  have hint : ∫ u in Ioo (-W / 3) (2 * W / 3), pwLin r1 u = pwPrim r1 (2 * W / 3) - pwPrim r1 (-W / 3) :=
    integral_pwLin_eq_sub_pwPrim hr1 (by unfold W; norm_num) (by unfold W; norm_num) (by unfold W; norm_num)
  have hp1 : (pwPrimNumInt r1 226 500 : ℝ) / (16384 * (500 : ℝ) ^ 2) = pwPrim r1 (2 * W / 3) := by
    have h := pwPrimNumInt_eq r1 (xn := 226) (xd := 500) (by norm_num) (by norm_num) (by norm_num)
    convert h using 2; unfold W; norm_num
  have hp2 : (pwPrimNumInt r1 (-113) 500 : ℝ) / (16384 * (500 : ℝ) ^ 2) = pwPrim r1 (-W / 3) := by
    have h := pwPrimNumInt_eq r1 (xn := -113) (xd := 500) (by norm_num) (by norm_num) (by norm_num)
    convert h using 2; unfold W; norm_num
  rw [hint, ← hp1, ← hp2]
  unfold activeNumInt RATE_NUM RATE_DEN at hle
  unfold certRate W
  push_cast at hle ⊢
  linarith

private lemma max_div_of_pos {a b c : ℝ} (hc : 0 < c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc.le)]

private lemma min_div_of_pos {a b c : ℝ} (hc : 0 < c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

theorem checkInactRat_sound {r0 r1 : RowData} {dmax umax : ℕ}
    (hr0 : r0.Valid dmax umax) (i : Bool) {zn zd : ℤ} (hzd : 0 < zd)
    (hlo : -(3 / 8 : ℝ) ≤ (zn : ℝ) / (zd : ℝ)) (hhi : (zn : ℝ) / (zd : ℝ) ≤ cutOf i)
    (hcheck : checkInactRat r0 (if i then r1 else r0) i zn zd dmax = true) :
    let f : Bool → ℝ → ℝ := fun b => if b then pwLin r1 else pwLin r0
    let z : ℝ := (zn : ℝ) / (zd : ℝ)
    certRate * f i z ≤ towerOp f i z - (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by
  intro f z
  have hzdR : (0 : ℝ) < (zd : ℝ) := by exact_mod_cast hzd
  have hcut_hi := (cutOf_bounds i).2
  have hzh : z ≤ 5 / 8 := by dsimp only [z]; linarith
  -- Unpack exact integer definitions inside checkInactRat
  unfold checkInactRat at hcheck
  dsimp only at hcheck
  set aN : ℤ := if i then 24321 else 25000
  set D_s : ℤ := 25425000 * zd
  set sN : ℤ := 1017 * aN * zn
  set pN : ℤ := max 0 (min (sN - 6356250 * zd) (3125000 * zn))
  set D_ep : ℤ := 250 * D_s
  set AN : ℤ := -1059375000 * zn + 339 * pN - 1436512500 * zd
  set BN : ℤ := AN + 4309537500 * zd + 339 * min 0 sN
  set EN : ℤ := -2 * AN
  set DN : ℤ := EN - 678 * max 0 (min (6356250 * zd) sN)
  have hDs_pos : 0 < D_s := by dsimp only [D_s]; omega
  have hDep_pos : 0 < D_ep := by dsimp only [D_ep]; omega
  have hDsR : (0 : ℝ) < (D_s : ℝ) := by exact_mod_cast hDs_pos
  have hDepR : (0 : ℝ) < (D_ep : ℝ) := by exact_mod_cast hDep_pos
  have haN_eq : (aN : ℝ) / 25000 = slopeOf i := by
    cases i <;> unfold slopeOf R_param <;> dsimp only [aN] <;> norm_num
  have hs_eq : (sN : ℝ) / (D_s : ℝ) = slopeOf i * z := by
    rw [← haN_eq]; dsimp only [sN, D_s, z]; push_cast; field_simp [hzdR.ne']; ring
  have hp_eq : (pN : ℝ) / (D_s : ℝ) = max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) := by
    rw [← hs_eq]
    have h1 : ((sN - 6356250 * zd : ℤ) : ℝ) / (D_s : ℝ) = (sN : ℝ) / (D_s : ℝ) - 1 / 4 := by
      dsimp only [D_s]; push_cast; field_simp [hzdR.ne']; ring
    have h2 : ((3125000 * zn : ℤ) : ℝ) / (D_s : ℝ) = -G * z / (2 * W) := by
      dsimp only [D_s, z]; unfold W G; push_cast; field_simp [hzdR.ne']; ring
    rw [← h1, ← h2]
    dsimp only [pN]
    rw [Int.cast_max, Int.cast_min, Int.cast_zero, max_div_of_pos hDsR,
      zero_div, min_div_of_pos hDsR]
  have hA_eq : (AN : ℝ) / (D_ep : ℝ) = G * z + 2 * W * ((pN : ℝ) / (D_s : ℝ)) - W / 3 := by
    dsimp only [AN, D_ep, D_s, z]; unfold W G; push_cast; field_simp [hzdR.ne']; ring
  have hB_eq : (BN : ℝ) / (D_ep : ℝ) = (AN : ℝ) / (D_ep : ℝ) + W + 2 * W * min 0 ((sN : ℝ) / (D_s : ℝ)) := by
    have hmin : ((min (0 : ℤ) sN : ℤ) : ℝ) / (D_s : ℝ) = min 0 ((sN : ℝ) / (D_s : ℝ)) := by
      rw [Int.cast_min, Int.cast_zero, min_div_of_pos hDsR, zero_div]
    rw [← hmin]; dsimp only [BN, D_ep, D_s]; unfold W; push_cast; field_simp [hzdR.ne']; ring
  have hE_eq : (EN : ℝ) / (D_ep : ℝ) = -2 * ((AN : ℝ) / (D_ep : ℝ)) := by
    dsimp only [EN]; push_cast; ring
  have hD_eq : (DN : ℝ) / (D_ep : ℝ) = (EN : ℝ) / (D_ep : ℝ) - 4 * W * max 0 (min (1 / 4) ((sN : ℝ) / (D_s : ℝ))) := by
    have h14 : ((6356250 * zd : ℤ) : ℝ) / (D_s : ℝ) = 1 / 4 := by
      dsimp only [D_s]; push_cast; field_simp [hzdR.ne']; ring
    have hmax : ((max (0 : ℤ) (min (6356250 * zd) sN) : ℤ) : ℝ) / (D_s : ℝ) =
        max 0 (min (1 / 4) ((sN : ℝ) / (D_s : ℝ))) := by
      rw [Int.cast_max, Int.cast_min, Int.cast_zero, max_div_of_pos hDsR, zero_div,
        min_div_of_pos hDsR, h14]
    rw [← hmax]; dsimp only [DN, D_ep, D_s]; unfold W; push_cast; field_simp [hzdR.ne']; ring
  -- Bounds on A, B, D, E in [-3/8, 5/8]
  set s := slopeOf i * z
  set p := max 0 (min (s - 1 / 4) (-G * z / (2 * W)))
  have hp0 : 0 ≤ p := le_max_left _ _
  have h2W : 0 < 2 * W := by unfold W; norm_num
  have h2Wp_le : 2 * W * p + G * z ≤ 1 / 16 := by
    rcases le_total 0 (min (s - 1 / 4) (-G * z / (2 * W))) with hm | hm
    · dsimp only [p]; rw [max_eq_right hm]
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (s - 1 / 4) (-G * z / (2 * W))) h2W.le
      have hc : 2 * W * (-G * z / (2 * W)) = -G * z := mul_div_cancel₀ _ h2W.ne'
      linarith
    · dsimp only [p]; rw [max_eq_left hm, mul_zero, zero_add]
      unfold G at *; linarith
  have hs_ge : -(3 / 8 : ℝ) ≤ s := by have := slopeOf_bounds i; dsimp only [s]; nlinarith
  have hA_lo : -(3 / 8 : ℝ) ≤ (AN : ℝ) / (D_ep : ℝ) := by rw [hA_eq, hp_eq]; unfold W G at *; nlinarith
  have hAB : (AN : ℝ) / (D_ep : ℝ) ≤ (BN : ℝ) / (D_ep : ℝ) := by
    rw [hB_eq, hs_eq]; unfold W at *; linarith [le_min (by norm_num : -(3 / 8 : ℝ) ≤ 0) hs_ge]
  have hB_hi : (BN : ℝ) / (D_ep : ℝ) ≤ 5 / 8 := by
    rw [hB_eq, hA_eq, hp_eq, hs_eq]; unfold W at *; linarith [min_le_left (0 : ℝ) s]
  have hD_lo : -(3 / 8 : ℝ) ≤ (DN : ℝ) / (D_ep : ℝ) := by
    have hm := max_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (min_le_left (1 / 4) s)
    rw [hD_eq, hE_eq, hA_eq, hp_eq, hs_eq]; unfold W at *; nlinarith
  have hDE : (DN : ℝ) / (D_ep : ℝ) ≤ (EN : ℝ) / (D_ep : ℝ) := by
    rw [hD_eq, hs_eq]; have := le_max_left (0 : ℝ) (min (1 / 4) s); nlinarith
  have hE_hi : (EN : ℝ) / (D_ep : ℝ) ≤ 5 / 8 := by
    rw [hE_eq, hA_eq, hp_eq]; unfold W G at *; nlinarith
  -- Connect pwPrimNumInt & pwLinNumInt to real pwPrim & pwLin
  have hpA := pwPrimNumInt_eq r0 hDep_pos hA_lo (le_trans hAB hB_hi)
  have hpB := pwPrimNumInt_eq r0 hDep_pos (le_trans hA_lo hAB) hB_hi
  have hpD := pwPrimNumInt_eq r0 hDep_pos hD_lo (le_trans hDE hE_hi)
  have hpE := pwPrimNumInt_eq r0 hDep_pos (le_trans hD_lo hDE) hE_hi
  have hfi_eq : f i z = pwLin (if i then r1 else r0) z := by cases i <;> rfl
  have hv_eq : (pwLinNumInt (if i then r1 else r0) zn zd : ℝ) / (zd : ℝ) = f i z := by
    rw [hfi_eq]; exact pwLinNumInt_eq (if i then r1 else r0) hzd hlo hzh
  have hTop : towerOp f i z =
      (125 * (2 * ((pwPrimNumInt r0 BN D_ep : ℝ) - (pwPrimNumInt r0 AN D_ep : ℝ)) +
        ((pwPrimNumInt r0 EN D_ep : ℝ) - (pwPrimNumInt r0 DN D_ep : ℝ)))) /
      (339 * 16384 * (D_ep : ℝ) ^ 2) := by
    unfold towerOp
    rw [if_pos ⟨hlo, hzh⟩, if_neg (not_lt.mpr hhi)]
    dsimp only [f]; simp only [Bool.false_eq_true, ite_false]
    have h1 : G * z + 2 * W * max 0 (min (slopeOf i * z - 1 / 4) (-G * z / (2 * W))) - W / 3 = (AN : ℝ) / (D_ep : ℝ) := by
      rw [hA_eq, hp_eq]
    have h2 : (AN : ℝ) / (D_ep : ℝ) + W + 2 * W * min 0 (slopeOf i * z) = (BN : ℝ) / (D_ep : ℝ) := by
      rw [hB_eq, hs_eq]
    have h3 : -2 * ((AN : ℝ) / (D_ep : ℝ)) = (EN : ℝ) / (D_ep : ℝ) := by rw [hE_eq]
    have h4 : (EN : ℝ) / (D_ep : ℝ) - 4 * W * max 0 (min (1 / 4) (slopeOf i * z)) = (DN : ℝ) / (D_ep : ℝ) := by
      rw [hD_eq, hs_eq]
    rw [h1, h2, h3, h4,
      integral_pwLin_eq_sub_pwPrim hr0 hA_lo hAB hB_hi,
      integral_pwLin_eq_sub_pwPrim hr0 hD_lo hDE hE_hi,
      ← hpA, ← hpB, ← hpD, ← hpE]
    unfold W; field_simp [hDepR.ne']; ring
  -- Unpack the decided integer inequality and divide by positive denominator!
  have hineqZ := of_decide_eq_true hcheck
  have hineqR : (RATE_NUM : ℝ) * 339 * 16384 * ((D_ep : ℝ) * (D_ep : ℝ)) * (pwLinNumInt (if i then r1 else r0) zn zd : ℝ) ≤
      10000000 * (125 * (2 * ((pwPrimNumInt r0 BN D_ep : ℝ) - (pwPrimNumInt r0 AN D_ep : ℝ)) +
        ((pwPrimNumInt r0 EN D_ep : ℝ) - (pwPrimNumInt r0 DN D_ep : ℝ)))) * (zd : ℝ) -
      5424000000 * (dmax : ℝ) * ((D_ep : ℝ) * (D_ep : ℝ)) * (zd : ℝ) := by
    exact_mod_cast hineqZ
  rw [hTop, ← hv_eq]
  unfold RATE_NUM at hineqR
  unfold certRate
  have hden_pos : (0 : ℝ) < 10000000 * 339 * 16384 * (D_ep : ℝ) ^ 2 * (zd : ℝ) := by positivity
  rw [← sub_nonneg]
  have hrew : (125 * (2 * ((pwPrimNumInt r0 BN D_ep : ℝ) - (pwPrimNumInt r0 AN D_ep : ℝ)) +
          ((pwPrimNumInt r0 EN D_ep : ℝ) - (pwPrimNumInt r0 DN D_ep : ℝ)))) /
        (339 * 16384 * (D_ep : ℝ) ^ 2) -
      4 / 5 * (dmax : ℝ) / 8192 -
      5805171 / 10000000 * ((pwLinNumInt (if i then r1 else r0) zn zd : ℝ) / (zd : ℝ)) =
      (10000000 * (125 * (2 * ((pwPrimNumInt r0 BN D_ep : ℝ) - (pwPrimNumInt r0 AN D_ep : ℝ)) +
          ((pwPrimNumInt r0 EN D_ep : ℝ) - (pwPrimNumInt r0 DN D_ep : ℝ)))) * (zd : ℝ) -
        5424000000 * (dmax : ℝ) * ((D_ep : ℝ) * (D_ep : ℝ)) * (zd : ℝ) -
        5805171 * 339 * 16384 * ((D_ep : ℝ) * (D_ep : ℝ)) * (pwLinNumInt (if i then r1 else r0) zn zd : ℝ)) /
      (10000000 * 339 * 16384 * (D_ep : ℝ) ^ 2 * (zd : ℝ)) := by
    field_simp [hDepR.ne', hzdR.ne']; ring
  rw [hrew]
  exact div_nonneg (by push_cast at hineqR; linarith) hden_pos.le

/-! ## Section 6. Master Reduction from Finite Checks to Continuous Sub-Eigenvector Inequality -/

/-- Exact rational numerators/denominators for the breakpoints `bp2 i` and `bp3 i`:
- `i = false` (`slope = 1`): `bp2 = 1/4`, `bp3 = 1 / (4 * (1 - 125/1017)) = 1017 / 3568`
- `i = true` (`slope = 24321/25000`): `bp2 = 6250 / 24321`,
  `bp3 = 1 / (4 * (24321/25000 - 125/1017)) = 6356250 / 21609457`. -/
def bp2Num (i : Bool) : ℤ := if i then 6250 else 1
def bp2Den (i : Bool) : ℤ := if i then 24321 else 4
def bp3Num (i : Bool) : ℤ := if i then 6356250 else 1017
def bp3Den (i : Bool) : ℤ := if i then 21609457 else 3568

lemma bp2_rat_eq (i : Bool) : (bp2Num i : ℝ) / (bp2Den i : ℝ) = bp2 i := by
  cases i <;> unfold bp2Num bp2Den bp2 slopeOf R_param <;> norm_num

lemma bp3_rat_eq (i : Bool) : (bp3Num i : ℝ) / (bp3Den i : ℝ) = bp3 i := by
  cases i <;> unfold bp3Num bp3Den bp3 slopeOf W G R_param <;> norm_num

/-- **Master Sub-Eigenvector Theorem:**
If all inactive grid points (`j ≤ cutIdx i`), the 4 non-grid breakpoints (`bp2 i`, `bp3 i`),
and all active grid points (`cutIdx i ≤ j ≤ 8192`) pass the exact `Int` checks, then
`certRate * f i z ≤ towerOp f i z` holds for EVERY `i : Bool` and EVERY `z ∈ [-3/8, 5/8]`! -/
theorem pwLin_subeig_of_checks {r0 r1 : RowData} {dmax umax : ℕ}
    (hr0 : r0.Valid dmax umax) (hr1 : r1.Valid dmax umax)
    (hinact_grid : ∀ (i : Bool) (j : ℕ), j ≤ cutIdx i →
      checkInactRat r0 (if i then r1 else r0) i ((j : ℤ) - 3072) 8192 dmax = true)
    (hinact_bp2 : ∀ i : Bool,
      checkInactRat r0 (if i then r1 else r0) i (bp2Num i) (bp2Den i) dmax = true)
    (hinact_bp3 : ∀ i : Bool,
      checkInactRat r0 (if i then r1 else r0) i (bp3Num i) (bp3Den i) dmax = true)
    (hact_grid : ∀ (i : Bool) (j : ℕ), cutIdx i ≤ j → j ≤ 8192 →
      checkActNode r1 (if i then r1 else r0) j = true) :
    let f : Bool → ℝ → ℝ := fun b => if b then pwLin r1 else pwLin r0
    ∀ (i : Bool) (z : ℝ), -(3 / 8 : ℝ) ≤ z → z ≤ 5 / 8 → certRate * f i z ≤ towerOp f i z := by
  intro f i z hzl hzh
  set ri : RowData := if i then r1 else r0
  have hfi : ∀ u, f i u = pwLin ri u := fun u => by cases i <;> rfl
  -- Locate grid cell j < 8192 with gridNode j ≤ z ≤ gridNode (j + 1):
  have hj_lt : cellIdx z < 8192 := by unfold cellIdx; omega
  have hj_lo : gridNode (cellIdx z) ≤ z := by
    unfold gridNode cellIdx
    have hle : ((min 8191 ⌊(z + 3 / 8) * 8192⌋₊ : ℕ) : ℝ) ≤ (z + 3 / 8) * 8192 :=
      le_trans (by exact_mod_cast min_le_right 8191 _) (Nat.floor_le (by linarith))
    linarith
  have hj_hi : z ≤ gridNode (cellIdx z + 1) := by
    unfold gridNode cellIdx
    by_cases h8 : ⌊(z + 3 / 8) * 8192⌋₊ ≤ 8191
    · rw [min_eq_right h8]; push_cast; linarith [Nat.lt_floor_add_one ((z + 3 / 8) * 8192)]
    · rw [min_eq_left (by omega)]; push_cast; linarith
  set j := cellIdx z
  by_cases hact : cutOf i < z
  · -- Active branch: `towerOp f i z` is constant while `pwLin ri` is linear on `[gridNode j, gridNode (j + 1)]`!
    have hj_ge : cutIdx i ≤ j := by
      by_contra hlt
      have h1 : j + 1 ≤ cutIdx i := by omega
      have h2 := gridNode_mono h1
      rw [gridNode_cut] at h2; linarith
    have hA0 := checkActNode_sound hr1 (hact_grid i j hj_ge (by omega))
    have hA1 := checkActNode_sound hr1 (hact_grid i (j + 1) (by omega) (by omega))
    have htop : towerOp f i z = (3 / (4 * W)) * ∫ u in Ioo (-W / 3) (2 * W / 3), pwLin r1 u := by
      unfold towerOp; rw [if_pos ⟨hzl, hzh⟩, if_pos hact]; rfl
    rw [htop, hfi z]
    set θ := (z - gridNode j) * 8192
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ1 : θ ≤ 1 := by dsimp only [θ]; rw [gridNode_succ] at hj_hi; linarith
    have hz_eq : z = (1 - θ) * gridNode j + θ * gridNode (j + 1) := by
      dsimp only [θ]; rw [gridNode_succ]; ring
    have hv0 : pwLin ri (gridNode j) = (ri.getVal j : ℝ) := by
      rw [pwLin_on_cell ri hj_lt (le_refl _) (gridNode_mono (Nat.le_succ j))]; ring
    have hv1 : pwLin ri (gridNode (j + 1)) = (ri.getVal (j + 1) : ℝ) := by
      rw [pwLin_on_cell ri hj_lt (gridNode_mono (Nat.le_succ j)) (le_refl _), gridNode_succ]; ring
    rw [hz_eq, pwLin_linear_on_cell ri hj_lt ⟨le_refl _, gridNode_mono (Nat.le_succ j)⟩
      ⟨gridNode_mono (Nat.le_succ j), le_refl _⟩ hθ0 hθ1, hv0, hv1]
    nlinarith
  · -- Inactive branch: `z ≤ cutOf i`, so `j < cutIdx i` (or `z = cutOf i` which is a grid node)!
    have hz_le_cut : z ≤ cutOf i := not_lt.mp hact
    have hGridOk : ∀ k ≤ cutIdx i,
        certRate * f i (gridNode k) ≤ towerOp f i (gridNode k) - (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by
      intro k hk
      have hgn : (((k : ℤ) - 3072 : ℤ) : ℝ) / ((8192 : ℤ) : ℝ) = gridNode k := by
        unfold gridNode; push_cast; ring
      have h := checkInactRat_sound hr0 i (r1 := r1) (zn := (k : ℤ) - 3072) (zd := 8192)
        (by norm_num) (by rw [hgn, ← gridNode_zero]; exact gridNode_mono (Nat.zero_le k))
        (by rw [hgn, ← gridNode_cut]; exact gridNode_mono hk) (hinact_grid i k hk)
      dsimp only at h; rwa [hgn] at h
    have hBp2Ok : certRate * f i (bp2 i) ≤ towerOp f i (bp2 i) - (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by
      have hord := bp_ordering i
      have h := checkInactRat_sound hr0 i (r1 := r1) (zn := bp2Num i) (zd := bp2Den i)
        (by cases i <;> unfold bp2Den <;> norm_num)
        (by rw [bp2_rat_eq]; linarith) (by rw [bp2_rat_eq]; linarith) (hinact_bp2 i)
      dsimp only at h; rwa [bp2_rat_eq] at h
    have hBp3Ok : certRate * f i (bp3 i) ≤ towerOp f i (bp3 i) - (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by
      have hord := bp_ordering i
      have h := checkInactRat_sound hr0 i (r1 := r1) (zn := bp3Num i) (zd := bp3Den i)
        (by cases i <;> unfold bp3Den <;> norm_num)
        (by rw [bp3_rat_eq]; linarith) (by rw [bp3_rat_eq]; linarith) (hinact_bp3 i)
      dsimp only at h; rwa [bp3_rat_eq] at h
    -- Helper: if `z ∈ [z₀, z₁] ⊆ [gridNode j, gridNode (j + 1)]` lies in a single regime and both endpoints pass:
    have hSub : ∀ {z₀ z₁ : ℝ}, gridNode j ≤ z₀ → z₀ ≤ z → z ≤ z₁ → z₁ ≤ gridNode (j + 1) →
        ((-(3 / 8 : ℝ) ≤ z₀ ∧ z₁ ≤ bp1) ∨ (bp1 ≤ z₀ ∧ z₁ ≤ bp2 i) ∨
          (bp2 i ≤ z₀ ∧ z₁ ≤ bp3 i) ∨ (bp3 i ≤ z₀ ∧ z₁ ≤ cutOf i)) →
        certRate * f i z₀ ≤ towerOp f i z₀ - (4 / 5 : ℝ) * (dmax : ℝ) / 8192 →
        certRate * f i z₁ ≤ towerOp f i z₁ - (4 / 5 : ℝ) * (dmax : ℝ) / 8192 →
        certRate * f i z ≤ towerOp f i z := by
      intro z₀ z₁ hz0_lo hz0z hzz1 hz1_hi hreg hok0 hok1
      by_cases heq : z₀ = z₁
      · have hzz0 : z = z₀ := by linarith
        rw [hzz0]; have : 0 ≤ (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by positivity
        linarith
      · have hlt : z₀ < z₁ := lt_of_le_of_ne (le_trans hz0z hzz1) heq
        set θ := (z - z₀) / (z₁ - z₀)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hz_eq : z = (1 - θ) * z₀ + θ * z₁ := by dsimp only [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hw : z₁ - z₀ ≤ 1 / 8192 := by rw [gridNode_succ] at hz1_hi; linarith
        have hch := towerOp_inactive_chord hr0 (r1 := r1) i hlt.le hw hθ0 hθ1 hreg
        rw [← hz_eq] at hch
        have hlin : f i z = (1 - θ) * f i z₀ + θ * f i z₁ := by
          rw [hfi z, hfi z₀, hfi z₁, hz_eq]
          exact pwLin_linear_on_cell ri hj_lt ⟨hz0_lo, le_trans (le_trans hz0z hzz1) hz1_hi⟩
            ⟨le_trans hz0_lo (le_trans hz0z hzz1), hz1_hi⟩ hθ0 hθ1
        rw [hlin]; nlinarith
    -- If z = cutOf i, directly done by hGridOk (cutIdx i):
    by_cases hzc : z = cutOf i
    · rw [hzc, ← gridNode_cut i]
      have h0 := hGridOk (cutIdx i) (le_refl _)
      have : 0 ≤ (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by positivity
      linarith
    · have hj_lt_cut : j < cutIdx i := by
        by_contra hge
        have h1 : gridNode (cutIdx i) ≤ gridNode j := gridNode_mono (not_lt.mp hge)
        rw [gridNode_cut] at h1
        exact hzc (le_antisymm hz_le_cut (le_trans h1 hj_lo))
      have hj1_le_cut : j + 1 ≤ cutIdx i := by omega
      have hokL := hGridOk j (le_of_lt hj_lt_cut)
      have hokR := hGridOk (j + 1) hj1_le_cut
      have hord := bp_ordering i
      -- Note bp1 = 0 = gridNode 3072 is ALREADY a grid node!
      -- Split on which of the 4 regimes z lies in!
      by_cases hz1 : z ≤ bp1
      · by_cases hz0 : z = bp1
        · rw [hz0, show bp1 = gridNode 3072 by unfold bp1 gridNode; norm_num]
          have h3072 : 3072 ≤ cutIdx i := by cases i <;> decide
          have h0 := hGridOk 3072 h3072
          have : 0 ≤ (4 / 5 : ℝ) * (dmax : ℝ) / 8192 := by positivity
          linarith
        · have hz_lt0 : z < bp1 := lt_of_le_of_ne hz1 hz0
          have hR_le : gridNode (j + 1) ≤ bp1 := by
            have hj_le_3072 : j + 1 ≤ 3072 := by
              by_contra hgt
              have h3072 : gridNode 3072 ≤ gridNode j := gridNode_mono (by omega)
              rw [show gridNode 3072 = bp1 by unfold gridNode bp1; norm_num] at h3072
              linarith
            have h := gridNode_mono hj_le_3072
            rwa [show gridNode 3072 = bp1 by unfold gridNode bp1; norm_num] at h
          exact hSub (le_refl _) hj_lo hj_hi (le_refl _)
            (Or.inl ⟨by rw [← gridNode_zero]; exact gridNode_mono (Nat.zero_le j), hR_le⟩) hokL hokR
      · have hz_gt0 : bp1 < z := not_le.mp hz1
        have hL_ge0 : bp1 ≤ gridNode j := by
          have : 3072 ≤ j := by
            by_contra hlt
            have h1 := gridNode_mono (show j + 1 ≤ 3072 by omega)
            rw [show gridNode 3072 = bp1 by unfold gridNode bp1; norm_num] at h1
            linarith
          have h := gridNode_mono this
          rwa [show gridNode 3072 = bp1 by unfold gridNode bp1; norm_num] at h
        -- Now z ∈ (0, cutOf i]; split against bp2 i and bp3 i (each may sit strictly inside a single cell!)
        by_cases hz2 : z ≤ bp2 i
        · by_cases hR2 : gridNode (j + 1) ≤ bp2 i
          · exact hSub (le_refl _) hj_lo hj_hi (le_refl _) (Or.inr (Or.inl ⟨hL_ge0, hR2⟩)) hokL hokR
          · exact hSub (le_refl _) hj_lo hz2 (not_le.mp hR2).le (Or.inr (Or.inl ⟨hL_ge0, le_refl _⟩)) hokL hBp2Ok
        · have hz_gt2 : bp2 i < z := not_le.mp hz2
          by_cases hz3 : z ≤ bp3 i
          · -- Left endpoint is max (gridNode j) (bp2 i), right endpoint is min (gridNode (j + 1)) (bp3 i)
            by_cases hL2 : bp2 i ≤ gridNode j
            · by_cases hR3 : gridNode (j + 1) ≤ bp3 i
              · exact hSub (le_refl _) hj_lo hj_hi (le_refl _) (Or.inr (Or.inr (Or.inl ⟨hL2, hR3⟩))) hokL hokR
              · exact hSub (le_refl _) hj_lo hz3 (not_le.mp hR3).le (Or.inr (Or.inr (Or.inl ⟨hL2, le_refl _⟩))) hokL hBp3Ok
            · have h2_in : gridNode j ≤ bp2 i := (not_le.mp hL2).le
              by_cases hR3 : gridNode (j + 1) ≤ bp3 i
              · exact hSub h2_in hz_gt2.le hj_hi (le_refl _) (Or.inr (Or.inr (Or.inl ⟨le_refl _, hR3⟩))) hBp2Ok hokR
              · exact hSub h2_in hz_gt2.le hz3 (not_le.mp hR3).le (Or.inr (Or.inr (Or.inl ⟨le_refl _, le_refl _⟩))) hBp2Ok hBp3Ok
          · have hz_gt3 : bp3 i < z := not_le.mp hz3
            have hR_cut : gridNode (j + 1) ≤ cutOf i := by
              rw [← gridNode_cut]; exact gridNode_mono hj1_le_cut
            by_cases hL3 : bp3 i ≤ gridNode j
            · exact hSub (le_refl _) hj_lo hj_hi (le_refl _) (Or.inr (Or.inr (Or.inr ⟨hL3, hR_cut⟩))) hokL hokR
            · exact hSub (not_le.mp hL3).le hz_gt3.le hj_hi (le_refl _)
                (Or.inr (Or.inr (Or.inr ⟨le_refl _, hR_cut⟩))) hBp3Ok hokR

end SignedTowerBehrend
