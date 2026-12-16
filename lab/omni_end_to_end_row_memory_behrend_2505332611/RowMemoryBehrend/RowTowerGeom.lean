import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic
import RowMemoryBehrend.Defs
import RowMemoryBehrend.Params

/-!
# One-Row-Memory Torus Tower Geometry, Lemmas 1–3, and Compactness `IsLatticeBlock`
(`RowMemoryBehrend.RowTowerGeom`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Defines the seam-free shifted one-row-memory Behrend `4c` torus tower `inRowTower` and
its compact closed `δ`-trimmed sub-tower `inClosedTrimTower`, proves:
1. Head coordinate strictly in `(9/100, 95/100)` and all coordinates in `[0, 1)`;
2. **Lemma 1 (`lemma1_triple_sum_exclusion`):** Triple-sum exclusion for Cases 1 and 2;
3. **Lemma 2 (`lemma2_midpoint_carry_excluded`):** Midpoint carry `m = -1` exclusion;
4. **Lemma 3 (`lemma3_height_gap`):** Positive quadratic height gap on carry `m = +1`;
5. **Lattice Block (`exists_closedTrimTower_isLatticeBlock`):** Every closed trimmed
   tower `inClosedTrimTower d δ x t σ h` is compact and admits a continuous bounded
   quadratic potential proving `IsLatticeBlock (2 ^ d)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open Set Finset

/-- Valid discrete branch flag `σ ∈ {1, -2}`. -/
def isValidSigma (σ : ℤ) : Prop := σ = 1 ∨ σ = -2

/-- Closed bounding box for valid states (`validState x t σ h → validStateClosed x t σ h`). -/
def validStateClosed (x t : ℝ) (σ : ℤ) (h : ℝ) : Prop :=
  isValidSigma σ ∧ 0 ≤ t ∧ t ≤ TC ∧ LC ≤ x ∧ x ≤ RC ∧ |h| ≤ κC

/-- Valid one-row-memory tower state `(x, t, σ, h)`. -/
def validState (x t : ℝ) (σ : ℤ) (h : ℝ) : Prop :=
  isValidSigma σ ∧ 0 ≤ t ∧ t ≤ TC ∧
    ((t = 0 ∧ LC ≤ x ∧ x ≤ RC ∧ |h| ≤ κC) ∨
     (0 < t ∧ loC ≤ x ∧ x ≤ hiC ∧ h = 0))

/-- Tail projection dropping coordinate `0`. -/
def tailVec {d : ℕ} (v : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun j => v j.succ

/-- Reflection-doubling coordinate map `u ↦ fract (4/5 - 2u)` on `[0, 1)`. -/
noncomputable def reflCoord (u : ℝ) : ℝ := Int.fract (4 / 5 - 2 * u)

/-- Reflection-doubling tail map on `[0, 1)^d`. -/
noncomputable def reflTail {d : ℕ} (u : Fin d → ℝ) : Fin d → ℝ :=
  fun j => reflCoord (u j)

/-- Exact child state `x'` on the low branch (`σ' = 1`). -/
noncomputable def xChildLow (x t y : ℝ) : ℝ :=
  gC * x + 2 * y - 1 / 3 - tNext x t

/-- Exact child state `x'` on the high branch (`σ' = -2`). -/
noncomputable def xChildHigh (x t y : ℝ) : ℝ :=
  -2 * gC * x + 8 / 3 - 4 * y + 2 * tNext x t

/-- Untrimmed seam-free shifted one-row-memory torus tower `K_{d+1}(x, t, σ, h) ⊂ [0, 1)^{d+1}`. -/
def inRowTower : ∀ (d : ℕ), ℝ → ℝ → ℤ → ℝ → Set (Fin (d + 1) → ℝ)
  | 0, _, _, _, _ => fun X => (1 : ℝ) / 6 < X 0 - 1 / 10 ∧ X 0 - 1 / 10 < 1 / 2
  | d + 1, x, t, σ, h => fun X =>
      let w := X 0 - 1 / 10
      let y := w - qShift σ t
      let p := pFun x t h
      let u := uFun x t
      let t' := tNext x t
      (p < y ∧ y < min (1 / 2 + p) (1 / 2 + u) ∧
        tailVec X ∈ inRowTower d (xChildLow x t y) t' 1 (hNext x t 1)) ∨
      (1 / 2 + p < y ∧ y < min (3 / 4 + p) (1 / 2 + u) ∧
        (∀ j, (0 : ℝ) ≤ tailVec X j ∧ tailVec X j < 1) ∧
        reflTail (tailVec X) ∈ inRowTower d (xChildHigh x t y) t' (-2) (hNext x t (-2)))

/-- Closed `δ`-trimmed seam-free one-row-memory torus tower `K̄_{d+1, δ}(x, t, σ, h)`.
Includes `|b(t) x - 1/2| ≥ δ` so `hNext` is locally constant and the joint graph is closed. -/
def inClosedTrimTower : ∀ (d : ℕ), ℝ → ℝ → ℝ → ℤ → ℝ → Set (Fin (d + 1) → ℝ)
  | 0, δ, _, _, _, _ => fun X =>
      (1 : ℝ) / 6 + δ ≤ X 0 - 1 / 10 ∧ X 0 - 1 / 10 ≤ 1 / 2 - δ
  | d + 1, δ, x, t, σ, h => fun X =>
      let w := X 0 - 1 / 10
      let y := w - qShift σ t
      let p := pFun x t h
      let u := uFun x t
      let t' := tNext x t
      (bFun t * x ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ bFun t * x) ∧
      ((p + δ ≤ y ∧ y ≤ min (1 / 2 + p) (1 / 2 + u) - δ ∧
          tailVec X ∈ inClosedTrimTower d δ (xChildLow x t y) t' 1 (hNext x t 1)) ∨
       (1 / 2 + p + δ ≤ y ∧ y ≤ min (3 / 4 + p) (1 / 2 + u) - δ ∧
          (∀ j, δ ≤ tailVec X j ∧ tailVec X j ≤ 1 - δ) ∧
          reflTail (tailVec X) ∈ inClosedTrimTower d δ (xChildHigh x t y) t' (-2) (hNext x t (-2))))

/-! ### Basic Bounds on States, Endpoints, and Coordinate Containment -/

lemma validState_x_bounds {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) :
    LC ≤ x ∧ x ≤ RC ∧ |h| ≤ κC := by
  rcases hv with ⟨_, _, _, (⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, rfl⟩)⟩
  · exact ⟨h1, h2, h3⟩
  · refine ⟨?_, ?_, ?_⟩
    · unfold LC loC at *; linarith
    · unfold RC hiC at *; linarith
    · rw [abs_zero]; exact κC_pos.le

lemma validState.toClosed {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) :
    validStateClosed x t σ h := by
  have hx := validState_x_bounds hv
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hx.1, hx.2.1, hx.2.2⟩

lemma validState_root : validState 0 0 1 0 := by
  refine ⟨Or.inl rfl, le_refl _, TC_bounds.1.le, Or.inl ⟨rfl, ?_, ?_, ?_⟩⟩
  · unfold LC; norm_num
  · unfold RC; norm_num
  · rw [abs_zero]; exact κC_pos.le

lemma qShift_bounds {σ : ℤ} {t : ℝ} (hσ : isValidSigma σ) (ht0 : 0 ≤ t) (ht1 : t ≤ TC) :
    -(1 : ℝ) / 500 ≤ qShift σ t ∧ qShift σ t ≤ 1 / 500 := by
  unfold qShift
  have hg := gC_bounds
  have hT := TC_bounds
  rcases hσ with rfl | rfl
  · push_cast; constructor <;> nlinarith
  · push_cast; constructor <;> nlinarith

lemma tNext_bounds (x t : ℝ) : 0 ≤ tNext x t ∧ tNext x t ≤ TC := by
  unfold tNext
  have hT := TC_bounds.1.le
  exact ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

lemma tNext_eq_zero_iff {x t : ℝ} : tNext x t = 0 ↔ bFun t * x ≤ 1 / 2 := by
  unfold tNext
  have hT := TC_bounds.1
  constructor
  · intro h
    have hle : min TC (bFun t * x - 1 / 2) ≤ 0 := max_eq_left_iff.mp h
    rcases le_total TC (bFun t * x - 1 / 2) with h1 | h1
    · rw [min_eq_left h1] at hle; linarith
    · rw [min_eq_right h1] at hle; linarith
  · intro h
    have hle : min TC (bFun t * x - 1 / 2) ≤ 0 := (min_le_right _ _).trans (by linarith)
    exact max_eq_left hle

lemma pFun_ge_half_h (x t h : ℝ) : h / 2 ≤ pFun x t h := le_max_left _ _

lemma pFun_bounds_closed {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validStateClosed x t σ h) :
    -(1 : ℝ) / 200 < pFun x t h ∧ pFun x t h < 9 / 100 := by
  have hx : LC ≤ x ∧ x ≤ RC ∧ |h| ≤ κC := ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  have hhl : -(1 : ℝ) / 200 < h / 2 := by
    have := (abs_le.mp hx.2.2).1; unfold κC at *; linarith
  have hhr : h / 2 < 9 / 100 := by
    have := (abs_le.mp hx.2.2).2; unfold κC at *; linarith
  have htr : (tNext x t - gC * x) / 2 < 9 / 100 := by
    have ht := tNext_bounds x t
    have hT := TC_bounds
    have hg := gC_bounds
    unfold LC RC at hx
    nlinarith
  refine ⟨lt_of_lt_of_le hhl (le_max_left _ _), ?_⟩
  exact max_lt hhr (lt_of_le_of_lt (min_le_right _ _) htr)

lemma pFun_bounds {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) :
    -(1 : ℝ) / 200 < pFun x t h ∧ pFun x t h < 9 / 100 :=
  pFun_bounds_closed hv.toClosed

lemma pFun_eq_on_mark_closed {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validStateClosed x t σ h)
    (hbx : 1 / 2 < bFun t * x) :
    pFun x t h = (tNext x t - gC * x) / 2 ∧
    3 / 4 + pFun x t h ≤ 1 / 2 + uFun x t := by
  have hbt := bFun_bounds hv.2.1 hv.2.2.1
  have hx : LC ≤ x ∧ x ≤ RC ∧ |h| ≤ κC := ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  have ht_pos : 0 < tNext x t := by
    unfold tNext
    have hT := TC_bounds.1
    exact lt_max_of_lt_right (lt_min hT (by linarith))
  have ht_le : tNext x t ≤ bFun t * x - 1 / 2 := by
    unfold tNext
    exact max_le (by linarith) (min_le_right _ _)
  have hmin : min (uFun x t - 1 / 4) ((tNext x t - gC * x) / 2) = (tNext x t - gC * x) / 2 := by
    apply min_eq_right
    unfold uFun; linarith
  have hx_ge : 1 / (2 * BC) < x := by
    have hBpos : (0 : ℝ) < BC := by unfold BC; norm_num
    have h1 : 1 / 2 < BC * x := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h_le_p : h / 2 ≤ (tNext x t - gC * x) / 2 := by
    have hh : h ≤ κC := (abs_le.mp hx.2.2).2
    have hκB := κC_lt_neg_g_div_2B
    have hBpos : (0 : ℝ) < BC := by unfold BC; norm_num
    have hgneg : gC < 0 := by unfold gC; norm_num
    have hgx : -gC / (2 * BC) < -gC * x := by
      have : -gC / (2 * BC) = (-gC) * (1 / (2 * BC)) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left hx_ge (by linarith)
    linarith
  have hp : pFun x t h = (tNext x t - gC * x) / 2 := by
    unfold pFun; rw [hmin, max_eq_right h_le_p]
  refine ⟨hp, ?_⟩
  rw [hp]; unfold uFun; linarith

lemma pFun_eq_on_mark {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h)
    (hbx : 1 / 2 < bFun t * x) :
    pFun x t h = (tNext x t - gC * x) / 2 ∧
    3 / 4 + pFun x t h ≤ 1 / 2 + uFun x t :=
  pFun_eq_on_mark_closed hv.toClosed hbx

lemma pFun_le_on_ord {x t : ℝ} {σ : ℤ} {h : ℝ} (_hv : validStateClosed x t σ h)
    (hbx : bFun t * x ≤ 1 / 2) :
    pFun x t h = max (h / 2) (uFun x t - 1 / 4) := by
  have ht0 : tNext x t = 0 := tNext_eq_zero_iff.mpr hbx
  unfold pFun; rw [ht0]
  have hmin : min (uFun x t - 1 / 4) ((0 - gC * x) / 2) = uFun x t - 1 / 4 := by
    apply min_eq_left
    unfold uFun; linarith
  rw [hmin]

/-- Child state validity on the low branch (even from a `validStateClosed` parent). -/
lemma validState_child_low_closed {x t y : ℝ} {σ : ℤ} {h : ℝ} (hv : validStateClosed x t σ h)
    (hylo : pFun x t h < y) (hyhi : y < min (1 / 2 + pFun x t h) (1 / 2 + uFun x t)) :
    validState (xChildLow x t y) (tNext x t) 1 (hNext x t 1) := by
  have htB := tNext_bounds x t
  have hbt := bFun_bounds hv.2.1 hv.2.2.1
  have hx : LC ≤ x ∧ x ≤ RC ∧ |h| ≤ κC := ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  have hg := gC_bounds
  have hT := TC_bounds
  have hy1 : y < 1 / 2 + pFun x t h := lt_of_lt_of_le hyhi (min_le_left _ _)
  have hy2 : y < 1 / 2 + uFun x t := lt_of_lt_of_le hyhi (min_le_right _ _)
  refine ⟨Or.inl rfl, htB.1, htB.2, ?_⟩
  by_cases hbx : bFun t * x ≤ 1 / 2
  · left
    have ht0 : tNext x t = 0 := tNext_eq_zero_iff.mpr hbx
    have hh_eq : hNext x t 1 = -(κC * x) := by unfold hNext; rw [if_pos ht0]; push_cast; ring
    have hp_eq := pFun_le_on_ord hv hbx
    have hx'_eq : xChildLow x t y = gC * x + 2 * y - 1 / 3 := by unfold xChildLow; rw [ht0]; ring
    refine ⟨ht0, ?_, ?_, ?_⟩
    · have hp_lo : h / 2 ≤ pFun x t h := pFun_ge_half_h x t h
      have hhh : -κC ≤ h := (abs_le.mp hx.2.2).1
      have hx_ub : x ≤ 1 / (2 * (229 / 200)) := by
        have : (229 : ℝ) / 200 * x ≤ 1 / 2 := by
          by_cases hx0 : 0 ≤ x
          · nlinarith
          · linarith
        linarith
      rw [hx'_eq]; unfold LC κC at *; nlinarith
    · rw [hx'_eq]
      have hp_le_max : pFun x t h ≤ max (κC / 2) (uFun x t - 1 / 4) := by
        rw [hp_eq]
        exact max_le_max_right _ (by linarith [(abs_le.mp hx.2.2).2])
      rcases le_total (κC / 2) (uFun x t - 1 / 4) with hm | hm
      · have hp_u : pFun x t h ≤ uFun x t - 1 / 4 := by rwa [max_eq_right hm] at hp_le_max
        have : gC * x + 2 * pFun x t h ≤ bFun t * x - 1 / 2 := by unfold uFun at hp_u; linarith
        unfold RC at *; linarith
      · have hp_k : pFun x t h ≤ κC / 2 := by rwa [max_eq_left hm] at hp_le_max
        unfold RC LC κC at *; nlinarith
    · rw [hh_eq, abs_neg, abs_mul, abs_of_pos κC_pos]
      have hxabs : |x| ≤ 1 := by
        rw [abs_le]; unfold LC RC at hx; constructor <;> linarith
      nlinarith [κC_pos]
  · right
    push_neg at hbx
    have ht_pos : 0 < tNext x t := by
      unfold tNext; exact lt_max_of_lt_right (lt_min hT.1 (by linarith))
    have hh0 : hNext x t 1 = 0 := by unfold hNext; rw [if_neg ht_pos.ne']
    have hp_m := (pFun_eq_on_mark_closed hv hbx).1
    refine ⟨ht_pos, ?_, ?_, hh0⟩
    · unfold xChildLow loC; linarith
    · unfold xChildLow hiC; linarith

/-- Child state validity on the low branch. -/
lemma validState_child_low {x t y : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h)
    (hylo : pFun x t h < y) (hyhi : y < min (1 / 2 + pFun x t h) (1 / 2 + uFun x t)) :
    validState (xChildLow x t y) (tNext x t) 1 (hNext x t 1) :=
  validState_child_low_closed hv.toClosed hylo hyhi

/-- Child state validity on the high branch (even from a `validStateClosed` parent). -/
lemma validState_child_high_closed {x t y : ℝ} {σ : ℤ} {h : ℝ} (hv : validStateClosed x t σ h)
    (hylo : 1 / 2 + pFun x t h < y) (hyhi : y < min (3 / 4 + pFun x t h) (1 / 2 + uFun x t)) :
    validState (xChildHigh x t y) (tNext x t) (-2) (hNext x t (-2)) := by
  have htB := tNext_bounds x t
  have hbt := bFun_bounds hv.2.1 hv.2.2.1
  have hx : LC ≤ x ∧ x ≤ RC ∧ |h| ≤ κC := ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  have hg := gC_bounds
  have hT := TC_bounds
  have hy1 : y < 3 / 4 + pFun x t h := lt_of_lt_of_le hyhi (min_le_left _ _)
  have hy2 : y < 1 / 2 + uFun x t := lt_of_lt_of_le hyhi (min_le_right _ _)
  refine ⟨Or.inr rfl, htB.1, htB.2, ?_⟩
  by_cases hbx : bFun t * x ≤ 1 / 2
  · left
    have ht0 : tNext x t = 0 := tNext_eq_zero_iff.mpr hbx
    have hh_eq : hNext x t (-2) = 2 * κC * x := by unfold hNext; rw [if_pos ht0]; push_cast; ring
    have hx'_eq : xChildHigh x t y = -2 * gC * x + 8 / 3 - 4 * y := by unfold xChildHigh; rw [ht0]; ring
    have hpu : pFun x t h < uFun x t := by linarith
    have hx_gt : -(1 : ℝ) / 100 < x := by
      have hp_lo : -κC / 2 ≤ pFun x t h := by linarith [(abs_le.mp hx.2.2).1, pFun_ge_half_h x t h]
      unfold uFun κC at *; nlinarith
    have hx_ub : x ≤ 1 / (2 * (229 / 200)) := by
      have : (229 : ℝ) / 200 * x ≤ 1 / 2 := by
        by_cases hx0 : 0 ≤ x
        · nlinarith
        · linarith
      linarith
    refine ⟨ht0, ?_, ?_, ?_⟩
    · rw [hx'_eq]; unfold uFun LC at *; linarith
    · rw [hx'_eq]
      have hp_lo : -κC / 2 ≤ pFun x t h := by linarith [(abs_le.mp hx.2.2).1, pFun_ge_half_h x t h]
      unfold RC κC at *; nlinarith
    · rw [hh_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos κC_pos]
      have hxabs : |x| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [κC_pos]
  · right
    push_neg at hbx
    have ht_pos : 0 < tNext x t := by
      unfold tNext; exact lt_max_of_lt_right (lt_min hT.1 (by linarith))
    have hh0 : hNext x t (-2) = 0 := by unfold hNext; rw [if_neg ht_pos.ne']
    have hp_m := (pFun_eq_on_mark_closed hv hbx).1
    refine ⟨ht_pos, ?_, ?_, hh0⟩
    · unfold xChildHigh loC; linarith
    · unfold xChildHigh hiC; linarith

/-- Child state validity on the high branch. -/
lemma validState_child_high {x t y : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h)
    (hylo : 1 / 2 + pFun x t h < y) (hyhi : y < min (3 / 4 + pFun x t h) (1 / 2 + uFun x t)) :
    validState (xChildHigh x t y) (tNext x t) (-2) (hNext x t (-2)) :=
  validState_child_high_closed hv.toClosed hylo hyhi

/-- Every point of `inRowTower` (even from `validStateClosed`) has head coordinate in `(9/100, 95/100)`. -/
lemma inRowTower_head_bounds_closed {d : ℕ} {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validStateClosed x t σ h)
    {X : Fin (d + 1) → ℝ} (hX : X ∈ inRowTower d x t σ h) :
    (9 : ℝ) / 100 < X 0 ∧ X 0 < 95 / 100 := by
  cases d with
  | zero =>
    rcases hX with ⟨h1, h2⟩
    constructor <;> linarith
  | succ d' =>
    have hq := qShift_bounds hv.1 hv.2.1 hv.2.2.1
    have hp := pFun_bounds_closed hv
    rcases hX with (⟨hylo, hyhi, _⟩ | ⟨hylo, hyhi, _, _⟩)
    · have hy1 : X 0 - 1 / 10 - qShift σ t < 1 / 2 + pFun x t h :=
        lt_of_lt_of_le hyhi (min_le_left _ _)
      constructor <;> linarith
    · have hy1 : X 0 - 1 / 10 - qShift σ t < 3 / 4 + pFun x t h :=
        lt_of_lt_of_le hyhi (min_le_left _ _)
      constructor <;> linarith

/-- Every point of `inRowTower` has head coordinate strictly in `(9/100, 95/100)`. -/
lemma inRowTower_head_bounds {d : ℕ} {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h)
    {X : Fin (d + 1) → ℝ} (hX : X ∈ inRowTower d x t σ h) :
    (9 : ℝ) / 100 < X 0 ∧ X 0 < 95 / 100 :=
  inRowTower_head_bounds_closed hv.toClosed hX

/-- Every point of `inRowTower` lies inside `[0, 1)^{d+1}`. -/
lemma inRowTower_subset_unitCube :
    ∀ (d : ℕ) (x t : ℝ) (σ : ℤ) (h : ℝ), validState x t σ h →
      inRowTower d x t σ h ⊆ Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1
  | 0, x, t, σ, h, hv, X, hX, j, _ => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      have hb := inRowTower_head_bounds hv hX
      exact ⟨by linarith, by linarith⟩
  | d + 1, x, t, σ, h, hv, X, hX, j, _ => by
      refine Fin.cases ?_ ?_ j
      · have hb := inRowTower_head_bounds hv hX
        exact ⟨by linarith, by linarith⟩
      · intro k
        rcases hX with (⟨hylo, hyhi, htail⟩ | ⟨_, _, hcube, _⟩)
        · exact inRowTower_subset_unitCube d _ _ _ _ (validState_child_low hv hylo hyhi) htail k (mem_univ k)
        · exact hcube k

/-- `inClosedTrimTower ⊆ inRowTower` whenever `0 < δ`. -/
lemma inClosedTrimTower_subset_inRowTower :
    ∀ (d : ℕ) {δ : ℝ}, 0 < δ → ∀ (x t : ℝ) (σ : ℤ) (h : ℝ),
      inClosedTrimTower d δ x t σ h ⊆ inRowTower d x t σ h
  | 0, δ, hδ, _, _, _, _, X, ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  | d + 1, δ, hδ, x, t, σ, h, X, ⟨_, hbr⟩ => by
      rcases hbr with (⟨h1, h2, htail⟩ | ⟨h1, h2, hbox, htail⟩)
      · left
        exact ⟨by linarith, by linarith,
          inClosedTrimTower_subset_inRowTower d hδ _ _ _ _ htail⟩
      · right
        exact ⟨by linarith, by linarith,
          fun j => ⟨by linarith [(hbox j).1], by linarith [(hbox j).2]⟩,
          inClosedTrimTower_subset_inRowTower d hδ _ _ _ _ htail⟩

/-- Every coordinate of `inClosedTrimTower` lies in `[δ, 1 - δ]` whenever `0 < δ ≤ 1/20` and `validStateClosed`. -/
lemma inClosedTrimTower_subset_box_closed :
    ∀ (d : ℕ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 20 → ∀ (x t : ℝ) (σ : ℤ) (h : ℝ), validStateClosed x t σ h →
      ∀ X ∈ inClosedTrimTower d δ x t σ h, ∀ j : Fin (d + 1), δ ≤ X j ∧ X j ≤ 1 - δ
  | 0, δ, hδ, hδu, x, t, σ, h, hv, X, hX, j => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      have hb := inRowTower_head_bounds_closed hv (inClosedTrimTower_subset_inRowTower 0 hδ _ _ _ _ hX)
      constructor <;> linarith
  | d + 1, δ, hδ, hδu, x, t, σ, h, hv, X, hX, j => by
      have hb := inRowTower_head_bounds_closed hv (inClosedTrimTower_subset_inRowTower (d + 1) hδ _ _ _ _ hX)
      refine Fin.cases ⟨by linarith, by linarith⟩ ?_ j
      intro k
      rcases hX.2 with (⟨h1, h2, htail⟩ | ⟨_, _, hbox, _⟩)
      · exact inClosedTrimTower_subset_box_closed d hδ hδu _ _ _ _
          (validState_child_low_closed hv (by linarith) (by linarith)).toClosed _ htail k
      · exact hbox k

lemma inClosedTrimTower_subset_box {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδu : δ ≤ 1 / 20)
    {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h)
    {X : Fin (d + 1) → ℝ} (hX : X ∈ inClosedTrimTower d δ x t σ h) (j : Fin (d + 1)) :
    δ ≤ X j ∧ X j ≤ 1 - δ :=
  inClosedTrimTower_subset_box_closed d hδ hδu x t σ h hv.toClosed X hX j

/-! ### Lemmas 1, 2, and 3 (Carry Exclusion and Height-Gap Positivity) -/

/-- **Lemma 1 (Triple-Sum Exclusion):**
If three valid states `(xᵢ, tᵢ, σᵢ, hᵢ)` (`i = 1, 2, 3`) satisfy:
- `∑ zᵢ = 0` (where `zᵢ = xᵢ + σᵢ tᵢ`),
- `∑ hᵢ ≥ 0`, `∑ xᵢ ≤ 0`, `∑ q_shift(σᵢ, tᵢ) ≥ 0`, and `∑ (q_shift(σᵢ, tᵢ) + u(xᵢ, tᵢ)) ≤ 0`,
then no triple `Xᵢ ∈ inRowTower d xᵢ tᵢ σᵢ hᵢ` satisfies `X₁ + X₂ + X₃ ≡ (4/5, ..., 4/5) (mod ℤ^{d+1})`. -/
theorem lemma1_triple_sum_exclusion :
    ∀ (d : ℕ)
      (x₁ t₁ : ℝ) (σ₁ : ℤ) (h₁ : ℝ) (x₂ t₂ : ℝ) (σ₂ : ℤ) (h₂ : ℝ) (x₃ t₃ : ℝ) (σ₃ : ℤ) (h₃ : ℝ),
      validState x₁ t₁ σ₁ h₁ → validState x₂ t₂ σ₂ h₂ → validState x₃ t₃ σ₃ h₃ →
      (x₁ + (σ₁ : ℝ) * t₁) + (x₂ + (σ₂ : ℝ) * t₂) + (x₃ + (σ₃ : ℝ) * t₃) = 0 →
      0 ≤ h₁ + h₂ + h₃ →
      x₁ + x₂ + x₃ ≤ 0 →
      0 ≤ qShift σ₁ t₁ + qShift σ₂ t₂ + qShift σ₃ t₃ →
      (qShift σ₁ t₁ + uFun x₁ t₁) + (qShift σ₂ t₂ + uFun x₂ t₂) + (qShift σ₃ t₃ + uFun x₃ t₃) ≤ 0 →
      ∀ X₁ ∈ inRowTower d x₁ t₁ σ₁ h₁,
      ∀ X₂ ∈ inRowTower d x₂ t₂ σ₂ h₂,
      ∀ X₃ ∈ inRowTower d x₃ t₃ σ₃ h₃,
      ¬ (∀ j : Fin (d + 1), ∃ m : ℤ, X₁ j + X₂ j + X₃ j - 4 / 5 = (m : ℝ))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, X₁, hX₁, X₂, hX₂, X₃, hX₃, hsum => by
      obtain ⟨m, hm⟩ := hsum 0
      rcases hX₁ with ⟨a1, b1⟩; rcases hX₂ with ⟨a2, b2⟩; rcases hX₃ with ⟨a3, b3⟩
      -- Xᵢ 0 ∈ (4/15, 3/5), so ∑ Xᵢ 0 - 4/5 ∈ (0, 1) — impossible to be an integer!
      have hm_gt : (0 : ℝ) < (m : ℝ) := by linarith
      have hm_lt : (m : ℝ) < 1 := by linarith
      have hm1 : (0 : ℤ) < m := by exact_mod_cast hm_gt
      have hm2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
  | d + 1, x₁, t₁, σ₁, h₁, x₂, t₂, σ₂, h₂, x₃, t₃, σ₃, h₃,
      hv₁, hv₂, hv₃, hzsum, hhsum, hxsum, hqsum, hqusum, X₁, hX₁, X₂, hX₂, X₃, hX₃, hsum => by
      obtain ⟨m0, hm0⟩ := hsum 0
      set w₁ := X₁ 0 - 1 / 10
      set w₂ := X₂ 0 - 1 / 10
      set w₃ := X₃ 0 - 1 / 10
      set y₁ := w₁ - qShift σ₁ t₁
      set y₂ := w₂ - qShift σ₂ t₂
      set y₃ := w₃ - qShift σ₃ t₃
      set p₁ := pFun x₁ t₁ h₁
      set p₂ := pFun x₂ t₂ h₂
      set p₃ := pFun x₃ t₃ h₃
      -- Lower/upper bounds on yᵢ from branch membership
      have hy_b : ∀ {x t : ℝ} {σ : ℤ} {h : ℝ} {X : Fin (d + 2) → ℝ},
          X ∈ inRowTower (d + 1) x t σ h →
          pFun x t h < X 0 - 1 / 10 - qShift σ t ∧
          X 0 - 1 / 10 - qShift σ t < 1 / 2 + uFun x t := by
        intro x t σ h X hX
        rcases hX with (⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩)
        · exact ⟨h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩
        · exact ⟨by linarith, lt_of_lt_of_le h2 (min_le_right _ _)⟩
      have hb₁ : p₁ < y₁ ∧ y₁ < 1 / 2 + uFun x₁ t₁ := hy_b hX₁
      have hb₂ : p₂ < y₂ ∧ y₂ < 1 / 2 + uFun x₂ t₂ := hy_b hX₂
      have hb₃ : p₃ < y₃ ∧ y₃ < 1 / 2 + uFun x₃ t₃ := hy_b hX₃
      have hp_sum : 0 ≤ p₁ + p₂ + p₃ := by
        linarith [pFun_ge_half_h x₁ t₁ h₁, pFun_ge_half_h x₂ t₂ h₂, pFun_ge_half_h x₃ t₃ h₃]
      have hw_gt : 0 < w₁ + w₂ + w₃ := by
        dsimp only [y₁, y₂, y₃] at hb₁ hb₂ hb₃
        linarith [hb₁.1, hb₂.1, hb₃.1]
      have hw_lt : w₁ + w₂ + w₃ < 3 / 2 := by
        dsimp only [y₁, y₂, y₃] at hb₁ hb₂ hb₃
        linarith [hb₁.2, hb₂.2, hb₃.2]
      have hm_eq : (m0 : ℝ) = (w₁ + w₂ + w₃) - 1 / 2 := by
        dsimp only [w₁, w₂, w₃]; linarith
      have hm_gt : -(1 : ℝ) / 2 < (m0 : ℝ) := by linarith
      have hm_lt : (m0 : ℝ) < 1 := by linarith
      have hm0_zero : m0 = 0 := by
        have h1 : (-1 : ℤ) < m0 := by exact_mod_cast (by linarith : (-1 : ℝ) < (m0 : ℝ))
        have h2 : m0 < (1 : ℤ) := by exact_mod_cast hm_lt
        omega
      have hw_sum : w₁ + w₂ + w₃ = 1 / 2 := by rw [hm0_zero] at hm_eq; push_cast at hm_eq; linarith
      have hy_sum : y₁ + y₂ + y₃ ≤ 1 / 2 := by dsimp only [y₁, y₂, y₃]; linarith
      -- No point can take the high branch!
      have hlow₁ : p₁ < y₁ ∧ y₁ < min (1 / 2 + p₁) (1 / 2 + uFun x₁ t₁) ∧
          tailVec X₁ ∈ inRowTower d (xChildLow x₁ t₁ y₁) (tNext x₁ t₁) 1 (hNext x₁ t₁ 1) := by
        rcases hX₁ with hL | ⟨hH, _, _, _⟩
        · exact hL
        · exfalso; change 1 / 2 + p₁ < y₁ at hH; linarith [hb₂.1, hb₃.1]
      have hlow₂ : p₂ < y₂ ∧ y₂ < min (1 / 2 + p₂) (1 / 2 + uFun x₂ t₂) ∧
          tailVec X₂ ∈ inRowTower d (xChildLow x₂ t₂ y₂) (tNext x₂ t₂) 1 (hNext x₂ t₂ 1) := by
        rcases hX₂ with hL | ⟨hH, _, _, _⟩
        · exact hL
        · exfalso; change 1 / 2 + p₂ < y₂ at hH; linarith [hb₁.1, hb₃.1]
      have hlow₃ : p₃ < y₃ ∧ y₃ < min (1 / 2 + p₃) (1 / 2 + uFun x₃ t₃) ∧
          tailVec X₃ ∈ inRowTower d (xChildLow x₃ t₃ y₃) (tNext x₃ t₃) 1 (hNext x₃ t₃ 1) := by
        rcases hX₃ with hL | ⟨hH, _, _, _⟩
        · exact hL
        · exfalso; change 1 / 2 + p₃ < y₃ at hH; linarith [hb₁.1, hb₂.1]
      -- Verify all child invariants for Case 2 (`σ' = 1`)!
      have hv'₁ := validState_child_low hv₁ hlow₁.1 hlow₁.2.1
      have hv'₂ := validState_child_low hv₂ hlow₂.1 hlow₂.2.1
      have hv'₃ := validState_child_low hv₃ hlow₃.1 hlow₃.2.1
      have hz'_eq : ∀ (x t y : ℝ) (σ : ℤ),
          xChildLow x t y + (1 : ℤ) * tNext x t =
            gC * (x + (σ : ℝ) * t) + 2 * (y + qShift σ t) - 1 / 3 := by
        intro x t y σ; unfold xChildLow qShift; push_cast; ring
      have hz'sum : (xChildLow x₁ t₁ y₁ + ((1 : ℤ) : ℝ) * tNext x₁ t₁) +
          (xChildLow x₂ t₂ y₂ + ((1 : ℤ) : ℝ) * tNext x₂ t₂) +
          (xChildLow x₃ t₃ y₃ + ((1 : ℤ) : ℝ) * tNext x₃ t₃) = 0 := by
        have e1 := hz'_eq x₁ t₁ y₁ σ₁
        have e2 := hz'_eq x₂ t₂ y₂ σ₂
        have e3 := hz'_eq x₃ t₃ y₃ σ₃
        have hw1 : y₁ + qShift σ₁ t₁ = w₁ := by ring
        have hw2 : y₂ + qShift σ₂ t₂ = w₂ := by ring
        have hw3 : y₃ + qShift σ₃ t₃ = w₃ := by ring
        rw [hw1] at e1; rw [hw2] at e2; rw [hw3] at e3
        linear_combination e1 + e2 + e3 + gC * hzsum + 2 * hw_sum
      -- Child `h'ᵢ ≥ -κC * xᵢ`!
      have hh'_ge : ∀ {x t : ℝ} {σ : ℤ} {h : ℝ}, validState x t σ h →
          -(κC * x) ≤ hNext x t 1 := by
        intro x t σ h hv
        unfold hNext
        split_ifs with ht0
        · push_cast; linarith
        · have hbx : 1 / 2 < bFun t * x := not_le.mp (fun hle => ht0 (tNext_eq_zero_iff.mpr hle))
          have hbt := bFun_bounds hv.2.1 hv.2.2.1
          have hxpos : 0 < x := by nlinarith
          nlinarith [κC_pos]
      have hh'sum : 0 ≤ hNext x₁ t₁ 1 + hNext x₂ t₂ 1 + hNext x₃ t₃ 1 := by
        have b1 := hh'_ge hv₁; have b2 := hh'_ge hv₂; have b3 := hh'_ge hv₃
        have hmul : κC * (x₁ + x₂ + x₃) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos κC_pos.le hxsum
        linarith only [b1, b2, b3, hmul]
      have hx'sum : xChildLow x₁ t₁ y₁ + xChildLow x₂ t₂ y₂ + xChildLow x₃ t₃ y₃ ≤ 0 := by
        have ht1 := (tNext_bounds x₁ t₁).1
        have ht2 := (tNext_bounds x₂ t₂).1
        have ht3 := (tNext_bounds x₃ t₃).1
        push_cast at hz'sum
        linarith only [hz'sum, ht1, ht2, ht3]
      have hq'_nonneg : ∀ (x t : ℝ), 0 ≤ qShift 1 (tNext x t) := by
        intro x t; unfold qShift
        have hg := gC_bounds.2; have ht := (tNext_bounds x t).1
        push_cast; nlinarith only [hg, ht]
      have hq'sum : 0 ≤ qShift 1 (tNext x₁ t₁) + qShift 1 (tNext x₂ t₂) + qShift 1 (tNext x₃ t₃) := by
        linarith only [hq'_nonneg x₁ t₁, hq'_nonneg x₂ t₂, hq'_nonneg x₃ t₃]
      -- Case 2 termwise surplus: `q_shift(1, t') + u(x', t') ≤ a * z'`!
      have hqu'_le : ∀ {x' t' : ℝ} {h' : ℝ}, validState x' t' 1 h' →
          qShift 1 t' + uFun x' t' ≤ aC * (x' + ((1 : ℤ) : ℝ) * t') := by
        intro x' t' h' hv'
        have hsurp := lemma1_surplus_real 1 x' t'
        have hBpos : (0 : ℝ) < BC := by unfold BC; norm_num
        have hge : 0 ≤ BC * t' * (((1 : ℤ) : ℝ) + 3 * x') := by
          rcases hv'.2.2.2 with (⟨ht0, _, _, _⟩ | ⟨htp, hxlo, _, _⟩)
          · rw [ht0]; simp
          · unfold loC at hxlo; push_cast
            exact mul_nonneg (mul_nonneg hBpos.le htp.le) (by linarith only [hxlo])
        linarith only [hsurp, hge]
      have hqu'sum : (qShift 1 (tNext x₁ t₁) + uFun (xChildLow x₁ t₁ y₁) (tNext x₁ t₁)) +
          (qShift 1 (tNext x₂ t₂) + uFun (xChildLow x₂ t₂ y₂) (tNext x₂ t₂)) +
          (qShift 1 (tNext x₃ t₃) + uFun (xChildLow x₃ t₃ y₃) (tNext x₃ t₃)) ≤ 0 := by
        have l1 := hqu'_le hv'₁
        have l2 := hqu'_le hv'₂
        have l3 := hqu'_le hv'₃
        have hsum_a : aC * (xChildLow x₁ t₁ y₁ + ((1 : ℤ) : ℝ) * tNext x₁ t₁) +
            aC * (xChildLow x₂ t₂ y₂ + ((1 : ℤ) : ℝ) * tNext x₂ t₂) +
            aC * (xChildLow x₃ t₃ y₃ + ((1 : ℤ) : ℝ) * tNext x₃ t₃) = 0 := by
          linear_combination aC * hz'sum
        linarith only [l1, l2, l3, hsum_a]
      exact lemma1_triple_sum_exclusion d _ _ _ _ _ _ _ _ _ _ _ _
        hv'₁ hv'₂ hv'₃ hz'sum hh'sum hx'sum hq'sum hqu'sum
        (tailVec X₁) hlow₁.2.2 (tailVec X₂) hlow₂.2.2 (tailVec X₃) hlow₃.2.2
        (fun j => hsum j.succ)

/-- **Lemma 2 (Midpoint Carry `m = -1` Exclusion):**
Three points `X, Y, Z ∈ inRowTower d x t σ h` (common valid state) with
`X + Z - 2 Y ∈ ℤ^{d+1}` CANNOT have head carry `X 0 + Z 0 - 2 Y 0 = -1`. -/
theorem lemma2_midpoint_carry_excluded {d : ℕ} {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h)
    {X Y Z : Fin (d + 1) → ℝ}
    (hX : X ∈ inRowTower d x t σ h) (hY : Y ∈ inRowTower d x t σ h) (hZ : Z ∈ inRowTower d x t σ h)
    (hAP : ∀ j : Fin (d + 1), ∃ e : ℤ, X j + Z j - 2 * Y j = (e : ℝ))
    (hcarry : X 0 + Z 0 - 2 * Y 0 = -1) : False := by
  cases d with
  | zero =>
    rcases hX with ⟨aX, bX⟩; rcases hY with ⟨aY, bY⟩; rcases hZ with ⟨aZ, bZ⟩
    linarith
  | succ d' =>
    set p := pFun x t h
    set u := uFun x t
    set q := qShift σ t
    set wX := X 0 - 1 / 10
    set wY := Y 0 - 1 / 10
    set wZ := Z 0 - 1 / 10
    set yX := wX - q
    set yY := wY - q
    set yZ := wZ - q
    have hy_carry : yX + yZ = 2 * yY - 1 := by dsimp only [yX, yY, yZ, wX, wY, wZ]; linarith
    have hbounds : ∀ {P : Fin (d' + 2) → ℝ}, P ∈ inRowTower (d' + 1) x t σ h →
        p < P 0 - 1 / 10 - q ∧ P 0 - 1 / 10 - q < 3 / 4 + p := by
      intro P hP
      rcases hP with (⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩)
      · exact ⟨h1, by linarith [lt_of_lt_of_le h2 (min_le_left _ _)]⟩
      · exact ⟨by linarith, lt_of_lt_of_le h2 (min_le_left _ _)⟩
    have bX : p < yX ∧ yX < 3 / 4 + p := hbounds hX
    have bY : p < yY ∧ yY < 3 / 4 + p := hbounds hY
    have bZ : p < yZ ∧ yZ < 3 / 4 + p := hbounds hZ
    -- Carry `yX + yZ = 2 yY - 1` forces `Y` high and `X, Z` low!
    have hyY_hi : 1 / 2 + p < yY := by linarith
    have hyX_lo : yX < 1 / 2 + p := by linarith
    have hyZ_lo : yZ < 1 / 2 + p := by linarith
    have hX_low : p < yX ∧ yX < min (1 / 2 + p) (1 / 2 + u) ∧
        tailVec X ∈ inRowTower d' (xChildLow x t yX) (tNext x t) 1 (hNext x t 1) := by
      rcases hX with hL | ⟨hH, _, _, _⟩
      · exact hL
      · exfalso; change 1 / 2 + p < yX at hH; linarith
    have hZ_low : p < yZ ∧ yZ < min (1 / 2 + p) (1 / 2 + u) ∧
        tailVec Z ∈ inRowTower d' (xChildLow x t yZ) (tNext x t) 1 (hNext x t 1) := by
      rcases hZ with hL | ⟨hH, _, _, _⟩
      · exact hL
      · exfalso; change 1 / 2 + p < yZ at hH; linarith
    have hY_high : 1 / 2 + p < yY ∧ yY < min (3 / 4 + p) (1 / 2 + u) ∧
        (∀ j, (0 : ℝ) ≤ tailVec Y j ∧ tailVec Y j < 1) ∧
        reflTail (tailVec Y) ∈ inRowTower d' (xChildHigh x t yY) (tNext x t) (-2) (hNext x t (-2)) := by
      rcases hY with ⟨_, hL, _⟩ | hH
      · exfalso; change yY < min (1 / 2 + p) (1 / 2 + u) at hL; linarith [lt_of_lt_of_le hL (min_le_left _ _)]
      · exact hH
    -- Check Case 1 invariants for `(X', Z', Y')` with equal `t' = tNext x t` and `σ' = (1, 1, -2)`!
    have hvX' := validState_child_low hv hX_low.1 hX_low.2.1
    have hvZ' := validState_child_low hv hZ_low.1 hZ_low.2.1
    have hvY' := validState_child_high hv hY_high.1 hY_high.2.1
    have hx'sum : xChildLow x t yX + xChildLow x t yZ + xChildHigh x t yY = 0 := by
      unfold xChildLow xChildHigh; linarith
    have hz'sum : (xChildLow x t yX + ((1 : ℤ) : ℝ) * tNext x t) +
        (xChildLow x t yZ + ((1 : ℤ) : ℝ) * tNext x t) +
        (xChildHigh x t yY + ((-2 : ℤ) : ℝ) * tNext x t) = 0 := by
      push_cast; linarith
    have hh'sum : 0 ≤ hNext x t 1 + hNext x t 1 + hNext x t (-2) := by
      unfold hNext
      split_ifs
      · push_cast; linarith
      · norm_num
    have hq'sum : 0 ≤ qShift 1 (tNext x t) + qShift 1 (tNext x t) + qShift (-2) (tNext x t) := by
      unfold qShift; push_cast; linarith
    have hqu'sum : (qShift 1 (tNext x t) + uFun (xChildLow x t yX) (tNext x t)) +
        (qShift 1 (tNext x t) + uFun (xChildLow x t yZ) (tNext x t)) +
        (qShift (-2) (tNext x t) + uFun (xChildHigh x t yY) (tNext x t)) ≤ 0 := by
      have s1 := lemma1_surplus_real 1 (xChildLow x t yX) (tNext x t)
      have s2 := lemma1_surplus_real 1 (xChildLow x t yZ) (tNext x t)
      have s3 := lemma1_surplus_real (-2) (xChildHigh x t yY) (tNext x t)
      have hS : BC * tNext x t * (((1 : ℤ) : ℝ) + 3 * xChildLow x t yX) +
          BC * tNext x t * (((1 : ℤ) : ℝ) + 3 * xChildLow x t yZ) +
          BC * tNext x t * (((-2 : ℤ) : ℝ) + 3 * xChildHigh x t yY) = 0 := by
        push_cast; linear_combination 3 * BC * tNext x t * hx'sum
      have heq0 : (qShift 1 (tNext x t) + uFun (xChildLow x t yX) (tNext x t)) +
          (qShift 1 (tNext x t) + uFun (xChildLow x t yZ) (tNext x t)) +
          (qShift (-2) (tNext x t) + uFun (xChildHigh x t yY) (tNext x t)) = 0 := by
        linear_combination aC * hz'sum - (s1 + s2 + s3) / 2 - hS / 2
      linarith only [heq0]
    -- Tail triple sum `tail X + tail Z + reflTail (tail Y) ≡ 4/5 (mod ℤ^{d'+1})`!
    have htail_sum : ∀ j : Fin (d' + 1),
        ∃ m : ℤ, tailVec X j + tailVec Z j + reflTail (tailVec Y) j - 4 / 5 = (m : ℝ) := by
      intro j
      obtain ⟨e, he⟩ := hAP j.succ
      refine ⟨e - ⌊4 / 5 - 2 * tailVec Y j⌋, ?_⟩
      change tailVec X j + tailVec Z j + Int.fract (4 / 5 - 2 * tailVec Y j) - 4 / 5 = _
      rw [Int.fract]; push_cast
      have : tailVec X j + tailVec Z j - 2 * tailVec Y j = (e : ℝ) := he
      linarith
    exact lemma1_triple_sum_exclusion d' _ _ _ _ _ _ _ _ _ _ _ _
      hvX' hvZ' hvY' hz'sum hh'sum hx'sum.le hq'sum hqu'sum
      (tailVec X) hX_low.2.2 (tailVec Z) hZ_low.2.2 (reflTail (tailVec Y)) hY_high.2.2.2 htail_sum

/-- **Lemma 3 (Height-Gap Positivity on Carry `m = +1`):**
If `wX + wZ - 2 wY = 1` and `wY > -1/100`, then `wX^2 + wZ^2 - 2 wY^2 > 48/100`. -/
theorem lemma3_height_gap {wX wY wZ : ℝ} (hcarry : wX + wZ - 2 * wY = 1) (hwY : -(1 : ℝ) / 100 < wY) :
    (48 : ℝ) / 100 < wX ^ 2 + wZ ^ 2 - 2 * wY ^ 2 := by
  have hid : 2 * (wX ^ 2 + wZ ^ 2 - 2 * wY ^ 2) = (wX - wZ) ^ 2 + 4 * wY + 1 := by
    linear_combination (wX + wZ + 2 * wY + 1) * hcarry
  have hsq : 0 ≤ (wX - wZ) ^ 2 := sq_nonneg _
  linarith

/-! ### Closedness and Compactness of `inClosedTrimTower` -/

/-- On any `u` whose `reflCoord u ∈ [δ, 1 - δ]` (`0 < δ ≤ 1/2`), `reflCoord` is continuous at `u`! -/
lemma continuousAt_reflCoord_of_mem_Icc {u δ : ℝ} (hδ : 0 < δ)
    (h1 : δ ≤ reflCoord u) (h2 : reflCoord u ≤ 1 - δ) :
    ContinuousAt reflCoord u := by
  unfold reflCoord
  set v := 4 / 5 - 2 * u
  have hnotint : ∀ n : ℤ, v ≠ (n : ℝ) := by
    intro n hn
    have h0 : Int.fract v = 0 := by rw [hn]; exact Int.fract_intCast n
    have h1' : δ ≤ Int.fract v := h1
    linarith
  have hcont_f : ContinuousAt Int.fract v := by
    have hfl : ContinuousAt (fun x : ℝ => (⌊x⌋ : ℝ)) v := by
      have hfloor_loc : ∀ᶠ x in nhds v, ⌊x⌋ = ⌊v⌋ := by
        have hlt1 : (⌊v⌋ : ℝ) < v := lt_of_le_of_ne (Int.floor_le v) (Ne.symm (hnotint ⌊v⌋))
        have hlt2 : v < (⌊v⌋ : ℝ) + 1 := Int.lt_floor_add_one v
        filter_upwards [Ioo_mem_nhds hlt1 hlt2] with x hx
        exact Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
      exact (continuousAt_const (y := (⌊v⌋ : ℝ))).congr (hfloor_loc.mono fun x hx => by simp [hx])
    have heq : Int.fract = fun x : ℝ => x - (⌊x⌋ : ℝ) := by funext x; rfl
    rw [heq]
    exact continuousAt_id.sub hfl
  have hlin : ContinuousAt (fun x : ℝ => 4 / 5 - 2 * x) u :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  exact ContinuousAt.comp (g := Int.fract) (f := fun x : ℝ => 4 / 5 - 2 * x) hcont_f hlin

lemma continuous_bFun : Continuous bFun := by
  unfold bFun; fun_prop

lemma continuous_qShift (σ : ℤ) : Continuous (qShift σ) := by
  unfold qShift; fun_prop

lemma continuous_uFun : Continuous (fun p : ℝ × ℝ => uFun p.1 p.2) := by
  unfold uFun bFun; fun_prop

lemma continuous_tNext : Continuous (fun p : ℝ × ℝ => tNext p.1 p.2) := by
  unfold tNext bFun; fun_prop

lemma continuous_pFun : Continuous (fun p : ℝ × ℝ × ℝ => pFun p.1 p.2.1 p.2.2) := by
  unfold pFun uFun tNext bFun; fun_prop

/-- If `u_n → u` and `∀ n, δ ≤ reflCoord (u_n) ≤ 1 - δ` (`0 < δ`), then `reflCoord (u_n) → reflCoord u`. -/
lemma tendsto_reflCoord_of_mem_Icc {u : ℕ → ℝ} {u₀ δ : ℝ} (hδ : 0 < δ)
    (ht : Filter.Tendsto u Filter.atTop (nhds u₀))
    (hb : ∀ n, δ ≤ reflCoord (u n) ∧ reflCoord (u n) ≤ 1 - δ) :
    Filter.Tendsto (fun n => reflCoord (u n)) Filter.atTop (nhds (reflCoord u₀)) := by
  have hnotint : ∀ k : ℤ, 4 / 5 - 2 * u₀ ≠ (k : ℝ) := by
    intro k hk
    have hvt : Filter.Tendsto (fun n => 4 / 5 - 2 * u n) Filter.atTop (nhds (k : ℝ)) := by
      rw [← hk]
      exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvt (δ / 2) (by linarith)
    have hn : |(4 / 5 - 2 * u N) - (k : ℝ)| < δ / 2 := by
      rw [← Real.dist_eq]; exact hN N (le_refl N)
    have hbn := hb N
    have hab := abs_lt.mp hn
    by_cases hge : (k : ℝ) ≤ 4 / 5 - 2 * u N
    · have hfl : ⌊4 / 5 - 2 * u N⌋ = k := by
        apply Int.floor_eq_iff.mpr
        refine ⟨hge, ?_⟩
        have hδ1 : δ ≤ 1 := by linarith [hbn.1, hbn.2]
        linarith
      have hfr : reflCoord (u N) = (4 / 5 - 2 * u N) - (k : ℝ) := by
        unfold reflCoord; rw [Int.fract, hfl]
      linarith
    · have hlt : 4 / 5 - 2 * u N < (k : ℝ) := not_le.mp hge
      have hfl : ⌊4 / 5 - 2 * u N⌋ = k - 1 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        have hδ1 : δ ≤ 1 := by linarith [hbn.1, hbn.2]
        constructor <;> linarith
      have hfr : reflCoord (u N) = (4 / 5 - 2 * u N) - ((k - 1 : ℤ) : ℝ) := by
        unfold reflCoord; rw [Int.fract, hfl]
      push_cast at hfr
      linarith
  have hcont : ContinuousAt reflCoord u₀ := by
    unfold reflCoord
    set v := 4 / 5 - 2 * u₀
    have hcont_f : ContinuousAt Int.fract v := by
      have hfl : ContinuousAt (fun x : ℝ => (⌊x⌋ : ℝ)) v := by
        have hfloor_loc : ∀ᶠ x in nhds v, ⌊x⌋ = ⌊v⌋ := by
          have hlt1 : (⌊v⌋ : ℝ) < v := lt_of_le_of_ne (Int.floor_le v) (Ne.symm (hnotint ⌊v⌋))
          have hlt2 : v < (⌊v⌋ : ℝ) + 1 := Int.lt_floor_add_one v
          filter_upwards [Ioo_mem_nhds hlt1 hlt2] with x hx
          exact Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
        exact (continuousAt_const (y := (⌊v⌋ : ℝ))).congr (hfloor_loc.mono fun x hx => by simp [hx])
      have heq : Int.fract = fun x : ℝ => x - (⌊x⌋ : ℝ) := by funext x; rfl
      rw [heq]
      exact continuousAt_id.sub hfl
    have hlin : ContinuousAt (fun x : ℝ => 4 / 5 - 2 * x) u₀ :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    exact ContinuousAt.comp (g := Int.fract) (f := fun x : ℝ => 4 / 5 - 2 * x) hcont_f hlin
  exact hcont.tendsto.comp ht

lemma isClosed_validStateClosed (σ : ℤ) :
    IsClosed {q : ℝ × ℝ × ℝ | validStateClosed q.1 q.2.1 σ q.2.2} := by
  by_cases hσ : isValidSigma σ
  · have heq : {q : ℝ × ℝ × ℝ | validStateClosed q.1 q.2.1 σ q.2.2} =
        {q | 0 ≤ q.2.1} ∩ {q | q.2.1 ≤ TC} ∩ {q | LC ≤ q.1} ∩ {q | q.1 ≤ RC} ∩
          {q | -κC ≤ q.2.2} ∩ {q | q.2.2 ≤ κC} := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, validStateClosed, abs_le]
      tauto
    rw [heq]
    have hx : Continuous (fun q : ℝ × ℝ × ℝ => q.1) := continuous_fst
    have ht : Continuous (fun q : ℝ × ℝ × ℝ => q.2.1) := continuous_fst.comp continuous_snd
    have hh : Continuous (fun q : ℝ × ℝ × ℝ => q.2.2) := continuous_snd.comp continuous_snd
    exact (((((isClosed_le continuous_const ht).inter (isClosed_le ht continuous_const)).inter
      (isClosed_le continuous_const hx)).inter (isClosed_le hx continuous_const)).inter
      (isClosed_le continuous_const hh)).inter (isClosed_le hh continuous_const)
  · have heq : {q : ℝ × ℝ × ℝ | validStateClosed q.1 q.2.1 σ q.2.2} = ∅ := by
      ext q; simp [validStateClosed, hσ]
    rw [heq]; exact isClosed_empty

/-- Joint closedness of `{(x, t, h, X) | validStateClosed x t σ h ∧ X ∈ inClosedTrimTower d δ x t σ h}`. -/
lemma isClosed_inClosedTrimTower_joint :
    ∀ (d : ℕ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 20 → ∀ (σ : ℤ),
      IsClosed {p : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) |
        validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧
        p.2 ∈ inClosedTrimTower d δ p.1.1 p.1.2.1 σ p.1.2.2}
  | 0, δ, _, _, σ => by
      have hvs : IsClosed {p : (ℝ × ℝ × ℝ) × (Fin 1 → ℝ) | validStateClosed p.1.1 p.1.2.1 σ p.1.2.2} :=
        (isClosed_validStateClosed σ).preimage continuous_fst
      have hc : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin 1 → ℝ) => p.2 0 - 1 / 10) :=
        ((continuous_apply 0).comp continuous_snd).sub continuous_const
      exact hvs.inter ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
  | d + 1, δ, hδ, hδu, σ => by
      have ih1 := isClosed_inClosedTrimTower_joint d hδ hδu 1
      have ih2 := isClosed_inClosedTrimTower_joint d hδ hδu (-2)
      have hvs : IsClosed {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
          validStateClosed p.1.1 p.1.2.1 σ p.1.2.2} :=
        (isClosed_validStateClosed σ).preimage continuous_fst
      have h_bx : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => bFun p.1.2.1 * p.1.1) :=
        (continuous_bFun.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).mul
          (continuous_fst.comp continuous_fst)
      have h_y : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          p.2 0 - 1 / 10 - qShift σ p.1.2.1) :=
        (((continuous_apply 0).comp continuous_snd).sub continuous_const).sub
          ((continuous_qShift σ).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      have h_p : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          pFun p.1.1 p.1.2.1 p.1.2.2) :=
        continuous_pFun.comp continuous_fst
      have h_u : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => uFun p.1.1 p.1.2.1) :=
        continuous_uFun.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      have h_t' : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tNext p.1.1 p.1.2.1) :=
        continuous_tNext.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      have h_tail : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tailVec p.2) :=
        continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd
      have h_xL : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1)) := by
        unfold xChildLow
        exact (((continuous_const.mul (continuous_fst.comp continuous_fst)).add
          (continuous_const.mul h_y)).sub continuous_const).sub h_t'
      have h_xH : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1)) := by
        unfold xChildHigh
        exact (((continuous_const.mul (continuous_fst.comp continuous_fst)).add continuous_const).sub
          (continuous_const.mul h_y)).add (continuous_const.mul h_t')
      have h_hL_ord : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => -(κC * p.1.1)) :=
        (continuous_const.mul (continuous_fst.comp continuous_fst)).neg
      have h_hH_ord : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => 2 * κC * p.1.1) :=
        continuous_const.mul (continuous_fst.comp continuous_fst)
      have h_zero : Continuous (fun _ : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => (0 : ℝ)) := continuous_const
      -- Helper for a single (ord/mark) × (low) branch
      have mkLow : ∀ (bxPred : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) → Prop)
          (hmap : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) → ℝ),
          IsClosed {p | bxPred p} → Continuous hmap →
          IsClosed {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
            validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧ bxPred p ∧
            pFun p.1.1 p.1.2.1 p.1.2.2 + δ ≤ p.2 0 - 1 / 10 - qShift σ p.1.2.1 ∧
            p.2 0 - 1 / 10 - qShift σ p.1.2.1 ≤
              min (1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2) (1 / 2 + uFun p.1.1 p.1.2.1) - δ ∧
            validStateClosed (xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
              (tNext p.1.1 p.1.2.1) 1 (hmap p) ∧
            tailVec p.2 ∈ inClosedTrimTower d δ
              (xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
              (tNext p.1.1 p.1.2.1) 1 (hmap p)} := by
        intro bxPred hmap hbxC hhmap
        have hc1 : IsClosed {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
            pFun p.1.1 p.1.2.1 p.1.2.2 + δ ≤ p.2 0 - 1 / 10 - qShift σ p.1.2.1} :=
          isClosed_le (h_p.add continuous_const) h_y
        have hc2 : IsClosed {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
            p.2 0 - 1 / 10 - qShift σ p.1.2.1 ≤
              min (1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2) (1 / 2 + uFun p.1.1 p.1.2.1) - δ} :=
          isClosed_le h_y (((continuous_const.add h_p).min (continuous_const.add h_u)).sub continuous_const)
        have hmap_full : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
            ((xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1),
              (tNext p.1.1 p.1.2.1, hmap p)), tailVec p.2)) :=
          (h_xL.prodMk (h_t'.prodMk hhmap)).prodMk h_tail
        exact hvs.inter (hbxC.inter (hc1.inter (hc2.inter (ih1.preimage hmap_full))))
      -- Helper for a single (ord/mark) × (high) branch via sequential closedness
      have mkHigh : ∀ (bxPred : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) → Prop)
          (hmap : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) → ℝ),
          IsClosed {p | bxPred p} → Continuous hmap →
          IsClosed {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
            validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧ bxPred p ∧
            1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2 + δ ≤ p.2 0 - 1 / 10 - qShift σ p.1.2.1 ∧
            p.2 0 - 1 / 10 - qShift σ p.1.2.1 ≤
              min (3 / 4 + pFun p.1.1 p.1.2.1 p.1.2.2) (1 / 2 + uFun p.1.1 p.1.2.1) - δ ∧
            (∀ j, δ ≤ tailVec p.2 j ∧ tailVec p.2 j ≤ 1 - δ) ∧
            validStateClosed (xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
              (tNext p.1.1 p.1.2.1) (-2) (hmap p) ∧
            reflTail (tailVec p.2) ∈ inClosedTrimTower d δ
              (xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
              (tNext p.1.1 p.1.2.1) (-2) (hmap p)} := by
        intro bxPred hmap hbxC hhmap
        rw [← isSeqClosed_iff_isClosed]
        intro s p hs htend
        have hp_vs : validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 :=
          hvs.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => (hs n).1)
        have hp_bx : bxPred p :=
          hbxC.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => (hs n).2.1)
        have hp_y1 : 1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2 + δ ≤ p.2 0 - 1 / 10 - qShift σ p.1.2.1 :=
          le_of_tendsto_of_tendsto
            (((continuous_const.add h_p).add continuous_const).continuousAt.tendsto.comp htend)
            (h_y.continuousAt.tendsto.comp htend)
            (Filter.Eventually.of_forall fun n => (hs n).2.2.1)
        have hp_y2 : p.2 0 - 1 / 10 - qShift σ p.1.2.1 ≤
            min (3 / 4 + pFun p.1.1 p.1.2.1 p.1.2.2) (1 / 2 + uFun p.1.1 p.1.2.1) - δ :=
          le_of_tendsto_of_tendsto
            (h_y.continuousAt.tendsto.comp htend)
            ((((continuous_const.add h_p).min (continuous_const.add h_u)).sub continuous_const).continuousAt.tendsto.comp htend)
            (Filter.Eventually.of_forall fun n => (hs n).2.2.2.1)
        have hp_box : ∀ j, δ ≤ tailVec p.2 j ∧ tailVec p.2 j ≤ 1 - δ := by
          intro j
          have hj_t : Filter.Tendsto (fun n => tailVec (s n).2 j) Filter.atTop (nhds (tailVec p.2 j)) :=
            ((continuous_apply j).comp h_tail).continuousAt.tendsto.comp htend
          exact ⟨ge_of_tendsto hj_t (Filter.Eventually.of_forall fun n => ((hs n).2.2.2.2.1 j).1),
                 le_of_tendsto hj_t (Filter.Eventually.of_forall fun n => ((hs n).2.2.2.2.1 j).2)⟩
        have ht_refl : Filter.Tendsto (fun n => reflTail (tailVec (s n).2)) Filter.atTop
            (nhds (reflTail (tailVec p.2))) := by
          rw [tendsto_pi_nhds]
          intro j
          have hj_t : Filter.Tendsto (fun n => tailVec (s n).2 j) Filter.atTop (nhds (tailVec p.2 j)) :=
            ((continuous_apply j).comp h_tail).continuousAt.tendsto.comp htend
          have hbj : ∀ n, δ ≤ reflCoord (tailVec (s n).2 j) ∧ reflCoord (tailVec (s n).2 j) ≤ 1 - δ := by
            intro n
            exact inClosedTrimTower_subset_box_closed d hδ hδu _ _ (-2) _
              (hs n).2.2.2.2.2.1 _ (hs n).2.2.2.2.2.2 j
          exact tendsto_reflCoord_of_mem_Icc hδ hj_t hbj
        have ht_child : Filter.Tendsto (fun n =>
            ((xChildHigh (s n).1.1 (s n).1.2.1 ((s n).2 0 - 1 / 10 - qShift σ (s n).1.2.1),
              (tNext (s n).1.1 (s n).1.2.1, hmap (s n))), reflTail (tailVec (s n).2)))
            Filter.atTop
            (nhds ((xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1),
              (tNext p.1.1 p.1.2.1, hmap p)), reflTail (tailVec p.2))) :=
          (((h_xH.continuousAt.tendsto.comp htend).prodMk_nhds
            ((h_t'.continuousAt.tendsto.comp htend).prodMk_nhds
              (hhmap.continuousAt.tendsto.comp htend))).prodMk_nhds ht_refl)
        have hlim := ih2.mem_of_tendsto ht_child (Filter.Eventually.of_forall fun n =>
          ⟨(hs n).2.2.2.2.2.1, (hs n).2.2.2.2.2.2⟩)
        exact ⟨hp_vs, hp_bx, hp_y1, hp_y2, hp_box, hlim.1, hlim.2⟩
      have hbx_le : IsClosed {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) | bFun p.1.2.1 * p.1.1 ≤ 1 / 2 - δ} :=
        isClosed_le h_bx continuous_const
      have hbx_ge : IsClosed {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) | 1 / 2 + δ ≤ bFun p.1.2.1 * p.1.1} :=
        isClosed_le continuous_const h_bx
      have hS1 := mkLow _ _ hbx_le h_hL_ord
      have hS2 := mkLow _ _ hbx_ge h_zero
      have hS3 := mkHigh _ _ hbx_le h_hH_ord
      have hS4 := mkHigh _ _ hbx_ge h_zero
      have hunion : {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
            validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧
            p.2 ∈ inClosedTrimTower (d + 1) δ p.1.1 p.1.2.1 σ p.1.2.2} =
          ({p | validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧ bFun p.1.2.1 * p.1.1 ≤ 1 / 2 - δ ∧
              pFun p.1.1 p.1.2.1 p.1.2.2 + δ ≤ p.2 0 - 1 / 10 - qShift σ p.1.2.1 ∧
              p.2 0 - 1 / 10 - qShift σ p.1.2.1 ≤
                min (1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2) (1 / 2 + uFun p.1.1 p.1.2.1) - δ ∧
              validStateClosed (xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
                (tNext p.1.1 p.1.2.1) 1 (-(κC * p.1.1)) ∧
              tailVec p.2 ∈ inClosedTrimTower d δ
                (xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
                (tNext p.1.1 p.1.2.1) 1 (-(κC * p.1.1))} ∪
           {p | validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧ 1 / 2 + δ ≤ bFun p.1.2.1 * p.1.1 ∧
              pFun p.1.1 p.1.2.1 p.1.2.2 + δ ≤ p.2 0 - 1 / 10 - qShift σ p.1.2.1 ∧
              p.2 0 - 1 / 10 - qShift σ p.1.2.1 ≤
                min (1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2) (1 / 2 + uFun p.1.1 p.1.2.1) - δ ∧
              validStateClosed (xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
                (tNext p.1.1 p.1.2.1) 1 0 ∧
              tailVec p.2 ∈ inClosedTrimTower d δ
                (xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
                (tNext p.1.1 p.1.2.1) 1 0}) ∪
          ({p | validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧ bFun p.1.2.1 * p.1.1 ≤ 1 / 2 - δ ∧
              1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2 + δ ≤ p.2 0 - 1 / 10 - qShift σ p.1.2.1 ∧
              p.2 0 - 1 / 10 - qShift σ p.1.2.1 ≤
                min (3 / 4 + pFun p.1.1 p.1.2.1 p.1.2.2) (1 / 2 + uFun p.1.1 p.1.2.1) - δ ∧
              (∀ j, δ ≤ tailVec p.2 j ∧ tailVec p.2 j ≤ 1 - δ) ∧
              validStateClosed (xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
                (tNext p.1.1 p.1.2.1) (-2) (2 * κC * p.1.1) ∧
              reflTail (tailVec p.2) ∈ inClosedTrimTower d δ
                (xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
                (tNext p.1.1 p.1.2.1) (-2) (2 * κC * p.1.1)} ∪
           {p | validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧ 1 / 2 + δ ≤ bFun p.1.2.1 * p.1.1 ∧
              1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2 + δ ≤ p.2 0 - 1 / 10 - qShift σ p.1.2.1 ∧
              p.2 0 - 1 / 10 - qShift σ p.1.2.1 ≤
                min (3 / 4 + pFun p.1.1 p.1.2.1 p.1.2.2) (1 / 2 + uFun p.1.1 p.1.2.1) - δ ∧
              (∀ j, δ ≤ tailVec p.2 j ∧ tailVec p.2 j ≤ 1 - δ) ∧
              validStateClosed (xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
                (tNext p.1.1 p.1.2.1) (-2) 0 ∧
              reflTail (tailVec p.2) ∈ inClosedTrimTower d δ
                (xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
                (tNext p.1.1 p.1.2.1) (-2) 0}) := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_union]
        have h_ord_1 : bFun p.1.2.1 * p.1.1 ≤ 1 / 2 - δ → hNext p.1.1 p.1.2.1 1 = -(κC * p.1.1) := by
          intro hle; unfold hNext
          rw [if_pos (tNext_eq_zero_iff.mpr (by linarith))]; push_cast; ring
        have h_ord_2 : bFun p.1.2.1 * p.1.1 ≤ 1 / 2 - δ → hNext p.1.1 p.1.2.1 (-2) = 2 * κC * p.1.1 := by
          intro hle; unfold hNext
          rw [if_pos (tNext_eq_zero_iff.mpr (by linarith))]; push_cast; ring
        have h_mk : ∀ σ', 1 / 2 + δ ≤ bFun p.1.2.1 * p.1.1 → hNext p.1.1 p.1.2.1 σ' = 0 := by
          intro σ' hge; unfold hNext
          have hne : tNext p.1.1 p.1.2.1 ≠ 0 := by
            intro h0; have := tNext_eq_zero_iff.mp h0; linarith
          rw [if_neg hne]
        constructor
        · rintro ⟨hvp, hbx, (⟨hy1, hy2, htail⟩ | ⟨hy1, hy2, hbox, htail⟩)⟩
          · have hv' := (validState_child_low_closed (y := p.2 0 - 1 / 10 - qShift σ p.1.2.1)
              hvp (by linarith) (by linarith)).toClosed
            rcases hbx with hle | hge
            · left; left
              have hh := h_ord_1 hle
              rw [hh] at hv' htail
              exact ⟨hvp, hle, hy1, hy2, hv', htail⟩
            · left; right
              have hh := h_mk 1 hge
              rw [hh] at hv' htail
              exact ⟨hvp, hge, hy1, hy2, hv', htail⟩
          · have hv' := (validState_child_high_closed (y := p.2 0 - 1 / 10 - qShift σ p.1.2.1)
              hvp (by linarith) (by linarith)).toClosed
            rcases hbx with hle | hge
            · right; left
              have hh := h_ord_2 hle
              rw [hh] at hv' htail
              exact ⟨hvp, hle, hy1, hy2, hbox, hv', htail⟩
            · right; right
              have hh := h_mk (-2) hge
              rw [hh] at hv' htail
              exact ⟨hvp, hge, hy1, hy2, hbox, hv', htail⟩
        · rintro ((⟨hvp, hle, hy1, hy2, _, htail⟩ | ⟨hvp, hge, hy1, hy2, _, htail⟩) |
                  (⟨hvp, hle, hy1, hy2, hbox, _, htail⟩ | ⟨hvp, hge, hy1, hy2, hbox, _, htail⟩))
          · refine ⟨hvp, Or.inl hle, Or.inl ⟨hy1, hy2, ?_⟩⟩
            rwa [h_ord_1 hle]
          · refine ⟨hvp, Or.inr hge, Or.inl ⟨hy1, hy2, ?_⟩⟩
            rwa [h_mk 1 hge]
          · refine ⟨hvp, Or.inl hle, Or.inr ⟨hy1, hy2, hbox, ?_⟩⟩
            rwa [h_ord_2 hle]
          · refine ⟨hvp, Or.inr hge, Or.inr ⟨hy1, hy2, hbox, ?_⟩⟩
            rwa [h_mk (-2) hge]
      rw [hunion]
      exact (hS1.union hS2).union (hS3.union hS4)

/-- Compactness of `inClosedTrimTower d δ x t σ h` for any valid state and `0 < δ ≤ 1/20`. -/
theorem isCompact_inClosedTrimTower {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδu : δ ≤ 1 / 20)
    {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) :
    IsCompact (inClosedTrimTower d δ x t σ h) := by
  have hcl : IsClosed (inClosedTrimTower d δ x t σ h) := by
    have hslice : inClosedTrimTower d δ x t σ h =
        (fun X : Fin (d + 1) → ℝ => ((x, (t, h)), X)) ⁻¹'
          {p : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) |
            validStateClosed p.1.1 p.1.2.1 σ p.1.2.2 ∧
            p.2 ∈ inClosedTrimTower d δ p.1.1 p.1.2.1 σ p.1.2.2} := by
      ext X; simp [hv.toClosed]
    rw [hslice]
    exact (isClosed_inClosedTrimTower_joint d hδ hδu σ).preimage
      (continuous_const.prodMk continuous_id)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (d + 1) => Set.Icc δ (1 - δ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset hcl (fun X hX j _ => inClosedTrimTower_subset_box hδ hδu hv hX j)

/-! ### Effective Lifted Coordinates and Compactness Proof of `IsLatticeBlock (2 ^ d)` -/

/-- Effective lifted tower coordinates `w_k(X)` along the recursive branch of `X` from `(x, t, σ, h)`. -/
noncomputable def effCoord : ∀ (d : ℕ), ℝ → ℝ → ℤ → ℝ → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ
  | 0, _, _, _, _, X => fun _ => X 0 - 1 / 10
  | d + 1, x, t, σ, h, X =>
      let w0 := X 0 - 1 / 10
      let y := w0 - qShift σ t
      let p := pFun x t h
      let t' := tNext x t
      Fin.cons w0
        (if y < 1 / 2 + p then
          effCoord d (xChildLow x t y) t' 1 (hNext x t 1) (tailVec X)
         else
          effCoord d (xChildHigh x t y) t' (-2) (hNext x t (-2)) (reflTail (tailVec X)))

/-- Branch choice sequence (`true` = low branch, `false` = high branch) at steps `0 .. d - 1`. -/
noncomputable def effBranch : ∀ (d : ℕ), ℝ → ℝ → ℤ → ℝ → (Fin (d + 1) → ℝ) → Fin d → Bool
  | 0, _, _, _, _, _ => Fin.elim0
  | d + 1, x, t, σ, h, X =>
      let y := X 0 - 1 / 10 - qShift σ t
      let p := pFun x t h
      let t' := tNext x t
      Fin.cons (decide (y < 1 / 2 + p))
        (if y < 1 / 2 + p then
          effBranch d (xChildLow x t y) t' 1 (hNext x t 1) (tailVec X)
         else
          effBranch d (xChildHigh x t y) t' (-2) (hNext x t (-2)) (reflTail (tailVec X)))

/-- Cast a tail vector across an equality of lengths `n₁ = n₂`. -/
def castTail {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : Fin (n₁ + 1) → ℝ) : Fin (n₂ + 1) → ℝ :=
  h ▸ v

lemma castTail_apply_zero {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : Fin (n₁ + 1) → ℝ) :
    castTail h v 0 = v 0 := by subst h; rfl

/-- State `(x_k, t_k, σ_k, h_k)` and remaining tail vector at depth `k ≤ d`. -/
noncomputable def effStep :
    ∀ {d : ℕ} (k : Fin (d + 1)), ℝ → ℝ → ℤ → ℝ → (Fin (d + 1) → ℝ) →
      (ℝ × ℝ × ℤ × ℝ) × (Fin ((d - k.val) + 1) → ℝ)
  | _, ⟨0, _⟩, x, t, σ, h, X => ((x, t, σ, h), X)
  | d + 1, ⟨k + 1, hk⟩, x, t, σ, h, X =>
      let y := X 0 - 1 / 10 - qShift σ t
      let p := pFun x t h
      let t' := tNext x t
      let r :=
        if y < 1 / 2 + p then
          effStep (d := d) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
            (xChildLow x t y) t' 1 (hNext x t 1) (tailVec X)
        else
          effStep (d := d) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
            (xChildHigh x t y) t' (-2) (hNext x t (-2)) (reflTail (tailVec X))
      (r.1, castTail (Nat.succ_sub_succ_eq_sub d k).symm r.2)

/-- `effStep k` preserves `validState` and `inClosedTrimTower`, and its head coordinate minus `1/10` is `effCoord k`. -/
lemma effStep_spec :
    ∀ {d : ℕ} (k : Fin (d + 1)) {δ : ℝ}, 0 < δ →
      ∀ (x t : ℝ) (σ : ℤ) (h : ℝ) (X : Fin (d + 1) → ℝ),
        validState x t σ h → X ∈ inClosedTrimTower d δ x t σ h →
        let r := effStep k x t σ h X
        validState r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 ∧
        r.2 ∈ inClosedTrimTower (d - k.val) δ r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 ∧
        effCoord d x t σ h X k = r.2 0 - 1 / 10
  | 0, ⟨0, _⟩, _, _, x, t, σ, h, X, hv, hX => by
      exact ⟨hv, hX, rfl⟩
  | d + 1, ⟨0, _⟩, _, _, x, t, σ, h, X, hv, hX => by
      exact ⟨hv, hX, rfl⟩
  | d + 1, ⟨k + 1, hk⟩, δ, hδ, x, t, σ, h, X, hv, hX => by
      have hsucc : (⟨k + 1, hk⟩ : Fin (d + 2)) = Fin.succ ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := rfl
      have hcast_in : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) {x' t' : ℝ} {σ' : ℤ} {h' : ℝ} {v : Fin (n₁ + 1) → ℝ},
          v ∈ inClosedTrimTower n₁ δ x' t' σ' h' →
          castTail he v ∈ inClosedTrimTower n₂ δ x' t' σ' h' := by
        intro _ _ he _ _ _ _ _ hv'; subst he; exact hv'
      rcases hX.2 with (⟨h1, h2, htail⟩ | ⟨h1, h2, _, htail⟩)
      · have hlt : X 0 - 1 / 10 - qShift σ t < 1 / 2 + pFun x t h := by
          have := le_trans h2 (sub_le_sub_right (min_le_left _ _) δ)
          linarith
        have hv' := validState_child_low (y := X 0 - 1 / 10 - qShift σ t) hv (by linarith) (by linarith)
        have ih := effStep_spec (d := d) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hδ _ _ 1 _ (tailVec X) hv' htail
        simp only [effStep, effCoord, hlt, ↓reduceIte, hsucc, Fin.cons_succ, castTail_apply_zero]
        exact ⟨ih.1, hcast_in (Nat.succ_sub_succ_eq_sub d k).symm ih.2.1, ih.2.2⟩
      · have hnotlt : ¬ (X 0 - 1 / 10 - qShift σ t < 1 / 2 + pFun x t h) := by linarith
        have hv' := validState_child_high (y := X 0 - 1 / 10 - qShift σ t) hv (by linarith) (by linarith)
        have ih := effStep_spec (d := d) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hδ _ _ (-2) _ (reflTail (tailVec X)) hv' htail
        simp only [effStep, effCoord, hnotlt, ↓reduceIte, hsucc, Fin.cons_succ, castTail_apply_zero]
        exact ⟨ih.1, hcast_in (Nat.succ_sub_succ_eq_sub d k).symm ih.2.1, ih.2.2⟩

/-- `effCoord` is measurable on `Fin (d + 1) → ℝ` (for every fixed `(x, t, σ, h)`). -/
lemma measurable_effCoord :
    ∀ (d : ℕ) (x t : ℝ) (σ : ℤ) (h : ℝ),
      Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) =>
        effCoord d q.1.1 q.1.2.1 σ q.1.2.2 q.2)
  | 0, _, _, σ, _ => by
      refine measurable_pi_iff.mpr fun _ => ?_
      exact ((measurable_pi_apply 0).comp measurable_snd).sub measurable_const
  | d + 1, _, _, σ, _ => by
      classical
      have ih1 := measurable_effCoord d 0 0 1 0
      have ih2 := measurable_effCoord d 0 0 (-2) 0
      have hm_x : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => q.1.1) :=
        measurable_fst.comp measurable_fst
      have hm_t : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => q.1.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hm_y : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          q.2 0 - 1 / 10 - qShift σ q.1.2.1) :=
        (((measurable_pi_apply 0).comp measurable_snd).sub measurable_const).sub
          ((continuous_qShift σ).measurable.comp hm_t)
      have hm_p : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          pFun q.1.1 q.1.2.1 q.1.2.2) :=
        continuous_pFun.measurable.comp measurable_fst
      have hm_t' : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tNext q.1.1 q.1.2.1) :=
        continuous_tNext.measurable.comp (hm_x.prodMk hm_t)
      have hm_hnext : ∀ σ' : ℤ,
          Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => hNext q.1.1 q.1.2.1 σ') := by
        intro σ'
        unfold hNext
        exact Measurable.ite (isClosed_singleton.measurableSet.preimage hm_t')
          ((measurable_const.mul hm_x).neg) measurable_const
      have hm_xL : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          xChildLow q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1)) := by
        unfold xChildLow
        exact (((measurable_const.mul hm_x).add (measurable_const.mul hm_y)).sub measurable_const).sub hm_t'
      have hm_xH : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          xChildHigh q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1)) := by
        unfold xChildHigh
        exact (((measurable_const.mul hm_x).add measurable_const).sub (measurable_const.mul hm_y)).add
          (measurable_const.mul hm_t')
      have hm_tail : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tailVec q.2) :=
        measurable_pi_iff.mpr fun j => (measurable_pi_apply j.succ).comp measurable_snd
      have hm_refl : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => reflTail (tailVec q.2)) :=
        measurable_pi_iff.mpr fun j =>
          measurable_fract.comp (measurable_const.sub (measurable_const.mul
            ((measurable_pi_apply j.succ).comp measurable_snd)))
      have hm_L : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          effCoord d (xChildLow q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1))
            (tNext q.1.1 q.1.2.1) 1 (hNext q.1.1 q.1.2.1 1) (tailVec q.2)) :=
        ih1.comp ((hm_xL.prodMk (hm_t'.prodMk (hm_hnext 1))).prodMk hm_tail)
      have hm_H : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          effCoord d (xChildHigh q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1))
            (tNext q.1.1 q.1.2.1) (-2) (hNext q.1.1 q.1.2.1 (-2)) (reflTail (tailVec q.2))) :=
        ih2.comp ((hm_xH.prodMk (hm_t'.prodMk (hm_hnext (-2)))).prodMk hm_refl)
      have hpred : MeasurableSet {q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
          q.2 0 - 1 / 10 - qShift σ q.1.2.1 < 1 / 2 + pFun q.1.1 q.1.2.1 q.1.2.2} :=
        measurableSet_lt hm_y (measurable_const.add hm_p)
      classical
      have hm_sub : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          if q.2 0 - 1 / 10 - qShift σ q.1.2.1 < 1 / 2 + pFun q.1.1 q.1.2.1 q.1.2.2 then
            effCoord d (xChildLow q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1))
              (tNext q.1.1 q.1.2.1) 1 (hNext q.1.1 q.1.2.1 1) (tailVec q.2)
          else
            effCoord d (xChildHigh q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1))
              (tNext q.1.1 q.1.2.1) (-2) (hNext q.1.1 q.1.2.1 (-2)) (reflTail (tailVec q.2))) :=
        Measurable.ite hpred hm_L hm_H
      refine measurable_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ ?_ i
      · exact ((measurable_pi_apply 0).comp measurable_snd).sub measurable_const
      · intro j
        have h1 : Measurable (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
            (if q.2 0 - 1 / 10 - qShift σ q.1.2.1 < 1 / 2 + pFun q.1.1 q.1.2.1 q.1.2.2 then
              effCoord d (xChildLow q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1))
                (tNext q.1.1 q.1.2.1) 1 (hNext q.1.1 q.1.2.1 1) (tailVec q.2)
            else
              effCoord d (xChildHigh q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1))
                (tNext q.1.1 q.1.2.1) (-2) (hNext q.1.1 q.1.2.1 (-2)) (reflTail (tailVec q.2))) j) :=
          (measurable_pi_apply j).comp hm_sub
        have hfun : (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
            (if q.2 0 - 1 / 10 - qShift σ q.1.2.1 < 1 / 2 + pFun q.1.1 q.1.2.1 q.1.2.2 then
              effCoord d (xChildLow q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1))
                (tNext q.1.1 q.1.2.1) 1 (hNext q.1.1 q.1.2.1 1) (tailVec q.2)
            else
              effCoord d (xChildHigh q.1.1 q.1.2.1 (q.2 0 - 1 / 10 - qShift σ q.1.2.1))
                (tNext q.1.1 q.1.2.1) (-2) (hNext q.1.1 q.1.2.1 (-2)) (reflTail (tailVec q.2))) j) =
            (fun q => effCoord (d + 1) q.1.1 q.1.2.1 σ q.1.2.2 q.2 j.succ) := by
          ext q; simp only [effCoord]; split_ifs <;> simp [Fin.cons_succ]
        rwa [← hfun]

/-- Both `effCoord` and `effBranch` are continuous on the joint closed valid-state tower! -/
lemma continuousOn_effCoord_effBranch :
    ∀ (d : ℕ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 20 → ∀ (σ : ℤ),
      ContinuousOn (fun q : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) =>
        (effCoord d q.1.1 q.1.2.1 σ q.1.2.2 q.2, effBranch d q.1.1 q.1.2.1 σ q.1.2.2 q.2))
        {q | validStateClosed q.1.1 q.1.2.1 σ q.1.2.2 ∧
             q.2 ∈ inClosedTrimTower d δ q.1.1 q.1.2.1 σ q.1.2.2}
  | 0, δ, _, _, σ => by
      have hc1 : Continuous (fun q : (ℝ × ℝ × ℝ) × (Fin 1 → ℝ) =>
          effCoord 0 q.1.1 q.1.2.1 σ q.1.2.2 q.2) :=
        continuous_pi fun _ => ((continuous_apply 0).comp continuous_snd).sub continuous_const
      have hc2 : Continuous (fun _ : (ℝ × ℝ × ℝ) × (Fin 1 → ℝ) => (Fin.elim0 : Fin 0 → Bool)) :=
        continuous_const
      exact (hc1.prodMk hc2).continuousOn
  | d + 1, δ, hδ, hδu, σ => by
      have ih1 := continuousOn_effCoord_effBranch d hδ hδu 1
      have ih2 := continuousOn_effCoord_effBranch d hδ hδu (-2)
      set S := {q : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
        validStateClosed q.1.1 q.1.2.1 σ q.1.2.2 ∧
        q.2 ∈ inClosedTrimTower (d + 1) δ q.1.1 q.1.2.1 σ q.1.2.2}
      intro q hq
      -- Continuity at `q ∈ S` within `S`: branch and `b(t)*x` side are locally constant on `S`!
      rw [continuousWithinAt_iff_continuousAt_restrict _ hq]
      -- Use `ContinuousWithinAt`: open neighborhoods in the ambient space fix both `y < 1/2 + p` and `b(t)*x` sign!
      rw [← continuousWithinAt_iff_continuousAt_restrict _ hq]
      have h_bx : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => bFun p.1.2.1 * p.1.1) :=
        (continuous_bFun.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).mul
          (continuous_fst.comp continuous_fst)
      have h_y : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          p.2 0 - 1 / 10 - qShift σ p.1.2.1) :=
        (((continuous_apply 0).comp continuous_snd).sub continuous_const).sub
          ((continuous_qShift σ).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      have h_p : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          pFun p.1.1 p.1.2.1 p.1.2.2) := continuous_pFun.comp continuous_fst
      have h_t' : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tNext p.1.1 p.1.2.1) :=
        continuous_tNext.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      have h_tail : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tailVec p.2) :=
        continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd
      have h_xL : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1)) := by
        unfold xChildLow
        exact (((continuous_const.mul (continuous_fst.comp continuous_fst)).add
          (continuous_const.mul h_y)).sub continuous_const).sub h_t'
      have h_xH : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1)) := by
        unfold xChildHigh
        exact (((continuous_const.mul (continuous_fst.comp continuous_fst)).add continuous_const).sub
          (continuous_const.mul h_y)).add (continuous_const.mul h_t')
      -- `hNext` is continuous at `q` because `bFun t * x ≠ 1/2` (separated by `δ > 0`)!
      have hhnext_cont : ∀ σ' : ℤ,
          ContinuousAt (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => hNext p.1.1 p.1.2.1 σ') q := by
        intro σ'
        rcases hq.2.1 with hle | hge
        · have hq_lt : q ∈ {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) | bFun p.1.2.1 * p.1.1 < 1 / 2} :=
            show bFun q.1.2.1 * q.1.1 < 1 / 2 by linarith
          have hev : ∀ᶠ p in nhds q, bFun p.1.2.1 * p.1.1 < 1 / 2 :=
            (isOpen_lt h_bx continuous_const).mem_nhds hq_lt
          have heq : (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => hNext p.1.1 p.1.2.1 σ') =ᶠ[nhds q]
              (fun p => -(κC * (σ' : ℝ) * p.1.1)) :=
            hev.mono fun p hp => by
              dsimp only; unfold hNext; rw [ite_eq_left_iff]; intro hne
              exact absurd (tNext_eq_zero_iff.mpr hp.le) hne
          exact ((continuous_const.mul (continuous_fst.comp continuous_fst)).neg.continuousAt).congr heq.symm
        · have hq_gt : q ∈ {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) | 1 / 2 < bFun p.1.2.1 * p.1.1} :=
            show 1 / 2 < bFun q.1.2.1 * q.1.1 by linarith
          have hev : ∀ᶠ p in nhds q, 1 / 2 < bFun p.1.2.1 * p.1.1 :=
            (isOpen_lt continuous_const h_bx).mem_nhds hq_gt
          have heq : (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => hNext p.1.1 p.1.2.1 σ') =ᶠ[nhds q]
              (fun _ => (0 : ℝ)) :=
            hev.mono fun p hp => by
              dsimp only; unfold hNext; rw [ite_eq_right_iff]; intro h0
              exact absurd (tNext_eq_zero_iff.mp h0) (not_le_of_gt hp)
          exact continuousAt_const.congr heq.symm
      have hw0 : Continuous (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => p.2 0 - 1 / 10) :=
        ((continuous_apply 0).comp continuous_snd).sub continuous_const
      rcases hq.2.2 with (⟨h1, h2, htail⟩ | ⟨h1, h2, hbox, htail⟩)
      · -- Low branch: `y < 1/2 + p` holds on an open nhd of `q`!
        have hlt_q : q.2 0 - 1 / 10 - qShift σ q.1.2.1 < 1 / 2 + pFun q.1.1 q.1.2.1 q.1.2.2 := by
          have := le_trans h2 (sub_le_sub_right (min_le_left _ _) δ); linarith
        have hev_lt : ∀ᶠ p in nhds q,
            p.2 0 - 1 / 10 - qShift σ p.1.2.1 < 1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2 :=
          (isOpen_lt h_y (continuous_const.add h_p)).mem_nhds hlt_q
        let g : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) → (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) := fun p =>
          ((xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1),
            (tNext p.1.1 p.1.2.1, hNext p.1.1 p.1.2.1 1)), tailVec p.2)
        have hg_cont : ContinuousAt g q :=
          ((h_xL.continuousAt.prodMk (h_t'.continuousAt.prodMk (hhnext_cont 1))).prodMk h_tail.continuousAt)
        have hmaps : ∀ᶠ p in nhdsWithin q S,
            g p ∈ {r : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) |
              validStateClosed r.1.1 r.1.2.1 1 r.1.2.2 ∧
              r.2 ∈ inClosedTrimTower d δ r.1.1 r.1.2.1 1 r.1.2.2} := by
          filter_upwards [nhdsWithin_le_nhds hev_lt, self_mem_nhdsWithin] with p hlt hpS
          rcases hpS.2.2 with (⟨a1, a2, atail⟩ | ⟨a1, _, _, _⟩)
          · exact ⟨(validState_child_low_closed (y := p.2 0 - 1 / 10 - qShift σ p.1.2.1)
              hpS.1 (by linarith) (by linarith)).toClosed, atail⟩
          · exfalso; linarith
        have hgq : g q ∈ {r : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) |
            validStateClosed r.1.1 r.1.2.1 1 r.1.2.2 ∧
            r.2 ∈ inClosedTrimTower d δ r.1.1 r.1.2.1 1 r.1.2.2} :=
          ⟨(validState_child_low_closed (y := q.2 0 - 1 / 10 - qShift σ q.1.2.1)
            hq.1 (by linarith) (by linarith)).toClosed, htail⟩
        have hsub : ContinuousWithinAt (fun p =>
            (effCoord d (g p).1.1 (g p).1.2.1 1 (g p).1.2.2 (g p).2,
             effBranch d (g p).1.1 (g p).1.2.1 1 (g p).1.2.2 (g p).2)) S q :=
          (ih1 (g q) hgq).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hg_cont.tendsto.mono_left nhdsWithin_le_nhds, hmaps⟩)
        have hcons : ContinuousWithinAt (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
            (Fin.cons (α := fun _ => ℝ) (p.2 0 - 1 / 10) (effCoord d (g p).1.1 (g p).1.2.1 1 (g p).1.2.2 (g p).2),
             Fin.cons (α := fun _ => Bool) true (effBranch d (g p).1.1 (g p).1.2.1 1 (g p).1.2.2 (g p).2))) S q := by
          refine ContinuousWithinAt.prodMk ?_ ?_
          · rw [continuousWithinAt_pi]; intro i
            refine Fin.cases (hw0.continuousWithinAt) (fun j => ?_) i
            simpa only [Fin.cons_succ, Function.comp_def] using
              ((continuous_apply j).comp continuous_fst).continuousAt.comp_continuousWithinAt hsub
          · rw [continuousWithinAt_pi]; intro i
            refine Fin.cases continuousWithinAt_const (fun j => ?_) i
            simpa only [Fin.cons_succ, Function.comp_def] using
              ((continuous_apply j).comp continuous_snd).continuousAt.comp_continuousWithinAt hsub
        refine hcons.congr_of_eventuallyEq ?_ (by simp only [effCoord, effBranch, hlt_q, ↓reduceIte, decide_true, g])
        filter_upwards [nhdsWithin_le_nhds hev_lt] with p hlt
        simp only [effCoord, effBranch, hlt, ↓reduceIte, decide_true, g]
      · -- High branch: `1/2 + p < y` holds on an open nhd of `q`, AND `reflTail` is continuous at `q`!
        have hgt_q : 1 / 2 + pFun q.1.1 q.1.2.1 q.1.2.2 < q.2 0 - 1 / 10 - qShift σ q.1.2.1 := by linarith
        have hev_gt : ∀ᶠ p in nhds q,
            1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2 < p.2 0 - 1 / 10 - qShift σ p.1.2.1 :=
          (isOpen_lt (continuous_const.add h_p) h_y).mem_nhds hgt_q
        have hv'_q := (validState_child_high_closed (y := q.2 0 - 1 / 10 - qShift σ q.1.2.1)
          hq.1 (by linarith) (by linarith)).toClosed
        have hrefl_cont : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => reflTail (tailVec p.2)) q := by
          rw [continuousAt_pi]
          intro j
          have hbj := inClosedTrimTower_subset_box_closed d hδ hδu _ _ (-2) _ hv'_q _ htail j
          exact ContinuousAt.comp (g := reflCoord) (f := fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tailVec p.2 j)
            (continuousAt_reflCoord_of_mem_Icc hδ hbj.1 hbj.2)
            (((continuous_apply j).comp h_tail).continuousAt)
        let g : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) → (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) := fun p =>
          ((xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1),
            (tNext p.1.1 p.1.2.1, hNext p.1.1 p.1.2.1 (-2))), reflTail (tailVec p.2))
        have hg_cont : ContinuousAt g q :=
          ((h_xH.continuousAt.prodMk (h_t'.continuousAt.prodMk (hhnext_cont (-2)))).prodMk hrefl_cont)
        have hmaps : ∀ᶠ p in nhdsWithin q S,
            g p ∈ {r : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) |
              validStateClosed r.1.1 r.1.2.1 (-2) r.1.2.2 ∧
              r.2 ∈ inClosedTrimTower d δ r.1.1 r.1.2.1 (-2) r.1.2.2} := by
          filter_upwards [nhdsWithin_le_nhds hev_gt, self_mem_nhdsWithin] with p hgt hpS
          rcases hpS.2.2 with (⟨_, a2, _⟩ | ⟨a1, a2, _, atail⟩)
          · exfalso; have := le_trans a2 (sub_le_sub_right (min_le_left _ _) δ); linarith
          · exact ⟨(validState_child_high_closed (y := p.2 0 - 1 / 10 - qShift σ p.1.2.1)
              hpS.1 (by linarith) (by linarith)).toClosed, atail⟩
        have hgq : g q ∈ {r : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) |
            validStateClosed r.1.1 r.1.2.1 (-2) r.1.2.2 ∧
            r.2 ∈ inClosedTrimTower d δ r.1.1 r.1.2.1 (-2) r.1.2.2} :=
          ⟨hv'_q, htail⟩
        have hsub : ContinuousWithinAt (fun p =>
            (effCoord d (g p).1.1 (g p).1.2.1 (-2) (g p).1.2.2 (g p).2,
             effBranch d (g p).1.1 (g p).1.2.1 (-2) (g p).1.2.2 (g p).2)) S q :=
          (ih2 (g q) hgq).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hg_cont.tendsto.mono_left nhdsWithin_le_nhds, hmaps⟩)
        have hcons : ContinuousWithinAt (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
            (Fin.cons (α := fun _ => ℝ) (p.2 0 - 1 / 10) (effCoord d (g p).1.1 (g p).1.2.1 (-2) (g p).1.2.2 (g p).2),
             Fin.cons (α := fun _ => Bool) false (effBranch d (g p).1.1 (g p).1.2.1 (-2) (g p).1.2.2 (g p).2))) S q := by
          refine ContinuousWithinAt.prodMk ?_ ?_
          · rw [continuousWithinAt_pi]; intro i
            refine Fin.cases (hw0.continuousWithinAt) (fun j => ?_) i
            simpa only [Fin.cons_succ, Function.comp_def] using
              ((continuous_apply j).comp continuous_fst).continuousAt.comp_continuousWithinAt hsub
          · rw [continuousWithinAt_pi]; intro i
            refine Fin.cases continuousWithinAt_const (fun j => ?_) i
            simpa only [Fin.cons_succ, Function.comp_def] using
              ((continuous_apply j).comp continuous_snd).continuousAt.comp_continuousWithinAt hsub
        have hnotlt_q : ¬ (q.2 0 - 1 / 10 - qShift σ q.1.2.1 < 1 / 2 + pFun q.1.1 q.1.2.1 q.1.2.2) := by linarith
        refine hcons.congr_of_eventuallyEq ?_ (by simp only [effCoord, effBranch, hnotlt_q, ↓reduceIte, decide_false, g])
        filter_upwards [nhdsWithin_le_nhds hev_gt] with p hgt
        have hnotlt : ¬ (p.2 0 - 1 / 10 - qShift σ p.1.2.1 < 1 / 2 + pFun p.1.1 p.1.2.1 p.1.2.2) := by linarith
        simp only [effCoord, effBranch, hnotlt, ↓reduceIte, decide_false, g]

/-- Equal `effCoord` for `i < k` forces equal branches for `i < k` and identical state at step `k`. -/
lemma effStep_eq_of_effCoord_eq :
    ∀ {d : ℕ} (k : Fin (d + 1)) (x t : ℝ) (σ : ℤ) (h : ℝ) (X Z : Fin (d + 1) → ℝ),
      (∀ i : Fin (d + 1), i.val < k.val → effCoord d x t σ h X i = effCoord d x t σ h Z i) →
      (∀ i : Fin d, i.val < k.val → effBranch d x t σ h X i = effBranch d x t σ h Z i) ∧
      (effStep k x t σ h X).1 = (effStep k x t σ h Z).1
  | 0, ⟨0, _⟩, _, _, _, _, _, _, _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | _ + 1, ⟨0, _⟩, _, _, _, _, _, _, _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | d + 1, ⟨k + 1, hk⟩, x, t, σ, h, X, Z, heq => by
      have h0 : X 0 - 1 / 10 = Z 0 - 1 / 10 := heq 0 (Nat.succ_pos k)
      have hy : X 0 - 1 / 10 - qShift σ t = Z 0 - 1 / 10 - qShift σ t := by linarith
      by_cases hlt : X 0 - 1 / 10 - qShift σ t < 1 / 2 + pFun x t h
      · have hltZ : Z 0 - 1 / 10 - qShift σ t < 1 / 2 + pFun x t h := by linarith
        have heq_sub : ∀ i : Fin (d + 1), i.val < k →
            effCoord d (xChildLow x t (X 0 - 1 / 10 - qShift σ t)) (tNext x t) 1 (hNext x t 1) (tailVec X) i =
            effCoord d (xChildLow x t (X 0 - 1 / 10 - qShift σ t)) (tNext x t) 1 (hNext x t 1) (tailVec Z) i := by
          intro i hi
          have := heq i.succ (Nat.succ_lt_succ hi)
          simpa only [effCoord, hlt, hltZ, hy, ↓reduceIte, Fin.cons_succ] using this
        have ih := effStep_eq_of_effCoord_eq ⟨k, Nat.lt_of_succ_lt_succ hk⟩ _ _ 1 _ (tailVec X) (tailVec Z) heq_sub
        refine ⟨fun i => ?_, ?_⟩
        · refine Fin.cases (fun _ => by simp only [effBranch, Fin.cons_zero, hy]) (fun j hj => ?_) i
          have hj' : j.val < k := Nat.lt_of_succ_lt_succ hj
          simpa only [effBranch, hlt, hltZ, hy, ↓reduceIte, Fin.cons_succ] using ih.1 j hj'
        · dsimp only [effStep]; simp only [hlt, hltZ, hy, ↓reduceIte]; simpa only [hy] using ih.2
      · have hltZ : ¬ (Z 0 - 1 / 10 - qShift σ t < 1 / 2 + pFun x t h) := by linarith
        have heq_sub : ∀ i : Fin (d + 1), i.val < k →
            effCoord d (xChildHigh x t (X 0 - 1 / 10 - qShift σ t)) (tNext x t) (-2) (hNext x t (-2)) (reflTail (tailVec X)) i =
            effCoord d (xChildHigh x t (X 0 - 1 / 10 - qShift σ t)) (tNext x t) (-2) (hNext x t (-2)) (reflTail (tailVec Z)) i := by
          intro i hi
          have := heq i.succ (Nat.succ_lt_succ hi)
          simpa only [effCoord, hlt, hltZ, hy, ↓reduceIte, Fin.cons_succ] using this
        have ih := effStep_eq_of_effCoord_eq ⟨k, Nat.lt_of_succ_lt_succ hk⟩ _ _ (-2) _
          (reflTail (tailVec X)) (reflTail (tailVec Z)) heq_sub
        refine ⟨fun i => ?_, ?_⟩
        · refine Fin.cases (fun _ => by simp only [effBranch, Fin.cons_zero, hy]) (fun j hj => ?_) i
          have hj' : j.val < k := Nat.lt_of_succ_lt_succ hj
          simpa only [effBranch, hlt, hltZ, hy, ↓reduceIte, Fin.cons_succ] using ih.1 j hj'
        · dsimp only [effStep]; simp only [hlt, hltZ, hy, ↓reduceIte]; simpa only [hy] using ih.2

/-- Generalized version: matching branches up to depth `k` across any 3 states preserves `X' + Z' - 2 Y' ∈ ℤ`. -/
lemma effStep_ap_mod_int_gen :
    ∀ {d : ℕ} (k : Fin (d + 1))
      (xX tX : ℝ) (σX : ℤ) (hX : ℝ) (X : Fin (d + 1) → ℝ)
      (xY tY : ℝ) (σY : ℤ) (hY : ℝ) (Y : Fin (d + 1) → ℝ)
      (xZ tZ : ℝ) (σZ : ℤ) (hZ : ℝ) (Z : Fin (d + 1) → ℝ),
      (∀ i : Fin d, i.val < k.val →
        effBranch d xX tX σX hX X i = effBranch d xY tY σY hY Y i ∧
        effBranch d xY tY σY hY Y i = effBranch d xZ tZ σZ hZ Z i) →
      (∀ j : Fin (d + 1), ∃ e : ℤ, X j + Z j - 2 * Y j = (e : ℝ)) →
      ∀ j : Fin ((d - k.val) + 1),
        ∃ e : ℤ, (effStep k xX tX σX hX X).2 j + (effStep k xZ tZ σZ hZ Z).2 j -
          2 * (effStep k xY tY σY hY Y).2 j = (e : ℝ)
  | 0, ⟨0, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAP => hAP
  | _ + 1, ⟨0, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAP => hAP
  | d + 1, ⟨k + 1, hk⟩, xX, tX, σX, hX, X, xY, tY, σY, hY, Y, xZ, tZ, σZ, hZ, Z, hbr, hAP => by
      have h0 := hbr 0 (Nat.succ_pos k)
      set yX := X 0 - 1 / 10 - qShift σX tX
      set yY := Y 0 - 1 / 10 - qShift σY tY
      set yZ := Z 0 - 1 / 10 - qShift σZ tZ
      have hdecX : decide (yX < 1 / 2 + pFun xX tX hX) = decide (yY < 1 / 2 + pFun xY tY hY) := h0.1
      have hdecY : decide (yY < 1 / 2 + pFun xY tY hY) = decide (yZ < 1 / 2 + pFun xZ tZ hZ) := h0.2
      have hcast_ap : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (u v w : Fin (n₁ + 1) → ℝ),
          (∀ j : Fin (n₁ + 1), ∃ e : ℤ, u j + w j - 2 * v j = (e : ℝ)) →
          ∀ j : Fin (n₂ + 1), ∃ e : ℤ, castTail he u j + castTail he w j - 2 * castTail he v j = (e : ℝ) := by
        intro _ _ he _ _ _ h; subst he; exact h
      by_cases hltX : yX < 1 / 2 + pFun xX tX hX
      · have hltY : yY < 1 / 2 + pFun xY tY hY := by
          rw [decide_eq_true hltX] at hdecX; exact of_decide_eq_true hdecX.symm
        have hltZ : yZ < 1 / 2 + pFun xZ tZ hZ := by
          rw [decide_eq_true hltY] at hdecY; exact of_decide_eq_true hdecY.symm
        have hbr' : ∀ i : Fin d, i.val < k →
            effBranch d (xChildLow xX tX yX) (tNext xX tX) 1 (hNext xX tX 1) (tailVec X) i =
            effBranch d (xChildLow xY tY yY) (tNext xY tY) 1 (hNext xY tY 1) (tailVec Y) i ∧
            effBranch d (xChildLow xY tY yY) (tNext xY tY) 1 (hNext xY tY 1) (tailVec Y) i =
            effBranch d (xChildLow xZ tZ yZ) (tNext xZ tZ) 1 (hNext xZ tZ 1) (tailVec Z) i := by
          intro i hi
          have := hbr i.succ (Nat.succ_lt_succ hi)
          simpa only [effBranch, yX, yY, yZ, hltX, hltY, hltZ, ↓reduceIte, Fin.cons_succ] using this
        have ih := effStep_ap_mod_int_gen ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          (xChildLow xX tX yX) (tNext xX tX) 1 (hNext xX tX 1) (tailVec X)
          (xChildLow xY tY yY) (tNext xY tY) 1 (hNext xY tY 1) (tailVec Y)
          (xChildLow xZ tZ yZ) (tNext xZ tZ) 1 (hNext xZ tZ 1) (tailVec Z) hbr' (fun j => hAP j.succ)
        intro j
        simp only [effStep, yX, yY, yZ, hltX, hltY, hltZ, ↓reduceIte]
        exact hcast_ap (Nat.succ_sub_succ_eq_sub d k).symm _ _ _ ih j
      · have hltY : ¬ (yY < 1 / 2 + pFun xY tY hY) := by
          rw [decide_eq_false hltX] at hdecX; exact of_decide_eq_false hdecX.symm
        have hltZ : ¬ (yZ < 1 / 2 + pFun xZ tZ hZ) := by
          rw [decide_eq_false hltY] at hdecY; exact of_decide_eq_false hdecY.symm
        have hbr' : ∀ i : Fin d, i.val < k →
            effBranch d (xChildHigh xX tX yX) (tNext xX tX) (-2) (hNext xX tX (-2)) (reflTail (tailVec X)) i =
            effBranch d (xChildHigh xY tY yY) (tNext xY tY) (-2) (hNext xY tY (-2)) (reflTail (tailVec Y)) i ∧
            effBranch d (xChildHigh xY tY yY) (tNext xY tY) (-2) (hNext xY tY (-2)) (reflTail (tailVec Y)) i =
            effBranch d (xChildHigh xZ tZ yZ) (tNext xZ tZ) (-2) (hNext xZ tZ (-2)) (reflTail (tailVec Z)) i := by
          intro i hi
          have := hbr i.succ (Nat.succ_lt_succ hi)
          simpa only [effBranch, yX, yY, yZ, hltX, hltY, hltZ, ↓reduceIte, Fin.cons_succ] using this
        have hAP' : ∀ j : Fin (d + 1),
            ∃ e : ℤ, reflTail (tailVec X) j + reflTail (tailVec Z) j - 2 * reflTail (tailVec Y) j = (e : ℝ) := by
          intro j
          obtain ⟨e, he⟩ := hAP j.succ
          refine ⟨-2 * e - ⌊4 / 5 - 2 * tailVec X j⌋ - ⌊4 / 5 - 2 * tailVec Z j⌋ +
            2 * ⌊4 / 5 - 2 * tailVec Y j⌋, ?_⟩
          change Int.fract (4 / 5 - 2 * tailVec X j) + Int.fract (4 / 5 - 2 * tailVec Z j) -
            2 * Int.fract (4 / 5 - 2 * tailVec Y j) = _
          simp only [Int.fract]
          push_cast
          have : tailVec X j + tailVec Z j - 2 * tailVec Y j = (e : ℝ) := he
          linarith
        have ih := effStep_ap_mod_int_gen ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          (xChildHigh xX tX yX) (tNext xX tX) (-2) (hNext xX tX (-2)) (reflTail (tailVec X))
          (xChildHigh xY tY yY) (tNext xY tY) (-2) (hNext xY tY (-2)) (reflTail (tailVec Y))
          (xChildHigh xZ tZ yZ) (tNext xZ tZ) (-2) (hNext xZ tZ (-2)) (reflTail (tailVec Z)) hbr' hAP'
        intro j
        simp only [effStep, yX, yY, yZ, hltX, hltY, hltZ, ↓reduceIte]
        exact hcast_ap (Nat.succ_sub_succ_eq_sub d k).symm _ _ _ ih j

/-- If `X` and `Z` follow the same branch for all steps `< j`, then
`w_j(X) - w_j(Z) ≡ (-2)^m * (X j - Z j) (mod ℤ)` for some `m ≤ j`. -/
lemma effCoord_diff_mod_int_gen :
    ∀ {d : ℕ} (j : Fin (d + 1))
      (xX tX : ℝ) (σX : ℤ) (hX : ℝ) (X : Fin (d + 1) → ℝ)
      (xZ tZ : ℝ) (σZ : ℤ) (hZ : ℝ) (Z : Fin (d + 1) → ℝ),
      (∀ i : Fin d, i.val < j.val →
        effBranch d xX tX σX hX X i = effBranch d xZ tZ σZ hZ Z i) →
      ∃ (m : ℕ) (k : ℤ), m ≤ j.val ∧
        effCoord d xX tX σX hX X j - effCoord d xZ tZ σZ hZ Z j =
          ((-2 : ℝ) ^ m) * (X j - Z j) + (k : ℝ)
  | 0, ⟨0, _⟩, _, _, _, _, X, _, _, _, _, Z, _ =>
      ⟨0, 0, le_refl 0, by simp [effCoord]⟩
  | d + 1, ⟨0, _⟩, _, _, _, _, X, _, _, _, _, Z, _ =>
      ⟨0, 0, le_refl 0, by simp [effCoord]⟩
  | d + 1, ⟨j + 1, hj⟩, xX, tX, σX, hX, X, xZ, tZ, σZ, hZ, Z, hbr => by
      have h0 := hbr 0 (Nat.succ_pos j)
      have hsucc : (⟨j + 1, hj⟩ : Fin (d + 2)) = Fin.succ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := rfl
      set yX := X 0 - 1 / 10 - qShift σX tX
      set yZ := Z 0 - 1 / 10 - qShift σZ tZ
      by_cases hltX : yX < 1 / 2 + pFun xX tX hX
      · have hltZ : yZ < 1 / 2 + pFun xZ tZ hZ := by
          have : decide (yX < 1 / 2 + pFun xX tX hX) = decide (yZ < 1 / 2 + pFun xZ tZ hZ) := h0
          rw [decide_eq_true hltX] at this; exact of_decide_eq_true this.symm
        have hbr' : ∀ i : Fin d, i.val < j →
            effBranch d (xChildLow xX tX yX) (tNext xX tX) 1 (hNext xX tX 1) (tailVec X) i =
            effBranch d (xChildLow xZ tZ yZ) (tNext xZ tZ) 1 (hNext xZ tZ 1) (tailVec Z) i := by
          intro i hi
          have := hbr i.succ (Nat.succ_lt_succ hi)
          simpa only [effBranch, yX, yZ, hltX, hltZ, ↓reduceIte, Fin.cons_succ] using this
        obtain ⟨m, k, hm, heq⟩ := effCoord_diff_mod_int_gen ⟨j, Nat.lt_of_succ_lt_succ hj⟩
          (xChildLow xX tX yX) (tNext xX tX) 1 (hNext xX tX 1) (tailVec X)
          (xChildLow xZ tZ yZ) (tNext xZ tZ) 1 (hNext xZ tZ 1) (tailVec Z) hbr'
        refine ⟨m, k, Nat.le_succ_of_le hm, ?_⟩
        simpa only [hsucc, effCoord, yX, yZ, hltX, hltZ, ↓reduceIte, Fin.cons_succ, tailVec] using heq
      · have hltZ : ¬ (yZ < 1 / 2 + pFun xZ tZ hZ) := by
          have : decide (yX < 1 / 2 + pFun xX tX hX) = decide (yZ < 1 / 2 + pFun xZ tZ hZ) := h0
          rw [decide_eq_false hltX] at this; exact of_decide_eq_false this.symm
        have hbr' : ∀ i : Fin d, i.val < j →
            effBranch d (xChildHigh xX tX yX) (tNext xX tX) (-2) (hNext xX tX (-2)) (reflTail (tailVec X)) i =
            effBranch d (xChildHigh xZ tZ yZ) (tNext xZ tZ) (-2) (hNext xZ tZ (-2)) (reflTail (tailVec Z)) i := by
          intro i hi
          have := hbr i.succ (Nat.succ_lt_succ hi)
          simpa only [effBranch, yX, yZ, hltX, hltZ, ↓reduceIte, Fin.cons_succ] using this
        obtain ⟨m, k, hm, heq⟩ := effCoord_diff_mod_int_gen ⟨j, Nat.lt_of_succ_lt_succ hj⟩
          (xChildHigh xX tX yX) (tNext xX tX) (-2) (hNext xX tX (-2)) (reflTail (tailVec X))
          (xChildHigh xZ tZ yZ) (tNext xZ tZ) (-2) (hNext xZ tZ (-2)) (reflTail (tailVec Z)) hbr'
        set fx := ⌊4 / 5 - 2 * tailVec X ⟨j, Nat.lt_of_succ_lt_succ hj⟩⌋
        set fz := ⌊4 / 5 - 2 * tailVec Z ⟨j, Nat.lt_of_succ_lt_succ hj⟩⌋
        refine ⟨m + 1, (-2 : ℤ) ^ m * (fz - fx) + k, Nat.succ_le_succ hm, ?_⟩
        have hdiff : reflTail (tailVec X) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ -
            reflTail (tailVec Z) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ =
            (-2 : ℝ) * (X ⟨j + 1, hj⟩ - Z ⟨j + 1, hj⟩) + ((fz - fx : ℤ) : ℝ) := by
          have hXeq : tailVec X ⟨j, Nat.lt_of_succ_lt_succ hj⟩ = X ⟨j + 1, hj⟩ := rfl
          have hZeq : tailVec Z ⟨j, Nat.lt_of_succ_lt_succ hj⟩ = Z ⟨j + 1, hj⟩ := rfl
          change Int.fract (4 / 5 - 2 * tailVec X ⟨j, Nat.lt_of_succ_lt_succ hj⟩) -
            Int.fract (4 / 5 - 2 * tailVec Z ⟨j, Nat.lt_of_succ_lt_succ hj⟩) = _
          simp only [Int.fract]; dsimp only [fx, fz]; rw [hXeq, hZeq]; push_cast; ring
        have hLHS : effCoord (d + 1) xX tX σX hX X ⟨j + 1, hj⟩ -
            effCoord (d + 1) xZ tZ σZ hZ Z ⟨j + 1, hj⟩ =
            ((-2 : ℝ) ^ m) * (reflTail (tailVec X) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ -
              reflTail (tailVec Z) ⟨j, Nat.lt_of_succ_lt_succ hj⟩) + (k : ℝ) := by
          simpa only [hsucc, effCoord, yX, yZ, hltX, hltZ, ↓reduceIte, Fin.cons_succ] using heq
        rw [hLHS, hdiff, pow_succ]
        push_cast
        ring

/-- Distance to nearest integer is minimal among all integers: `|u - round u| ≤ |u - k|`. -/
lemma abs_sub_round_le_abs_sub_int (u : ℝ) (k : ℤ) : |u - round u| ≤ |u - (k : ℝ)| := by
  have hhalf : |u - round u| ≤ 1 / 2 := abs_sub_round u
  by_cases hke : k = round u
  · rw [hke]
  · have hge1 : (1 : ℝ) ≤ |(k : ℝ) - (round u : ℝ)| := by
      have : (1 : ℤ) ≤ |k - round u| := Int.one_le_abs (sub_ne_zero.mpr hke)
      exact_mod_cast this
    have htri : |(k : ℝ) - (round u : ℝ)| ≤ |u - (k : ℝ)| + |u - (round u : ℝ)| := by
      have h1 : (k : ℝ) - (round u : ℝ) = (u - (round u : ℝ)) - (u - (k : ℝ)) := by ring
      rw [h1]
      exact (abs_sub _ _).trans (by rw [add_comm])
    linarith

/-- **Main Lattice-Block Theorem for Closed Trimmed One-Row-Memory Towers:**
For every depth `d`, margin `0 < δ ≤ 1/20`, and valid state `(x, t, σ, h)`,
the compact set `inClosedTrimTower d δ x t σ h` admits a measurable bounded quadratic potential
`F` satisfying `IsLatticeBlock (2 ^ d) (inClosedTrimTower d δ x t σ h) F`. -/
theorem exists_closedTrimTower_isLatticeBlock {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδu : δ ≤ 1 / 20)
    {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) :
    ∃ F : (Fin (d + 1) → ℝ) → ℝ, IsLatticeBlock (2 ^ d) (inClosedTrimTower d δ x t σ h) F := by
  set K := inClosedTrimTower d δ x t σ h
  have hK_comp : IsCompact K := isCompact_inClosedTrimTower hδ hδu hv
  have hK_sub : K ⊆ Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1 :=
    (inClosedTrimTower_subset_inRowTower d hδ x t σ h).trans (inRowTower_subset_unitCube d x t σ h hv)
  set w : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := effCoord d x t σ h
  set br : (Fin (d + 1) → ℝ) → Fin d → Bool := effBranch d x t σ h
  have hw_meas : Measurable w :=
    (measurable_effCoord d x t σ h).comp ((measurable_const (a := (x, (t, h)))).prodMk measurable_id)
  have hwbr_cont : ContinuousOn (fun X => (w X, br X)) K := by
    have hslice : Continuous (fun X : Fin (d + 1) → ℝ => ((x, (t, h)), X)) :=
      continuous_const.prodMk continuous_id
    have hmaps : Set.MapsTo (fun X => ((x, (t, h)), X)) K
        {q | validStateClosed q.1.1 q.1.2.1 σ q.1.2.2 ∧
             q.2 ∈ inClosedTrimTower d δ q.1.1 q.1.2.1 σ q.1.2.2} :=
      fun X hX => ⟨hv.toClosed, hX⟩
    exact (continuousOn_effCoord_effBranch d hδ hδu σ).comp hslice.continuousOn hmaps
  have hw_cont : ContinuousOn w K := continuous_fst.comp_continuousOn hwbr_cont
  have hbr_cont : ContinuousOn br K := continuous_snd.comp_continuousOn hwbr_cont
  -- Bounds on `w X k` for `X ∈ K`: `w X k ∈ (-1/100, 85/100)`!
  have hw_bds : ∀ X ∈ K, ∀ k : Fin (d + 1), -(1 : ℝ) / 100 < w X k ∧ w X k < 85 / 100 := by
    intro X hX k
    have hsp := effStep_spec k hδ x t σ h X hv hX
    have hhb := inRowTower_head_bounds hsp.1
      (inClosedTrimTower_subset_inRowTower _ hδ _ _ _ _ hsp.2.1)
    dsimp only [w]; rw [hsp.2.2]
    constructor <;> linarith [hhb.1, hhb.2]
  -- Compact arithmetic triple set `C ⊆ K × K × K`
  have hIntClosed : IsClosed (Set.range ((↑) : ℤ → ℝ)) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro a ha
    set n : ℤ := round a
    have hna : |a - (n : ℝ)| ≤ 1 / 2 := abs_sub_round a
    have hpos : 0 < |a - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr fun heq => ha ⟨n, heq.symm⟩)
    refine ⟨|a - (n : ℝ)|, hpos, fun y hy ⟨m, hm⟩ => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, ← hm] at hy
    by_cases hmn : m = n
    · subst hmn; rw [abs_sub_comm] at hy; linarith
    · have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
        have hZ : (1 : ℤ) ≤ |m - n| := by
          rcases lt_or_gt_of_ne hmn with hlt | hgt
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact_mod_cast hZ
      have htri : |(m : ℝ) - (n : ℝ)| ≤ |(m : ℝ) - a| + |a - (n : ℝ)| := by
        have : (m : ℝ) - (n : ℝ) = ((m : ℝ) - a) + (a - (n : ℝ)) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
  set C : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :=
    {p | p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧
      ∀ j : Fin (d + 1), ∃ e : ℤ, p.1 j + p.2.2 j - 2 * p.2.1 j = (e : ℝ)}
  have hC_comp : IsCompact C := by
    have hK3 : IsCompact (K ×ˢ (K ×ˢ K)) := hK_comp.prod (hK_comp.prod hK_comp)
    have hC_sub : C ⊆ K ×ˢ (K ×ˢ K) := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hC_cl : IsClosed C := by
      have h1 : IsClosed (K ×ˢ (K ×ˢ K)) := hK3.isClosed
      have h2 : IsClosed {p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) |
          ∀ j : Fin (d + 1), p.1 j + p.2.2 j - 2 * p.2.1 j ∈ Set.range ((↑) : ℤ → ℝ)} := by
        rw [Set.setOf_forall]
        refine isClosed_iInter fun j => ?_
        have hcont_j : Continuous (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) =>
            p.1 j + p.2.2 j - 2 * p.2.1 j) :=
          (((continuous_apply j).comp continuous_fst).add
            ((continuous_apply j).comp (continuous_snd.comp continuous_snd))).sub
            (continuous_const.mul ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
        exact hIntClosed.preimage hcont_j
      have hC_eq : C = (K ×ˢ (K ×ˢ K)) ∩
          {p | ∀ j : Fin (d + 1), p.1 j + p.2.2 j - 2 * p.2.1 j ∈ Set.range ((↑) : ℤ → ℝ)} := by
        ext p; simp [C, Set.mem_range, eq_comm]; tauto
      rw [hC_eq]; exact h1.inter h2
    exact hK3.of_isClosed_subset hC_cl hC_sub
  -- Quadratic defect `g k (X, Y, Z) = (w X k)^2 + (w Z k)^2 - 2 (w Y k)^2`
  let g : Fin (d + 1) → ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) → ℝ :=
    fun k p => (w p.1 k) ^ 2 + (w p.2.2 k) ^ 2 - 2 * (w p.2.1 k) ^ 2
  have hg_cont : ∀ k, ContinuousOn (g k) C := by
    intro k
    have hc1 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => w p.1 k) C :=
      (continuous_apply k).comp_continuousOn (hw_cont.comp continuous_fst.continuousOn (fun p hp => hp.1))
    have hc2 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => w p.2.1 k) C :=
      (continuous_apply k).comp_continuousOn (hw_cont.comp (continuous_fst.comp continuous_snd).continuousOn (fun p hp => hp.2.1))
    have hc3 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => w p.2.2 k) C :=
      (continuous_apply k).comp_continuousOn (hw_cont.comp (continuous_snd.comp continuous_snd).continuousOn (fun p hp => hp.2.2.1))
    exact ((hc1.pow 2).add (hc3.pow 2)).sub (continuousOn_const.mul (hc2.pow 2))
  -- Step 1: By induction on `m ≤ d + 1`, choose positive weights `ρ : Fin (d + 1) → ℝ` and `c > 0`
  -- such that `G_m(p) = ∑_{i < m} ρ i * g i p` satisfies:
  -- (a) `c * ∑_{i < m} (w X i - w Z i)^2 ≤ G_m(p)` on `C`, and
  -- (b) `G_m(p) = 0 → ∀ i < m, w X i = w Y i ∧ w Y i = w Z i`.
  have h_ind : ∀ m : ℕ, m ≤ d + 1 →
      ∃ (ρ : Fin (d + 1) → ℝ) (c : ℝ), (∀ i, 0 < ρ i) ∧ 0 < c ∧
        (∀ p ∈ C, c * ∑ i : Fin (d + 1), (if i.val < m then (w p.1 i - w p.2.2 i) ^ 2 else 0) ≤
            ∑ i : Fin (d + 1), (if i.val < m then ρ i * g i p else 0)) ∧
        (∀ p ∈ C, (∑ i : Fin (d + 1), (if i.val < m then ρ i * g i p else 0)) = 0 →
            ∀ i : Fin (d + 1), i.val < m → w p.1 i = w p.2.1 i ∧ w p.2.1 i = w p.2.2 i) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => 1, 1, fun _ => zero_lt_one, zero_lt_one, ?_, ?_⟩
      · intro p _; simp
      · intro p _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm
      obtain ⟨ρ, c, hρpos, hcpos, hbound, hzero⟩ := ih (Nat.le_of_succ_le hm)
      set k : Fin (d + 1) := ⟨m, hm⟩
      let Gm : ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) → ℝ :=
        fun p => ∑ i : Fin (d + 1), (if i.val < m then ρ i * g i p else 0)
      have hGm_cont : ContinuousOn Gm C := by
        refine continuousOn_finset_sum _ fun i _ => ?_
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceIte]; exact continuousOn_const.mul (hg_cont i)
        · simp only [hi, ↓reduceIte]; exact continuousOn_const
      -- Compact "bad carry / diverged history" subset `B ⊆ C` at step `m`!
      set B : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :=
        {p ∈ C | (∃ i : Fin d, i.val < m ∧ (br p.1 i ≠ br p.2.1 i ∨ br p.2.1 i ≠ br p.2.2 i)) ∨
          w p.1 k + w p.2.2 k - 2 * w p.2.1 k = -1}
      have hB_comp : IsCompact B := by
        have hbr1 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => br p.1) C :=
          hbr_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
        have hbr2 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => br p.2.1) C :=
          hbr_cont.comp (continuous_fst.comp continuous_snd).continuousOn (fun p hp => hp.2.1)
        have hbr3 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => br p.2.2) C :=
          hbr_cont.comp (continuous_snd.comp continuous_snd).continuousOn (fun p hp => hp.2.2.1)
        have hw1 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => w p.1 k) C :=
          (continuous_apply k).comp_continuousOn (hw_cont.comp continuous_fst.continuousOn (fun p hp => hp.1))
        have hw2 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => w p.2.1 k) C :=
          (continuous_apply k).comp_continuousOn (hw_cont.comp (continuous_fst.comp continuous_snd).continuousOn (fun p hp => hp.2.1))
        have hw3 : ContinuousOn (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => w p.2.2 k) C :=
          (continuous_apply k).comp_continuousOn (hw_cont.comp (continuous_snd.comp continuous_snd).continuousOn (fun p hp => hp.2.2.1))
        have hS_ne : ∀ i : Fin d, IsClosed {p ∈ C | br p.1 i ≠ br p.2.1 i ∨ br p.2.1 i ≠ br p.2.2 i} := by
          intro i
          have hpair : ContinuousOn (fun p => (br p.1 i, br p.2.1 i, br p.2.2 i)) C :=
            ((continuous_apply i).comp_continuousOn hbr1).prodMk
              (((continuous_apply i).comp_continuousOn hbr2).prodMk
                ((continuous_apply i).comp_continuousOn hbr3))
          have hcl_bool : IsClosed {b : Bool × Bool × Bool | b.1 ≠ b.2.1 ∨ b.2.1 ≠ b.2.2} :=
            isClosed_discrete _
          exact hpair.preimage_isClosed_of_isClosed hC_comp.isClosed hcl_bool
        have hS1 : IsClosed (⋃ i ∈ (Finset.univ.filter fun i : Fin d => i.val < m),
            {p ∈ C | br p.1 i ≠ br p.2.1 i ∨ br p.2.1 i ≠ br p.2.2 i}) :=
          (Finset.finite_toSet _).isClosed_biUnion fun i _ => hS_ne i
        have hS2 : IsClosed {p ∈ C | w p.1 k + w p.2.2 k - 2 * w p.2.1 k = -1} := by
          have hlin : ContinuousOn (fun p => w p.1 k + w p.2.2 k - 2 * w p.2.1 k) C :=
            (hw1.add hw3).sub (continuousOn_const.mul hw2)
          exact hlin.preimage_isClosed_of_isClosed hC_comp.isClosed isClosed_singleton
        have hBeq : B = (⋃ i ∈ (Finset.univ.filter fun i : Fin d => i.val < m),
            {p ∈ C | br p.1 i ≠ br p.2.1 i ∨ br p.2.1 i ≠ br p.2.2 i}) ∪
            {p ∈ C | w p.1 k + w p.2.2 k - 2 * w p.2.1 k = -1} := by
          ext p; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, B]
          constructor
          · rintro ⟨hpC, ⟨i, hi, hbr⟩ | hw⟩
            · exact Or.inl ⟨i, hi, hpC, hbr⟩
            · exact Or.inr ⟨hpC, hw⟩
          · rintro (⟨i, hi, hpC, hbr⟩ | ⟨hpC, hw⟩)
            · exact ⟨hpC, Or.inl ⟨i, hi, hbr⟩⟩
            · exact ⟨hpC, Or.inr hw⟩
        rw [hBeq]
        exact hC_comp.of_isClosed_subset (hS1.union hS2) (by rw [← hBeq]; exact fun p hp => hp.1)
      -- Every `p ∈ B` has `Gm p > 0`!
      have hGm_pos_B : ∀ p ∈ B, 0 < Gm p := by
        intro p hpB
        have hpC : p ∈ C := hpB.1
        have hnn : 0 ≤ Gm p := by
          have hsq : 0 ≤ ∑ i : Fin (d + 1), (if i.val < m then (w p.1 i - w p.2.2 i) ^ 2 else 0) :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
          exact le_trans (mul_nonneg hcpos.le hsq) (hbound p hpC)
        refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
        have heq_w := hzero p hpC h0
        have heqXY := effStep_eq_of_effCoord_eq k x t σ h p.1 p.2.1 (fun i hi => (heq_w i hi).1)
        have heqYZ := effStep_eq_of_effCoord_eq k x t σ h p.2.1 p.2.2 (fun i hi => (heq_w i hi).2)
        rcases hpB.2 with (⟨i, hi, hne | hne⟩ | hcarry)
        · exact hne (heqXY.1 i hi)
        · exact hne (heqYZ.1 i hi)
        · -- Same state at step `k` AND carry `m = -1`: contradicts Lemma 2!
          have hspX := effStep_spec k hδ x t σ h p.1 hv hpC.1
          have hspY := effStep_spec k hδ x t σ h p.2.1 hv hpC.2.1
          have hspZ := effStep_spec k hδ x t σ h p.2.2 hv hpC.2.2.1
          have hAPk := effStep_ap_mod_int_gen k x t σ h p.1 x t σ h p.2.1 x t σ h p.2.2
            (fun i hi => ⟨heqXY.1 i hi, heqYZ.1 i hi⟩) hpC.2.2.2
          set st := (effStep k x t σ h p.1).1
          have hstY : (effStep k x t σ h p.2.1).1 = st := heqXY.2.symm
          have hstZ : (effStep k x t σ h p.2.2).1 = st := heqYZ.2.symm.trans heqXY.2.symm
          have hX_in : (effStep k x t σ h p.1).2 ∈ inRowTower (d - m) st.1 st.2.1 st.2.2.1 st.2.2.2 :=
            inClosedTrimTower_subset_inRowTower _ hδ _ _ _ _ hspX.2.1
          have hY_in : (effStep k x t σ h p.2.1).2 ∈ inRowTower (d - m) st.1 st.2.1 st.2.2.1 st.2.2.2 := by
            rw [← hstY]; exact inClosedTrimTower_subset_inRowTower _ hδ _ _ _ _ hspY.2.1
          have hZ_in : (effStep k x t σ h p.2.2).2 ∈ inRowTower (d - m) st.1 st.2.1 st.2.2.1 st.2.2.2 := by
            rw [← hstZ]; exact inClosedTrimTower_subset_inRowTower _ hδ _ _ _ _ hspZ.2.1
          have hcar0 : (effStep k x t σ h p.1).2 0 + (effStep k x t σ h p.2.2).2 0 -
              2 * (effStep k x t σ h p.2.1).2 0 = -1 := by
            have eX := hspX.2.2; have eY := hspY.2.2; have eZ := hspZ.2.2
            change w p.1 k = _ at eX; change w p.2.1 k = _ at eY; change w p.2.2 k = _ at eZ
            linarith
          exact lemma2_midpoint_carry_excluded (d := d - m) hspX.1 hX_in hY_in hZ_in hAPk hcar0
      -- Obtain positive minimum `μ > 0` of `Gm` on compact `B`!
      obtain ⟨μ, hμpos, hμle⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ B, μ ≤ Gm p := by
        by_cases hne : B.Nonempty
        · obtain ⟨p₀, hp₀B, hmin⟩ := hB_comp.exists_isMinOn hne (hGm_cont.mono fun _ hp => hp.1)
          exact ⟨Gm p₀, hGm_pos_B p₀ hp₀B, fun p hp => hmin hp⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨1, zero_lt_one, fun p hp => by rw [hne] at hp; exact False.elim hp⟩
      -- Set `ρ_new` updating coordinate `k` to `ρk = min 1 (μ / 10)`!
      set ρk : ℝ := min 1 (μ / 10)
      have hρk_pos : 0 < ρk := lt_min zero_lt_one (by linarith)
      have hρk_le : ρk ≤ μ / 10 := min_le_right _ _
      let ρ' : Fin (d + 1) → ℝ := Function.update ρ k ρk
      set c' : ℝ := min (c / 2) ((48 / 100) * ρk)
      have hc'_pos : 0 < c' := lt_min (by linarith) (by positivity)
      -- Notice `∑_{i < m+1} f i = (∑_{i < m} f i) + f k`!
      have hsum_split : ∀ f : Fin (d + 1) → ℝ,
          (∑ i : Fin (d + 1), (if i.val < m + 1 then f i else 0)) =
            (∑ i : Fin (d + 1), (if i.val < m then f i else 0)) + f k := by
        intro f
        have h1 : ∀ i : Fin (d + 1),
            (if i.val < m + 1 then f i else 0) =
              (if i.val < m then f i else 0) + (if i = k then f i else 0) := by
          intro i
          by_cases hik : i = k
          · subst hik; simp [k]
          · have hne : i.val ≠ m := fun h => hik (Fin.ext h)
            have hiff : (i.val < m + 1) ↔ (i.val < m) := by omega
            simp [hik, hiff]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hGm_eq : ∀ p, (∑ i : Fin (d + 1), (if i.val < m then ρ' i * g i p else 0)) = Gm p := by
        intro p
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < m
        · have hne : i ≠ k := fun h => by subst h; simp [k] at hi
          simp [hi, ρ', Function.update_of_ne hne]
        · simp [hi]
      have hGk_eq : ∀ p, (∑ i : Fin (d + 1), (if i.val < m + 1 then ρ' i * g i p else 0)) =
          Gm p + ρk * g k p := by
        intro p
        rw [hsum_split, hGm_eq]
        simp [ρ']
      -- Helper: for any `p ∈ C`, `|g k p| ≤ 4` and `(w p.1 k - w p.2.2 k)^2 ≤ 1`.
      have hgk_bd : ∀ p ∈ C, -4 ≤ g k p ∧ (w p.1 k - w p.2.2 k) ^ 2 ≤ 1 := by
        intro p hpC
        have b1 := hw_bds p.1 hpC.1 k
        have b2 := hw_bds p.2.1 hpC.2.1 k
        have b3 := hw_bds p.2.2 hpC.2.2.1 k
        refine ⟨?_, ?_⟩
        · change -4 ≤ (w p.1 k) ^ 2 + (w p.2.2 k) ^ 2 - 2 * (w p.2.1 k) ^ 2
          nlinarith
        · nlinarith
      -- Helper: for any `p ∈ C \ B`, `g k p ≥ (48 / 100) * (w p.1 k - w p.2.2 k)^2` and
      -- `g k p = 0 → w p.1 k = w p.2.1 k ∧ w p.2.1 k = w p.2.2 k`!
      have hgood : ∀ p ∈ C, p ∉ B →
          (48 / 100) * (w p.1 k - w p.2.2 k) ^ 2 ≤ g k p ∧
          (g k p = 0 → w p.1 k = w p.2.1 k ∧ w p.2.1 k = w p.2.2 k) := by
        intro p hpC hpNB
        have hsame : ∀ i : Fin d, i.val < m → br p.1 i = br p.2.1 i ∧ br p.2.1 i = br p.2.2 i := by
          intro i hi
          by_contra hnot
          push_neg at hnot
          have : br p.1 i ≠ br p.2.1 i ∨ br p.2.1 i ≠ br p.2.2 i := by tauto
          exact hpNB ⟨hpC, Or.inl ⟨i, hi, this⟩⟩
        have hnotm1 : w p.1 k + w p.2.2 k - 2 * w p.2.1 k ≠ -1 := fun h => hpNB ⟨hpC, Or.inr h⟩
        have hAPk := effStep_ap_mod_int_gen k x t σ h p.1 x t σ h p.2.1 x t σ h p.2.2 hsame hpC.2.2.2
        obtain ⟨e, he⟩ := hAPk 0
        have hspX := effStep_spec k hδ x t σ h p.1 hv hpC.1
        have hspY := effStep_spec k hδ x t σ h p.2.1 hv hpC.2.1
        have hspZ := effStep_spec k hδ x t σ h p.2.2 hv hpC.2.2.1
        have hwe : w p.1 k + w p.2.2 k - 2 * w p.2.1 k = (e : ℝ) := by
          change effCoord d x t σ h p.1 k + effCoord d x t σ h p.2.2 k -
            2 * effCoord d x t σ h p.2.1 k = (e : ℝ)
          rw [hspX.2.2, hspY.2.2, hspZ.2.2]; linarith
        have b1 := hw_bds p.1 hpC.1 k
        have b2 := hw_bds p.2.1 hpC.2.1 k
        have b3 := hw_bds p.2.2 hpC.2.2.1 k
        have he_gt : (-2 : ℤ) < e := by exact_mod_cast (by linarith : (-2 : ℝ) < (e : ℝ))
        have he_lt : e < (2 : ℤ) := by exact_mod_cast (by linarith : (e : ℝ) < (2 : ℝ))
        have he_nem1 : e ≠ -1 := fun h => hnotm1 (by rw [hwe, h]; norm_num)
        have he_cases : e = 0 ∨ e = 1 := by omega
        rcases he_cases with rfl | rfl
        · push_cast at hwe
          have hgid : g k p = (1 / 2) * (w p.1 k - w p.2.2 k) ^ 2 := by
            change (w p.1 k) ^ 2 + (w p.2.2 k) ^ 2 - 2 * (w p.2.1 k) ^ 2 = _
            linear_combination (w p.1 k + w p.2.2 k + 2 * w p.2.1 k) / 2 * hwe
          refine ⟨by rw [hgid]; nlinarith [sq_nonneg (w p.1 k - w p.2.2 k)], fun hg0 => ?_⟩
          rw [hgid] at hg0
          have hsq0 : (w p.1 k - w p.2.2 k) ^ 2 = 0 := by linarith
          have hXZ : w p.1 k = w p.2.2 k := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          exact ⟨by linarith, by linarith⟩
        · push_cast at hwe
          have hgap : (48 : ℝ) / 100 < g k p := lemma3_height_gap hwe b2.1
          have hsq1 := (hgk_bd p hpC).2
          exact ⟨by nlinarith, fun hg0 => by linarith⟩
      refine ⟨ρ', c', ?_, hc'_pos, ?_, ?_⟩
      · intro i
        by_cases hik : i = k
        · subst hik; simp [ρ', hρk_pos]
        · simp [ρ', Function.update_of_ne hik, hρpos i]
      · intro p hpC
        rw [hGk_eq, hsum_split]
        have hGm_lb := hbound p hpC
        by_cases hpB : p ∈ B
        · have hμp := hμle p hpB
          have hbd := hgk_bd p hpC
          have hsq_nn : 0 ≤ ∑ i : Fin (d + 1), (if i.val < m then (w p.1 i - w p.2.2 i) ^ 2 else 0) :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
          have hc1 : c' ≤ c / 2 := min_le_left _ _
          have hc2 : c' ≤ (48 / 100) * ρk := min_le_right _ _
          nlinarith
        · have hg_lb := (hgood p hpC hpB).1
          have hsq_nn : 0 ≤ ∑ i : Fin (d + 1), (if i.val < m then (w p.1 i - w p.2.2 i) ^ 2 else 0) :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
          have hc1 : c' ≤ c := le_trans (min_le_left _ _) (by linarith)
          have hc2 : c' ≤ (48 / 100) * ρk := min_le_right _ _
          nlinarith [sq_nonneg (w p.1 k - w p.2.2 k)]
      · intro p hpC h0 i hi
        rw [hGk_eq] at h0
        have hpNB : p ∉ B := by
          intro hpB
          have hμp := hμle p hpB
          have hbd := (hgk_bd p hpC).1
          nlinarith
        have hGm_nn : 0 ≤ Gm p := by
          have hsq_nn : 0 ≤ ∑ j : Fin (d + 1), (if j.val < m then (w p.1 j - w p.2.2 j) ^ 2 else 0) :=
            Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
          exact le_trans (mul_nonneg hcpos.le hsq_nn) (hbound p hpC)
        have hgk_nn : 0 ≤ g k p := le_trans (by positivity) (hgood p hpC hpNB).1
        have hGm0 : Gm p = 0 := by nlinarith
        have hgk0 : g k p = 0 := by nlinarith
        by_cases him : i.val < m
        · exact hzero p hpC hGm0 i him
        · have hik : i = k := Fin.ext (show i.val = m by omega)
          subst hik
          exact (hgood p hpC hpNB).2 hgk0
  -- Extract full-depth weights `ρ, c` at `m = d + 1`!
  obtain ⟨ρ, c, hρpos, hcpos, hbound_all, _⟩ := h_ind (d + 1) (le_refl _)
  -- Step 2: For each coordinate `j : Fin (d + 1)`, bound `‖2^d (X j - Z j)‖_𝕋^2 ≤ M_j * ∑ i, (w X i - w Z i)^2`!
  have h_coord_dom : ∀ j : Fin (d + 1), ∃ Mj : ℝ, 0 < Mj ∧
      ∀ X ∈ K, ∀ Z ∈ K,
        (((2 ^ d : ℕ) : ℝ) * (X j - Z j) - round (((2 ^ d : ℕ) : ℝ) * (X j - Z j))) ^ 2 ≤
          Mj * ∑ i : Fin (d + 1), (w X i - w Z i) ^ 2 := by
    intro j
    set Dj : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :=
      {q | q.1 ∈ K ∧ q.2 ∈ K ∧ ∃ i : Fin d, i.val < j.val ∧ br q.1 i ≠ br q.2 i}
    have hDj_comp : IsCompact Dj := by
      have hK2 : IsCompact (K ×ˢ K) := hK_comp.prod hK_comp
      have hbr1 : ContinuousOn (fun q : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => br q.1) (K ×ˢ K) :=
        hbr_cont.comp continuous_fst.continuousOn (fun _ hq => hq.1)
      have hbr2 : ContinuousOn (fun q : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => br q.2) (K ×ˢ K) :=
        hbr_cont.comp continuous_snd.continuousOn (fun _ hq => hq.2)
      have hcl_i : ∀ i : Fin d, IsClosed {q ∈ K ×ˢ K | br q.1 i ≠ br q.2 i} := by
        intro i
        have hp : ContinuousOn (fun q => (br q.1 i, br q.2 i)) (K ×ˢ K) :=
          ((continuous_apply i).comp_continuousOn hbr1).prodMk
            ((continuous_apply i).comp_continuousOn hbr2)
        exact hp.preimage_isClosed_of_isClosed hK2.isClosed
          (isClosed_discrete {b : Bool × Bool | b.1 ≠ b.2})
      have hU : IsClosed (⋃ i ∈ (Finset.univ.filter fun i : Fin d => i.val < j.val),
          {q ∈ K ×ˢ K | br q.1 i ≠ br q.2 i}) :=
        (Finset.finite_toSet _).isClosed_biUnion fun i _ => hcl_i i
      have hDeq : Dj = ⋃ i ∈ (Finset.univ.filter fun i : Fin d => i.val < j.val),
          {q ∈ K ×ˢ K | br q.1 i ≠ br q.2 i} := by
        ext q; simp [Dj]; tauto
      rw [hDeq]
      exact hK2.of_isClosed_subset hU (by rw [← hDeq]; exact fun q hq => ⟨hq.1, hq.2.1⟩)
    let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) → ℝ :=
      fun q => ∑ i : Fin (d + 1), (w q.1 i - w q.2 i) ^ 2
    have hΦ_cont : ContinuousOn Φ (K ×ˢ K) := by
      refine continuousOn_finset_sum _ fun i _ => ?_
      have hc1 : ContinuousOn (fun q : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => w q.1 i) (K ×ˢ K) :=
        (continuous_apply i).comp_continuousOn (hw_cont.comp continuous_fst.continuousOn (fun _ hq => hq.1))
      have hc2 : ContinuousOn (fun q : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) => w q.2 i) (K ×ˢ K) :=
        (continuous_apply i).comp_continuousOn (hw_cont.comp continuous_snd.continuousOn (fun _ hq => hq.2))
      exact (hc1.sub hc2).pow 2
    have hΦ_pos_Dj : ∀ q ∈ Dj, 0 < Φ q := by
      intro q hq
      have hnn : 0 ≤ Φ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      have hterm0 : ∀ i : Fin (d + 1), w q.1 i = w q.2 i := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (w q.1 r - w q.2 r))).mp h0 i (Finset.mem_univ i)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hsame := (effStep_eq_of_effCoord_eq j x t σ h q.1 q.2 (fun i _ => hterm0 i)).1
      rcases hq.2.2 with ⟨i, hi, hne⟩
      exact hne (hsame i hi)
    obtain ⟨η, hηpos, hηle⟩ : ∃ η : ℝ, 0 < η ∧ ∀ q ∈ Dj, η ≤ Φ q := by
      by_cases hne : Dj.Nonempty
      · obtain ⟨q₀, hq₀, hmin⟩ := hDj_comp.exists_isMinOn hne (hΦ_cont.mono fun q hq => ⟨hq.1, hq.2.1⟩)
        exact ⟨Φ q₀, hΦ_pos_Dj q₀ hq₀, fun q hq => hmin hq⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun q hq => by rw [hne] at hq; exact False.elim hq⟩
    refine ⟨max (1 / (4 * η)) ((4 : ℝ) ^ d), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
    intro X hX Z hZ
    by_cases hdiv : ∃ i : Fin d, i.val < j.val ∧ br X i ≠ br Z i
    · have hη_bd : η ≤ Φ (X, Z) := hηle (X, Z) ⟨hX, hZ, hdiv⟩
      have hhalf : |((2 ^ d : ℕ) : ℝ) * (X j - Z j) - round (((2 ^ d : ℕ) : ℝ) * (X j - Z j))| ≤ 1 / 2 :=
        abs_sub_round _
      have hsq_le : (((2 ^ d : ℕ) : ℝ) * (X j - Z j) - round (((2 ^ d : ℕ) : ℝ) * (X j - Z j))) ^ 2 ≤ 1 / 4 := by
        have h1 := abs_le.mp hhalf
        nlinarith only [h1.1, h1.2]
      have hM : 1 / (4 * η) ≤ max (1 / (4 * η)) ((4 : ℝ) ^ d) := le_max_left _ _
      have hΦ_nn : 0 ≤ Φ (X, Z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h14 : (1 : ℝ) / 4 ≤ (1 / (4 * η)) * Φ (X, Z) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      exact hsq_le.trans (h14.trans (mul_le_mul_of_nonneg_right hM hΦ_nn))
    · push_neg at hdiv
      obtain ⟨m, k, hm, hmod⟩ := effCoord_diff_mod_int_gen j x t σ h X x t σ h Z hdiv
      have hmd : m ≤ d := le_trans hm (Nat.lt_succ_iff.mp j.isLt)
      set u : ℝ := ((2 ^ d : ℕ) : ℝ) * (X j - Z j)
      set mult : ℤ := (-1 : ℤ) ^ m * (2 : ℤ) ^ (d - m)
      have hu_sub : u - (-(mult * k) : ℤ) = (mult : ℝ) * (w X j - w Z j) := by
        have h2d : ((2 ^ d : ℕ) : ℝ) = (mult : ℝ) * ((-2 : ℝ) ^ m) := by
          push_cast [mult]
          calc ((2 : ℝ) ^ d) = (2 : ℝ) ^ (d - m) * (2 : ℝ) ^ m := by
                rw [← pow_add, Nat.sub_add_cancel hmd]
            _ = (-1 : ℝ) ^ m * (2 : ℝ) ^ (d - m) * ((-2 : ℝ) ^ m) := by
                have : (-1 : ℝ) ^ m * ((-2 : ℝ) ^ m) = (2 : ℝ) ^ m := by
                  rw [← mul_pow]; norm_num
                linear_combination -(2 : ℝ) ^ (d - m) * this
        calc u - (-(mult * k) : ℤ)
            = (mult : ℝ) * (((-2 : ℝ) ^ m) * (X j - Z j) + (k : ℝ)) := by
                simp only [u, h2d]; push_cast; ring
          _ = (mult : ℝ) * (w X j - w Z j) := by rw [← hmod]
      have habs : |u - round u| ≤ (2 : ℝ) ^ d * |w X j - w Z j| := by
        have h1 := abs_sub_round_le_abs_sub_int u (-(mult * k))
        rw [hu_sub, abs_mul] at h1
        have hmult : |(mult : ℝ)| ≤ (2 : ℝ) ^ d := by
          push_cast [mult]
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d - m))]
          exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le d m)
        exact h1.trans (mul_le_mul_of_nonneg_right hmult (abs_nonneg _))
      have hsq : (u - round u) ^ 2 ≤ (4 : ℝ) ^ d * (w X j - w Z j) ^ 2 := by
        have h1 := abs_le.mp habs
        have hsq1 : (u - round u) ^ 2 ≤ ((2 : ℝ) ^ d * |w X j - w Z j|) ^ 2 := by
          nlinarith only [h1.1, h1.2]
        have h4 : ((2 : ℝ) ^ d * |w X j - w Z j|) ^ 2 = (4 : ℝ) ^ d * (w X j - w Z j) ^ 2 := by
          rw [mul_pow, sq_abs, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
        linarith only [hsq1, h4]
      have hterm : (w X j - w Z j) ^ 2 ≤ Φ (X, Z) :=
        Finset.single_le_sum (f := fun i => (w X i - w Z i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hM : (4 : ℝ) ^ d ≤ max (1 / (4 * η)) ((4 : ℝ) ^ d) := le_max_right _ _
      exact hsq.trans (le_trans (mul_le_mul_of_nonneg_left hterm (by positivity))
        (mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  -- Combine all coordinates into one global scale `S_M = ∑ j, M_j` and define `F`!
  choose M hMpos hMle using h_coord_dom
  set SM : ℝ := ∑ j : Fin (d + 1), M j
  have hSM_pos : 0 < SM := Finset.sum_pos (fun j _ => hMpos j) Finset.univ_nonempty
  set scale : ℝ := SM / c
  have hscale_pos : 0 < scale := div_pos hSM_pos hcpos
  refine ⟨fun X => scale * ∑ i : Fin (d + 1), ρ i * (w X i) ^ 2, ?_⟩
  refine ⟨hK_sub, hK_comp.measurableSet, ?_, ?_, ?_⟩
  · exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (((measurable_pi_apply i).comp hw_meas).pow_const 2))
  · refine ⟨scale * ∑ i : Fin (d + 1), ρ i, fun X hX => ?_⟩
    rw [abs_of_nonneg (mul_nonneg hscale_pos.le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hρpos i).le (sq_nonneg _)))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hscale_pos.le
    have bi := hw_bds X hX i
    have hsq1 : (w X i) ^ 2 ≤ 1 := by nlinarith
    nlinarith [hρpos i]
  · intro X hX Y hY Z hZ hAP
    have hpC : (X, Y, Z) ∈ C := ⟨hX, hY, hZ, hAP⟩
    have hG_bd := hbound_all (X, Y, Z) hpC
    have hG_simp : (∑ i : Fin (d + 1), (if i.val < d + 1 then ρ i * g i (X, Y, Z) else 0)) =
        ∑ i : Fin (d + 1), ρ i * g i (X, Y, Z) :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    have hS_simp : (∑ i : Fin (d + 1), (if i.val < d + 1 then (w X i - w Z i) ^ 2 else 0)) =
        ∑ i : Fin (d + 1), (w X i - w Z i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hG_simp, hS_simp] at hG_bd
    have hsum_j : ∑ j : Fin (d + 1),
        (((2 ^ d : ℕ) : ℝ) * (X j - Z j) - round (((2 ^ d : ℕ) : ℝ) * (X j - Z j))) ^ 2 ≤
        SM * ∑ i : Fin (d + 1), (w X i - w Z i) ^ 2 := by
      calc ∑ j : Fin (d + 1), (((2 ^ d : ℕ) : ℝ) * (X j - Z j) - round (((2 ^ d : ℕ) : ℝ) * (X j - Z j))) ^ 2
          ≤ ∑ j : Fin (d + 1), M j * ∑ i : Fin (d + 1), (w X i - w Z i) ^ 2 :=
            Finset.sum_le_sum fun j _ => hMle j X hX Z hZ
        _ = SM * ∑ i : Fin (d + 1), (w X i - w Z i) ^ 2 := by rw [← Finset.sum_mul]
    have hdef : scale * ∑ i : Fin (d + 1), ρ i * (w X i) ^ 2 +
        scale * ∑ i : Fin (d + 1), ρ i * (w Z i) ^ 2 -
        2 * (scale * ∑ i : Fin (d + 1), ρ i * (w Y i) ^ 2) =
        scale * ∑ i : Fin (d + 1), ρ i * g i (X, Y, Z) := by
      rw [← mul_add, ← mul_assoc, mul_comm 2 scale, mul_assoc, ← mul_sub]
      congr 1
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ρ i * (w X i) ^ 2 + ρ i * (w Z i) ^ 2 - 2 * (ρ i * (w Y i) ^ 2) =
        ρ i * ((w X i) ^ 2 + (w Z i) ^ 2 - 2 * (w Y i) ^ 2)
      ring
    have hscale_mul : SM * ∑ i : Fin (d + 1), (w X i - w Z i) ^ 2 ≤
        scale * ∑ i : Fin (d + 1), ρ i * g i (X, Y, Z) := by
      have h1 := mul_le_mul_of_nonneg_left hG_bd hscale_pos.le
      have h2 : scale * (c * ∑ i : Fin (d + 1), (w X i - w Z i) ^ 2) =
          SM * ∑ i : Fin (d + 1), (w X i - w Z i) ^ 2 := by
        simp only [scale]; field_simp [hcpos.ne']
      linarith
    linarith

end RowMemoryBehrend
