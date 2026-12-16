import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import RowMemoryBehrend.Params
import RowMemoryBehrend.CertCore
import RowMemoryBehrend.ReductionCore
import RowMemoryBehrend.ChordLemma
import RowMemoryBehrend.MarkConcavity

/-!
# Generic Witness-to-Continuum Bridge (`RowMemoryBehrend.BridgeCore`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Parameterizes the piecewise-linear witness `pwW` and its exact quadratic/cubic/quartic primitives
`pwP, pwH, pwJ` over arbitrary depth-15 `Cert.NTree` tables `(wt, st, s2t, s3t)` (WITHOUT loading
the 336 MB concrete witness trees), proves all `QInt.toReal` homomorphisms, exact `primPos`
evaluations, exact 5-subinterval `evalMarkKnotQ = GHatFun` identities, continuum S-proxy quadratic
sag, and constructs `WitnessHyp` from the finite boolean certificates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open MeasureTheory Set RowMemoryBehrend.Cert

/-! ### Piecewise-Polynomial Real Witness Definitions -/

/-- Real table entry `w[i] / unit`. -/
noncomputable def wVal (wt : NTree) (i : ℕ) : ℝ :=
  (wAt wt i : ℝ) / (wUnit : ℝ)

/-- Cell index `min (lastIdx - 1) ⌊(x - LC) * nGrid⌋₊` for `x ∈ ℝ`. -/
noncomputable def cellIdx (x : ℝ) : ℕ :=
  min (lastIdx - 1) (Nat.floor ((x - LC) * (nGrid : ℝ)))

/-- Local cell coordinate `t ∈ [0, 1]` on cell `cellIdx x`. -/
noncomputable def cellFrac (x : ℝ) : ℝ :=
  (x - LC) * (nGrid : ℝ) - (cellIdx x : ℝ)

/-- Polynomial formulas on a single cell `i` as a function of `x : ℝ` (with `t = (x - gridPt i) * nGrid`). -/
noncomputable def cellPolyW (wt : NTree) (i : ℕ) (x : ℝ) : ℝ :=
  let t := (x - gridPt i) * (nGrid : ℝ)
  let wi : ℝ := (wAt wt i : ℝ)
  let w1 : ℝ := (wAt wt (i + 1) : ℝ)
  (wi + t * (w1 - wi)) / (wUnit : ℝ)

noncomputable def cellPolyP (wt st : NTree) (i : ℕ) (x : ℝ) : ℝ :=
  let t := (x - gridPt i) * (nGrid : ℝ)
  let wi : ℝ := (wAt wt i : ℝ)
  let w1 : ℝ := (wAt wt (i + 1) : ℝ)
  let si : ℝ := (st.get 15 i : ℝ)
  (si + 2 * t * wi + t ^ 2 * (w1 - wi)) / (2 * (nGrid : ℝ) * (wUnit : ℝ))

noncomputable def cellPolyH (wt st s2t : NTree) (i : ℕ) (x : ℝ) : ℝ :=
  let t := (x - gridPt i) * (nGrid : ℝ)
  let wi : ℝ := (wAt wt i : ℝ)
  let w1 : ℝ := (wAt wt (i + 1) : ℝ)
  let si : ℝ := (st.get 15 i : ℝ)
  let s2i : ℝ := (s2t.get 15 i : ℝ)
  (s2i + 3 * t * si + 3 * t ^ 2 * wi + t ^ 3 * (w1 - wi)) / (6 * (nGrid : ℝ) ^ 2 * (wUnit : ℝ))

noncomputable def cellPolyJ (wt st s2t s3t : NTree) (i : ℕ) (x : ℝ) : ℝ :=
  let t := (x - gridPt i) * (nGrid : ℝ)
  let wi : ℝ := (wAt wt i : ℝ)
  let w1 : ℝ := (wAt wt (i + 1) : ℝ)
  let si : ℝ := (st.get 15 i : ℝ)
  let s2i : ℝ := (s2t.get 15 i : ℝ)
  let s3i : ℝ := (s3t.get 15 i : ℝ)
  (s3i + 4 * t * s2i + 6 * t ^ 2 * si + 4 * t ^ 3 * wi + t ^ 4 * (w1 - wi)) /
    (24 * (nGrid : ℝ) ^ 3 * (wUnit : ℝ))

/-- Global piecewise-linear witness `pwW` and exact primitives `pwP, pwH, pwJ`. -/
noncomputable def pwW (wt : NTree) (x : ℝ) : ℝ := cellPolyW wt (cellIdx x) x
noncomputable def pwP (wt st : NTree) (x : ℝ) : ℝ := cellPolyP wt st (cellIdx x) x
noncomputable def pwH (wt st s2t : NTree) (x : ℝ) : ℝ := cellPolyH wt st s2t (cellIdx x) x
noncomputable def pwJ (wt st s2t s3t : NTree) (x : ℝ) : ℝ := cellPolyJ wt st s2t s3t (cellIdx x) x

/-! ### Grid / Cell Agreement & Continuity + FTC Infrastructure -/

lemma gridPt_zero : gridPt 0 = LC := by unfold gridPt; simp
lemma gridPt_last : gridPt lastIdx = RC := by unfold gridPt lastIdx nGrid LC RC; norm_num
lemma gridPt_mono {a b : ℕ} (hab : a ≤ b) : gridPt a ≤ gridPt b := by
  unfold gridPt
  have h1 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have h2 : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
  linarith [div_le_div_of_nonneg_right h1 h2.le]

lemma cellIdx_eq_on_Ico {i : ℕ} (hi : i < lastIdx) {x : ℝ}
    (hx1 : gridPt i ≤ x) (hx2 : x < gridPt (i + 1)) : cellIdx x = i := by
  have hn : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
  have h1 : (i : ℝ) ≤ (x - LC) * (nGrid : ℝ) := by
    unfold gridPt at hx1; have := (div_le_iff₀ hn).mp (show (i : ℝ) / (nGrid : ℝ) ≤ x - LC by linarith); linarith
  have h2 : (x - LC) * (nGrid : ℝ) < ((i + 1 : ℕ) : ℝ) := by
    unfold gridPt at hx2; push_cast
    have := (lt_div_iff₀ hn).mp (show x - LC < ((i : ℝ) + 1) / (nGrid : ℝ) by push_cast at hx2; linarith)
    linarith
  have hfl : Nat.floor ((x - LC) * (nGrid : ℝ)) = i := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) h1)]
    exact ⟨h1, by simpa using h2⟩
  unfold cellIdx; rw [hfl]; exact min_eq_right (by omega)

lemma cellIdx_at_last : cellIdx (gridPt lastIdx) = lastIdx - 1 := by
  have h : (gridPt lastIdx - LC) * (nGrid : ℝ) = (lastIdx : ℝ) := by
    unfold gridPt; have hn : (nGrid : ℝ) ≠ 0 := by unfold nGrid; norm_num
    field_simp [hn]; ring
  unfold cellIdx; rw [h, Nat.floor_natCast]; exact min_eq_left (by unfold lastIdx; omega)

lemma gridPt_lt_succ (i : ℕ) : gridPt i < gridPt (i + 1) := by
  unfold gridPt; push_cast
  have hn : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
  linarith [div_lt_div_of_pos_right (show (i : ℝ) < (i : ℝ) + 1 by linarith) hn]

lemma cellIdx_gridPt {i : ℕ} (hi : i < lastIdx) : cellIdx (gridPt i) = i :=
  cellIdx_eq_on_Ico hi (le_refl _) (gridPt_lt_succ i)

private lemma max_div_pos (a b c : ℝ) (hc : 0 ≤ c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private lemma min_div_pos (a b c : ℝ) (hc : 0 ≤ c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

lemma cellPoly_derivs (wt st s2t s3t : NTree) (i : ℕ) (x : ℝ) :
    HasDerivAt (cellPolyP wt st i) (cellPolyW wt i x) x ∧
    HasDerivAt (cellPolyH wt st s2t i) (cellPolyP wt st i x) x ∧
    HasDerivAt (cellPolyJ wt st s2t s3t i) (cellPolyH wt st s2t i x) x := by
  have hn : (nGrid : ℝ) ≠ 0 := by unfold nGrid; norm_num
  have hu : (wUnit : ℝ) ≠ 0 := by unfold wUnit; norm_num
  let wi : ℝ := (wAt wt i : ℝ)
  let w1 : ℝ := (wAt wt (i + 1) : ℝ)
  let si : ℝ := (st.get 15 i : ℝ)
  let s2i : ℝ := (s2t.get 15 i : ℝ)
  let s3i : ℝ := (s3t.get 15 i : ℝ)
  have ht : HasDerivAt (fun y => (y - gridPt i) * (nGrid : ℝ)) (nGrid : ℝ) x := by
    simpa using ((hasDerivAt_id x).sub_const (gridPt i)).mul_const (nGrid : ℝ)
  set t := (x - gridPt i) * (nGrid : ℝ)
  have ht2 : HasDerivAt (fun y => ((y - gridPt i) * (nGrid : ℝ)) ^ 2) (2 * t * (nGrid : ℝ)) x := by
    simpa [Function.comp_def, Nat.cast_ofNat] using (hasDerivAt_pow 2 t).comp x ht
  have ht3 : HasDerivAt (fun y => ((y - gridPt i) * (nGrid : ℝ)) ^ 3) (3 * t ^ 2 * (nGrid : ℝ)) x := by
    simpa [Function.comp_def, Nat.cast_ofNat] using (hasDerivAt_pow 3 t).comp x ht
  have ht4 : HasDerivAt (fun y => ((y - gridPt i) * (nGrid : ℝ)) ^ 4) (4 * t ^ 3 * (nGrid : ℝ)) x := by
    simpa [Function.comp_def, Nat.cast_ofNat] using (hasDerivAt_pow 4 t).comp x ht
  refine ⟨?_, ?_, ?_⟩
  · have h := ((((hasDerivAt_const x si).add ((ht.const_mul 2).mul_const wi)).add
      (ht2.mul_const (w1 - wi))).div_const (2 * (nGrid : ℝ) * (wUnit : ℝ)))
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      unfold cellPolyP; simp only [Pi.add_apply]; dsimp only [wi, w1, si])).congr_deriv (by
      unfold cellPolyW; dsimp only [wi, w1, t]; field_simp [hn, hu]; ring)
  · have h := (((((hasDerivAt_const x s2i).add ((ht.const_mul 3).mul_const si)).add
      ((ht2.const_mul 3).mul_const wi)).add (ht3.mul_const (w1 - wi))).div_const
      (6 * (nGrid : ℝ) ^ 2 * (wUnit : ℝ)))
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      unfold cellPolyH; simp only [Pi.add_apply]; dsimp only [wi, w1, si, s2i])).congr_deriv (by
      unfold cellPolyP; dsimp only [wi, w1, si, t]; field_simp [hn, hu]; ring)
  · have h := ((((((hasDerivAt_const x s3i).add ((ht.const_mul 4).mul_const s2i)).add
      ((ht2.const_mul 6).mul_const si)).add ((ht3.const_mul 4).mul_const wi)).add
      (ht4.mul_const (w1 - wi))).div_const (24 * (nGrid : ℝ) ^ 3 * (wUnit : ℝ)))
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      unfold cellPolyJ; simp only [Pi.add_apply]; dsimp only [wi, w1, si, s2i, s3i])).congr_deriv (by
      unfold cellPolyH; dsimp only [wi, w1, si, s2i, t]; field_simp [hn, hu]; ring)

/-- Generic piecewise-polynomial continuity & exact FTC integral bridge across `[LC, RC]`. -/
lemma piecewise_continuous_and_integral {f F : ℝ → ℝ} {pf pF : ℕ → ℝ → ℝ}
    (hagree : ∀ i < lastIdx, ∀ x ∈ Icc (gridPt i) (gridPt (i + 1)), f x = pf i x ∧ F x = pF i x)
    (hderiv : ∀ i < lastIdx, ∀ x, HasDerivAt (pF i) (pf i x) x)
    (hcont : ∀ i < lastIdx, Continuous (pf i)) :
    ContinuousOn f (Icc LC RC) ∧ ContinuousOn F (Icc LC RC) ∧
    (∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, f s = F v - F u) := by
  -- Induction on `k ≤ lastIdx` for `ContinuousOn` and `∫ LC..(gridPt k) f = F (gridPt k) - F LC`!
  have hind : ∀ k ≤ lastIdx,
      ContinuousOn f (Icc LC (gridPt k)) ∧ ContinuousOn F (Icc LC (gridPt k)) ∧
      (∀ x ∈ Icc LC (gridPt k), ∫ s in LC..x, f s = F x - F LC) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [gridPt_zero]
      have hsing : Icc LC LC = {LC} := Icc_self LC
      refine ⟨by rw [hsing]; exact continuousOn_singleton _ _,
              by rw [hsing]; exact continuousOn_singleton _ _, fun x hx => ?_⟩
      have hx_eq : x = LC := le_antisymm hx.2 hx.1
      subst hx_eq; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < lastIdx := by omega
      obtain ⟨hf_k, hF_k, hint_k⟩ := ih (Nat.le_of_succ_le hk)
      have hcell_f : ContinuousOn f (Icc (gridPt k) (gridPt (k + 1))) :=
        (hcont k hk_lt).continuousOn.congr fun x hx => (hagree k hk_lt x hx).1
      have hcell_F : ContinuousOn F (Icc (gridPt k) (gridPt (k + 1))) :=
        (continuous_iff_continuousAt.mpr fun x => (hderiv k hk_lt x).continuousAt).continuousOn
          |>.congr fun x hx => (hagree k hk_lt x hx).2
      have hLC_k : LC ≤ gridPt k := by rw [← gridPt_zero]; exact gridPt_mono (Nat.zero_le k)
      have hk_k1 : gridPt k ≤ gridPt (k + 1) := gridPt_mono (Nat.le_succ k)
      have hcf : ContinuousOn f (Icc LC (gridPt (k + 1))) := by
        rw [← Icc_union_Icc_eq_Icc hLC_k hk_k1]
        exact hf_k.union_of_isClosed hcell_f isClosed_Icc isClosed_Icc
      have hcF : ContinuousOn F (Icc LC (gridPt (k + 1))) := by
        rw [← Icc_union_Icc_eq_Icc hLC_k hk_k1]
        exact hF_k.union_of_isClosed hcell_F isClosed_Icc isClosed_Icc
      refine ⟨hcf, hcF, fun x hx => ?_⟩
      by_cases hxk : x ≤ gridPt k
      · exact hint_k x ⟨hx.1, hxk⟩
      · have hkx : gridPt k ≤ x := le_of_not_ge hxk
        have h1 := hint_k (gridPt k) ⟨hLC_k, le_refl _⟩
        have h2 : ∫ s in (gridPt k)..x, f s = F x - F (gridPt k) := by
          have hcongr : ∫ s in (gridPt k)..x, f s = ∫ s in (gridPt k)..x, pf k s := by
            apply intervalIntegral.integral_congr
            intro s hs; rw [Set.uIcc_of_le hkx] at hs
            exact (hagree k hk_lt s ⟨hs.1, le_trans hs.2 hx.2⟩).1
          rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ => hderiv k hk_lt s) ((hcont k hk_lt).intervalIntegrable _ _)]
          rw [(hagree k hk_lt x ⟨hkx, hx.2⟩).2, (hagree k hk_lt (gridPt k) ⟨le_refl _, hk_k1⟩).2]
        have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hcf.mono (uIcc_subset_Icc ⟨le_refl _, le_trans hLC_k hk_k1⟩ ⟨hLC_k, hk_k1⟩)).intervalIntegrable)
          ((hcf.mono (uIcc_subset_Icc ⟨hLC_k, hk_k1⟩ hx)).intervalIntegrable)
        linarith [h1, h2, h3]
  obtain ⟨hcf, hcF, hint⟩ := hind lastIdx (le_refl _)
  rw [gridPt_last] at hcf hcF hint
  refine ⟨hcf, hcF, fun u v hu1 hu2 hv1 hv2 => ?_⟩
  have h1 := hint u ⟨hu1, hu2⟩
  have h2 := hint v ⟨hv1, hv2⟩
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcf.mono (uIcc_subset_Icc ⟨le_refl _, by unfold LC RC; norm_num⟩ ⟨hu1, hu2⟩)).intervalIntegrable)
    ((hcf.mono (uIcc_subset_Icc ⟨hu1, hu2⟩ ⟨hv1, hv2⟩)).intervalIntegrable)
  linarith [h1, h2, h3]

/-- Cell-level agreement for all four functions `(pwW, pwP, pwH, pwJ)` using the prefix-sum recurrences! -/
lemma pw_agree_on_cell {wt st s2t s3t : NTree}
    (hpref : ∀ i, i + 1 < lastC →
      let u := wAt wt i; let v := wAt wt (i + 1)
      st.get 15 (i + 1) = st.get 15 i + u + v ∧
      s2t.get 15 (i + 1) = s2t.get 15 i + 3 * st.get 15 i + 2 * u + v ∧
      s3t.get 15 (i + 1) = s3t.get 15 i + 4 * s2t.get 15 i + 6 * st.get 15 i + 3 * u + v)
    {i : ℕ} (hi : i < lastIdx) {x : ℝ} (hx : x ∈ Icc (gridPt i) (gridPt (i + 1))) :
    pwW wt x = cellPolyW wt i x ∧
    pwP wt st x = cellPolyP wt st i x ∧
    pwH wt st s2t x = cellPolyH wt st s2t i x ∧
    pwJ wt st s2t s3t x = cellPolyJ wt st s2t s3t i x := by
  by_cases hlt : x < gridPt (i + 1)
  · have hci := cellIdx_eq_on_Ico hi hx.1 hlt
    unfold pwW pwP pwH pwJ; rw [hci]; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hxeq : x = gridPt (i + 1) := le_antisymm hx.2 (le_of_not_gt hlt)
    subst hxeq
    have hn : (nGrid : ℝ) ≠ 0 := by unfold nGrid; norm_num
    have ht1 : (gridPt (i + 1) - gridPt i) * (nGrid : ℝ) = 1 := by
      unfold gridPt; push_cast; field_simp [hn]; ring
    by_cases hi1 : i + 1 < lastIdx
    · have hci : cellIdx (gridPt (i + 1)) = i + 1 := cellIdx_gridPt hi1
      have ht0 : (gridPt (i + 1) - gridPt (i + 1)) * (nGrid : ℝ) = 0 := by ring
      have hp := hpref i (by unfold lastC lastIdx at *; omega)
      have hp1 : (st.get 15 (i + 1) : ℝ) = (st.get 15 i : ℝ) + (wAt wt i : ℝ) + (wAt wt (i + 1) : ℝ) := by exact_mod_cast hp.1
      have hp2 : (s2t.get 15 (i + 1) : ℝ) = (s2t.get 15 i : ℝ) + 3 * (st.get 15 i : ℝ) + 2 * (wAt wt i : ℝ) + (wAt wt (i + 1) : ℝ) := by exact_mod_cast hp.2.1
      have hp3 : (s3t.get 15 (i + 1) : ℝ) = (s3t.get 15 i : ℝ) + 4 * (s2t.get 15 i : ℝ) + 6 * (st.get 15 i : ℝ) + 3 * (wAt wt i : ℝ) + (wAt wt (i + 1) : ℝ) := by exact_mod_cast hp.2.2
      unfold pwW pwP pwH pwJ; rw [hci]
      unfold cellPolyW cellPolyP cellPolyH cellPolyJ
      rw [ht0, ht1, hp1, hp2, hp3]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · have hilast : i + 1 = lastIdx := by omega
      have hci : cellIdx (gridPt (i + 1)) = i := by rw [hilast, cellIdx_at_last]; omega
      unfold pwW pwP pwH pwJ; rw [hci]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Exact `QInt.toReal` Homomorphisms -/

/-- Rational value of `q : Cert.QInt` in `ℝ`. -/
noncomputable def qToReal (q : QInt) : ℝ := (q.num : ℝ) / (q.den : ℝ)

/-- Positive-denominator invariant for `Cert.QInt`. -/
def qPos (q : QInt) : Prop := 0 < q.den

lemma qRed_pos {q : QInt} (hq : qPos q) : qPos (QInt.red q) := by
  unfold QInt.red qPos at *
  set g : Int := Int.ofNat (Nat.gcd q.num.natAbs q.den.natAbs)
  by_cases hg : g ≤ 1
  · rw [if_pos hg]; exact hq
  · rw [if_neg hg]
    have hg_pos : (0 : ℤ) < g := by omega
    have hg_dvd : g ∣ q.den := by
      dsimp only [g]
      have h1 : Nat.gcd q.num.natAbs q.den.natAbs ∣ q.den.natAbs := Nat.gcd_dvd_right _ _
      have h2 : (Nat.gcd q.num.natAbs q.den.natAbs : ℤ) ∣ (q.den.natAbs : ℤ) := Int.ofNat_dvd.mpr h1
      rwa [Int.natAbs_of_nonneg hq.le] at h2
    obtain ⟨k, hk⟩ := hg_dvd
    have hk_pos : 0 < k := by nlinarith
    have hdiv : q.den / g = k := by rw [hk, Int.mul_ediv_cancel_left k hg_pos.ne']
    simpa [hdiv] using hk_pos

lemma qRed_toReal {q : QInt} (hq : qPos q) : qToReal (QInt.red q) = qToReal q := by
  unfold QInt.red qToReal
  set g : Int := Int.ofNat (Nat.gcd q.num.natAbs q.den.natAbs)
  by_cases hg : g ≤ 1
  · rw [if_pos hg]
  · rw [if_neg hg]
    have hg_pos : (0 : ℤ) < g := by omega
    have hd1 : g ∣ q.num := by
      dsimp only [g]
      have h1 : Nat.gcd q.num.natAbs q.den.natAbs ∣ q.num.natAbs := Nat.gcd_dvd_left _ _
      exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h1)
    have hd2 : g ∣ q.den := by
      dsimp only [g]
      have h1 : Nat.gcd q.num.natAbs q.den.natAbs ∣ q.den.natAbs := Nat.gcd_dvd_right _ _
      exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h1)
    obtain ⟨a, ha⟩ := hd1
    obtain ⟨b, hb⟩ := hd2
    have h1 : q.num / g = a := by rw [ha, Int.mul_ediv_cancel_left a hg_pos.ne']
    have h2 : q.den / g = b := by rw [hb, Int.mul_ediv_cancel_left b hg_pos.ne']
    dsimp only; rw [h1, h2, ha, hb]; push_cast
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hbR : (b : ℝ) ≠ 0 := by
      have : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hb; unfold qPos at hq; omega
      exact_mod_cast this
    field_simp [hgR, hbR]

lemma qAdd_spec {x y : QInt} (hx : qPos x) (hy : qPos y) :
    qPos (x + y) ∧ qToReal (x + y) = qToReal x + qToReal y := by
  have h0 : qPos ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩ := mul_pos hx hy
  refine ⟨qRed_pos h0, ?_⟩
  change qToReal (QInt.red ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩) = _
  rw [qRed_toReal h0]; unfold qToReal; dsimp only; push_cast
  have hxR : (x.den : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyR : (y.den : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp [hxR, hyR]

lemma qSub_spec {x y : QInt} (hx : qPos x) (hy : qPos y) :
    qPos (x - y) ∧ qToReal (x - y) = qToReal x - qToReal y := by
  have h0 : qPos ⟨x.num * y.den - y.num * x.den, x.den * y.den⟩ := mul_pos hx hy
  refine ⟨qRed_pos h0, ?_⟩
  change qToReal (QInt.red ⟨x.num * y.den - y.num * x.den, x.den * y.den⟩) = _
  rw [qRed_toReal h0]; unfold qToReal; dsimp only; push_cast
  have hxR : (x.den : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyR : (y.den : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp [hxR, hyR]

lemma qMul_spec {x y : QInt} (hx : qPos x) (hy : qPos y) :
    qPos (x * y) ∧ qToReal (x * y) = qToReal x * qToReal y := by
  have h0 : qPos ⟨x.num * y.num, x.den * y.den⟩ := mul_pos hx hy
  refine ⟨qRed_pos h0, ?_⟩
  change qToReal (QInt.red ⟨x.num * y.num, x.den * y.den⟩) = _
  rw [qRed_toReal h0]; unfold qToReal; dsimp only; push_cast
  have hxR : (x.den : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyR : (y.den : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp [hxR, hyR]

lemma qDiv_spec {x y : QInt} (hx : qPos x) (hy : qPos y) (hy0 : y.num ≠ 0) :
    qPos (x / y) ∧ qToReal (x / y) = qToReal x / qToReal y := by
  change qPos (QInt.mk' (x.num * y.den) (x.den * y.num)) ∧
         qToReal (QInt.mk' (x.num * y.den) (x.den * y.num)) = _
  unfold QInt.mk'
  have hxR : (x.den : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyR : (y.den : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hynR : (y.num : ℝ) ≠ 0 := by exact_mod_cast hy0
  by_cases hneg : x.den * y.num < 0
  · rw [if_pos hneg]
    have h0 : qPos ⟨-(x.num * y.den), -(x.den * y.num)⟩ := by unfold qPos; dsimp only; omega
    refine ⟨qRed_pos h0, ?_⟩
    rw [qRed_toReal h0]; unfold qToReal; dsimp only; push_cast; field_simp [hxR, hyR, hynR]
  · rw [if_neg hneg]
    have h0 : qPos ⟨x.num * y.den, x.den * y.num⟩ := by
      unfold qPos; dsimp only; have hne : x.den * y.num ≠ 0 := mul_ne_zero hx.ne' hy0; omega
    refine ⟨qRed_pos h0, ?_⟩
    rw [qRed_toReal h0]; unfold qToReal; dsimp only; push_cast; field_simp [hxR, hyR, hynR]

lemma qNeg_spec {x : QInt} (hx : qPos x) : qPos (-x) ∧ qToReal (-x) = -qToReal x := by
  refine ⟨hx, ?_⟩; change ((-x.num : ℤ) : ℝ) / (x.den : ℝ) = -((x.num : ℝ) / (x.den : ℝ)); push_cast; ring

lemma qAbs_spec {x : QInt} (hx : qPos x) : qPos (QInt.abs x) ∧ qToReal (QInt.abs x) = |qToReal x| := by
  unfold QInt.abs qToReal
  have hxR : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast hx
  by_cases h : x.num < 0
  · rw [if_pos h]; refine ⟨hx, ?_⟩
    dsimp only; push_cast
    have : (x.num : ℝ) / (x.den : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) hxR
    rw [abs_of_neg this]; ring
  · rw [if_neg h]; refine ⟨hx, ?_⟩
    have : 0 ≤ (x.num : ℝ) / (x.den : ℝ) := div_nonneg (by exact_mod_cast (show 0 ≤ x.num by omega)) hxR.le
    rw [abs_of_nonneg this]

lemma qLe_iff {x y : QInt} (hx : qPos x) (hy : qPos y) :
    QInt.le x y = true ↔ qToReal x ≤ qToReal y := by
  unfold QInt.le qToReal
  rw [decide_eq_true_eq]
  have hxR : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast hx
  have hyR : (0 : ℝ) < (y.den : ℝ) := by exact_mod_cast hy
  rw [div_le_div_iff₀ hxR hyR]
  exact_mod_cast Iff.rfl

lemma qLt_iff {x y : QInt} (hx : qPos x) (hy : qPos y) :
    QInt.lt x y = true ↔ qToReal x < qToReal y := by
  unfold QInt.lt qToReal
  rw [decide_eq_true_eq]
  have hxR : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast hx
  have hyR : (0 : ℝ) < (y.den : ℝ) := by exact_mod_cast hy
  rw [div_lt_div_iff₀ hxR hyR]
  exact_mod_cast Iff.rfl

lemma qMin_spec {x y : QInt} (hx : qPos x) (hy : qPos y) :
    qPos (QInt.min x y) ∧ qToReal (QInt.min x y) = min (qToReal x) (qToReal y) := by
  unfold QInt.min
  by_cases h : QInt.le x y = true
  · rw [if_pos h]; exact ⟨hx, (min_eq_left ((qLe_iff hx hy).mp h)).symm⟩
  · rw [if_neg h]; have hgt : qToReal y < qToReal x := lt_of_not_ge (fun hle => h ((qLe_iff hx hy).mpr hle))
    exact ⟨hy, (min_eq_right hgt.le).symm⟩

lemma qMax_spec {x y : QInt} (hx : qPos x) (hy : qPos y) :
    qPos (QInt.max x y) ∧ qToReal (QInt.max x y) = max (qToReal x) (qToReal y) := by
  unfold QInt.max
  by_cases h : QInt.le x y = true
  · rw [if_pos h]; exact ⟨hy, (max_eq_right ((qLe_iff hx hy).mp h)).symm⟩
  · rw [if_neg h]; have hgt : qToReal y < qToReal x := lt_of_not_ge (fun hle => h ((qLe_iff hx hy).mpr hle))
    exact ⟨hx, (max_eq_left hgt.le).symm⟩

/-! ### Exact `primPos`, `evalWQ`, `evalPQ`, `evalPHJQ` Real Bridges -/

/-- Exact integer-locator primitive identity: for `0 < d`, `0 ≤ pos < lastIdx * d`:
`(primPos wt st pos d : ℝ) / (2 * nGrid * wUnit * d^2) = pwP wt st (LC + pos / (nGrid * d))`. -/
lemma primPos_toReal {wt st : NTree} {pos d : ℤ} (hd : 0 < d) (hp0 : 0 ≤ pos)
    (hp1 : pos < (lastIdx : ℤ) * d) :
    (primPos wt st pos d : ℝ) / (2 * (nGrid : ℝ) * (wUnit : ℝ) * (d : ℝ) ^ 2) =
      pwP wt st (LC + (pos : ℝ) / ((nGrid : ℝ) * (d : ℝ))) := by
  set idx : ℕ := (pos / d).toNat
  set rem : ℤ := pos % d
  have hdiv_nn : 0 ≤ pos / d := Int.ediv_nonneg hp0 hd.le
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg pos hd.ne'
  have hrem_lt : rem < d := Int.emod_lt_of_pos pos hd
  have hdecomp : pos = d * (pos / d) + rem := (Int.mul_ediv_add_emod pos d).symm
  have hidx_cast : (idx : ℤ) = pos / d := Int.toNat_of_nonneg hdiv_nn
  have hidx_lt : idx < lastIdx := by
    have : pos / d < (lastIdx : ℤ) := Int.ediv_lt_of_lt_mul hd (by linarith)
    omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnR : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
  have huR : (0 : ℝ) < (wUnit : ℝ) := by unfold wUnit; norm_num
  set x : ℝ := LC + (pos : ℝ) / ((nGrid : ℝ) * (d : ℝ))
  have hx_ge : gridPt idx ≤ x := by
    unfold gridPt; dsimp only [x]
    have : (idx : ℝ) * (d : ℝ) ≤ (pos : ℝ) := by
      have : (idx : ℤ) * d ≤ pos := by rw [hidx_cast]; linarith
      exact_mod_cast this
    have hdiv : (idx : ℝ) / (nGrid : ℝ) ≤ (pos : ℝ) / ((nGrid : ℝ) * (d : ℝ)) := by
      rw [div_le_div_iff₀ hnR (mul_pos hnR hdR)]; nlinarith
    linarith
  have hx_lt : x < gridPt (idx + 1) := by
    unfold gridPt; dsimp only [x]; push_cast
    have : (pos : ℝ) < ((idx : ℝ) + 1) * (d : ℝ) := by
      have : pos < ((idx : ℤ) + 1) * d := by rw [hidx_cast]; linarith
      exact_mod_cast this
    have hdiv : (pos : ℝ) / ((nGrid : ℝ) * (d : ℝ)) < ((idx : ℝ) + 1) / (nGrid : ℝ) := by
      rw [div_lt_div_iff₀ (mul_pos hnR hdR) hnR]; nlinarith
    linarith
  have hci : cellIdx x = idx := cellIdx_eq_on_Ico hidx_lt hx_ge hx_lt
  have ht_eq : (x - gridPt idx) * (nGrid : ℝ) = (rem : ℝ) / (d : ℝ) := by
    unfold gridPt; dsimp only [x]
    have hpR : (pos : ℝ) = (d : ℝ) * (idx : ℝ) + (rem : ℝ) := by
      have : pos = d * (idx : ℤ) + rem := by rw [hidx_cast]; exact hdecomp
      exact_mod_cast this
    rw [hpR]; field_simp [hnR.ne', hdR.ne']; ring
  unfold pwP; rw [hci]; unfold cellPolyP primPos
  dsimp only; rw [ht_eq]
  push_cast
  field_simp [hnR.ne', huR.ne', hdR.ne']; ring

lemma evalWQ_spec {wt : NTree} {q : QInt} (hq : qPos q)
    (hlo : LC ≤ qToReal q) (hhi : qToReal q < RC) :
    qPos (evalWQ wt q) ∧ qToReal (evalWQ wt q) = pwW wt (qToReal q) := by
  unfold evalWQ
  set qNum := nC * (2 * q.num + q.den)
  set qDen := 2 * q.den
  have hqd_pos : 0 < qDen := by dsimp only [qDen]; unfold qPos at hq; omega
  have hqn_nn : 0 ≤ qNum := by
    have hqR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hq
    have : -(1 : ℝ) / 2 ≤ (q.num : ℝ) / (q.den : ℝ) := hlo
    have : -(q.den : ℝ) ≤ 2 * (q.num : ℝ) := by rw [div_le_div_iff₀ (by norm_num) hqR] at this; linarith
    have : 0 ≤ 2 * q.num + q.den := by
      have : (0 : ℝ) ≤ (2 * q.num + q.den : ℤ) := by push_cast; linarith
      exact_mod_cast this
    dsimp only [qNum]; unfold nC; nlinarith
  have hqn_lt : qNum < (lastIdx : ℤ) * qDen := by
    have hqR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hq
    have : (q.num : ℝ) / (q.den : ℝ) < 5 / 6 := hhi
    have : 6 * (q.num : ℝ) < 5 * (q.den : ℝ) := by rw [div_lt_div_iff₀ hqR (by norm_num)] at this; linarith
    have : 6 * q.num < 5 * q.den := by exact_mod_cast (show (6 * q.num : ℤ) < (5 * q.den : ℤ) by
      have : ((6 * q.num : ℤ) : ℝ) < ((5 * q.den : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this)
    dsimp only [qNum, qDen]; unfold nC lastIdx; omega
  have hpos_pre : qPos ⟨qDen * wAt wt (qNum / qDen).toNat +
      qNum % qDen * (wAt wt ((qNum / qDen).toNat + 1) - wAt wt (qNum / qDen).toNat), unitC * qDen⟩ := by
    unfold qPos unitC; dsimp only; positivity
  refine ⟨qRed_pos hpos_pre, ?_⟩
  rw [qRed_toReal hpos_pre]
  set idx : ℕ := (qNum / qDen).toNat
  set rem : ℤ := qNum % qDen
  have hidx_cast : (idx : ℤ) = qNum / qDen := Int.toNat_of_nonneg (Int.ediv_nonneg hqn_nn hqd_pos.le)
  have hidx_lt : idx < lastIdx := by
    have : qNum / qDen < (lastIdx : ℤ) := Int.ediv_lt_of_lt_mul hqd_pos (by linarith)
    omega
  have hdecomp : qNum = qDen * (idx : ℤ) + rem := by rw [hidx_cast]; exact (Int.mul_ediv_add_emod qNum qDen).symm
  have hqR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hq
  have hqdR : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqd_pos
  have hnR : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
  have huR : (0 : ℝ) < (wUnit : ℝ) := by unfold wUnit; norm_num
  have hrel : (qToReal q - LC) * (nGrid : ℝ) = (qNum : ℝ) / (qDen : ℝ) := by
    unfold qToReal LC; dsimp only [qNum, qDen]; unfold nC nGrid; push_cast; field_simp [hqR.ne']; ring
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg qNum hqd_pos.ne'
  have hrem_lt : rem < qDen := Int.emod_lt_of_pos qNum hqd_pos
  have hx_ge : gridPt idx ≤ qToReal q := by
    unfold gridPt; have : (idx : ℝ) ≤ (qNum : ℝ) / (qDen : ℝ) := by
      rw [le_div_iff₀ hqdR]; have : (idx : ℤ) * qDen ≤ qNum := by linarith
      exact_mod_cast this
    rw [← hrel] at this
    have := (div_le_iff₀ hnR).mpr (by linarith : (idx : ℝ) ≤ (qToReal q - LC) * (nGrid : ℝ))
    linarith
  have hx_lt : qToReal q < gridPt (idx + 1) := by
    unfold gridPt; push_cast
    have : (qNum : ℝ) / (qDen : ℝ) < (idx : ℝ) + 1 := by
      rw [div_lt_iff₀ hqdR]; have : qNum < ((idx : ℤ) + 1) * qDen := by linarith
      exact_mod_cast this
    rw [← hrel] at this
    have := (lt_div_iff₀ hnR).mpr (by linarith : (qToReal q - LC) * (nGrid : ℝ) < (idx : ℝ) + 1)
    linarith
  have hci : cellIdx (qToReal q) = idx := cellIdx_eq_on_Ico hidx_lt hx_ge hx_lt
  have ht_eq : (qToReal q - gridPt idx) * (nGrid : ℝ) = (rem : ℝ) / (qDen : ℝ) := by
    have : (qToReal q - gridPt idx) * (nGrid : ℝ) = (qToReal q - LC) * (nGrid : ℝ) - (idx : ℝ) := by
      unfold gridPt; field_simp [hnR.ne']; ring
    rw [this, hrel]
    have hqNumR : (qNum : ℝ) = (qDen : ℝ) * (idx : ℝ) + (rem : ℝ) := by exact_mod_cast hdecomp
    rw [hqNumR]; field_simp [hqdR.ne']; ring
  unfold pwW; rw [hci]; unfold cellPolyW
  dsimp only; rw [ht_eq]; unfold qToReal
  have hu_eq : (unitC : ℝ) = (wUnit : ℝ) := by unfold unitC wUnit; norm_num
  push_cast; rw [hu_eq]; field_simp [hqdR.ne', huR.ne']

lemma evalPHJQ_spec {wt st s2t s3t : NTree} {q : QInt} (hq : qPos q)
    (hlo : LC ≤ qToReal q) (hhi : qToReal q < RC) :
    let r := evalPHJQ wt st s2t s3t q
    qPos r.1 ∧ qPos r.2.1 ∧ qPos r.2.2 ∧
    qToReal r.1 = pwP wt st (qToReal q) ∧
    qToReal r.2.1 = pwH wt st s2t (qToReal q) ∧
    qToReal r.2.2 = pwJ wt st s2t s3t (qToReal q) := by
  dsimp only [evalPHJQ]
  set qNum := nC * (2 * q.num + q.den)
  set qDen := 2 * q.den
  have hqd_pos : 0 < qDen := by dsimp only [qDen]; unfold qPos at hq; omega
  have hqn_nn : 0 ≤ qNum := by
    have hqR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hq
    have : -(1 : ℝ) / 2 ≤ (q.num : ℝ) / (q.den : ℝ) := hlo
    have : -(q.den : ℝ) ≤ 2 * (q.num : ℝ) := by rw [div_le_div_iff₀ (by norm_num) hqR] at this; linarith
    have : 0 ≤ 2 * q.num + q.den := by
      have : (0 : ℝ) ≤ (2 * q.num + q.den : ℤ) := by push_cast; linarith
      exact_mod_cast this
    dsimp only [qNum]; unfold nC; nlinarith
  have hqn_lt : qNum < (lastIdx : ℤ) * qDen := by
    have hqR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hq
    have : (q.num : ℝ) / (q.den : ℝ) < 5 / 6 := hhi
    have : 6 * (q.num : ℝ) < 5 * (q.den : ℝ) := by rw [div_lt_div_iff₀ hqR (by norm_num)] at this; linarith
    have : 6 * q.num < 5 * q.den := by
      have : ((6 * q.num : ℤ) : ℝ) < ((5 * q.den : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    dsimp only [qNum, qDen]; unfold nC lastIdx; omega
  have hp1 : ∀ n : ℤ, qPos ⟨n, 2 * nC * unitC * (qDen * qDen)⟩ := fun _ => by unfold qPos nC unitC; dsimp only; positivity
  have hp2 : ∀ n : ℤ, qPos ⟨n, 6 * nC * nC * unitC * (qDen * qDen * qDen)⟩ := fun _ => by unfold qPos nC unitC; dsimp only; positivity
  have hp3 : ∀ n : ℤ, qPos ⟨n, 24 * nC * nC * nC * unitC * (qDen * qDen * qDen * qDen)⟩ := fun _ => by unfold qPos nC unitC; dsimp only; positivity
  set idx : ℕ := (qNum / qDen).toNat
  set rem : ℤ := qNum % qDen
  have hidx_cast : (idx : ℤ) = qNum / qDen := Int.toNat_of_nonneg (Int.ediv_nonneg hqn_nn hqd_pos.le)
  have hidx_lt : idx < lastIdx := by
    have : qNum / qDen < (lastIdx : ℤ) := Int.ediv_lt_of_lt_mul hqd_pos (by linarith)
    omega
  have hdecomp : qNum = qDen * (idx : ℤ) + rem := by rw [hidx_cast]; exact (Int.mul_ediv_add_emod qNum qDen).symm
  have hqR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hq
  have hqdR : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqd_pos
  have hnR : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
  have huR : (0 : ℝ) < (wUnit : ℝ) := by unfold wUnit; norm_num
  have hrel : (qToReal q - LC) * (nGrid : ℝ) = (qNum : ℝ) / (qDen : ℝ) := by
    unfold qToReal LC; dsimp only [qNum, qDen]; unfold nC nGrid; push_cast; field_simp [hqR.ne']; ring
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg qNum hqd_pos.ne'
  have hrem_lt : rem < qDen := Int.emod_lt_of_pos qNum hqd_pos
  have hx_ge : gridPt idx ≤ qToReal q := by
    unfold gridPt
    have : (idx : ℝ) ≤ (qNum : ℝ) / (qDen : ℝ) := by
      rw [le_div_iff₀ hqdR]
      have : (idx : ℤ) * qDen ≤ qNum := by linarith
      exact_mod_cast this
    rw [← hrel] at this
    linarith [(div_le_iff₀ hnR).mpr (by linarith : (idx : ℝ) ≤ (qToReal q - LC) * (nGrid : ℝ))]
  have hx_lt : qToReal q < gridPt (idx + 1) := by
    unfold gridPt; push_cast
    have : (qNum : ℝ) / (qDen : ℝ) < (idx : ℝ) + 1 := by
      rw [div_lt_iff₀ hqdR]
      have : qNum < ((idx : ℤ) + 1) * qDen := by linarith
      exact_mod_cast this
    rw [← hrel] at this
    linarith [(lt_div_iff₀ hnR).mpr (by linarith : (qToReal q - LC) * (nGrid : ℝ) < (idx : ℝ) + 1)]
  have hci : cellIdx (qToReal q) = idx := cellIdx_eq_on_Ico hidx_lt hx_ge hx_lt
  have ht_eq : (qToReal q - gridPt idx) * (nGrid : ℝ) = (rem : ℝ) / (qDen : ℝ) := by
    have : (qToReal q - gridPt idx) * (nGrid : ℝ) = (qToReal q - LC) * (nGrid : ℝ) - (idx : ℝ) := by
      unfold gridPt; field_simp [hnR.ne']; ring
    rw [this, hrel]
    have hqNumR : (qNum : ℝ) = (qDen : ℝ) * (idx : ℝ) + (rem : ℝ) := by exact_mod_cast hdecomp
    rw [hqNumR]; field_simp [hqdR.ne']; ring
  have hn_eq : (nC : ℝ) = (nGrid : ℝ) := by unfold nC nGrid; norm_num
  have hu_eq : (unitC : ℝ) = (wUnit : ℝ) := by unfold unitC wUnit; norm_num
  refine ⟨qRed_pos (hp1 _), qRed_pos (hp2 _), qRed_pos (hp3 _), ?_, ?_, ?_⟩
  · rw [qRed_toReal (hp1 _)]; unfold pwP; rw [hci]; unfold cellPolyP
    dsimp only; rw [ht_eq]; unfold qToReal; push_cast; rw [hn_eq, hu_eq]; field_simp [hnR.ne', huR.ne', hqdR.ne']
  · rw [qRed_toReal (hp2 _)]; unfold pwH; rw [hci]; unfold cellPolyH
    dsimp only; rw [ht_eq]; unfold qToReal; push_cast; rw [hn_eq, hu_eq]; field_simp [hnR.ne', huR.ne', hqdR.ne']
  · rw [qRed_toReal (hp3 _)]; unfold pwJ; rw [hci]; unfold cellPolyJ
    dsimp only; rw [ht_eq]; unfold qToReal; push_cast; rw [hn_eq, hu_eq]; field_simp [hnR.ne', huR.ne', hqdR.ne']

lemma evalPQ_spec {wt st : NTree} {q : QInt} (hq : qPos q)
    (hlo : LC ≤ qToReal q) (hhi : qToReal q < RC) :
    qPos (evalPQ wt st q) ∧ qToReal (evalPQ wt st q) = pwP wt st (qToReal q) := by
  have h := evalPHJQ_spec (wt := wt) (st := st) (s2t := st) (s3t := st) hq hlo hhi
  exact ⟨h.1, h.2.2.2.1⟩

/-! ### Exact `QInt` Constant Identities -/

lemma qConst_vals :
    (qPos qB ∧ qToReal qB = BC) ∧ (qPos qG ∧ qToReal qG = gC) ∧
    (qPos qT ∧ qToReal qT = TC) ∧ (qPos qKappa ∧ qToReal qKappa = κC) ∧
    (qPos qR ∧ qToReal qR = rC) ∧ (qPos qLo ∧ qToReal qLo = loC) ∧
    (qPos qHi ∧ qToReal qHi = hiC) ∧ (qPos qHalf ∧ qToReal qHalf = 1 / 2) ∧
    (qPos qLam ∧ qToReal qLam = lamC) ∧ (qPos qG0 ∧ qToReal qG0 = γ0C) ∧
    (qPos qG1 ∧ qToReal qG1 = γ1C) ∧ (qPos qP1 ∧ qToReal qP1 = p1C) ∧
    (qPos qP2 ∧ qToReal qP2 = p2C) ∧ (qPos qAlpha0 ∧ qToReal qAlpha0 = α0C) ∧
    (qPos qAlpha1 ∧ qToReal qAlpha1 = α1C) ∧ (qPos qChiNeg ∧ qToReal qChiNeg = χNegC) ∧
    (qPos qChiPos ∧ qToReal qChiPos = χPosC) ∧ (qPos qMix ∧ qToReal qMix = mMixC) := by
  unfold qPos qToReal qB qG qT qKappa qR qLo qHi qHalf qLam qG0 qG1 qP1 qP2 qAlpha0 qAlpha1 qChiNeg qChiPos qMix
    γ0C γ1C p1C p2C α0C α1C χNegC χPosC mMixC b0C b1C BC gC TC κC rC loC hiC lamC
  norm_num

lemma qOfInt_spec (a : Int) : qPos (qOfInt a) ∧ qToReal (qOfInt a) = (a : ℝ) := by
  unfold qPos qToReal qOfInt; simp

lemma edgesQ_spec {x b : QInt} (hx : qPos x) (hb : qPos b) :
    let r := edgesQ x b
    qPos r.1 ∧ qPos r.2.1 ∧ qPos r.2.2.1 ∧ qPos r.2.2.2 ∧
    (qToReal r.1, qToReal r.2.1, qToReal r.2.2.1, qToReal r.2.2.2) =
      edgesReal (qToReal x) (qToReal b) := by
  have hc := qConst_vals
  dsimp only [edgesQ, edgesReal]
  have hgx := qMul_spec hc.2.1.1 hx
  have hbx := qMul_spec hb hx
  have hbxm := qSub_spec hbx.1 hc.2.2.2.2.2.2.2.1.1
  have hmx := qMax_spec hgx.1 hbxm.1
  have hA := qAdd_spec hmx.1 hc.2.2.2.2.2.1.1
  have hbg := qSub_spec hb hc.2.1.1
  have hbgx := qMul_spec hbg.1 hx
  have h1 := qOfInt_spec 1
  have h0 := qOfInt_spec 0
  have hA1 := qAdd_spec hA.1 h1.1
  have hmn0 := qMin_spec h0.1 hbgx.1
  have hU := qAdd_spec hA1.1 hmn0.1
  have hm2 := qOfInt_spec (-2)
  have hD := qMul_spec hm2.1 hA.1
  have hmx0 := qMax_spec h0.1 hbgx.1
  have hmn12 := qMin_spec hc.2.2.2.2.2.2.2.1.1 hmx0.1
  have h2 := qOfInt_spec 2
  have h2m := qMul_spec h2.1 hmn12.1
  have hE := qSub_spec hD.1 h2m.1
  refine ⟨hA.1, hU.1, hD.1, hE.1, ?_⟩
  simp only [hU.2, hD.2, hE.2, hA1.2, hA.2, hmn0.2, h2m.2, hmn12.2, hmx0.2, hbgx.2, hbg.2,
      hmx.2, hgx.2, hbxm.2, hbx.2, h1.2, h0.2, hm2.2, h2.2,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      hc.2.1.2, hc.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.1.2]

lemma quadIntQ_spec {u : QInt} (hu : qPos u) :
    qPos (quadIntQ u) ∧ qToReal (quadIntQ u) = quadIntReal (qToReal u) := by
  have hc := qConst_vals
  dsimp only [quadIntQ, quadIntReal]
  have hru := qSub_spec hc.2.2.2.2.1.1 hu
  have ht1 := qMul_spec hc.2.2.2.2.2.2.2.2.2.1.1 hru.1
  have hr2 := qMul_spec hc.2.2.2.2.1.1 hc.2.2.2.2.1.1
  have hu2 := qMul_spec hu hu
  have hru2 := qSub_spec hr2.1 hu2.1
  have ht2a := qMul_spec hc.2.2.2.2.2.2.2.2.2.2.1.1 hru2.1
  have h2 := qOfInt_spec 2
  have ht2 := qDiv_spec ht2a.1 h2.1 (by decide)
  have htot := qAdd_spec ht1.1 ht2.1
  refine ⟨htot.1, ?_⟩
  rw [htot.2, ht1.2, hru.2, ht2.2, ht2a.2, hru2.2, hr2.2, hu2.2, h2.2,
      hc.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.2.1.2]
  ring

lemma evalRstarQ_spec {wt st : NTree} {x : QInt} (hx : qPos x)
    (hx1 : LC ≤ qToReal x) (hbx : BC * qToReal x ≤ 1 / 2) :
    qPos (evalRstarQ wt st x) ∧ qToReal (evalRstarQ wt st x) = RstarFun (pwP wt st) BC (qToReal x) := by
  have hc := qConst_vals
  have hEd := edgesQ_spec hx hc.1.1
  set A := (edgesQ x qB).1
  set U := (edgesQ x qB).2.1
  set D := (edgesQ x qB).2.2.1
  set E := (edgesQ x qB).2.2.2
  have hEd_r : (qToReal A, qToReal U, qToReal D, qToReal E) = edgesReal (qToReal x) BC := by
    rw [← hc.1.2]; exact hEd.2.2.2.2
  have heb := edgesReal_bounds (by unfold BC; norm_num) (le_refl BC) hx1 hbx
  rw [← hEd_r] at heb
  have hE0 := qMin_spec hc.2.2.2.2.1.1 hEd.2.2.2.1
  have htp := qMin_spec hc.2.2.2.2.1.1 hEd.2.1
  have hPU := evalPQ_spec (wt := wt) (st := st) hEd.2.1 (le_trans heb.1.le heb.2.1.le) heb.2.2.1
  have hPA := evalPQ_spec (wt := wt) (st := st) hEd.1 heb.1.le (lt_trans heb.2.1 heb.2.2.1)
  have hPD := evalPQ_spec (wt := wt) (st := st) hEd.2.2.1 (le_trans heb.2.2.2.1.le heb.2.2.2.2.1) heb.2.2.2.2.2.1
  have hPE := evalPQ_spec (wt := wt) (st := st) hEd.2.2.2.1 heb.2.2.2.1.le (lt_of_le_of_lt heb.2.2.2.2.1 heb.2.2.2.2.2.1)
  have hA_r : qToReal A ≤ rC := by linarith [heb.2.2.2.2.2.2.1, rC_bounds.1]
  have htp_in : qToReal (QInt.min qR U) ∈ Icc LC rC := by
    rw [htp.2, hc.2.2.2.2.1.2]
    exact ⟨le_min (by unfold LC rC; norm_num) (le_trans heb.1.le heb.2.1.le), min_le_left _ _⟩
  have hE0_in : qToReal (QInt.min qR E) ∈ Icc LC rC := by
    rw [hE0.2, hc.2.2.2.2.1.2]
    exact ⟨le_min (by unfold LC rC; norm_num) heb.2.2.2.1.le, min_le_left _ _⟩
  have hg_in : ∀ s : QInt, qPos s → qToReal s ∈ Icc LC rC →
      qPos (qG * s + qLo) ∧ LC ≤ qToReal (qG * s + qLo) ∧ qToReal (qG * s + qLo) < RC ∧
      qToReal (qG * s + qLo) = gC * qToReal s + loC := fun s hs hsr => by
    have h1 := qMul_spec hc.2.1.1 hs
    have h2 := qAdd_spec h1.1 hc.2.2.2.2.2.1.1
    have hval : qToReal (qG * s + qLo) = gC * qToReal s + loC := by rw [h2.2, h1.2, hc.2.1.2, hc.2.2.2.2.2.1.2]
    have hbox := gs_lo_in_A_box hsr.1 hsr.2
    refine ⟨h2.1, ?_, ?_, hval⟩
    · rw [hval]; exact (A_box_sub_Icc hbox).1
    · rw [hval]; linarith [hbox.2, show A_hiC < RC by rw [A_hiC_eq]; unfold RC; norm_num]
  have hgtp := hg_in _ htp.1 htp_in
  have hgA := hg_in _ hEd.1 ⟨heb.1.le, hA_r⟩
  have hgr := hg_in _ hc.2.2.2.2.1.1 ⟨by rw [hc.2.2.2.2.1.2]; unfold LC rC; norm_num, by rw [hc.2.2.2.2.1.2]⟩
  have hgE0 := hg_in _ hE0.1 hE0_in
  have hPgtp := evalPQ_spec (wt := wt) (st := st) hgtp.1 hgtp.2.1 hgtp.2.2.1
  have hPgA := evalPQ_spec (wt := wt) (st := st) hgA.1 hgA.2.1 hgA.2.2.1
  have hPgr := evalPQ_spec (wt := wt) (st := st) hgr.1 hgr.2.1 hgr.2.2.1
  have hPgE0 := evalPQ_spec (wt := wt) (st := st) hgE0.1 hgE0.2.1 hgE0.2.2.1
  -- All arithmetic steps in `evalRstarQ` preserve `qPos` and `qToReal`!
  unfold evalRstarQ
  change qPos _ ∧ _
  -- Evaluate subexpressions step by step
  have h2 := qOfInt_spec 2; have h3 := qOfInt_spec 3; have h4 := qOfInt_spec 4; have h0 := qOfInt_spec 0
  have hbaseV : qPos (((qOfInt 2) * (evalPQ wt st U - evalPQ wt st A) +
      evalPQ wt st D - evalPQ wt st E) / qOfInt 4) ∧
      qToReal (((qOfInt 2) * (evalPQ wt st U - evalPQ wt st A) +
      evalPQ wt st D - evalPQ wt st E) / qOfInt 4) =
      (2 * (pwP wt st (qToReal U) - pwP wt st (qToReal A)) + (pwP wt st (qToReal D) - pwP wt st (qToReal E))) / 4 := by
    have s1 := qSub_spec hPU.1 hPA.1
    have s2 := qMul_spec h2.1 s1.1
    have s3 := qAdd_spec s2.1 hPD.1
    have s4 := qSub_spec s3.1 hPE.1
    have s5 := qDiv_spec s4.1 h4.1 (by decide)
    refine ⟨s5.1, ?_⟩
    rw [s5.2, s4.2, s3.2, s2.2, s1.2, hPU.2, hPA.2, hPD.2, hPE.2, h2.2, h4.2]; ring
  have hpSum : qPos (evalPQ wt st (qG * QInt.min qR U + qLo) - evalPQ wt st (qG * A + qLo) -
      evalPQ wt st (qG * qR + qLo) + evalPQ wt st (qG * QInt.min qR E + qLo)) ∧
      qToReal (evalPQ wt st (qG * QInt.min qR U + qLo) - evalPQ wt st (qG * A + qLo) -
      evalPQ wt st (qG * qR + qLo) + evalPQ wt st (qG * QInt.min qR E + qLo)) =
      pwP wt st (gC * min (qToReal U) rC + loC) - pwP wt st (gC * qToReal A + loC) -
      pwP wt st (gC * rC + loC) + pwP wt st (gC * min rC (qToReal E) + loC) := by
    have s1 := qSub_spec hPgtp.1 hPgA.1
    have s2 := qSub_spec s1.1 hPgr.1
    have s3 := qAdd_spec s2.1 hPgE0.1
    refine ⟨s3.1, ?_⟩
    rw [s3.2, s2.2, s1.2, hPgtp.2, hPgA.2, hPgr.2, hPgE0.2,
        hgtp.2.2.2, hgA.2.2.2, hgr.2.2.2, hgE0.2.2.2, htp.2, hE0.2, hc.2.2.2.2.1.2, min_comm rC (qToReal U)]
  set tpQ := QInt.min qR U
  set E0Q := QInt.min qR E
  have hpolyF : qPos (qP1 * (tpQ * tpQ - A * A - qR * qR + E0Q * E0Q) / qOfInt 2 +
      qP2 * (tpQ * tpQ * tpQ - A * A * A - qR * qR * qR + E0Q * E0Q * E0Q) / qOfInt 3) ∧
      qToReal (qP1 * (tpQ * tpQ - A * A - qR * qR + E0Q * E0Q) / qOfInt 2 +
      qP2 * (tpQ * tpQ * tpQ - A * A * A - qR * qR * qR + E0Q * E0Q * E0Q) / qOfInt 3) =
      p1C * (min (qToReal U) rC ^ 2 - qToReal A ^ 2 - rC ^ 2 + min rC (qToReal E) ^ 2) / 2 +
      p2C * (min (qToReal U) rC ^ 3 - qToReal A ^ 3 - rC ^ 3 + min rC (qToReal E) ^ 3) / 3 := by
    have tp2 := qMul_spec htp.1 htp.1; have A2 := qMul_spec hEd.1 hEd.1
    have r2 := qMul_spec hc.2.2.2.2.1.1 hc.2.2.2.2.1.1; have E2 := qMul_spec hE0.1 hE0.1
    have d2a := qSub_spec tp2.1 A2.1; have d2b := qSub_spec d2a.1 r2.1; have d2c := qAdd_spec d2b.1 E2.1
    have m2 := qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.1.1 d2c.1
    have t2 := qDiv_spec m2.1 h2.1 (by decide)
    have tp3 := qMul_spec tp2.1 htp.1; have A3 := qMul_spec A2.1 hEd.1
    have r3 := qMul_spec r2.1 hc.2.2.2.2.1.1; have E3 := qMul_spec E2.1 hE0.1
    have d3a := qSub_spec tp3.1 A3.1; have d3b := qSub_spec d3a.1 r3.1; have d3c := qAdd_spec d3b.1 E3.1
    have m3 := qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.1.1 d3c.1
    have t3 := qDiv_spec m3.1 h3.1 (by decide)
    have hsum := qAdd_spec t2.1 t3.1
    refine ⟨hsum.1, ?_⟩
    rw [hsum.2, t2.2, m2.2, d2c.2, d2b.2, d2a.2,
        t3.2, m3.2, d3c.2, d3b.2, d3a.2, tp3.2, A3.2, r3.2, E3.2,
        tp2.2, A2.2, r2.2, E2.2,
        h2.2, h3.2, htp.2, hE0.2,
        hc.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.2.2.1.2,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.1.2, min_comm rC (qToReal U)]
    push_cast; ring
  have h2lam := qMul_spec h2.1 hc.2.2.2.2.2.2.2.2.1.1
  have h2lam_ne : ((qOfInt 2) * qLam).num ≠ 0 := by decide
  have hjV : qPos (( (evalPQ wt st (qG * tpQ + qLo) - evalPQ wt st (qG * A + qLo) -
      evalPQ wt st (qG * qR + qLo) + evalPQ wt st (qG * E0Q + qLo)) / qG +
      qKappa * (qP1 * (tpQ * tpQ - A * A - qR * qR + E0Q * E0Q) / qOfInt 2 +
      qP2 * (tpQ * tpQ * tpQ - A * A * A - qR * qR * qR + E0Q * E0Q * E0Q) / qOfInt 3) ) / ((qOfInt 2) * qLam)) ∧
      qToReal (( (evalPQ wt st (qG * tpQ + qLo) - evalPQ wt st (qG * A + qLo) -
      evalPQ wt st (qG * qR + qLo) + evalPQ wt st (qG * E0Q + qLo)) / qG +
      qKappa * (qP1 * (tpQ * tpQ - A * A - qR * qR + E0Q * E0Q) / qOfInt 2 +
      qP2 * (tpQ * tpQ * tpQ - A * A * A - qR * qR * qR + E0Q * E0Q * E0Q) / qOfInt 3) ) / ((qOfInt 2) * qLam)) =
      FFun (pwP wt st) (qToReal U) - FFun (pwP wt st) (qToReal A) - FFun (pwP wt st) rC + FFun (pwP wt st) (min rC (qToReal E)) := by
    have s1 := qDiv_spec hpSum.1 hc.2.1.1 (by decide)
    have s2 := qMul_spec hc.2.2.2.1.1 hpolyF.1
    have s3 := qAdd_spec s1.1 s2.1
    have s4 := qDiv_spec s3.1 h2lam.1 h2lam_ne
    refine ⟨s4.1, ?_⟩
    rw [s4.2, s3.2, s1.2, s2.2, h2lam.2, hpSum.2, hpolyF.2, h2.2, hc.2.1.2, hc.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.1.2]
    unfold FFun; rw [min_eq_left hA_r, min_self, min_eq_left (min_le_left rC (qToReal E))]; ring
  have hchiC : qPos (if QInt.lt (qOfInt 0) x then qChiPos else qChiNeg) ∧
      qToReal (if QInt.lt (qOfInt 0) x then qChiPos else qChiNeg) =
      if 0 < qToReal x then χPosC else χNegC := by
    have hlt := qLt_iff h0.1 hx
    rw [h0.2, Int.cast_zero] at hlt
    by_cases h : QInt.lt (qOfInt 0) x = true
    · rw [if_pos h, if_pos (hlt.mp h)]; exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [if_neg h, if_neg (fun hp => h (hlt.mpr hp))]; exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqA := quadIntQ_spec hEd.1
  have hqE0 := quadIntQ_spec hE0.1
  have hqA2 := qDiv_spec hqA.1 h2.1 (by decide)
  have hch1 := qAdd_spec hqA2.1 hqE0.1
  have hch := qAdd_spec hch1.1 hchiC.1
  have hkx := qMul_spec hc.2.2.2.1.1 hx
  have hkxj := qMul_spec hkx.1 hjV.1
  have hkxj2 := qDiv_spec hkxj.1 h2.1 (by decide)
  have hpart1 := qAdd_spec hbaseV.1 hkxj2.1
  have hk2 := qMul_spec hc.2.2.2.1.1 hc.2.2.2.1.1
  have hchx := qMul_spec hch.1 hx
  have hchx2 := qMul_spec hchx.1 hx
  have habsx := qAbs_spec hx
  have hmixx := qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 habsx.1
  have hbr := qAdd_spec hchx2.1 hmixx.1
  have hpart2 := qMul_spec hk2.1 hbr.1
  have htot := qSub_spec hpart1.1 hpart2.1
  refine ⟨htot.1, ?_⟩
  rw [htot.2, hpart1.2, hbaseV.2, hkxj2.2, hkxj.2, hkx.2, hjV.2,
      hpart2.2, hk2.2, hbr.2, hchx2.2, hchx.2, hch.2, hch1.2, hqA2.2, hqA.2, hqE0.2, hchiC.2,
      hmixx.2, habsx.2, h2.2, hE0.2, hc.2.2.2.1.2, hc.2.2.2.2.1.2,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  unfold RstarFun baseOpFun deltaOpFun
  rw [← hEd_r]; dsimp only; ring

/-! ### Exact Mark-Knot Integral Identity `evalMarkKnotQ = GHatFun` -/

/-- Exact `averageQ` integral identity: `(y - x) * (averageQ wt st s2t s3t p q).toReal = ∫ s in x..y, pwP wt st (p + (q-p)/(y-x)*(s-x))`. -/
lemma averageQ_integral {wt st s2t s3t : NTree}
    (hPH : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, pwP wt st s = pwH wt st s2t v - pwH wt st s2t u)
    {x y p q_ : QInt} (hx : qPos x) (hy : qPos y) (hp : qPos p) (hq : qPos q_)
    (hxy : qToReal x < qToReal y) (hneq : p = q_ ∨ qToReal p ≠ qToReal q_)
    (hp_in : LC ≤ qToReal p ∧ qToReal p < RC) (hq_in : LC ≤ qToReal q_ ∧ qToReal q_ < RC) :
    qPos (averageQ wt st s2t s3t p q_) ∧
    (qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t p q_) =
      ∫ s in (qToReal x)..(qToReal y),
        pwP wt st (qToReal p + ((qToReal q_ - qToReal p) / (qToReal y - qToReal x)) * (s - qToReal x)) := by
  have hp_sp := evalPHJQ_spec (wt := wt) (st := st) (s2t := s2t) (s3t := s3t) hp hp_in.1 hp_in.2
  have hq_sp := evalPHJQ_spec (wt := wt) (st := st) (s2t := s2t) (s3t := s3t) hq hq_in.1 hq_in.2
  unfold averageQ
  by_cases hbeq : (p == q_) = true
  · have hpq : p = q_ := eq_of_beq hbeq
    subst hpq
    simp only [hbeq, ↓reduceIte]
    refine ⟨hp_sp.1, ?_⟩
    rw [hp_sp.2.2.2.1]
    simp only [sub_self, zero_div, zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte]
    have hval : qToReal p ≠ qToReal q_ := by
      rcases hneq with rfl | hne
      · exact absurd (beq_self_eq_true p) hbeq
      · exact hne
    have hsub := qSub_spec hq hp
    have hnum_ne : (q_ - p).num ≠ 0 := fun hz => hval (by
      have : qToReal (q_ - p) = 0 := by unfold qToReal; rw [hz]; simp
      linarith [hsub.2])
    have hHsub := qSub_spec hq_sp.2.1 hp_sp.2.1
    have hdiv := qDiv_spec hHsub.1 hsub.1 hnum_ne
    refine ⟨hdiv.1, ?_⟩
    rw [hdiv.2, hHsub.2, hsub.2, hq_sp.2.2.2.2.1, hp_sp.2.2.2.2.1]
    set m : ℝ := (qToReal q_ - qToReal p) / (qToReal y - qToReal x)
    have hm_ne : m ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hval)) (sub_ne_zero.mpr hxy.ne')
    have harg_eq : ∀ s : ℝ, qToReal p + m * (s - qToReal x) = m * s + (qToReal p - m * qToReal x) := fun s => by ring
    simp_rw [harg_eq]
    have hsubI := intervalIntegral.integral_comp_mul_add (f := pwP wt st) (a := qToReal x) (b := qToReal y) hm_ne (qToReal p - m * qToReal x)
    have ha : m * qToReal x + (qToReal p - m * qToReal x) = qToReal p := by ring
    have hb : m * qToReal y + (qToReal p - m * qToReal x) = qToReal q_ := by
      dsimp only [m]; field_simp [sub_ne_zero.mpr hxy.ne']; ring
    rw [ha, hb, hPH _ _ hp_in.1 hp_in.2.le hq_in.1 hq_in.2.le] at hsubI
    rw [hsubI, smul_eq_mul]
    dsimp only [m]; field_simp [sub_ne_zero.mpr (Ne.symm hval), sub_ne_zero.mpr hxy.ne']

set_option maxHeartbeats 800000 in
/-- Exact `momentQ` integral identity via integration by parts on `(pwP, pwH, pwJ)`! -/
lemma momentQ_integral {wt st s2t s3t : NTree}
    (hP_cont : ContinuousOn (pwP wt st) (Icc LC RC))
    (hH_cont : ContinuousOn (pwH wt st s2t) (Icc LC RC))
    (hPH : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, pwP wt st s = pwH wt st s2t v - pwH wt st s2t u)
    (hHJ : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, pwH wt st s2t s = pwJ wt st s2t s3t v - pwJ wt st s2t s3t u)
    {x y p q_ d2 d3 d4 d5 : QInt} (hx : qPos x) (hy : qPos y) (hp : qPos p) (hq : qPos q_)
    (hd2 : qPos d2 ∧ qToReal d2 = (qToReal y ^ 2 - qToReal x ^ 2) / 2)
    (hd3 : qPos d3 ∧ qToReal d3 = (qToReal y ^ 3 - qToReal x ^ 3) / 3)
    (hd4 : qPos d4 ∧ qToReal d4 = (qToReal y ^ 4 - qToReal x ^ 4) / 4)
    (hd5 : qPos d5 ∧ qToReal d5 = (qToReal y ^ 5 - qToReal x ^ 5) / 5)
    (hxy : qToReal x < qToReal y)
    (hp_in : LC ≤ qToReal p ∧ qToReal p ≤ rC) (hq_in : LC ≤ qToReal q_ ∧ qToReal q_ ≤ rC) :
    qPos (momentQ wt st s2t s3t x y p q_ d2 d3 d4 d5) ∧
    qToReal (momentQ wt st s2t s3t x y p q_ d2 d3 d4 d5) =
      ∫ s in (qToReal x)..(qToReal y),
        s * FFun (pwP wt st) (qToReal p + ((qToReal q_ - qToReal p) / (qToReal y - qToReal x)) * (s - qToReal x)) := by
  have hc := qConst_vals
  have h2 := qOfInt_spec 2; have h3 := qOfInt_spec 3
  have hyx := qSub_spec hy hx
  have hyx_ne : (y - x).num ≠ 0 := fun hz => by
    have : qToReal (y - x) = 0 := by unfold qToReal; rw [hz]; simp
    linarith [hyx.2]
  have hqp := qSub_spec hq hp
  have hm := qDiv_spec hqp.1 hyx.1 hyx_ne
  set mQ := (q_ - p) / (y - x)
  have hmx := qMul_spec hm.1 hx
  have hcQ := qSub_spec hp hmx.1
  set cQ := p - mQ * x
  set mR : ℝ := (qToReal q_ - qToReal p) / (qToReal y - qToReal x)
  set cR : ℝ := qToReal p - mR * qToReal x
  have hmR : qToReal mQ = mR := by rw [hm.2, hqp.2, hyx.2]
  have hcR : qToReal cQ = cR := by rw [hcQ.2, hmx.2, hmR]
  have hline_in : ∀ s ∈ Icc (qToReal x) (qToReal y), mR * s + cR ∈ Icc LC rC := fun s hs => by
    have hconv : mR * s + cR = ((qToReal y - s) * qToReal p + (s - qToReal x) * qToReal q_) / (qToReal y - qToReal x) := by
      dsimp only [cR, mR]; field_simp [sub_ne_zero.mpr hxy.ne']; ring
    rw [hconv]
    have hpos : 0 < qToReal y - qToReal x := sub_pos.mpr hxy
    constructor
    · rw [le_div_iff₀ hpos]; nlinarith only [hs.1, hs.2, hp_in.1, hq_in.1]
    · rw [div_le_iff₀ hpos]; nlinarith only [hs.1, hs.2, hp_in.2, hq_in.2]
  have hg_in_pt : ∀ s : QInt, qPos s → qToReal s ∈ Icc LC rC →
      qPos (qG * s + qLo) ∧ LC < qToReal (qG * s + qLo) ∧ qToReal (qG * s + qLo) < RC ∧
      qToReal (qG * s + qLo) = gC * qToReal s + loC := fun s hs hsr => by
    have h1 := qMul_spec hc.2.1.1 hs
    have h2' := qAdd_spec h1.1 hc.2.2.2.2.2.1.1
    have hval : qToReal (qG * s + qLo) = gC * qToReal s + loC := by rw [h2'.2, h1.2, hc.2.1.2, hc.2.2.2.2.2.1.2]
    have hbox := gs_lo_in_A_box hsr.1 hsr.2
    refine ⟨h2'.1, ?_, ?_, hval⟩
    · rw [hval]; linarith [hbox.1, show LC < A_loC by rw [A_loC_eq]; unfold LC; norm_num]
    · rw [hval]; linarith [hbox.2, show A_hiC < RC by rw [A_hiC_eq]; unfold RC; norm_num]
  have hv := hg_in_pt p hp hp_in
  have hgv := evalPHJQ_spec (wt := wt) (st := st) (s2t := s2t) (s3t := s3t) hv.1 hv.2.1.le hv.2.2.1
  have hw := hg_in_pt q_ hq hq_in
  have hgw := evalPHJQ_spec (wt := wt) (st := st) (s2t := s2t) (s3t := s3t) hw.1 hw.2.1.le hw.2.2.1
  -- Evaluate `mass`
  have hmass : qPos (if mQ.num == 0 then d2 * (evalPHJQ wt st s2t s3t (qG * p + qLo)).1
        else (y * (evalPHJQ wt st s2t s3t (qG * q_ + qLo)).2.1 - x * (evalPHJQ wt st s2t s3t (qG * p + qLo)).2.1) / (qG * mQ) -
             ((evalPHJQ wt st s2t s3t (qG * q_ + qLo)).2.2 - (evalPHJQ wt st s2t s3t (qG * p + qLo)).2.2) / ((qG * mQ) * (qG * mQ))) ∧
      qToReal (if mQ.num == 0 then d2 * (evalPHJQ wt st s2t s3t (qG * p + qLo)).1
        else (y * (evalPHJQ wt st s2t s3t (qG * q_ + qLo)).2.1 - x * (evalPHJQ wt st s2t s3t (qG * p + qLo)).2.1) / (qG * mQ) -
             ((evalPHJQ wt st s2t s3t (qG * q_ + qLo)).2.2 - (evalPHJQ wt st s2t s3t (qG * p + qLo)).2.2) / ((qG * mQ) * (qG * mQ))) =
      ∫ s in (qToReal x)..(qToReal y), s * pwP wt st (gC * (mR * s + cR) + loC) := by
    by_cases hm0 : (mQ.num == 0) = true
    · rw [if_pos hm0]
      have hm_eq0 : mQ.num = 0 := eq_of_beq hm0
      have hmR0 : mR = 0 := by rw [← hmR]; unfold qToReal; rw [hm_eq0]; simp
      have hcRp : cR = qToReal p := by dsimp only [cR]; rw [hmR0]; ring
      have hmul := qMul_spec hd2.1 hgv.1
      refine ⟨hmul.1, ?_⟩
      rw [hmul.2, hd2.2, hgv.2.2.2.1, hv.2.2.2, hmR0, hcRp]
      simp only [zero_mul, zero_add]
      rw [intervalIntegral.integral_mul_const, show (fun s : ℝ => s) = fun s => s ^ 1 by ext; simp, integral_pow]
      ring
    · rw [if_neg hm0]
      have hm_ne : mQ.num ≠ 0 := fun hz => hm0 (by simp [hz])
      have hmR_ne : mR ≠ 0 := by
        rw [← hmR]; unfold qToReal; exact div_ne_zero (by exact_mod_cast hm_ne) (by exact_mod_cast hm.1.ne')
      have hsl := qMul_spec hc.2.1.1 hm.1
      have hsl_ne : (qG * mQ).num ≠ 0 := fun hz => by
        have : qToReal (qG * mQ) = 0 := by unfold qToReal; rw [hz]; simp
        rw [hsl.2, hc.2.1.2, hmR] at this
        have hg_ne : gC ≠ 0 := by unfold gC; norm_num
        exact mul_ne_zero hg_ne hmR_ne this
      have hsl2 := qMul_spec hsl.1 hsl.1
      have hsl2_ne : ((qG * mQ) * (qG * mQ)).num ≠ 0 := fun hz => by
        have : qToReal ((qG * mQ) * (qG * mQ)) = 0 := by unfold qToReal; rw [hz]; simp
        rw [hsl2.2, hsl.2, hc.2.1.2, hmR] at this
        have hg_ne : gC ≠ 0 := by unfold gC; norm_num
        exact mul_ne_zero (mul_ne_zero hg_ne hmR_ne) (mul_ne_zero hg_ne hmR_ne) this
      have hyH := qMul_spec hy hgw.2.1; have hxH := qMul_spec hx hgv.2.1
      have hdH := qSub_spec hyH.1 hxH.1; have ht1 := qDiv_spec hdH.1 hsl.1 hsl_ne
      have hdJ := qSub_spec hgw.2.2.1 hgv.2.2.1; have ht2 := qDiv_spec hdJ.1 hsl2.1 hsl2_ne
      have hres := qSub_spec ht1.1 ht2.1
      refine ⟨hres.1, ?_⟩
      rw [hres.2, ht1.2, hdH.2, hyH.2, hxH.2, ht2.2, hdJ.2, hsl2.2, hsl.2, hc.2.1.2, hmR,
          hgw.2.2.2.2.1, hgv.2.2.2.2.1, hgw.2.2.2.2.2, hgv.2.2.2.2.2, hw.2.2.2, hv.2.2.2]
      -- FTC for `Φ(s) = s * pwH(g*(m*s+c)+lo)/(g*m) - pwJ(g*(m*s+c)+lo)/(g*m)^2`!
      set sl : ℝ := gC * mR
      have hsl_neR : sl ≠ 0 := mul_ne_zero (by unfold gC; norm_num) hmR_ne
      let Φ : ℝ → ℝ := fun s => s * pwH wt st s2t (gC * (mR * s + cR) + loC) / sl -
        pwJ wt st s2t s3t (gC * (mR * s + cR) + loC) / sl ^ 2
      have hderiv_Φ : ∀ s ∈ uIcc (qToReal x) (qToReal y),
          HasDerivAt Φ (s * pwP wt st (gC * (mR * s + cR) + loC)) s := by
        intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
        have hbox := gs_lo_in_A_box (hline_in s hs).1 (hline_in s hs).2
        have hu1 : LC < gC * (mR * s + cR) + loC := by linarith [hbox.1, show LC < A_loC by rw [A_loC_eq]; unfold LC; norm_num]
        have hu2 : gC * (mR * s + cR) + loC < RC := by linarith [hbox.2, show A_hiC < RC by rw [A_hiC_eq]; unfold RC; norm_num]
        have harg : HasDerivAt (fun t => gC * (mR * t + cR) + loC) sl s :=
          (((((hasDerivAt_id s).const_mul mR).add_const cR).const_mul gC).add_const loC).congr_deriv
            (by dsimp only [sl]; ring)
        have hH_d : HasDerivAt (pwH wt st s2t) (pwP wt st (gC * (mR * s + cR) + loC)) (gC * (mR * s + cR) + loC) := by
          have hca := hP_cont.continuousAt (Icc_mem_nhds hu1 hu2)
          have hi := (hP_cont.mono (uIcc_subset_Icc ⟨le_refl _, by unfold LC RC; norm_num⟩ ⟨hu1.le, hu2.le⟩)).intervalIntegrable (μ := volume)
          have hsm : StronglyMeasurableAtFilter (pwP wt st) (nhds (gC * (mR * s + cR) + loC)) volume :=
            ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hP_cont.mono Ioo_subset_Icc_self) _ ⟨hu1, hu2⟩
          have hd := (intervalIntegral.integral_hasDerivAt_right hi hsm hca).const_add (pwH wt st s2t LC)
          refine hd.congr_of_eventuallyEq (Filter.Eventually.mono (Ioo_mem_nhds hu1 hu2) fun z hz => ?_)
          dsimp only; rw [hPH LC z (le_refl _) (by unfold LC RC; norm_num) hz.1.le hz.2.le]; ring
        have hJ_d : HasDerivAt (pwJ wt st s2t s3t) (pwH wt st s2t (gC * (mR * s + cR) + loC)) (gC * (mR * s + cR) + loC) := by
          have hca := hH_cont.continuousAt (Icc_mem_nhds hu1 hu2)
          have hi := (hH_cont.mono (uIcc_subset_Icc ⟨le_refl _, by unfold LC RC; norm_num⟩ ⟨hu1.le, hu2.le⟩)).intervalIntegrable (μ := volume)
          have hsm : StronglyMeasurableAtFilter (pwH wt st s2t) (nhds (gC * (mR * s + cR) + loC)) volume :=
            ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hH_cont.mono Ioo_subset_Icc_self) _ ⟨hu1, hu2⟩
          have hd := (intervalIntegral.integral_hasDerivAt_right hi hsm hca).const_add (pwJ wt st s2t s3t LC)
          refine hd.congr_of_eventuallyEq (Filter.Eventually.mono (Ioo_mem_nhds hu1 hu2) fun z hz => ?_)
          dsimp only; rw [hHJ LC z (le_refl _) (by unfold LC RC; norm_num) hz.1.le hz.2.le]; ring
        have h1 := ((hasDerivAt_id s).mul (hH_d.comp s harg)).div_const sl
        have h2 := (hJ_d.comp s harg).div_const (sl ^ 2)
        exact ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
          simp only [Φ, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, id_eq])).congr_deriv (by
          simp only [Function.comp_apply, id_eq]; field_simp [hsl_neR]; ring)
      have hcont_int : ContinuousOn (fun s => s * pwP wt st (gC * (mR * s + cR) + loC)) (uIcc (qToReal x) (qToReal y)) := by
        rw [Set.uIcc_of_le hxy.le]
        exact continuousOn_id.mul (hP_cont.comp (((continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const)).add continuous_const)).continuousOn
          fun s hs => A_box_sub_Icc (gs_lo_in_A_box (hline_in s hs).1 (hline_in s hs).2))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_Φ hcont_int.intervalIntegrable]
      have hax : mR * qToReal x + cR = qToReal p := by dsimp only [cR]; ring
      have hby : mR * qToReal y + cR = qToReal q_ := by dsimp only [cR, mR]; field_simp [sub_ne_zero.mpr hxy.ne']; ring
      dsimp only [Φ]; rw [hax, hby]; dsimp only [sl]; ring
  -- Evaluate `poly2` and `poly3` and combine!
  have hpoly : ∀ (p2q p3q : QInt),
      p2q = mQ * mQ * d4 + (qOfInt 2) * mQ * cQ * d3 + cQ * cQ * d2 →
      p3q = mQ * mQ * mQ * d5 + (qOfInt 3) * mQ * mQ * cQ * d4 + (qOfInt 3) * mQ * cQ * cQ * d3 + cQ * cQ * cQ * d2 →
      qPos p2q ∧ qPos p3q ∧
      qToReal p2q = ∫ s in (qToReal x)..(qToReal y), s * (mR * s + cR) ^ 2 ∧
      qToReal p3q = ∫ s in (qToReal x)..(qToReal y), s * (mR * s + cR) ^ 3 := by
    intro p2q p3q hp2q hp3q
    subst hp2q; subst hp3q
    have m2 := qMul_spec hm.1 hm.1; have c2 := qMul_spec hcQ.1 hcQ.1
    have m3 := qMul_spec m2.1 hm.1; have c3 := qMul_spec c2.1 hcQ.1
    have a1 := qMul_spec m2.1 hd4.1
    have a2a := qMul_spec h2.1 hm.1; have a2b := qMul_spec a2a.1 hcQ.1; have a2 := qMul_spec a2b.1 hd3.1
    have a3 := qMul_spec c2.1 hd2.1
    have s2a := qAdd_spec a1.1 a2.1; have s2 := qAdd_spec s2a.1 a3.1
    have b1 := qMul_spec m3.1 hd5.1
    have b2a := qMul_spec h3.1 hm.1; have b2b := qMul_spec b2a.1 hm.1; have b2c := qMul_spec b2b.1 hcQ.1; have b2 := qMul_spec b2c.1 hd4.1
    have b3a := qMul_spec h3.1 hm.1; have b3b := qMul_spec b3a.1 hcQ.1; have b3c := qMul_spec b3b.1 hcQ.1; have b3 := qMul_spec b3c.1 hd3.1
    have b4 := qMul_spec c3.1 hd2.1
    have s3a := qAdd_spec b1.1 b2.1; have s3b := qAdd_spec s3a.1 b3.1; have s3 := qAdd_spec s3b.1 b4.1
    refine ⟨s2.1, s3.1, ?_, ?_⟩
    · rw [s2.2, s2a.2, a1.2, a2.2, a2b.2, a2a.2, a3.2, m2.2, c2.2, h2.2, hmR, hcR, hd2.2, hd3.2, hd4.2]
      have hexp : ∀ s : ℝ, s * (mR * s + cR) ^ 2 = (mR ^ 2) * s ^ 3 + (2 * mR * cR) * s ^ 2 + (cR ^ 2) * s ^ 1 := fun s => by ring
      simp_rw [hexp]
      have hi3 : IntervalIntegrable (fun s => (mR ^ 2) * s ^ 3) volume (qToReal x) (qToReal y) :=
        (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => (2 * mR * cR) * s ^ 2) volume (qToReal x) (qToReal y) :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      have hi1 : IntervalIntegrable (fun s => (cR ^ 2) * s ^ 1) volume (qToReal x) (qToReal y) :=
        (continuous_const.mul (continuous_pow 1)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi3.add hi2) hi1,
          intervalIntegral.integral_add hi3 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_pow, integral_pow, integral_pow]
      push_cast; ring
    · rw [s3.2, s3b.2, s3a.2, b1.2, b2.2, b2c.2, b2b.2, b2a.2, b3.2, b3c.2, b3b.2, b3a.2, b4.2,
          m3.2, m2.2, c3.2, c2.2, h3.2, hmR, hcR, hd2.2, hd3.2, hd4.2, hd5.2]
      have hexp : ∀ s : ℝ, s * (mR * s + cR) ^ 3 =
          (mR ^ 3) * s ^ 4 + (3 * mR ^ 2 * cR) * s ^ 3 + (3 * mR * cR ^ 2) * s ^ 2 + (cR ^ 3) * s ^ 1 := fun s => by ring
      simp_rw [hexp]
      have hi4 : IntervalIntegrable (fun s => (mR ^ 3) * s ^ 4) volume (qToReal x) (qToReal y) :=
        (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun s => (3 * mR ^ 2 * cR) * s ^ 3) volume (qToReal x) (qToReal y) :=
        (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => (3 * mR * cR ^ 2) * s ^ 2) volume (qToReal x) (qToReal y) :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      have hi1 : IntervalIntegrable (fun s => (cR ^ 3) * s ^ 1) volume (qToReal x) (qToReal y) :=
        (continuous_const.mul (continuous_pow 1)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add ((hi4.add hi3).add hi2) hi1,
          intervalIntegral.integral_add (hi4.add hi3) hi2,
          intervalIntegral.integral_add hi4 hi3,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_pow, integral_pow, integral_pow, integral_pow]
      push_cast; ring
  obtain ⟨hp2_pos, hp3_pos, hp2_eq, hp3_eq⟩ := hpoly _ _ rfl rfl
  unfold momentQ; dsimp only
  have h2lam := qMul_spec h2.1 hc.2.2.2.2.2.2.2.2.1.1
  have h2lam_ne : ((qOfInt 2) * qLam).num ≠ 0 := by decide
  have hm_g := qDiv_spec hmass.1 hc.2.1.1 (by decide)
  have hpp1 := qDiv_spec (qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.1.1 hp2_pos).1 h2.1 (by decide)
  have hpp2 := qDiv_spec (qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hp3_pos).1 h3.1 (by decide)
  have hpp := qMul_spec hc.2.2.2.1.1 (qAdd_spec hpp1.1 hpp2.1).1
  have hnum := qAdd_spec hm_g.1 hpp.1
  have hres := qDiv_spec hnum.1 h2lam.1 h2lam_ne
  refine ⟨hres.1, ?_⟩
  rw [hres.2, hnum.2, hm_g.2, hpp.2, (qAdd_spec hpp1.1 hpp2.1).2, hpp1.2, hpp2.2,
      (qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.1.1 hp2_pos).2, (qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hp3_pos).2,
      h2lam.2, h2.2, h3.2, hc.2.1.2, hc.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.1.2,
      hc.2.2.2.2.2.2.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.2.2.2.1.2, hmass.2, hp2_eq, hp3_eq]
  have hcongr_F : ∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) (qToReal p + mR * (s - qToReal x)) =
      ∫ s in (qToReal x)..(qToReal y),
        ((1 / (2 * lamC * gC)) * (s * pwP wt st (gC * (mR * s + cR) + loC)) +
         (κC * p1C / (4 * lamC)) * (s * (mR * s + cR) ^ 2) +
         (κC * p2C / (6 * lamC)) * (s * (mR * s + cR) ^ 3)) := by
    apply intervalIntegral.integral_congr
    intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have harg : qToReal p + mR * (s - qToReal x) = mR * s + cR := by dsimp only [cR]; ring
    dsimp only; rw [harg]; unfold FFun; rw [min_eq_left (hline_in s hs).2]; ring
  rw [hcongr_F]
  have hii1 : IntervalIntegrable (fun s => (1 / (2 * lamC * gC)) * (s * pwP wt st (gC * (mR * s + cR) + loC)))
      volume (qToReal x) (qToReal y) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hxy.le]
    exact continuousOn_const.mul (continuousOn_id.mul
      (hP_cont.comp ((continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const)).add continuous_const).continuousOn
        fun s hs => A_box_sub_Icc (gs_lo_in_A_box (hline_in s hs).1 (hline_in s hs).2)))
  have hii2 : IntervalIntegrable (fun s => (κC * p1C / (4 * lamC)) * (s * (mR * s + cR) ^ 2)) volume (qToReal x) (qToReal y) :=
    (continuous_const.mul (continuous_id.mul (((continuous_const.mul continuous_id).add continuous_const).pow 2))).intervalIntegrable _ _
  have hii3 : IntervalIntegrable (fun s => (κC * p2C / (6 * lamC)) * (s * (mR * s + cR) ^ 3)) volume (qToReal x) (qToReal y) :=
    (continuous_const.mul (continuous_id.mul (((continuous_const.mul continuous_id).add continuous_const).pow 3))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hii1.add hii2) hii3, intervalIntegral.integral_add hii1 hii2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Exact `intX2QuadQ` integral identity: `∫ s in x..y, s^2 * quadIntReal(p + (q-p)/(y-x)*(s-x))`. -/
lemma intX2QuadQ_integral {x y p q_ d3 d4 d5 : QInt}
    (hx : qPos x) (hy : qPos y) (hp : qPos p) (hq : qPos q_)
    (hd3 : qPos d3 ∧ qToReal d3 = (qToReal y ^ 3 - qToReal x ^ 3) / 3)
    (hd4 : qPos d4 ∧ qToReal d4 = (qToReal y ^ 4 - qToReal x ^ 4) / 4)
    (hd5 : qPos d5 ∧ qToReal d5 = (qToReal y ^ 5 - qToReal x ^ 5) / 5)
    (hxy : qToReal x < qToReal y) :
    qPos (intX2QuadQ x y p q_ d3 d4 d5) ∧
    qToReal (intX2QuadQ x y p q_ d3 d4 d5) =
      ∫ s in (qToReal x)..(qToReal y),
        s ^ 2 * quadIntReal (qToReal p + ((qToReal q_ - qToReal p) / (qToReal y - qToReal x)) * (s - qToReal x)) := by
  have hc := qConst_vals
  have h2 := qOfInt_spec 2
  have hyx := qSub_spec hy hx
  have hyx_ne : (y - x).num ≠ 0 := fun hz => by
    have : qToReal (y - x) = 0 := by unfold qToReal; rw [hz]; simp
    linarith [hyx.2]
  have hqp := qSub_spec hq hp
  have hm := qDiv_spec hqp.1 hyx.1 hyx_ne
  set mQ := (q_ - p) / (y - x)
  have hcQ := qSub_spec hp (qMul_spec hm.1 hx).1
  set cQ := p - mQ * x
  set mR : ℝ := (qToReal q_ - qToReal p) / (qToReal y - qToReal x)
  set cR : ℝ := qToReal p - mR * qToReal x
  have hmR : qToReal mQ = mR := by rw [hm.2, hqp.2, hyx.2]
  have hcR : qToReal cQ = cR := by rw [hcQ.2, (qMul_spec hm.1 hx).2, hmR]
  unfold intX2QuadQ; dsimp only
  have g1r := qMul_spec hc.2.2.2.2.2.2.2.2.2.2.1.1 hc.2.2.2.2.1.1
  have g1r2 := qMul_spec g1r.1 hc.2.2.2.2.1.1
  have t1a := qMul_spec hc.2.2.2.2.2.2.2.2.2.1.1 hc.2.2.2.2.1.1
  have t1b := qDiv_spec g1r2.1 h2.1 (by decide)
  have t1 := qMul_spec (qAdd_spec t1a.1 t1b.1).1 hd3.1
  have t2a := qAdd_spec (qMul_spec hm.1 hd4.1).1 (qMul_spec hcQ.1 hd3.1).1
  have t2 := qMul_spec hc.2.2.2.2.2.2.2.2.2.1.1 t2a.1
  have m2 := qMul_spec hm.1 hm.1; have c2 := qMul_spec hcQ.1 hcQ.1
  have t3a := qMul_spec m2.1 hd5.1
  have t3b := qMul_spec (qMul_spec (qMul_spec h2.1 hm.1).1 hcQ.1).1 hd4.1
  have t3c := qMul_spec c2.1 hd3.1
  have t3 := qMul_spec (qDiv_spec hc.2.2.2.2.2.2.2.2.2.2.1.1 h2.1 (by decide)).1 (qAdd_spec (qAdd_spec t3a.1 t3b.1).1 t3c.1).1
  have hres := qSub_spec (qSub_spec t1.1 t2.1).1 t3.1
  refine ⟨hres.1, ?_⟩
  rw [hres.2, (qSub_spec t1.1 t2.1).2, t1.2, (qAdd_spec t1a.1 t1b.1).2, t1a.2, t1b.2,
      g1r2.2, g1r.2,
      t2.2, t2a.2, (qMul_spec hm.1 hd4.1).2, (qMul_spec hcQ.1 hd3.1).2,
      t3.2, (qDiv_spec hc.2.2.2.2.2.2.2.2.2.2.1.1 h2.1 (by decide)).2,
      (qAdd_spec (qAdd_spec t3a.1 t3b.1).1 t3c.1).2, (qAdd_spec t3a.1 t3b.1).2,
      t3a.2, t3b.2, (qMul_spec (qMul_spec h2.1 hm.1).1 hcQ.1).2, (qMul_spec h2.1 hm.1).2, t3c.2,
      m2.2, c2.2, h2.2, hmR, hcR, hd3.2, hd4.2, hd5.2,
      hc.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.2.1.2]
  have hexp : ∀ s : ℝ, s ^ 2 * quadIntReal (qToReal p + mR * (s - qToReal x)) =
      (-(γ1C / 2) * mR ^ 2) * s ^ 4 + (-(γ0C * mR) - γ1C * mR * cR) * s ^ 3 +
      (γ0C * (rC - cR) + (γ1C / 2) * (rC ^ 2 - cR ^ 2)) * s ^ 2 := fun s => by
    have : qToReal p + mR * (s - qToReal x) = mR * s + cR := by dsimp only [cR]; ring
    rw [this]; unfold quadIntReal; ring
  simp_rw [hexp]
  have hi4 : IntervalIntegrable (fun s => (-(γ1C / 2) * mR ^ 2) * s ^ 4) volume (qToReal x) (qToReal y) :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun s => (-(γ0C * mR) - γ1C * mR * cR) * s ^ 3) volume (qToReal x) (qToReal y) :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => (γ0C * (rC - cR) + (γ1C / 2) * (rC ^ 2 - cR ^ 2)) * s ^ 2) volume (qToReal x) (qToReal y) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi4.add hi3) hi2,
      intervalIntegral.integral_add hi4 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow]
  push_cast; ring

set_option maxHeartbeats 800000 in
/-- Exact `markSubQ` integral identity on any smooth subinterval `[x, y]` of constant sign where all
6 edges `(A, U, D, E, min rC U, min rC E)` are affine! -/
lemma markSubQ_integral {wt st s2t s3t : NTree}
    (hP_cont : ContinuousOn (pwP wt st) (Icc LC RC))
    (hH_cont : ContinuousOn (pwH wt st s2t) (Icc LC RC))
    (hPH : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, pwP wt st s = pwH wt st s2t v - pwH wt st s2t u)
    (hHJ : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, pwH wt st s2t s = pwJ wt st s2t s3t v - pwJ wt st s2t s3t u)
    {x y b : QInt} (hx : qPos x) (hy : qPos y) (hb : qPos b)
    (hb1 : (229 : ℝ) / 200 < qToReal b) (hb2 : qToReal b ≤ BC)
    (hxy : qToReal x < qToReal y) (hxlo : loC ≤ qToReal x) (hyhi : qToReal b * qToReal y ≤ 1 / 2)
    (hsign : qToReal y ≤ 0 ∨ 0 ≤ qToReal x)
    (hA_ne : (edgesQ x b).1 = (edgesQ y b).1 ∨ qToReal (edgesQ x b).1 ≠ qToReal (edgesQ y b).1)
    (hU_ne : (edgesQ x b).2.1 = (edgesQ y b).2.1 ∨ qToReal (edgesQ x b).2.1 ≠ qToReal (edgesQ y b).2.1)
    (hD_ne : (edgesQ x b).2.2.1 = (edgesQ y b).2.2.1 ∨ qToReal (edgesQ x b).2.2.1 ≠ qToReal (edgesQ y b).2.2.1)
    (hE_ne : (edgesQ x b).2.2.2 = (edgesQ y b).2.2.2 ∨ qToReal (edgesQ x b).2.2.2 ≠ qToReal (edgesQ y b).2.2.2)
    (haff : ∀ s ∈ Icc (qToReal x) (qToReal y),
      let bR := qToReal b
      let t := (s - qToReal x) / (qToReal y - qToReal x)
      (edgesReal s bR).1 = (edgesReal (qToReal x) bR).1 + ((edgesReal (qToReal y) bR).1 - (edgesReal (qToReal x) bR).1) * t ∧
      (edgesReal s bR).2.1 = (edgesReal (qToReal x) bR).2.1 + ((edgesReal (qToReal y) bR).2.1 - (edgesReal (qToReal x) bR).2.1) * t ∧
      (edgesReal s bR).2.2.1 = (edgesReal (qToReal x) bR).2.2.1 + ((edgesReal (qToReal y) bR).2.2.1 - (edgesReal (qToReal x) bR).2.2.1) * t ∧
      (edgesReal s bR).2.2.2 = (edgesReal (qToReal x) bR).2.2.2 + ((edgesReal (qToReal y) bR).2.2.2 - (edgesReal (qToReal x) bR).2.2.2) * t ∧
      min rC (edgesReal s bR).2.1 = min rC (edgesReal (qToReal x) bR).2.1 + (min rC (edgesReal (qToReal y) bR).2.1 - min rC (edgesReal (qToReal x) bR).2.1) * t ∧
      min rC (edgesReal s bR).2.2.2 = min rC (edgesReal (qToReal x) bR).2.2.2 + (min rC (edgesReal (qToReal y) bR).2.2.2 - min rC (edgesReal (qToReal x) bR).2.2.2) * t) :
    qPos (markSubQ wt st s2t s3t x y b) ∧
    qToReal (markSubQ wt st s2t s3t x y b) =
      (1 / lamC) * ∫ s in (qToReal x)..(qToReal y), RstarFun (pwP wt st) (qToReal b) s := by
  have hc := qConst_vals
  have h0 := qOfInt_spec 0; have h2 := qOfInt_spec 2; have h3 := qOfInt_spec 3
  have h4 := qOfInt_spec 4; have h5 := qOfInt_spec 5
  have hEx := edgesQ_spec hx hb
  have hEy := edgesQ_spec hy hb
  have hbx_le : qToReal b * qToReal x ≤ 1 / 2 := by nlinarith
  have hxLC : LC ≤ qToReal x := le_trans (by unfold LC loC; norm_num) hxlo
  have hyLC : LC ≤ qToReal y := le_trans hxLC hxy.le
  have hbx_eb := edgesReal_bounds hb1 hb2 hxLC hbx_le
  have hby_eb := edgesReal_bounds hb1 hb2 hyLC hyhi
  rw [← hEx.2.2.2.2] at hbx_eb
  rw [← hEy.2.2.2.2] at hby_eb
  -- Powers `d2, d3, d4, d5`
  have hx2 := qMul_spec hx hx; have hx3 := qMul_spec hx2.1 hx; have hx4 := qMul_spec hx3.1 hx; have hx5 := qMul_spec hx4.1 hx
  have hy2 := qMul_spec hy hy; have hy3 := qMul_spec hy2.1 hy; have hy4 := qMul_spec hy3.1 hy; have hy5 := qMul_spec hy4.1 hy
  have hd2_s := qDiv_spec (qSub_spec hy2.1 hx2.1).1 h2.1 (by decide)
  have hd3_s := qDiv_spec (qSub_spec hy3.1 hx3.1).1 h3.1 (by decide)
  have hd4_s := qDiv_spec (qSub_spec hy4.1 hx4.1).1 h4.1 (by decide)
  have hd5_s := qDiv_spec (qSub_spec hy5.1 hx5.1).1 h5.1 (by decide)
  have hd2 : qPos ((y * y - x * x) / qOfInt 2) ∧ qToReal ((y * y - x * x) / qOfInt 2) = (qToReal y ^ 2 - qToReal x ^ 2) / 2 :=
    ⟨hd2_s.1, by rw [hd2_s.2, (qSub_spec hy2.1 hx2.1).2, hy2.2, hx2.2, h2.2]; ring⟩
  have hd3 : qPos ((y * y * y - x * x * x) / qOfInt 3) ∧ qToReal ((y * y * y - x * x * x) / qOfInt 3) = (qToReal y ^ 3 - qToReal x ^ 3) / 3 :=
    ⟨hd3_s.1, by rw [hd3_s.2, (qSub_spec hy3.1 hx3.1).2, hy3.2, hy2.2, hx3.2, hx2.2, h3.2]; ring⟩
  have hd4 : qPos ((y * y * y * y - x * x * x * x) / qOfInt 4) ∧ qToReal ((y * y * y * y - x * x * x * x) / qOfInt 4) = (qToReal y ^ 4 - qToReal x ^ 4) / 4 :=
    ⟨hd4_s.1, by rw [hd4_s.2, (qSub_spec hy4.1 hx4.1).2, hy4.2, hy3.2, hy2.2, hx4.2, hx3.2, hx2.2, h4.2]; ring⟩
  have hd5 : qPos ((y * y * y * y * y - x * x * x * x * x) / qOfInt 5) ∧ qToReal ((y * y * y * y * y - x * x * x * x * x) / qOfInt 5) = (qToReal y ^ 5 - qToReal x ^ 5) / 5 :=
    ⟨hd5_s.1, by rw [hd5_s.2, (qSub_spec hy5.1 hx5.1).2, hy5.2, hy4.2, hy3.2, hy2.2, hx5.2, hx4.2, hx3.2, hx2.2, h5.2]; ring⟩
  -- 4 averages
  have hAvgA := averageQ_integral (s3t := s3t) hPH hx hy hEx.1 hEy.1 hxy hA_ne
    ⟨hbx_eb.1.le, lt_trans hbx_eb.2.1 hbx_eb.2.2.1⟩ ⟨hby_eb.1.le, lt_trans hby_eb.2.1 hby_eb.2.2.1⟩
  have hAvgU := averageQ_integral (s3t := s3t) hPH hx hy hEx.2.1 hEy.2.1 hxy hU_ne
    ⟨le_trans hbx_eb.1.le hbx_eb.2.1.le, hbx_eb.2.2.1⟩ ⟨le_trans hby_eb.1.le hby_eb.2.1.le, hby_eb.2.2.1⟩
  have hAvgD := averageQ_integral (s3t := s3t) hPH hx hy hEx.2.2.1 hEy.2.2.1 hxy hD_ne
    ⟨le_trans hbx_eb.2.2.2.1.le hbx_eb.2.2.2.2.1, hbx_eb.2.2.2.2.2.1⟩ ⟨le_trans hby_eb.2.2.2.1.le hby_eb.2.2.2.2.1, hby_eb.2.2.2.2.2.1⟩
  have hAvgE := averageQ_integral (s3t := s3t) hPH hx hy hEx.2.2.2.1 hEy.2.2.2.1 hxy hE_ne
    ⟨hbx_eb.2.2.2.1.le, lt_of_le_of_lt hbx_eb.2.2.2.2.1 hbx_eb.2.2.2.2.2.1⟩ ⟨hby_eb.2.2.2.1.le, lt_of_le_of_lt hby_eb.2.2.2.2.1 hby_eb.2.2.2.2.2.1⟩
  -- 4 moments & 2 quadratic integrals
  have hUx0 := qMin_spec hc.2.2.2.2.1.1 hEx.2.1
  have hUy0 := qMin_spec hc.2.2.2.2.1.1 hEy.2.1
  have hEx0 := qMin_spec hc.2.2.2.2.1.1 hEx.2.2.2.1
  have hEy0 := qMin_spec hc.2.2.2.2.1.1 hEy.2.2.2.1
  have hmT := momentQ_integral hP_cont hH_cont hPH hHJ hx hy hUx0.1 hUy0.1 hd2 hd3 hd4 hd5 hxy
    ⟨by rw [hUx0.2, hc.2.2.2.2.1.2]; exact le_min (by unfold LC rC; norm_num) (le_trans hbx_eb.1.le hbx_eb.2.1.le),
     by rw [hUx0.2, hc.2.2.2.2.1.2]; exact min_le_left _ _⟩
    ⟨by rw [hUy0.2, hc.2.2.2.2.1.2]; exact le_min (by unfold LC rC; norm_num) (le_trans hby_eb.1.le hby_eb.2.1.le),
     by rw [hUy0.2, hc.2.2.2.2.1.2]; exact min_le_left _ _⟩
  have hmU := momentQ_integral hP_cont hH_cont hPH hHJ hx hy hEx.1 hEy.1 hd2 hd3 hd4 hd5 hxy
    ⟨hbx_eb.1.le, by linarith [hbx_eb.2.2.2.2.2.2.1, rC_bounds.1]⟩
    ⟨hby_eb.1.le, by linarith [hby_eb.2.2.2.2.2.2.1, rC_bounds.1]⟩
  have hmV := momentQ_integral hP_cont hH_cont hPH hHJ hx hy hc.2.2.2.2.1.1 hc.2.2.2.2.1.1 hd2 hd3 hd4 hd5 hxy
    ⟨by rw [hc.2.2.2.2.1.2]; unfold LC rC; norm_num, by rw [hc.2.2.2.2.1.2]⟩
    ⟨by rw [hc.2.2.2.2.1.2]; unfold LC rC; norm_num, by rw [hc.2.2.2.2.1.2]⟩
  have hmZ := momentQ_integral hP_cont hH_cont hPH hHJ hx hy hEx0.1 hEy0.1 hd2 hd3 hd4 hd5 hxy
    ⟨by rw [hEx0.2, hc.2.2.2.2.1.2]; exact le_min (by unfold LC rC; norm_num) hbx_eb.2.2.2.1.le,
     by rw [hEx0.2, hc.2.2.2.2.1.2]; exact min_le_left _ _⟩
    ⟨by rw [hEy0.2, hc.2.2.2.2.1.2]; exact le_min (by unfold LC rC; norm_num) hby_eb.2.2.2.1.le,
     by rw [hEy0.2, hc.2.2.2.2.1.2]; exact min_le_left _ _⟩
  have hqA := intX2QuadQ_integral hx hy hEx.1 hEy.1 hd3 hd4 hd5 hxy
  have hqE := intX2QuadQ_integral hx hy hEx0.1 hEy0.1 hd3 hd4 hd5 hxy
  -- Sign / chi / abs integral!
  have hchiC : qPos (if QInt.le (qOfInt 0) x then qChiPos else qChiNeg) ∧
      qToReal (if QInt.le (qOfInt 0) x then qChiPos else qChiNeg) * qToReal ((y * y * y - x * x * x) / qOfInt 3) =
      ∫ s in (qToReal x)..(qToReal y), (if 0 < s then χPosC else χNegC) * s ^ 2 := by
    have hle := qLe_iff h0.1 hx; rw [h0.2, Int.cast_zero] at hle
    rcases hsign with hy0 | hx0
    · have hxneg : ¬ (0 ≤ qToReal x) := by linarith only [hxy, hy0]
      have hfalse : ¬ (QInt.le (qOfInt 0) x = true) := fun h => hxneg (hle.mp h)
      rw [if_neg hfalse]
      refine ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, ?_⟩
      rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2, hd3.2]
      have hcongr : ∫ s in (qToReal x)..(qToReal y), (if 0 < s then χPosC else χNegC) * s ^ 2 =
          ∫ s in (qToReal x)..(qToReal y), χNegC * s ^ 2 := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le hxy.le] at hs; dsimp only; rw [if_neg (not_lt.mpr (le_trans hs.2 hy0))]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; ring
    · have htrue : QInt.le (qOfInt 0) x = true := hle.mpr hx0
      rw [if_pos htrue]
      refine ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, ?_⟩
      rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2, hd3.2]
      have hcongr : ∫ s in (qToReal x)..(qToReal y), (if 0 < s then χPosC else χNegC) * s ^ 2 =
          ∫ s in (qToReal x)..(qToReal y), χPosC * s ^ 2 := by
        rw [intervalIntegral.integral_of_le hxy.le, intervalIntegral.integral_of_le hxy.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [if_pos (lt_of_le_of_lt hx0 hs.1)]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; ring
  have habs_int : qPos (QInt.abs ((y * y - x * x) / qOfInt 2)) ∧
      qToReal (QInt.abs ((y * y - x * x) / qOfInt 2)) = ∫ s in (qToReal x)..(qToReal y), |s| := by
    have ha := qAbs_spec hd2.1
    refine ⟨ha.1, ?_⟩
    rw [ha.2, hd2.2]
    rcases hsign with hy0 | hx0
    · have hnp : (qToReal y ^ 2 - qToReal x ^ 2) / 2 ≤ 0 := by nlinarith only [hxy, hy0]
      rw [abs_of_nonpos hnp]
      have hcongr : ∫ s in (qToReal x)..(qToReal y), |s| = ∫ s in (qToReal x)..(qToReal y), (-s) := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le hxy.le] at hs; exact abs_of_nonpos (le_trans hs.2 hy0)
      rw [hcongr, intervalIntegral.integral_neg, show (fun s : ℝ => s) = fun s => s ^ 1 by ext; simp, integral_pow]; ring
    · have hnn : 0 ≤ (qToReal y ^ 2 - qToReal x ^ 2) / 2 := by nlinarith only [hxy, hx0]
      rw [abs_of_nonneg hnn]
      have hcongr : ∫ s in (qToReal x)..(qToReal y), |s| = ∫ s in (qToReal x)..(qToReal y), s := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le hxy.le] at hs; exact abs_of_nonneg (le_trans hx0 hs.1)
      rw [hcongr, show (fun s : ℝ => s) = fun s => s ^ 1 by ext; simp, integral_pow]; ring
  -- Assemble `markSubQ` and match `∫ RstarFun`!
  unfold markSubQ; dsimp only
  set yx := y - x
  have hyx := qSub_spec hy hx
  have hUA := qSub_spec hAvgU.1 hAvgA.1
  have h2UA := qMul_spec h2.1 hUA.1
  have hUAD := qAdd_spec h2UA.1 hAvgD.1
  have hUADE := qSub_spec hUAD.1 hAvgE.1
  have hyxM := qMul_spec hyx.1 hUADE.1
  have hmain_p := qDiv_spec hyxM.1 h4.1 (by decide)
  have hmTU := qSub_spec hmT.1 hmU.1
  have hmTUV := qSub_spec hmTU.1 hmV.1
  have hm_sum := qAdd_spec hmTUV.1 hmZ.1
  have hk_ms := qMul_spec hc.2.2.2.1.1 hm_sum.1
  have hcorr1 := qDiv_spec hk_ms.1 h2.1 (by decide)
  have hqA2 := qDiv_spec hqA.1 h2.1 (by decide)
  have hqAE := qAdd_spec hqA2.1 hqE.1
  have hchiM := qMul_spec hchiC.1 hd3.1
  have hchInt := qAdd_spec hqAE.1 hchiM.1
  have hk2 := qMul_spec hc.2.2.2.1.1 hc.2.2.2.1.1
  have hmixM := qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 habs_int.1
  have hchMix := qAdd_spec hchInt.1 hmixM.1
  have hcorr2 := qMul_spec hk2.1 hchMix.1
  have hcorr := qSub_spec hcorr1.1 hcorr2.1
  have hnumTot := qAdd_spec hmain_p.1 hcorr.1
  have htot := qDiv_spec hnumTot.1 hc.2.2.2.2.2.2.2.2.1.1 (by decide)
  refine ⟨htot.1, ?_⟩
  rw [htot.2, hnumTot.2, hmain_p.2, hyxM.2, hUADE.2, hUAD.2, h2UA.2, hUA.2, hyx.2,
      hcorr.2, hcorr1.2, hk_ms.2, hm_sum.2, hmTUV.2, hmTU.2,
      hcorr2.2, hk2.2, hchMix.2, hchInt.2, hqAE.2, hqA2.2, hchiM.2, hmixM.2,
      h2.2, h4.2, hc.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  -- Rewrite all 11 integrals using `haff` so every integrand agrees pointwise with `RstarFun`!
  have hlin_alg : ∀ (a b' u v s : ℝ), ((b' - a) / (v - u)) * (s - u) = (b' - a) * ((s - u) / (v - u)) := fun _ _ _ _ _ => by ring
  have hA_i : (qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t (edgesQ x b).1 (edgesQ y b).1) =
      ∫ s in (qToReal x)..(qToReal y), pwP wt st (edgesReal s (qToReal b)).1 := by
    rw [hAvgA.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).1; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    apply congrArg (pwP wt st); rw [hlin_alg]; exact h.symm
  have hU_i : (qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t (edgesQ x b).2.1 (edgesQ y b).2.1) =
      ∫ s in (qToReal x)..(qToReal y), pwP wt st (edgesReal s (qToReal b)).2.1 := by
    rw [hAvgU.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).2.1; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    apply congrArg (pwP wt st); rw [hlin_alg]; exact h.symm
  have hD_i : (qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t (edgesQ x b).2.2.1 (edgesQ y b).2.2.1) =
      ∫ s in (qToReal x)..(qToReal y), pwP wt st (edgesReal s (qToReal b)).2.2.1 := by
    rw [hAvgD.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).2.2.1; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    apply congrArg (pwP wt st); rw [hlin_alg]; exact h.symm
  have hE_i : (qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t (edgesQ x b).2.2.2 (edgesQ y b).2.2.2) =
      ∫ s in (qToReal x)..(qToReal y), pwP wt st (edgesReal s (qToReal b)).2.2.2 := by
    rw [hAvgE.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).2.2.2.1; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    apply congrArg (pwP wt st); rw [hlin_alg]; exact h.symm
  have hmT_i : qToReal (momentQ wt st s2t s3t x y (QInt.min qR (edgesQ x b).2.1) (QInt.min qR (edgesQ y b).2.1)
        ((y * y - x * x) / qOfInt 2) ((y * y * y - x * x * x) / qOfInt 3)
        ((y * y * y * y - x * x * x * x) / qOfInt 4) ((y * y * y * y * y - x * x * x * x * x) / qOfInt 5)) =
      ∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) (edgesReal s (qToReal b)).2.1 := by
    rw [hmT.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).2.2.2.2.1; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    have harg : qToReal (QInt.min qR (edgesQ x b).2.1) + ((qToReal (QInt.min qR (edgesQ y b).2.1) - qToReal (QInt.min qR (edgesQ x b).2.1)) / (qToReal y - qToReal x)) * (s - qToReal x) =
        min rC (edgesReal s (qToReal b)).2.1 := by
      rw [hUx0.2, hUy0.2, hc.2.2.2.2.1.2, hlin_alg]; exact h.symm
    dsimp only; rw [harg]; apply congrArg (s * ·); unfold FFun; rw [min_comm rC _, min_eq_left (min_le_right _ rC)]
  have hmU_i : qToReal (momentQ wt st s2t s3t x y (edgesQ x b).1 (edgesQ y b).1
        ((y * y - x * x) / qOfInt 2) ((y * y * y - x * x * x) / qOfInt 3)
        ((y * y * y * y - x * x * x * x) / qOfInt 4) ((y * y * y * y * y - x * x * x * x * x) / qOfInt 5)) =
      ∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) (edgesReal s (qToReal b)).1 := by
    rw [hmU.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).1; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    dsimp only; apply congrArg (fun u => s * FFun (pwP wt st) u); rw [hlin_alg]; exact h.symm
  have hmV_i : qToReal (momentQ wt st s2t s3t x y qR qR
        ((y * y - x * x) / qOfInt 2) ((y * y * y - x * x * x) / qOfInt 3)
        ((y * y * y * y - x * x * x * x) / qOfInt 4) ((y * y * y * y * y - x * x * x * x * x) / qOfInt 5)) =
      ∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) rC := by
    rw [hmV.2]; apply intervalIntegral.integral_congr; intro s _; dsimp only; rw [hc.2.2.2.2.1.2]; simp
  have hmZ_i : qToReal (momentQ wt st s2t s3t x y (QInt.min qR (edgesQ x b).2.2.2) (QInt.min qR (edgesQ y b).2.2.2)
        ((y * y - x * x) / qOfInt 2) ((y * y * y - x * x * x) / qOfInt 3)
        ((y * y * y * y - x * x * x * x) / qOfInt 4) ((y * y * y * y * y - x * x * x * x * x) / qOfInt 5)) =
      ∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) (min rC (edgesReal s (qToReal b)).2.2.2) := by
    rw [hmZ.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).2.2.2.2.2; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    dsimp only; apply congrArg (fun u => s * FFun (pwP wt st) u); rw [hEx0.2, hEy0.2, hc.2.2.2.2.1.2, hlin_alg]; exact h.symm
  have hqA_i : qToReal (intX2QuadQ x y (edgesQ x b).1 (edgesQ y b).1
        ((y * y * y - x * x * x) / qOfInt 3) ((y * y * y * y - x * x * x * x) / qOfInt 4)
        ((y * y * y * y * y - x * x * x * x * x) / qOfInt 5)) =
      ∫ s in (qToReal x)..(qToReal y), s ^ 2 * quadIntReal (edgesReal s (qToReal b)).1 := by
    rw [hqA.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).1; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    dsimp only; apply congrArg (fun u => s ^ 2 * quadIntReal u); rw [hlin_alg]; exact h.symm
  have hqE_i : qToReal (intX2QuadQ x y (QInt.min qR (edgesQ x b).2.2.2) (QInt.min qR (edgesQ y b).2.2.2)
        ((y * y * y - x * x * x) / qOfInt 3) ((y * y * y * y - x * x * x * x) / qOfInt 4)
        ((y * y * y * y * y - x * x * x * x * x) / qOfInt 5)) =
      ∫ s in (qToReal x)..(qToReal y), s ^ 2 * quadIntReal (min rC (edgesReal s (qToReal b)).2.2.2) := by
    rw [hqE.2]; apply intervalIntegral.integral_congr; intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
    have h := (haff s hs).2.2.2.2.2; rw [← hEx.2.2.2.2, ← hEy.2.2.2.2] at h; dsimp only at h
    dsimp only; apply congrArg (fun u => s ^ 2 * quadIntReal u); rw [hEx0.2, hEy0.2, hc.2.2.2.2.1.2, hlin_alg]; exact h.symm
  -- Combine all 11 integrals into `∫ RstarFun`!
  have hR_split : ∫ s in (qToReal x)..(qToReal y), RstarFun (pwP wt st) (qToReal b) s =
      (2 * ((∫ s in (qToReal x)..(qToReal y), pwP wt st (edgesReal s (qToReal b)).2.1) -
            (∫ s in (qToReal x)..(qToReal y), pwP wt st (edgesReal s (qToReal b)).1)) +
       ((∫ s in (qToReal x)..(qToReal y), pwP wt st (edgesReal s (qToReal b)).2.2.1) -
        (∫ s in (qToReal x)..(qToReal y), pwP wt st (edgesReal s (qToReal b)).2.2.2))) / 4 +
      κC * ((∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) (edgesReal s (qToReal b)).2.1) -
            (∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) (edgesReal s (qToReal b)).1) -
            (∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) rC) +
            (∫ s in (qToReal x)..(qToReal y), s * FFun (pwP wt st) (min rC (edgesReal s (qToReal b)).2.2.2))) / 2 -
      κC ^ 2 * ((∫ s in (qToReal x)..(qToReal y), s ^ 2 * quadIntReal (edgesReal s (qToReal b)).1) / 2 +
                (∫ s in (qToReal x)..(qToReal y), s ^ 2 * quadIntReal (min rC (edgesReal s (qToReal b)).2.2.2)) +
                (∫ s in (qToReal x)..(qToReal y), (if 0 < s then χPosC else χNegC) * s ^ 2) +
                mMixC * (∫ s in (qToReal x)..(qToReal y), |s|)) := by
    have hA_c : Continuous (fun s => (edgesReal s (qToReal b)).1) := by unfold edgesReal; dsimp only; fun_prop
    have hU_c : Continuous (fun s => (edgesReal s (qToReal b)).2.1) := by unfold edgesReal; dsimp only; fun_prop
    have hD_c : Continuous (fun s => (edgesReal s (qToReal b)).2.2.1) := by unfold edgesReal; dsimp only; fun_prop
    have hE_c : Continuous (fun s => (edgesReal s (qToReal b)).2.2.2) := by unfold edgesReal; dsimp only; fun_prop
    have hE0_c : Continuous (fun s => min rC (edgesReal s (qToReal b)).2.2.2) := continuous_const.min hE_c
    have hEd_in : ∀ s ∈ uIcc (qToReal x) (qToReal y),
        (edgesReal s (qToReal b)).1 ∈ Icc LC RC ∧ (edgesReal s (qToReal b)).2.1 ∈ Icc LC RC ∧
        (edgesReal s (qToReal b)).2.2.1 ∈ Icc LC RC ∧ (edgesReal s (qToReal b)).2.2.2 ∈ Icc LC RC := by
      intro s hs; rw [Set.uIcc_of_le hxy.le] at hs
      have hsb : qToReal b * s ≤ 1 / 2 := by nlinarith only [hs.2, hb1, hyhi]
      have he := edgesReal_bounds hb1 hb2 (le_trans hxLC hs.1) hsb
      exact ⟨⟨he.1.le, le_trans he.2.1.le he.2.2.1.le⟩, ⟨le_trans he.1.le he.2.1.le, he.2.2.1.le⟩,
             ⟨le_trans he.2.2.2.1.le he.2.2.2.2.1, he.2.2.2.2.2.1.le⟩, ⟨he.2.2.2.1.le, le_trans he.2.2.2.2.1 he.2.2.2.2.2.1.le⟩⟩
    have hF_c : ContinuousOn (FFun (pwP wt st)) (Icc LC RC) := by
      unfold FFun
      refine ContinuousOn.div_const (ContinuousOn.add (ContinuousOn.div_const ?_ _) ?_) _
      · exact hP_cont.comp ((continuous_const.mul (continuous_id.min continuous_const)).add continuous_const).continuousOn
          fun s hs => A_box_sub_Icc (gs_lo_in_A_box (le_min hs.1 (by unfold LC rC; norm_num)) (min_le_right _ _))
      · exact (continuous_const.mul (((continuous_const.mul ((continuous_id.min continuous_const).pow 2)).div_const _).add
          ((continuous_const.mul ((continuous_id.min continuous_const).pow 3)).div_const _))).continuousOn
    have hq_c : Continuous quadIntReal := by unfold quadIntReal; fun_prop
    have iU : IntervalIntegrable (fun s => pwP wt st (edgesReal s (qToReal b)).2.1) volume (qToReal x) (qToReal y) :=
      (hP_cont.comp hU_c.continuousOn fun s hs => (hEd_in s hs).2.1).intervalIntegrable
    have iA : IntervalIntegrable (fun s => pwP wt st (edgesReal s (qToReal b)).1) volume (qToReal x) (qToReal y) :=
      (hP_cont.comp hA_c.continuousOn fun s hs => (hEd_in s hs).1).intervalIntegrable
    have iD : IntervalIntegrable (fun s => pwP wt st (edgesReal s (qToReal b)).2.2.1) volume (qToReal x) (qToReal y) :=
      (hP_cont.comp hD_c.continuousOn fun s hs => (hEd_in s hs).2.2.1).intervalIntegrable
    have iE : IntervalIntegrable (fun s => pwP wt st (edgesReal s (qToReal b)).2.2.2) volume (qToReal x) (qToReal y) :=
      (hP_cont.comp hE_c.continuousOn fun s hs => (hEd_in s hs).2.2.2).intervalIntegrable
    have iFT : IntervalIntegrable (fun s => s * FFun (pwP wt st) (edgesReal s (qToReal b)).2.1) volume (qToReal x) (qToReal y) :=
      (continuousOn_id.mul (hF_c.comp hU_c.continuousOn fun s hs => (hEd_in s hs).2.1)).intervalIntegrable
    have iFA : IntervalIntegrable (fun s => s * FFun (pwP wt st) (edgesReal s (qToReal b)).1) volume (qToReal x) (qToReal y) :=
      (continuousOn_id.mul (hF_c.comp hA_c.continuousOn fun s hs => (hEd_in s hs).1)).intervalIntegrable
    have iFR : IntervalIntegrable (fun s => s * FFun (pwP wt st) rC) volume (qToReal x) (qToReal y) :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    have iFZ : IntervalIntegrable (fun s => s * FFun (pwP wt st) (min rC (edgesReal s (qToReal b)).2.2.2)) volume (qToReal x) (qToReal y) :=
      (continuousOn_id.mul (hF_c.comp hE0_c.continuousOn fun s hs =>
        ⟨le_min (by unfold LC rC; norm_num) (hEd_in s hs).2.2.2.1, le_trans (min_le_left _ _) (by unfold rC RC; norm_num)⟩)).intervalIntegrable
    have iQA : IntervalIntegrable (fun s => s ^ 2 * quadIntReal (edgesReal s (qToReal b)).1) volume (qToReal x) (qToReal y) :=
      ((continuous_pow 2).mul (hq_c.comp hA_c)).intervalIntegrable _ _
    have iQE : IntervalIntegrable (fun s => s ^ 2 * quadIntReal (min rC (edgesReal s (qToReal b)).2.2.2)) volume (qToReal x) (qToReal y) :=
      ((continuous_pow 2).mul (hq_c.comp hE0_c)).intervalIntegrable _ _
    have iChi : IntervalIntegrable (fun s => (if 0 < s then χPosC else χNegC) * s ^ 2) volume (qToReal x) (qToReal y) := by
      rcases hsign with hy0 | hx0
      · have heq : EqOn (fun s => (if 0 < s then χPosC else χNegC) * s ^ 2) (fun s => χNegC * s ^ 2) (Icc (qToReal x) (qToReal y)) :=
          fun s hs => by dsimp only; rw [if_neg (not_lt.mpr (le_trans hs.2 hy0))]
        exact ((continuous_const.mul (continuous_pow 2)).continuousOn.congr heq).intervalIntegrable_of_Icc hxy.le
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le]
        have hp_i : IntegrableOn (fun s => χPosC * s ^ 2) (Ioc (qToReal x) (qToReal y)) volume :=
          (continuous_const.mul (continuous_pow 2)).integrableOn_Ioc
        exact hp_i.congr_fun (fun s hs => by dsimp only; rw [if_pos (lt_of_le_of_lt hx0 hs.1)]) measurableSet_Ioc
    have iAbs : IntervalIntegrable (fun s => |s|) volume (qToReal x) (qToReal y) :=
      continuous_abs.intervalIntegrable _ _
    have hpt : ∀ s, RstarFun (pwP wt st) (qToReal b) s =
        (1 / 2) * pwP wt st (edgesReal s (qToReal b)).2.1 -
        (1 / 2) * pwP wt st (edgesReal s (qToReal b)).1 +
        (1 / 4) * pwP wt st (edgesReal s (qToReal b)).2.2.1 -
        (1 / 4) * pwP wt st (edgesReal s (qToReal b)).2.2.2 +
        (κC / 2) * (s * FFun (pwP wt st) (edgesReal s (qToReal b)).2.1) -
        (κC / 2) * (s * FFun (pwP wt st) (edgesReal s (qToReal b)).1) -
        (κC / 2) * (s * FFun (pwP wt st) rC) +
        (κC / 2) * (s * FFun (pwP wt st) (min rC (edgesReal s (qToReal b)).2.2.2)) -
        (κC ^ 2 / 2) * (s ^ 2 * quadIntReal (edgesReal s (qToReal b)).1) -
        (κC ^ 2) * (s ^ 2 * quadIntReal (min rC (edgesReal s (qToReal b)).2.2.2)) -
        (κC ^ 2) * ((if 0 < s then χPosC else χNegC) * s ^ 2) -
        (κC ^ 2 * mMixC) * |s| := fun s => by
      unfold RstarFun baseOpFun deltaOpFun; dsimp only [edgesReal]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (((((((((((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)).sub (iE.const_mul _)).add (iFT.const_mul _)).sub (iFA.const_mul _)).sub (iFR.const_mul _)).add (iFZ.const_mul _)).sub (iQA.const_mul _)).sub (iQE.const_mul _)).sub (iChi.const_mul _)) (iAbs.const_mul _),
        intervalIntegral.integral_sub ((((((((((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)).sub (iE.const_mul _)).add (iFT.const_mul _)).sub (iFA.const_mul _)).sub (iFR.const_mul _)).add (iFZ.const_mul _)).sub (iQA.const_mul _)).sub (iQE.const_mul _)) (iChi.const_mul _),
        intervalIntegral.integral_sub (((((((((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)).sub (iE.const_mul _)).add (iFT.const_mul _)).sub (iFA.const_mul _)).sub (iFR.const_mul _)).add (iFZ.const_mul _)).sub (iQA.const_mul _)) (iQE.const_mul _),
        intervalIntegral.integral_sub ((((((((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)).sub (iE.const_mul _)).add (iFT.const_mul _)).sub (iFA.const_mul _)).sub (iFR.const_mul _)).add (iFZ.const_mul _)) (iQA.const_mul _),
        intervalIntegral.integral_add (((((((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)).sub (iE.const_mul _)).add (iFT.const_mul _)).sub (iFA.const_mul _)).sub (iFR.const_mul _)) (iFZ.const_mul _),
        intervalIntegral.integral_sub ((((((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)).sub (iE.const_mul _)).add (iFT.const_mul _)).sub (iFA.const_mul _)) (iFR.const_mul _),
        intervalIntegral.integral_sub (((((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)).sub (iE.const_mul _)).add (iFT.const_mul _)) (iFA.const_mul _),
        intervalIntegral.integral_add ((((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)).sub (iE.const_mul _)) (iFT.const_mul _),
        intervalIntegral.integral_sub (((iU.const_mul _).sub (iA.const_mul _)).add (iD.const_mul _)) (iE.const_mul _),
        intervalIntegral.integral_add ((iU.const_mul _).sub (iA.const_mul _)) (iD.const_mul _),
        intervalIntegral.integral_sub (iU.const_mul _) (iA.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hR_split]
  have hmain_rew : (qToReal y - qToReal x) * (2 * (qToReal (averageQ wt st s2t s3t (edgesQ x b).2.1 (edgesQ y b).2.1) -
      qToReal (averageQ wt st s2t s3t (edgesQ x b).1 (edgesQ y b).1)) +
      qToReal (averageQ wt st s2t s3t (edgesQ x b).2.2.1 (edgesQ y b).2.2.1) -
      qToReal (averageQ wt st s2t s3t (edgesQ x b).2.2.2 (edgesQ y b).2.2.2)) =
      2 * ((qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t (edgesQ x b).2.1 (edgesQ y b).2.1) -
           (qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t (edgesQ x b).1 (edgesQ y b).1)) +
      ((qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t (edgesQ x b).2.2.1 (edgesQ y b).2.2.1) -
       (qToReal y - qToReal x) * qToReal (averageQ wt st s2t s3t (edgesQ x b).2.2.2 (edgesQ y b).2.2.2)) := by ring
  push_cast
  rw [hmain_rew, hU_i, hA_i, hD_i, hE_i, hmT_i, hmU_i, hmV_i, hmZ_i, hqA_i, hqE_i, hchiC.2, habs_int.2]
  ring

/-! ### Exact `checkOrdNode` Algebra Bridge -/

lemma checkOrdNode_implies_ineq {wt st : NTree} {i : ℕ} (hi : i ≤ firstIdx)
    (hchk : checkOrdNode wt st i = true) :
    auxC * pwW wt (gridPt i) ≤ RstarFun (pwP wt st) BC (gridPt i) := by
  unfold checkOrdNode at hchk
  rw [decide_eq_true_eq] at hchk
  set xN : ℤ := (i : ℤ) - 12288
  set gx_s : ℤ := -2304 * xN
  set bxm_s : ℤ := 16128 * xN - 166957056
  set A_pos : ℤ := max gx_s bxm_s + 55652352
  set bgx_s : ℤ := 18432 * xN
  set U_pos : ℤ := A_pos + 333914112 + min 0 bgx_s
  set D_pos : ℤ := 500871168 - 2 * A_pos
  set E_pos : ℤ := D_pos - 2 * min 166957056 (max 0 bgx_s)
  set tp : ℤ := min rPosC U_pos
  set up : ℤ := A_pos
  set vp : ℤ := rPosC
  set yp : ℤ := min rPosC E_pos
  have hx_eq : gridPt i = (xN : ℝ) / (nGrid : ℝ) := by
    unfold gridPt LC nGrid; dsimp only [xN]; push_cast; ring
  have hx_lo : LC ≤ gridPt i := by rw [← gridPt_zero]; exact gridPt_mono (Nat.zero_le i)
  have hbx_le : BC * gridPt i ≤ 1 / 2 := by
    have h1 : gridPt i ≤ gridPt firstIdx := gridPt_mono hi
    have h2 : gridPt firstIdx = 1 / (2 * BC) := by unfold gridPt firstIdx LC nGrid BC; norm_num
    rw [h2] at h1; exact (le_div_iff₀ (by unfold BC; norm_num : (0 : ℝ) < 2 * BC)).mp h1 |> fun h => by linarith
  have heb := edgesReal_bounds (by unfold BC; norm_num) (le_refl BC) hx_lo hbx_le
  dsimp only at heb
  -- Exact rational locator identities: `LC + pos / (nGrid * denC) = edge`!
  have hM : (nGrid : ℝ) * (denC : ℝ) = 333914112 := by unfold nGrid denC; norm_num
  have hA_loc : LC + (A_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = (edgesReal (gridPt i) BC).1 := by
    rw [hx_eq]; unfold edgesReal LC loC BC gC nGrid denC; dsimp only [A_pos, gx_s, bxm_s]
    have hmax : (max (-2304 * (xN : ℝ)) (16128 * (xN : ℝ) - 166957056)) / 333914112 =
        max ((-768 / 4529 : ℝ) * ((xN : ℝ) / 24576)) ((768 / 647 : ℝ) * ((xN : ℝ) / 24576) - 1 / 2) := by
      rw [max_div_pos _ _ _ (by norm_num : (0 : ℝ) ≤ 333914112)]
      congr 1 <;> ring
    push_cast; linarith
  have hU_loc : LC + (U_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = (edgesReal (gridPt i) BC).2.1 := by
    have hbg : (bgx_s : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = (BC - gC) * gridPt i := by
      rw [hx_eq, hM]; dsimp only [bgx_s]; unfold BC gC nGrid; push_cast; ring
    have hmin : (min (0 : ℤ) bgx_s : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = min 0 ((BC - gC) * gridPt i) := by
      have hpos : (0 : ℝ) ≤ (nGrid : ℝ) * (denC : ℝ) := by rw [hM]; norm_num
      rw [← hbg, Int.cast_zero, min_div_pos _ _ _ hpos, zero_div]
    have h1 : LC + (U_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) =
        (LC + (A_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ))) + 1 + (min (0 : ℤ) bgx_s : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) := by
      dsimp only [U_pos]; push_cast; rw [hM]; ring
    rw [h1, hA_loc, hmin]; rfl
  have hD_loc : LC + (D_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = (edgesReal (gridPt i) BC).2.2.1 := by
    have h1 : LC + (D_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = -2 * (LC + (A_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ))) := by
      dsimp only [D_pos]; push_cast; rw [hM]; unfold LC; ring
    rw [h1, hA_loc]; rfl
  have hE_loc : LC + (E_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = (edgesReal (gridPt i) BC).2.2.2 := by
    have hbg : (bgx_s : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = (BC - gC) * gridPt i := by
      rw [hx_eq, hM]; dsimp only [bgx_s]; unfold BC gC nGrid; push_cast; ring
    have hmm : (min 166957056 (max (0 : ℤ) bgx_s) : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) =
        min (1 / 2) (max 0 ((BC - gC) * gridPt i)) := by
      have hpos : (0 : ℝ) ≤ (nGrid : ℝ) * (denC : ℝ) := by rw [hM]; norm_num
      rw [← hbg, Int.cast_zero, min_div_pos _ _ _ hpos, max_div_pos _ _ _ hpos, zero_div, hM]; norm_num
    have h1 : LC + (E_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) =
        (LC + (D_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ))) - 2 * ((min 166957056 (max (0 : ℤ) bgx_s) : ℝ) / ((nGrid : ℝ) * (denC : ℝ))) := by
      dsimp only [E_pos]; push_cast; ring
    rw [h1, hD_loc, hmm]; rfl
  have hr_loc : LC + (rPosC : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = rC := by
    rw [hM]; unfold LC rPosC rC; norm_num
  have htp_loc : LC + (tp : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = min rC (edgesReal (gridPt i) BC).2.1 := by
    dsimp only [tp]; rw [← hr_loc, ← hU_loc]
    have hpos : (0 : ℝ) ≤ (nGrid : ℝ) * (denC : ℝ) := by rw [hM]; norm_num
    rw [Int.cast_min, min_div_pos _ _ _ hpos, add_min]
  have hyp_loc : LC + (yp : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) = min rC (edgesReal (gridPt i) BC).2.2.2 := by
    dsimp only [yp]; rw [← hr_loc, ← hE_loc]
    have hpos : (0 : ℝ) ≤ (nGrid : ℝ) * (denC : ℝ) := by rw [hM]; norm_num
    rw [Int.cast_min, min_div_pos _ _ _ hpos, add_min]
  -- Helper: integer pos in `[0, lastIdx * d)` whenever `LC ≤ LC + pos / (nGrid * d) < RC`!
  have hpos_range : ∀ (p d : ℤ), 0 < d → LC ≤ LC + (p : ℝ) / ((nGrid : ℝ) * (d : ℝ)) →
      LC + (p : ℝ) / ((nGrid : ℝ) * (d : ℝ)) < RC → 0 ≤ p ∧ p < (lastIdx : ℤ) * d := by
    intro p d hd h1 h2
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hnR : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by
      have : 0 ≤ (p : ℝ) / ((nGrid : ℝ) * (d : ℝ)) := by linarith
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (mul_pos hnR hdR)))
    have hp1 : (p : ℝ) < (lastIdx : ℝ) * (d : ℝ) := by
      have : (p : ℝ) / ((nGrid : ℝ) * (d : ℝ)) < 4 / 3 := by unfold LC RC at h2; linarith
      have := (div_lt_iff₀ (mul_pos hnR hdR)).mp this
      have hlast : (lastIdx : ℝ) = (4 / 3) * (nGrid : ℝ) := by unfold lastIdx nGrid; norm_num
      rw [hlast]; linarith
    exact ⟨by exact_mod_cast hp0, by exact_mod_cast hp1⟩
  have hden_pos : (0 : ℤ) < denC := by unfold denC; norm_num
  have hden2_pos : (0 : ℤ) < den2C := by unfold den2C; norm_num
  have hpA := hpos_range A_pos denC hden_pos (by rw [hA_loc]; exact heb.1.le) (by rw [hA_loc]; exact lt_trans heb.2.1 heb.2.2.1)
  have hpU := hpos_range U_pos denC hden_pos (by rw [hU_loc]; exact le_trans heb.1.le heb.2.1.le) (by rw [hU_loc]; exact heb.2.2.1)
  have hpD := hpos_range D_pos denC hden_pos (by rw [hD_loc]; exact le_trans heb.2.2.2.1.le heb.2.2.2.2.1) (by rw [hD_loc]; exact heb.2.2.2.2.2.1)
  have hpE := hpos_range E_pos denC hden_pos (by rw [hE_loc]; exact heb.2.2.2.1.le) (by rw [hE_loc]; exact lt_of_le_of_lt heb.2.2.2.2.1 heb.2.2.2.2.2.1)
  -- Inner locators `1140817563648 - 2304 * p`!
  have hinner_loc : ∀ (p : ℤ),
      LC + ((1140817563648 - 2304 * p : ℤ) : ℝ) / ((nGrid : ℝ) * (den2C : ℝ)) =
      gC * (LC + (p : ℝ) / ((nGrid : ℝ) * (denC : ℝ))) + loC := by
    intro p; push_cast; unfold LC loC gC nGrid denC den2C; ring
  have hinner_rg : ∀ (p : ℤ), LC ≤ LC + (p : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) →
      LC + (p : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) ≤ rC →
      0 ≤ 1140817563648 - 2304 * p ∧ 1140817563648 - 2304 * p < (lastIdx : ℤ) * den2C := by
    intro p h1 h2
    apply hpos_range _ den2C hden2_pos
    · rw [hinner_loc]; exact (A_box_sub_Icc (gs_lo_in_A_box h1 h2)).1
    · rw [hinner_loc]; linarith [(gs_lo_in_A_box h1 h2).2, show A_hiC < RC by rw [A_hiC_eq]; unfold RC; norm_num]
  have hA_r : LC + (A_pos : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) ≤ rC := by rw [hA_loc]; linarith [heb.2.2.2.2.2.2.1, rC_bounds.1]
  have htp_r := hinner_rg tp (by rw [htp_loc]; exact le_min (by unfold LC rC; norm_num) (le_trans heb.1.le heb.2.1.le)) (by rw [htp_loc]; exact min_le_left _ _)
  have hup_r := hinner_rg up (by rw [hA_loc]; exact heb.1.le) hA_r
  have hvp_r := hinner_rg vp (by rw [hr_loc]; unfold LC rC; norm_num) (by rw [hr_loc])
  have hyp_r := hinner_rg yp (by rw [hyp_loc]; exact le_min (by unfold LC rC; norm_num) heb.2.2.2.1.le) (by rw [hyp_loc]; exact min_le_left _ _)
  -- Rewrite all 8 `primPos` calls into `pwP`!
  have hPA := primPos_toReal (wt := wt) (st := st) hden_pos hpA.1 hpA.2
  have hPU := primPos_toReal (wt := wt) (st := st) hden_pos hpU.1 hpU.2
  have hPD := primPos_toReal (wt := wt) (st := st) hden_pos hpD.1 hpD.2
  have hPE := primPos_toReal (wt := wt) (st := st) hden_pos hpE.1 hpE.2
  have hPtp := primPos_toReal (wt := wt) (st := st) hden2_pos htp_r.1 htp_r.2
  have hPup := primPos_toReal (wt := wt) (st := st) hden2_pos hup_r.1 hup_r.2
  have hPvp := primPos_toReal (wt := wt) (st := st) hden2_pos hvp_r.1 hvp_r.2
  have hPyp := primPos_toReal (wt := wt) (st := st) hden2_pos hyp_r.1 hyp_r.2
  rw [hA_loc] at hPA; rw [hU_loc] at hPU; rw [hD_loc] at hPD; rw [hE_loc] at hPE
  rw [hinner_loc, htp_loc] at hPtp; rw [hinner_loc, hA_loc] at hPup
  rw [hinner_loc, hr_loc] at hPvp; rw [hinner_loc, hyp_loc] at hPyp
  -- Centered coordinates `tc = 2 * tp - 333914112 = 2 * nGrid * denC * (min rC U)`!
  have hcent : ∀ (p : ℤ), ((2 * p - 333914112 : ℤ) : ℝ) / (2 * (nGrid : ℝ) * (denC : ℝ)) =
      LC + (p : ℝ) / ((nGrid : ℝ) * (denC : ℝ)) := by
    intro p; push_cast; unfold LC nGrid denC; ring
  have hrc_eq : (rCentC : ℝ) / (2 * (nGrid : ℝ) * (denC : ℝ)) = rC := by
    unfold rCentC nGrid denC rC; norm_num
  -- `pwW wt (gridPt i) = wAt wt i / wUnit`
  have hWi : pwW wt (gridPt i) = (wAt wt i : ℝ) / (wUnit : ℝ) := by
    have hilt : i < lastIdx := lt_of_le_of_lt hi (by unfold firstIdx lastIdx; norm_num)
    have hci := cellIdx_gridPt hilt
    unfold pwW; rw [hci]; unfold cellPolyW; simp
  -- Exact rational ratio identities `C_k / D_ORD`!
  have hD_pos : (0 : ℝ) < (D_ORD : ℝ) := by unfold D_ORD; norm_num
  have hval_nn : (0 : ℝ) ≤
      ((C_base : ℝ) / (D_ORD : ℝ)) * ((2 * (primPos wt st U_pos denC - primPos wt st A_pos denC) + primPos wt st D_pos denC - primPos wt st E_pos denC : ℤ) : ℝ) +
      ((C_inner : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * ((primPos wt st (1140817563648 - 2304 * tp) den2C - primPos wt st (1140817563648 - 2304 * up) den2C - primPos wt st (1140817563648 - 2304 * vp) den2C + primPos wt st (1140817563648 - 2304 * yp) den2C : ℤ) : ℝ) +
      ((C_p1 : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * (((2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112) : ℤ) : ℝ) +
      ((C_p2 : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * (((2 * tp - 333914112) * (2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112) * (2 * yp - 333914112) : ℤ) : ℝ) +
      ((C_q1 : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) * (((rCentC - (2 * up - 333914112)) + 2 * (rCentC - (2 * yp - 333914112)) : ℤ) : ℝ) +
      ((C_q2 : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) * (((rCentC * rCentC - (2 * up - 333914112) * (2 * up - 333914112)) + 2 * (rCentC * rCentC - (2 * yp - 333914112) * (2 * yp - 333914112)) : ℤ) : ℝ) +
      (((if xN > 0 then C_chi_pos else C_chi_neg : ℤ) : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) +
      ((C_mix : ℝ) / (D_ORD : ℝ)) * (((if xN ≥ 0 then xN else -xN : ℤ) : ℝ)) +
      ((C_aux : ℝ) / (D_ORD : ℝ)) * (wAt wt i : ℝ) := by
    have hR : (0 : ℝ) ≤ ((
      C_base * (2 * (primPos wt st U_pos denC - primPos wt st A_pos denC) + primPos wt st D_pos denC - primPos wt st E_pos denC) +
      C_inner * xN * (primPos wt st (1140817563648 - 2304 * tp) den2C - primPos wt st (1140817563648 - 2304 * up) den2C - primPos wt st (1140817563648 - 2304 * vp) den2C + primPos wt st (1140817563648 - 2304 * yp) den2C) +
      C_p1 * xN * ((2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112)) +
      C_p2 * xN * ((2 * tp - 333914112) * (2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112) * (2 * yp - 333914112)) +
      C_q1 * (xN * xN) * ((rCentC - (2 * up - 333914112)) + 2 * (rCentC - (2 * yp - 333914112))) +
      C_q2 * (xN * xN) * ((rCentC * rCentC - (2 * up - 333914112) * (2 * up - 333914112)) + 2 * (rCentC * rCentC - (2 * yp - 333914112) * (2 * yp - 333914112))) +
      (if xN > 0 then C_chi_pos else C_chi_neg) * (xN * xN) +
      C_mix * (if xN ≥ 0 then xN else -xN) +
      C_aux * wAt wt i : ℤ) : ℝ) := by exact_mod_cast hchk
    have hdiv := div_nonneg hR hD_pos.le
    have hre : ((
      C_base * (2 * (primPos wt st U_pos denC - primPos wt st A_pos denC) + primPos wt st D_pos denC - primPos wt st E_pos denC) +
      C_inner * xN * (primPos wt st (1140817563648 - 2304 * tp) den2C - primPos wt st (1140817563648 - 2304 * up) den2C - primPos wt st (1140817563648 - 2304 * vp) den2C + primPos wt st (1140817563648 - 2304 * yp) den2C) +
      C_p1 * xN * ((2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112)) +
      C_p2 * xN * ((2 * tp - 333914112) * (2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112) * (2 * yp - 333914112)) +
      C_q1 * (xN * xN) * ((rCentC - (2 * up - 333914112)) + 2 * (rCentC - (2 * yp - 333914112))) +
      C_q2 * (xN * xN) * ((rCentC * rCentC - (2 * up - 333914112) * (2 * up - 333914112)) + 2 * (rCentC * rCentC - (2 * yp - 333914112) * (2 * yp - 333914112))) +
      (if xN > 0 then C_chi_pos else C_chi_neg) * (xN * xN) +
      C_mix * (if xN ≥ 0 then xN else -xN) +
      C_aux * wAt wt i : ℤ) : ℝ) / (D_ORD : ℝ) =
      ((C_base : ℝ) / (D_ORD : ℝ)) * ((2 * (primPos wt st U_pos denC - primPos wt st A_pos denC) + primPos wt st D_pos denC - primPos wt st E_pos denC : ℤ) : ℝ) +
      ((C_inner : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * ((primPos wt st (1140817563648 - 2304 * tp) den2C - primPos wt st (1140817563648 - 2304 * up) den2C - primPos wt st (1140817563648 - 2304 * vp) den2C + primPos wt st (1140817563648 - 2304 * yp) den2C : ℤ) : ℝ) +
      ((C_p1 : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * (((2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112) : ℤ) : ℝ) +
      ((C_p2 : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * (((2 * tp - 333914112) * (2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112) * (2 * yp - 333914112) : ℤ) : ℝ) +
      ((C_q1 : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) * (((rCentC - (2 * up - 333914112)) + 2 * (rCentC - (2 * yp - 333914112)) : ℤ) : ℝ) +
      ((C_q2 : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) * (((rCentC * rCentC - (2 * up - 333914112) * (2 * up - 333914112)) + 2 * (rCentC * rCentC - (2 * yp - 333914112) * (2 * yp - 333914112)) : ℤ) : ℝ) +
      (((if xN > 0 then C_chi_pos else C_chi_neg : ℤ) : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) +
      ((C_mix : ℝ) / (D_ORD : ℝ)) * (((if xN ≥ 0 then xN else -xN : ℤ) : ℝ)) +
      ((C_aux : ℝ) / (D_ORD : ℝ)) * (wAt wt i : ℝ) := by push_cast; ring
    rwa [← hre]
  -- 10 exact rational coefficient identities via `norm_num`!
  have k1 : (C_base : ℝ) / (D_ORD : ℝ) = 1 / (8 * (nGrid : ℝ) * (denC : ℝ) ^ 2 * (wUnit : ℝ)) := by
    unfold C_base D_ORD nGrid denC wUnit; norm_num
  have k2 : (C_inner : ℝ) / (D_ORD : ℝ) = κC / (8 * lamC * gC * (nGrid : ℝ) ^ 2 * (den2C : ℝ) ^ 2 * (wUnit : ℝ)) := by
    unfold C_inner D_ORD κC lamC gC nGrid den2C wUnit; norm_num
  have k3 : (C_p1 : ℝ) / (D_ORD : ℝ) = κC ^ 2 * p1C / (8 * lamC * (nGrid : ℝ) * (2 * (nGrid : ℝ) * (denC : ℝ)) ^ 2) := by
    unfold C_p1 D_ORD p1C α0C α1C κC lamC nGrid denC; norm_num
  have k4 : (C_p2 : ℝ) / (D_ORD : ℝ) = κC ^ 2 * p2C / (12 * lamC * (nGrid : ℝ) * (2 * (nGrid : ℝ) * (denC : ℝ)) ^ 3) := by
    unfold C_p2 D_ORD p2C α1C gC κC lamC nGrid denC; norm_num
  have k5 : (C_q1 : ℝ) / (D_ORD : ℝ) = -(κC ^ 2 * γ0C) / (2 * (nGrid : ℝ) ^ 2 * (2 * (nGrid : ℝ) * (denC : ℝ))) := by
    unfold C_q1 D_ORD γ0C b0C b1C κC lamC nGrid denC; norm_num
  have k6 : (C_q2 : ℝ) / (D_ORD : ℝ) = -(κC ^ 2 * γ1C) / (4 * (nGrid : ℝ) ^ 2 * (2 * (nGrid : ℝ) * (denC : ℝ)) ^ 2) := by
    unfold C_q2 D_ORD γ1C b1C gC κC lamC nGrid denC; norm_num
  have k7a : (C_chi_neg : ℝ) / (D_ORD : ℝ) = -(κC ^ 2 * χNegC) / (nGrid : ℝ) ^ 2 := by
    unfold C_chi_neg D_ORD κC χNegC nGrid; norm_num
  have k7b : (C_chi_pos : ℝ) / (D_ORD : ℝ) = -(κC ^ 2 * χPosC) / (nGrid : ℝ) ^ 2 := by
    unfold C_chi_pos D_ORD κC χPosC nGrid; norm_num
  have k8 : (C_mix : ℝ) / (D_ORD : ℝ) = -(κC ^ 2 * mMixC) / (nGrid : ℝ) := by
    unfold C_mix D_ORD κC mMixC nGrid; norm_num
  have k9 : (C_aux : ℝ) / (D_ORD : ℝ) = -auxC / (wUnit : ℝ) := by
    unfold C_aux D_ORD auxC wUnit; norm_num
  have hchi_if : (((if xN > 0 then C_chi_pos else C_chi_neg : ℤ) : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) =
      -(κC ^ 2 * (if 0 < gridPt i then χPosC else χNegC)) * (gridPt i) ^ 2 := by
    rw [hx_eq]; have hn : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
    by_cases hxp : xN > 0
    · have hp : 0 < (xN : ℝ) / (nGrid : ℝ) := div_pos (by exact_mod_cast hxp) hn
      rw [if_pos hxp, if_pos hp, k7b]; push_cast; ring
    · have hnp : ¬ (0 < (xN : ℝ) / (nGrid : ℝ)) := by
        intro hp; exact hxp (by exact_mod_cast ((div_pos_iff_of_pos_right hn).mp hp))
      rw [if_neg hxp, if_neg hnp, k7a]; push_cast; ring
  have habs_if : ((C_mix : ℝ) / (D_ORD : ℝ)) * (((if xN ≥ 0 then xN else -xN : ℤ) : ℝ)) =
      -(κC ^ 2 * mMixC * |gridPt i|) := by
    rw [hx_eq, k8]; have hn : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
    by_cases hxn : xN ≥ 0
    · have hnn : 0 ≤ (xN : ℝ) / (nGrid : ℝ) := div_nonneg (by exact_mod_cast hxn) hn.le
      rw [if_pos hxn, abs_of_nonneg hnn]; ring
    · have hng : (xN : ℝ) / (nGrid : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast (show xN < 0 by omega)) hn
      rw [if_neg hxn, abs_of_neg hng]; push_cast; ring
  -- Express every `primPos` as `2 * n * unit * d^2 * pwP` and every centered integer as `M2 * coord`!
  set M2 : ℝ := 2 * (nGrid : ℝ) * (denC : ℝ)
  have hM2_ne : M2 ≠ 0 := by dsimp only [M2]; unfold nGrid denC; norm_num
  have hD1_ne : 2 * (nGrid : ℝ) * (wUnit : ℝ) * (denC : ℝ) ^ 2 ≠ 0 := by unfold nGrid wUnit denC; norm_num
  have hD2_ne : 2 * (nGrid : ℝ) * (wUnit : ℝ) * (den2C : ℝ) ^ 2 ≠ 0 := by unfold nGrid wUnit den2C; norm_num
  have ePA : (primPos wt st A_pos denC : ℝ) = (2 * (nGrid : ℝ) * (wUnit : ℝ) * (denC : ℝ) ^ 2) * pwP wt st (edgesReal (gridPt i) BC).1 := by
    rw [← hPA, mul_div_cancel₀ _ hD1_ne]
  have ePU : (primPos wt st U_pos denC : ℝ) = (2 * (nGrid : ℝ) * (wUnit : ℝ) * (denC : ℝ) ^ 2) * pwP wt st (edgesReal (gridPt i) BC).2.1 := by
    rw [← hPU, mul_div_cancel₀ _ hD1_ne]
  have ePD : (primPos wt st D_pos denC : ℝ) = (2 * (nGrid : ℝ) * (wUnit : ℝ) * (denC : ℝ) ^ 2) * pwP wt st (edgesReal (gridPt i) BC).2.2.1 := by
    rw [← hPD, mul_div_cancel₀ _ hD1_ne]
  have ePE : (primPos wt st E_pos denC : ℝ) = (2 * (nGrid : ℝ) * (wUnit : ℝ) * (denC : ℝ) ^ 2) * pwP wt st (edgesReal (gridPt i) BC).2.2.2 := by
    rw [← hPE, mul_div_cancel₀ _ hD1_ne]
  have ePtp : (primPos wt st (1140817563648 - 2304 * tp) den2C : ℝ) = (2 * (nGrid : ℝ) * (wUnit : ℝ) * (den2C : ℝ) ^ 2) * pwP wt st (gC * min rC (edgesReal (gridPt i) BC).2.1 + loC) := by
    rw [← hPtp, mul_div_cancel₀ _ hD2_ne]
  have ePup : (primPos wt st (1140817563648 - 2304 * up) den2C : ℝ) = (2 * (nGrid : ℝ) * (wUnit : ℝ) * (den2C : ℝ) ^ 2) * pwP wt st (gC * (edgesReal (gridPt i) BC).1 + loC) := by
    rw [← hPup, mul_div_cancel₀ _ hD2_ne]
  have ePvp : (primPos wt st (1140817563648 - 2304 * vp) den2C : ℝ) = (2 * (nGrid : ℝ) * (wUnit : ℝ) * (den2C : ℝ) ^ 2) * pwP wt st (gC * rC + loC) := by
    rw [← hPvp, mul_div_cancel₀ _ hD2_ne]
  have ePyp : (primPos wt st (1140817563648 - 2304 * yp) den2C : ℝ) = (2 * (nGrid : ℝ) * (wUnit : ℝ) * (den2C : ℝ) ^ 2) * pwP wt st (gC * min rC (edgesReal (gridPt i) BC).2.2.2 + loC) := by
    rw [← hPyp, mul_div_cancel₀ _ hD2_ne]
  have etc : 2 * (tp : ℝ) - 333914112 = M2 * min rC (edgesReal (gridPt i) BC).2.1 := by
    have h : ((2 * tp - 333914112 : ℤ) : ℝ) = M2 * min rC (edgesReal (gridPt i) BC).2.1 := by
      rw [← htp_loc, ← hcent tp]; exact (mul_div_cancel₀ _ hM2_ne).symm
    push_cast at h; exact h
  have euc : 2 * (up : ℝ) - 333914112 = M2 * (edgesReal (gridPt i) BC).1 := by
    have h : ((2 * up - 333914112 : ℤ) : ℝ) = M2 * (edgesReal (gridPt i) BC).1 := by
      rw [← hA_loc, ← hcent up]; exact (mul_div_cancel₀ _ hM2_ne).symm
    push_cast at h; exact h
  have evc : 2 * (vp : ℝ) - 333914112 = M2 * rC := by
    have h : ((2 * vp - 333914112 : ℤ) : ℝ) = M2 * rC := by
      rw [← hr_loc, ← hcent vp]; exact (mul_div_cancel₀ _ hM2_ne).symm
    push_cast at h; exact h
  have eyc : 2 * (yp : ℝ) - 333914112 = M2 * min rC (edgesReal (gridPt i) BC).2.2.2 := by
    have h : ((2 * yp - 333914112 : ℤ) : ℝ) = M2 * min rC (edgesReal (gridPt i) BC).2.2.2 := by
      rw [← hyp_loc, ← hcent yp]; exact (mul_div_cancel₀ _ hM2_ne).symm
    push_cast at h; exact h
  have erc : (rCentC : ℝ) = M2 * rC := by rw [← hrc_eq, mul_div_cancel₀ _ hM2_ne]
  -- Substitute into `hval_nn` and close by `ring`!
  have hAr : (edgesReal (gridPt i) BC).1 ≤ rC := by rw [← hA_loc]; exact hA_r
  have hmatch : RstarFun (pwP wt st) BC (gridPt i) - auxC * pwW wt (gridPt i) =
      ((C_base : ℝ) / (D_ORD : ℝ)) * ((2 * (primPos wt st U_pos denC - primPos wt st A_pos denC) + primPos wt st D_pos denC - primPos wt st E_pos denC : ℤ) : ℝ) +
      ((C_inner : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * ((primPos wt st (1140817563648 - 2304 * tp) den2C - primPos wt st (1140817563648 - 2304 * up) den2C - primPos wt st (1140817563648 - 2304 * vp) den2C + primPos wt st (1140817563648 - 2304 * yp) den2C : ℤ) : ℝ) +
      ((C_p1 : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * (((2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112) : ℤ) : ℝ) +
      ((C_p2 : ℝ) / (D_ORD : ℝ)) * (xN : ℝ) * (((2 * tp - 333914112) * (2 * tp - 333914112) * (2 * tp - 333914112) - (2 * up - 333914112) * (2 * up - 333914112) * (2 * up - 333914112) - (2 * vp - 333914112) * (2 * vp - 333914112) * (2 * vp - 333914112) + (2 * yp - 333914112) * (2 * yp - 333914112) * (2 * yp - 333914112) : ℤ) : ℝ) +
      ((C_q1 : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) * (((rCentC - (2 * up - 333914112)) + 2 * (rCentC - (2 * yp - 333914112)) : ℤ) : ℝ) +
      ((C_q2 : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) * (((rCentC * rCentC - (2 * up - 333914112) * (2 * up - 333914112)) + 2 * (rCentC * rCentC - (2 * yp - 333914112) * (2 * yp - 333914112)) : ℤ) : ℝ) +
      (((if xN > 0 then C_chi_pos else C_chi_neg : ℤ) : ℝ) / (D_ORD : ℝ)) * ((xN * xN : ℤ) : ℝ) +
      ((C_mix : ℝ) / (D_ORD : ℝ)) * (((if xN ≥ 0 then xN else -xN : ℤ) : ℝ)) +
      ((C_aux : ℝ) / (D_ORD : ℝ)) * (wAt wt i : ℝ) := by
    rw [hchi_if, habs_if, k1, k2, k3, k4, k5, k6, k9, hWi]
    push_cast
    rw [ePA, ePU, ePD, ePE, ePtp, ePup, ePvp, ePyp, etc, euc, evc, eyc, erc, hx_eq]
    rw [hx_eq] at hAr
    unfold RstarFun baseOpFun deltaOpFun FFun quadIntReal; dsimp only
    rw [min_comm (edgesReal ((xN : ℝ) / (nGrid : ℝ)) BC).2.1 rC, min_eq_left hAr, min_self,
        min_eq_left (min_le_left rC _)]
    have hn_ne : (nGrid : ℝ) ≠ 0 := by unfold nGrid; norm_num
    have hu_ne : (wUnit : ℝ) ≠ 0 := by unfold wUnit; norm_num
    have hd1_ne : (denC : ℝ) ≠ 0 := by unfold denC; norm_num
    have hd2_ne : (den2C : ℝ) ≠ 0 := by unfold den2C; norm_num
    have hg_ne : gC ≠ 0 := by unfold gC; norm_num
    have hl_ne : lamC ≠ 0 := lamC_pos.ne'
    dsimp only [M2]
    field_simp [hn_ne, hu_ne, hd1_ne, hd2_ne, hg_ne, hl_ne]
    ring
  linarith

/-! ### Local Decoupled `checkRange_spec` & `checkWRowBridge` (Zero `Witness*` Import!) -/

private theorem checkRangePow2_spec :
    ∀ (d base lo hi : Nat) (f : Nat → Bool),
      checkRangePow2 d base lo hi f = true →
      ∀ i, base ≤ i → i < base + (1 <<< d) → lo ≤ i → i < hi → f i = true
  | 0, base, lo, hi, f, h, i, h1, h2, hlo, hhi => by
      have hi_eq : i = base := by
        have hpow : (1 : Nat) <<< 0 = 1 := rfl
        omega
      subst hi_eq
      unfold checkRangePow2 at h
      have hcond : (decide (lo ≤ i) && decide (i < hi)) = true := by
        simp [hlo, hhi]
      simpa [hcond] using h
  | d + 1, base, lo, hi, f, h, i, h1, h2, hlo, hhi => by
      unfold checkRangePow2 at h
      have hsplit : (1 : Nat) <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hboth := Bool.and_eq_true_iff.mp h
      by_cases hlt : i < base + (1 <<< d)
      · have hlo_mid : lo < base + (1 <<< d) := by omega
        have hL : checkRangePow2 d base lo hi f = true := by simpa [hlo_mid] using hboth.1
        exact checkRangePow2_spec d base lo hi f hL i h1 hlt hlo hhi
      · have hmid_hi : base + (1 <<< d) < hi := by omega
        have hR : checkRangePow2 d (base + (1 <<< d)) lo hi f = true := by simpa [hmid_hi] using hboth.2
        exact checkRangePow2_spec d (base + (1 <<< d)) lo hi f hR i (by omega) (by omega) hlo hhi

private theorem checkRange_spec {lo hi : Nat} {f : Nat → Bool}
    (h : checkRange lo hi f = true) {i : Nat} (hlo : lo ≤ i) (hhi : i < hi) (hlt : i < 32768) :
    f i = true :=
  checkRangePow2_spec 15 0 lo hi f h i (Nat.zero_le i) hlt hlo hhi

/-- Exact definitionally identical copy of `Cert.checkWRow`, keeping `BridgeCore` decoupled from `Witness*`. -/
def checkWRowBridge (i : Nat) (u v : Int) : Bool :=
  let diff := v - u
  decide (3 * unitC ≤ 20 * u) &&
  decide (u ≤ unitC) &&
  decide (-3 * unitC ≤ 1000 * nC * diff) &&
  decide (100 * nC * diff ≤ 108 * unitC) &&
  (if 18432 ≤ i then decide (4 * unitC ≤ 5 * u) else true) &&
  (if 22860 ≤ i then decide (u = unitC) else true) &&
  (if 2395 ≤ i && i < 6346 then
      decide (100 * u ≤ 42 * unitC) &&
      decide (100 * nC * nC * diff ≤ (130 * nC + 85 * ((i : Int) - 12288)) * unitC)
    else true) &&
  (if 2374 ≤ i && i < 2747 then decide (100 * u ≤ 26 * unitC) else true) &&
  (if 5104 ≤ i && i < 5774 then
      let uK : Int := (i : Int) - 4096
      let val : Int := SP_w * u + SP_0 + SP_1 * uK + SP_2 * uK * uK
      decide (-SP_tol ≤ val && val ≤ SP_tol)
    else true)

/-! ### Standalone Mark-Knot Certificate Bridge (Fresh Context for Fast Checking) -/

set_option maxHeartbeats 800000 in
private lemma mark_knots_of_certs {wt st s2t s3t : NTree}
    (hP_cont : ContinuousOn (pwP wt st) (Icc LC RC))
    (hH_cont : ContinuousOn (pwH wt st s2t) (Icc LC RC))
    (hPH : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, pwP wt st s = pwH wt st s2t v - pwH wt st s2t u)
    (hHJ : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, pwH wt st s2t s = pwJ wt st s2t s3t v - pwJ wt st s2t s3t u)
    (hknots : ∀ m, m ≤ 20 → checkMarkKnot wt st s2t s3t m = true) :
    ∀ m : ℕ, m ≤ nPieces → lamC * H_mark (pwW wt) (markKnot m) ≤ GHatFun (pwW wt) (pwP wt st) (markKnot m) := by
  have hn_eq : (nC : ℝ) = (nGrid : ℝ) := by unfold nC nGrid; norm_num
  have hu_eq : (unitC : ℝ) = (wUnit : ℝ) := by unfold unitC wUnit; norm_num
  intro m hm
  have hm20 : m ≤ 20 := by unfold nPieces at hm; omega
  have hchk := hknots m hm20
  unfold checkMarkKnot at hchk
  have hc := qConst_vals
  have h1 := qOfInt_spec 1; have h0 := qOfInt_spec 0; have h2 := qOfInt_spec 2
  have h3 := qOfInt_spec 3; have h4 := qOfInt_spec 4
  set hKnot : QInt := QInt.red ⟨wAt wt (firstC + 11 * m), unitC⟩
  have hhK_pos : qPos hKnot := qRed_pos (by unfold qPos unitC; norm_num)
  have hhK_val : qToReal hKnot = H_mark (pwW wt) (markKnot m) := by
    rw [qRed_toReal (by unfold qPos unitC; norm_num)]
    unfold H_mark qToReal
    have hkx : 1 / (2 * BC) + markKnot m / BC = gridPt (firstIdx + 11 * m) := by
      unfold markKnot gridPt TC BC firstIdx nGrid nPieces LC; push_cast; ring
    rw [hkx]
    have hlt : firstIdx + 11 * m < lastIdx := by unfold firstIdx lastIdx; omega
    have hci := cellIdx_gridPt hlt
    unfold pwW; rw [hci]; unfold cellPolyW; simp [firstC, firstIdx, hu_eq]
  set tVal : QInt := QInt.red ⟨(m : Int) * 55, 20 * 5176⟩
  have htV_pos : qPos tVal := qRed_pos (by unfold qPos; norm_num)
  have htV_val : qToReal tVal = markKnot m := by
    rw [qRed_toReal (by unfold qPos; norm_num)]; unfold qToReal markKnot TC nPieces; push_cast; ring
  have htV_0 : 0 ≤ markKnot m := by unfold markKnot TC nPieces; positivity
  have htV_T : markKnot m ≤ TC := by
    unfold markKnot nPieces; push_cast; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
    have : (m : ℝ) ≤ 20 := by exact_mod_cast hm20
    nlinarith only [this, TC_bounds.1]
  have hbt := bFun_bounds htV_0 htV_T
  set bQ : QInt := qB * (qOfInt 1 - (qOfInt 3) * tVal)
  have hbQ := qMul_spec hc.1.1 (qSub_spec h1.1 (qMul_spec h3.1 htV_pos).1).1
  have hbQ_val : qToReal bQ = bFun (markKnot m) := by
    rw [hbQ.2, (qSub_spec h1.1 (qMul_spec h3.1 htV_pos).1).2, (qMul_spec h3.1 htV_pos).2, h1.2, h3.2, hc.1.2, htV_val]
    unfold bFun; push_cast; ring
  have hbQ_ne : bQ.num ≠ 0 := fun hz => by
    have : qToReal bQ = 0 := by unfold qToReal; rw [hz]; simp
    linarith only [this, hbQ_val, hbt.1]
  set cutQ : QInt := (qHi - qR) / bQ
  have hcutQ := qDiv_spec (qSub_spec hc.2.2.2.2.2.2.1.1 hc.2.2.2.2.1.1).1 hbQ.1 hbQ_ne
  have hcut_val : qToReal cutQ = (hiC - rC) / bFun (markKnot m) := by
    rw [hcutQ.2, (qSub_spec hc.2.2.2.2.2.2.1.1 hc.2.2.2.2.1.1).2, hc.2.2.2.2.2.2.1.2, hc.2.2.2.2.1.2, hbQ_val]
  set x0Q : QInt := qLo
  set x1Q : QInt := -cutQ
  set x2Q : QInt := qOfInt 0
  set x3Q : QInt := cutQ / qOfInt 2
  have hbgQ := qSub_spec hbQ.1 hc.2.1.1
  have hbgQ_ne : (bQ - qG).num ≠ 0 := fun hz => by
    have : qToReal (bQ - qG) = 0 := by unfold qToReal; rw [hz]; simp
    rw [hbgQ.2, hbQ_val, hc.2.1.2] at this; linarith only [this, hbt.1, gC_bounds.2]
  set x4Q : QInt := qHalf / (bQ - qG)
  set x5Q : QInt := qHalf / bQ
  have hx0 : qPos x0Q ∧ qToReal x0Q = loC := hc.2.2.2.2.2.1
  have hx1 : qPos x1Q ∧ qToReal x1Q = -((hiC - rC) / bFun (markKnot m)) := by
    have h := qNeg_spec hcutQ.1; exact ⟨h.1, by rw [h.2, hcut_val]⟩
  have hx2 : qPos x2Q ∧ qToReal x2Q = 0 := by exact ⟨h0.1, by simpa using h0.2⟩
  have hx3 : qPos x3Q ∧ qToReal x3Q = (hiC - rC) / (2 * bFun (markKnot m)) := by
    have h := qDiv_spec hcutQ.1 h2.1 (by decide)
    exact ⟨h.1, by rw [h.2, hcut_val, h2.2]; push_cast; ring⟩
  have hx4 : qPos x4Q ∧ qToReal x4Q = rbFun (bFun (markKnot m)) := by
    have h := qDiv_spec hc.2.2.2.2.2.2.2.1.1 hbgQ.1 hbgQ_ne
    have hbg_ne' : bFun (markKnot m) - gC ≠ 0 := by linarith only [hbt.1, gC_bounds.2]
    exact ⟨h.1, by rw [h.2, hc.2.2.2.2.2.2.2.1.2, hbgQ.2, hbQ_val, hc.2.1.2]; unfold rbFun; field_simp [hbg_ne']⟩
  have hx5 : qPos x5Q ∧ qToReal x5Q = 1 / (2 * bFun (markKnot m)) := by
    have h := qDiv_spec hc.2.2.2.2.2.2.2.1.1 hbQ.1 hbQ_ne
    have hb_ne' : bFun (markKnot m) ≠ 0 := by linarith only [hbt.1]
    exact ⟨h.1, by rw [h.2, hc.2.2.2.2.2.2.2.1.2, hbQ_val]; field_simp [hb_ne']⟩
  set bR := bFun (markKnot m)
  have hb_pos : 0 < bR := by linarith only [hbt.1]
  have hrb := rbFun_bounds hbt.1 hbt.2.1
  have hord5 : loC < -((hiC - rC) / bR) ∧ -((hiC - rC) / bR) < 0 ∧
      (0 : ℝ) < (hiC - rC) / (2 * bR) ∧ (hiC - rC) / (2 * bR) < rbFun bR ∧ rbFun bR < 1 / (2 * bR) := by
    have hB : BC < 6 / 5 := BC_bounds.2.2
    have hg := gC_bounds; have hr := rC_bounds
    refine ⟨?_, ?_, div_pos (by unfold hiC; linarith only [hr.2]) (by linarith only [hb_pos]), ?_, hrb.2.2⟩
    · unfold loC hiC; rw [lt_neg, div_lt_iff₀ hb_pos]; linarith only [hbt.1, hr.1]
    · rw [neg_lt_zero]; exact div_pos (by unfold hiC; linarith only [hr.2]) hb_pos
    · unfold rbFun hiC; rw [div_lt_div_iff₀ (by linarith only [hb_pos]) (by linarith only [hbt.1, hg.2])]; nlinarith only [hbt.1, hbt.2.1, hB, hg.1, hg.2, hr.1, hr.2]
  have hbg_pos : 0 < bR - gC := by linarith only [hbt.1, gC_bounds.2]
  have hbr_id : (bR - gC) * rbFun bR = 1 / 2 := by unfold rbFun; field_simp [hbg_pos.ne']
  have hg_ne : gC ≠ 0 := by unfold gC; norm_num
  have hmk_aff : ∀ {u v : ℝ} (huv : u < v),
      (∃ a₀ cA u₀ cU d₀ cD e₀ cE tp₀ cTp e0₀ cE0,
        ∀ s ∈ Icc u v,
          edgesReal s bR = (a₀ + cA * s, u₀ + cU * s, d₀ + cD * s, e₀ + cE * s) ∧
          min rC (edgesReal s bR).2.1 = tp₀ + cTp * s ∧
          min rC (edgesReal s bR).2.2.2 = e0₀ + cE0 * s) →
      ∀ s ∈ Icc u v,
        let t := (s - u) / (v - u)
        (edgesReal s bR).1 = (edgesReal u bR).1 + ((edgesReal v bR).1 - (edgesReal u bR).1) * t ∧
        (edgesReal s bR).2.1 = (edgesReal u bR).2.1 + ((edgesReal v bR).2.1 - (edgesReal u bR).2.1) * t ∧
        (edgesReal s bR).2.2.1 = (edgesReal u bR).2.2.1 + ((edgesReal v bR).2.2.1 - (edgesReal u bR).2.2.1) * t ∧
        (edgesReal s bR).2.2.2 = (edgesReal u bR).2.2.2 + ((edgesReal v bR).2.2.2 - (edgesReal u bR).2.2.2) * t ∧
        min rC (edgesReal s bR).2.1 = min rC (edgesReal u bR).2.1 + (min rC (edgesReal v bR).2.1 - min rC (edgesReal u bR).2.1) * t ∧
        min rC (edgesReal s bR).2.2.2 = min rC (edgesReal u bR).2.2.2 + (min rC (edgesReal v bR).2.2.2 - min rC (edgesReal u bR).2.2.2) * t := by
    intro u v huv ⟨a₀, cA, u₀, cU, d₀, cD, e₀, cE, tp₀, cTp, e0₀, cE0, h⟩ s hs
    have hlin : ∀ p₀ cP : ℝ, p₀ + cP * s = (p₀ + cP * u) + ((p₀ + cP * v) - (p₀ + cP * u)) * ((s - u) / (v - u)) := by
      intro p₀ cP; field_simp [sub_ne_zero.mpr huv.ne']; ring
    have hu := h u ⟨le_refl u, huv.le⟩; have hv := h v ⟨huv.le, le_refl v⟩; have hs' := h s hs
    rw [hu.2.1, hv.2.1, hs'.2.1, hu.2.2, hv.2.2, hs'.2.2, hu.1, hv.1, hs'.1]
    exact ⟨hlin a₀ cA, hlin u₀ cU, hlin d₀ cD, hlin e₀ cE, hlin tp₀ cTp, hlin e0₀ cE0⟩
  have hne_of_slope : ∀ {p q : QInt} {u v a₀ c : ℝ}, u < v → c ≠ 0 →
      qToReal p = a₀ + c * u → qToReal q = a₀ + c * v → p = q ∨ qToReal p ≠ qToReal q := by
    intro p q u v a₀ c huv hc' hp hq; right; rw [hp, hq]
    intro heq; exact (sub_ne_zero.mpr huv.ne') (by
      have : c * (v - u) = 0 := by linarith only [heq]
      exact (mul_eq_zero.mp this).resolve_left hc')
  have hgB := gC_bounds
  have hrB := rC_bounds
  have hr1 : ∀ s ∈ Icc (qToReal x0Q) (qToReal x1Q),
      edgesReal s bR = (loC + gC * s, 2 / 3 + bR * s, 2 / 3 + (-2 * gC) * s, 2 / 3 + (-2 * gC) * s) ∧
      min rC (edgesReal s bR).2.1 = 2 / 3 + bR * s ∧ min rC (edgesReal s bR).2.2.2 = rC + 0 * s := by
    intro s hs; rw [hx0.2, hx1.2] at hs
    have hs0 : s ≤ 0 := le_trans hs.2 hord5.2.1.le
    have hU_le : 2 / 3 + bR * s ≤ rC := by
      have : bR * s ≤ -(hiC - rC) := by
        have := (le_neg.mp hs.2); rw [div_le_iff₀ hb_pos] at this; linarith only [this]
      unfold hiC at this; linarith only [this]
    have hed : edgesReal s bR = (loC + gC * s, 2 / 3 + bR * s, 2 / 3 + (-2 * gC) * s, 2 / 3 + (-2 * gC) * s) := by
      unfold edgesReal; dsimp only
      have hbg_le0 : (bR - gC) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbg_pos.le hs0
      rw [max_eq_left (by nlinarith only [hbg_le0]), min_eq_right hbg_le0,
          max_eq_left hbg_le0, min_eq_right (by norm_num)]
      unfold loC; ext <;> ring
    refine ⟨hed, ?_, ?_⟩
    · rw [hed]; dsimp only; exact min_eq_right hU_le
    · have hslo : loC ≤ s := hs.1; unfold loC at hslo
      rw [hed]; dsimp only; rw [min_eq_left (by nlinarith only [hgB.1, hgB.2, hrB.2, hslo, hs0])]; ring
  have hr2 : ∀ s ∈ Icc (qToReal x1Q) (qToReal x2Q),
      edgesReal s bR = (loC + gC * s, 2 / 3 + bR * s, 2 / 3 + (-2 * gC) * s, 2 / 3 + (-2 * gC) * s) ∧
      min rC (edgesReal s bR).2.1 = rC + 0 * s ∧ min rC (edgesReal s bR).2.2.2 = rC + 0 * s := by
    intro s hs; rw [hx1.2, hx2.2] at hs
    have hU_ge : rC ≤ 2 / 3 + bR * s := by
      have : -(hiC - rC) ≤ bR * s := by
        have := neg_le.mp hs.1; rw [le_div_iff₀ hb_pos] at this; linarith only [this]
      unfold hiC at this; linarith only [this]
    have hed : edgesReal s bR = (loC + gC * s, 2 / 3 + bR * s, 2 / 3 + (-2 * gC) * s, 2 / 3 + (-2 * gC) * s) := by
      unfold edgesReal; dsimp only
      have hbg_le0 : (bR - gC) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbg_pos.le hs.2
      rw [max_eq_left (by nlinarith only [hbg_le0]), min_eq_right hbg_le0,
          max_eq_left hbg_le0, min_eq_right (by norm_num)]
      unfold loC; ext <;> ring
    refine ⟨hed, ?_, ?_⟩
    · rw [hed]; dsimp only; rw [min_eq_left hU_ge]; ring
    · have hslo : loC ≤ s := le_trans hord5.1.le hs.1; unfold loC at hslo
      rw [hed]; dsimp only; rw [min_eq_left (by nlinarith only [hgB.1, hgB.2, hrB.2, hslo, hs.2])]; ring
  have hr3 : ∀ s ∈ Icc (qToReal x2Q) (qToReal x3Q),
      edgesReal s bR = (loC + gC * s, 2 / 3 + gC * s, 2 / 3 + (-2 * gC) * s, 2 / 3 + (-2 * bR) * s) ∧
      min rC (edgesReal s bR).2.1 = rC + 0 * s ∧ min rC (edgesReal s bR).2.2.2 = rC + 0 * s := by
    intro s hs; rw [hx2.2, hx3.2] at hs
    have hsr : s ≤ rbFun bR := le_trans hs.2 hord5.2.2.2.1.le
    have hE_ge : rC ≤ 2 / 3 + (-2 * bR) * s := by
      have := (le_div_iff₀ (by linarith only [hb_pos] : 0 < 2 * bR)).mp hs.2; unfold hiC at this; linarith only [this]
    have hbg_nn : 0 ≤ (bR - gC) * s := mul_nonneg hbg_pos.le hs.1
    have hbg_le : (bR - gC) * s ≤ 1 / 2 := by nlinarith only [hsr, hbg_pos, hbr_id]
    have hed : edgesReal s bR = (loC + gC * s, 2 / 3 + gC * s, 2 / 3 + (-2 * gC) * s, 2 / 3 + (-2 * bR) * s) := by
      unfold edgesReal; dsimp only
      rw [max_eq_left (by linarith only [hbg_le]), min_eq_left hbg_nn,
          max_eq_right hbg_nn, min_eq_right hbg_le]
      unfold loC; ext <;> ring
    refine ⟨hed, ?_, ?_⟩
    · rw [hed]; dsimp only; rw [min_eq_left (by nlinarith only [hgB.1, hgB.2, hrB.2, hsr, hrb.2.1])]; ring
    · rw [hed]; dsimp only; rw [min_eq_left hE_ge]; ring
  have hr4 : ∀ s ∈ Icc (qToReal x3Q) (qToReal x4Q),
      edgesReal s bR = (loC + gC * s, 2 / 3 + gC * s, 2 / 3 + (-2 * gC) * s, 2 / 3 + (-2 * bR) * s) ∧
      min rC (edgesReal s bR).2.1 = rC + 0 * s ∧ min rC (edgesReal s bR).2.2.2 = 2 / 3 + (-2 * bR) * s := by
    intro s hs; rw [hx3.2, hx4.2] at hs
    have hs0 : 0 ≤ s := le_trans hord5.2.2.1.le hs.1
    have hE_le : 2 / 3 + (-2 * bR) * s ≤ rC := by
      have := (div_le_iff₀ (by linarith only [hb_pos] : 0 < 2 * bR)).mp hs.1; unfold hiC at this; linarith only [this]
    have hbg_nn : 0 ≤ (bR - gC) * s := mul_nonneg hbg_pos.le hs0
    have hbg_le : (bR - gC) * s ≤ 1 / 2 := by nlinarith only [hs.2, hbg_pos, hbr_id]
    have hed : edgesReal s bR = (loC + gC * s, 2 / 3 + gC * s, 2 / 3 + (-2 * gC) * s, 2 / 3 + (-2 * bR) * s) := by
      unfold edgesReal; dsimp only
      rw [max_eq_left (by linarith only [hbg_le]), min_eq_left hbg_nn,
          max_eq_right hbg_nn, min_eq_right hbg_le]
      unfold loC; ext <;> ring
    refine ⟨hed, ?_, ?_⟩
    · rw [hed]; dsimp only; rw [min_eq_left (by nlinarith only [hgB.1, hgB.2, hrB.2, hs.2, hrb.2.1])]; ring
    · rw [hed]; dsimp only; exact min_eq_right hE_le
  have hr5 : ∀ s ∈ Icc (qToReal x4Q) (qToReal x5Q),
      edgesReal s bR = (-(5 / 6) + bR * s, 1 / 6 + bR * s, 5 / 3 + (-2 * bR) * s, 2 / 3 + (-2 * bR) * s) ∧
      min rC (edgesReal s bR).2.1 = rC + 0 * s ∧ min rC (edgesReal s bR).2.2.2 = 2 / 3 + (-2 * bR) * s := by
    intro s hs; rw [hx4.2, hx5.2] at hs
    have hE_le : 2 / 3 + (-2 * bR) * s ≤ rC := by
      have : (hiC - rC) / (2 * bR) ≤ s := le_trans hord5.2.2.2.1.le hs.1
      have := (div_le_iff₀ (by linarith only [hb_pos] : 0 < 2 * bR)).mp this; unfold hiC at this; linarith only [this]
    have hbg_ge : 1 / 2 ≤ (bR - gC) * s := by nlinarith only [hs.1, hbg_pos, hbr_id]
    have hbg_nn : 0 ≤ (bR - gC) * s := by linarith only [hbg_ge]
    have hed : edgesReal s bR = (-(5 / 6) + bR * s, 1 / 6 + bR * s, 5 / 3 + (-2 * bR) * s, 2 / 3 + (-2 * bR) * s) := by
      unfold edgesReal; dsimp only
      rw [max_eq_right (by linarith only [hbg_ge]), min_eq_left hbg_nn,
          max_eq_right hbg_nn, min_eq_left hbg_ge]
      unfold loC; ext <;> ring
    refine ⟨hed, ?_, ?_⟩
    · rw [hed]; dsimp only; rw [min_eq_left (by nlinarith only [hs.1, hrb.1, hbt.1, hrB.2, hgB.1, hbr_id])]; ring
    · rw [hed]; dsimp only; exact min_eq_right hE_le
  have hsub1 : qPos (markSubQ wt st s2t s3t x0Q x1Q bQ) ∧ qToReal (markSubQ wt st s2t s3t x0Q x1Q bQ) =
      (1 / lamC) * ∫ s in (qToReal x0Q)..(qToReal x1Q), RstarFun (pwP wt st) bR s := by
    have hEx0 := (edgesQ_spec hx0.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx0
    have hEx1 := (edgesQ_spec hx1.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx1
    have h0' := (hr1 _ ⟨le_refl _, by rw [hx0.2, hx1.2]; exact hord5.1.le⟩).1
    have h1' := (hr1 _ ⟨by rw [hx0.2, hx1.2]; exact hord5.1.le, le_refl _⟩).1
    rw [← hEx0] at h0'; rw [← hEx1] at h1'; simp only [Prod.mk.injEq] at h0' h1'
    have hlt : qToReal x0Q < qToReal x1Q := by rw [hx0.2, hx1.2]; exact hord5.1
    have h := markSubQ_integral hP_cont hH_cont hPH hHJ hx0.1 hx1.1 hbQ.1
      (by rw [hbQ_val]; exact hbt.1) (by rw [hbQ_val]; exact hbt.2.1) hlt (by rw [hx0.2])
      (by rw [hbQ_val, hx1.2]; nlinarith only [hb_pos, hord5.2.1]) (Or.inl (by rw [hx1.2]; exact hord5.2.1.le))
      (hne_of_slope hlt hg_ne h0'.1 h1'.1) (hne_of_slope hlt hb_pos.ne' h0'.2.1 h1'.2.1)
      (hne_of_slope hlt (by linarith only [hgB.2]) h0'.2.2.1 h1'.2.2.1) (hne_of_slope hlt (by linarith only [hgB.2]) h0'.2.2.2 h1'.2.2.2)
      (by rw [hbQ_val]; exact hmk_aff hlt ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr1⟩)
    rwa [hbQ_val] at h
  have hsub2 : qPos (markSubQ wt st s2t s3t x1Q x2Q bQ) ∧ qToReal (markSubQ wt st s2t s3t x1Q x2Q bQ) =
      (1 / lamC) * ∫ s in (qToReal x1Q)..(qToReal x2Q), RstarFun (pwP wt st) bR s := by
    have hEx1 := (edgesQ_spec hx1.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx1
    have hEx2 := (edgesQ_spec hx2.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx2
    have h0' := (hr2 _ ⟨le_refl _, by rw [hx1.2, hx2.2]; exact hord5.2.1.le⟩).1
    have h1' := (hr2 _ ⟨by rw [hx1.2, hx2.2]; exact hord5.2.1.le, le_refl _⟩).1
    rw [← hEx1] at h0'; rw [← hEx2] at h1'; simp only [Prod.mk.injEq] at h0' h1'
    have hlt : qToReal x1Q < qToReal x2Q := by rw [hx1.2, hx2.2]; exact hord5.2.1
    have h := markSubQ_integral hP_cont hH_cont hPH hHJ hx1.1 hx2.1 hbQ.1
      (by rw [hbQ_val]; exact hbt.1) (by rw [hbQ_val]; exact hbt.2.1) hlt (by rw [hx1.2]; exact hord5.1.le)
      (by rw [hbQ_val, hx2.2]; norm_num) (Or.inl (by rw [hx2.2]))
      (hne_of_slope hlt hg_ne h0'.1 h1'.1) (hne_of_slope hlt hb_pos.ne' h0'.2.1 h1'.2.1)
      (hne_of_slope hlt (by linarith only [hgB.2]) h0'.2.2.1 h1'.2.2.1) (hne_of_slope hlt (by linarith only [hgB.2]) h0'.2.2.2 h1'.2.2.2)
      (by rw [hbQ_val]; exact hmk_aff hlt ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr2⟩)
    rwa [hbQ_val] at h
  have hsub3 : qPos (markSubQ wt st s2t s3t x2Q x3Q bQ) ∧ qToReal (markSubQ wt st s2t s3t x2Q x3Q bQ) =
      (1 / lamC) * ∫ s in (qToReal x2Q)..(qToReal x3Q), RstarFun (pwP wt st) bR s := by
    have hEx2 := (edgesQ_spec hx2.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx2
    have hEx3 := (edgesQ_spec hx3.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx3
    have h0' := (hr3 _ ⟨le_refl _, by rw [hx2.2, hx3.2]; exact hord5.2.2.1.le⟩).1
    have h1' := (hr3 _ ⟨by rw [hx2.2, hx3.2]; exact hord5.2.2.1.le, le_refl _⟩).1
    rw [← hEx2] at h0'; rw [← hEx3] at h1'; simp only [Prod.mk.injEq] at h0' h1'
    have hlt : qToReal x2Q < qToReal x3Q := by rw [hx2.2, hx3.2]; exact hord5.2.2.1
    have h := markSubQ_integral hP_cont hH_cont hPH hHJ hx2.1 hx3.1 hbQ.1
      (by rw [hbQ_val]; exact hbt.1) (by rw [hbQ_val]; exact hbt.2.1) hlt (by rw [hx2.2]; unfold loC; norm_num)
      (by rw [hbQ_val, hx3.2]; have : (hiC - rC) / (2 * bR) ≤ 1 / (2 * bR) := by linarith only [hord5.2.2.2.1, hord5.2.2.2.2]
          have := (le_div_iff₀ (by linarith only [hb_pos] : 0 < 2 * bR)).mp this; linarith only [this])
      (Or.inr (by rw [hx2.2]))
      (hne_of_slope hlt hg_ne h0'.1 h1'.1) (hne_of_slope hlt hg_ne h0'.2.1 h1'.2.1)
      (hne_of_slope hlt (by linarith only [hgB.2]) h0'.2.2.1 h1'.2.2.1) (hne_of_slope hlt (by linarith only [hb_pos]) h0'.2.2.2 h1'.2.2.2)
      (by rw [hbQ_val]; exact hmk_aff hlt ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr3⟩)
    rwa [hbQ_val] at h
  have hsub4 : qPos (markSubQ wt st s2t s3t x3Q x4Q bQ) ∧ qToReal (markSubQ wt st s2t s3t x3Q x4Q bQ) =
      (1 / lamC) * ∫ s in (qToReal x3Q)..(qToReal x4Q), RstarFun (pwP wt st) bR s := by
    have hEx3 := (edgesQ_spec hx3.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx3
    have hEx4 := (edgesQ_spec hx4.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx4
    have h0' := (hr4 _ ⟨le_refl _, by rw [hx3.2, hx4.2]; exact hord5.2.2.2.1.le⟩).1
    have h1' := (hr4 _ ⟨by rw [hx3.2, hx4.2]; exact hord5.2.2.2.1.le, le_refl _⟩).1
    rw [← hEx3] at h0'; rw [← hEx4] at h1'; simp only [Prod.mk.injEq] at h0' h1'
    have hlt : qToReal x3Q < qToReal x4Q := by rw [hx3.2, hx4.2]; exact hord5.2.2.2.1
    have h := markSubQ_integral hP_cont hH_cont hPH hHJ hx3.1 hx4.1 hbQ.1
      (by rw [hbQ_val]; exact hbt.1) (by rw [hbQ_val]; exact hbt.2.1) hlt (by rw [hx3.2]; linarith only [hord5.1, hord5.2.1, hord5.2.2.1])
      (by rw [hbQ_val, hx4.2]; have := (le_div_iff₀ (by linarith only [hb_pos] : 0 < 2 * bR)).mp hord5.2.2.2.2.le; linarith only [this])
      (Or.inr (by rw [hx3.2]; exact hord5.2.2.1.le))
      (hne_of_slope hlt hg_ne h0'.1 h1'.1) (hne_of_slope hlt hg_ne h0'.2.1 h1'.2.1)
      (hne_of_slope hlt (by linarith only [hgB.2]) h0'.2.2.1 h1'.2.2.1) (hne_of_slope hlt (by linarith only [hb_pos]) h0'.2.2.2 h1'.2.2.2)
      (by rw [hbQ_val]; exact hmk_aff hlt ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr4⟩)
    rwa [hbQ_val] at h
  have hsub5 : qPos (markSubQ wt st s2t s3t x4Q x5Q bQ) ∧ qToReal (markSubQ wt st s2t s3t x4Q x5Q bQ) =
      (1 / lamC) * ∫ s in (qToReal x4Q)..(qToReal x5Q), RstarFun (pwP wt st) bR s := by
    have hEx4 := (edgesQ_spec hx4.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx4
    have hEx5 := (edgesQ_spec hx5.1 hbQ.1).2.2.2.2; rw [hbQ_val] at hEx5
    have h0' := (hr5 _ ⟨le_refl _, by rw [hx4.2, hx5.2]; exact hord5.2.2.2.2.le⟩).1
    have h1' := (hr5 _ ⟨by rw [hx4.2, hx5.2]; exact hord5.2.2.2.2.le, le_refl _⟩).1
    rw [← hEx4] at h0'; rw [← hEx5] at h1'; simp only [Prod.mk.injEq] at h0' h1'
    have hlt : qToReal x4Q < qToReal x5Q := by rw [hx4.2, hx5.2]; exact hord5.2.2.2.2
    have h := markSubQ_integral hP_cont hH_cont hPH hHJ hx4.1 hx5.1 hbQ.1
      (by rw [hbQ_val]; exact hbt.1) (by rw [hbQ_val]; exact hbt.2.1) hlt (by rw [hx4.2]; linarith only [hord5.1, hord5.2.1, hord5.2.2.1, hord5.2.2.2.1])
      (by rw [hbQ_val, hx5.2]; field_simp [hb_pos.ne']; linarith)
      (Or.inr (by rw [hx4.2]; exact hrb.1.le))
      (hne_of_slope hlt hb_pos.ne' h0'.1 h1'.1) (hne_of_slope hlt hb_pos.ne' h0'.2.1 h1'.2.1)
      (hne_of_slope hlt (by linarith only [hb_pos]) h0'.2.2.1 h1'.2.2.1) (hne_of_slope hlt (by linarith only [hb_pos]) h0'.2.2.2 h1'.2.2.2)
      (by rw [hbQ_val]; exact hmk_aff hlt ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr5⟩)
    rwa [hbQ_val] at h
  have hR_int : IntervalIntegrable (fun s => RstarFun (pwP wt st) bR s) volume loC (1 / (2 * bR)) := by
    have hA_c : Continuous (fun s => (edgesReal s bR).1) := by unfold edgesReal; dsimp only; fun_prop
    have hU_c : Continuous (fun s => (edgesReal s bR).2.1) := by unfold edgesReal; dsimp only; fun_prop
    have hD_c : Continuous (fun s => (edgesReal s bR).2.2.1) := by unfold edgesReal; dsimp only; fun_prop
    have hE_c : Continuous (fun s => (edgesReal s bR).2.2.2) := by unfold edgesReal; dsimp only; fun_prop
    have hE0_c : Continuous (fun s => min rC (edgesReal s bR).2.2.2) := continuous_const.min hE_c
    have hlo_hi : loC ≤ 1 / (2 * bR) := by linarith only [hord5.1, hord5.2.1, hord5.2.2.1, hord5.2.2.2.1, hord5.2.2.2.2]
    have hEd_in : ∀ s ∈ Icc loC (1 / (2 * bR)),
        (edgesReal s bR).1 ∈ Icc LC RC ∧ (edgesReal s bR).2.1 ∈ Icc LC RC ∧
        (edgesReal s bR).2.2.1 ∈ Icc LC RC ∧ (edgesReal s bR).2.2.2 ∈ Icc LC RC := fun s hs => by
      have hsb : bR * s ≤ 1 / 2 := by have := (le_div_iff₀ (by linarith only [hb_pos] : 0 < 2 * bR)).mp hs.2; linarith only [this]
      have he := edgesReal_bounds hbt.1 hbt.2.1 (le_trans (by unfold LC loC; norm_num) hs.1) hsb
      exact ⟨⟨he.1.le, le_trans he.2.1.le he.2.2.1.le⟩, ⟨le_trans he.1.le he.2.1.le, he.2.2.1.le⟩,
             ⟨le_trans he.2.2.2.1.le he.2.2.2.2.1, he.2.2.2.2.2.1.le⟩, ⟨he.2.2.2.1.le, le_trans he.2.2.2.2.1 he.2.2.2.2.2.1.le⟩⟩
    have hF_c : ContinuousOn (FFun (pwP wt st)) (Icc LC RC) := by
      unfold FFun
      refine ContinuousOn.div_const (ContinuousOn.add (ContinuousOn.div_const ?_ _) ?_) _
      · exact hP_cont.comp ((continuous_const.mul (continuous_id.min continuous_const)).add continuous_const).continuousOn
          fun s hs => A_box_sub_Icc (gs_lo_in_A_box (le_min hs.1 (by unfold LC rC; norm_num)) (min_le_right _ _))
      · exact (continuous_const.mul (((continuous_const.mul ((continuous_id.min continuous_const).pow 2)).div_const _).add
          ((continuous_const.mul ((continuous_id.min continuous_const).pow 3)).div_const _))).continuousOn
    have hq_c : Continuous quadIntReal := by unfold quadIntReal; fun_prop
    have hbase_c : ContinuousOn (baseOpFun (pwP wt st) bR) (Icc loC (1 / (2 * bR))) := by
      unfold baseOpFun
      exact ContinuousOn.div_const (ContinuousOn.add
        (continuousOn_const.mul ((hP_cont.comp hU_c.continuousOn fun s hs => (hEd_in s hs).2.1).sub
          (hP_cont.comp hA_c.continuousOn fun s hs => (hEd_in s hs).1)))
        ((hP_cont.comp hD_c.continuousOn fun s hs => (hEd_in s hs).2.2.1).sub
          (hP_cont.comp hE_c.continuousOn fun s hs => (hEd_in s hs).2.2.2))) _
    have hD_l : IntervalIntegrable (deltaOpFun (pwP wt st) bR) volume loC 0 := by
      have hc : ContinuousOn (fun s => κC * s * (FFun (pwP wt st) (edgesReal s bR).2.1 - FFun (pwP wt st) (edgesReal s bR).1 -
          FFun (pwP wt st) rC + FFun (pwP wt st) (min rC (edgesReal s bR).2.2.2)) / 2 -
          κC ^ 2 * ((quadIntReal (edgesReal s bR).1 / 2 + quadIntReal (min rC (edgesReal s bR).2.2.2) + χNegC) * s ^ 2 + mMixC * |s|)) (Icc loC 0) :=
        (ContinuousOn.div_const ((continuousOn_const.mul continuousOn_id).mul
          ((((hF_c.comp hU_c.continuousOn fun s hs => (hEd_in s ⟨hs.1, le_trans hs.2 (by positivity)⟩).2.1).sub
             (hF_c.comp hA_c.continuousOn fun s hs => (hEd_in s ⟨hs.1, le_trans hs.2 (by positivity)⟩).1)).sub continuousOn_const).add
             (hF_c.comp hE0_c.continuousOn fun s hs => ⟨le_min (by unfold LC rC; norm_num) (hEd_in s ⟨hs.1, le_trans hs.2 (by positivity)⟩).2.2.2.1, le_trans (min_le_left _ _) (by unfold rC RC; norm_num)⟩))) _).sub
        (continuousOn_const.mul ((((((hq_c.comp hA_c).div_const _).add (hq_c.comp hE0_c)).add continuous_const).mul (continuous_pow 2)).add (continuous_const.mul continuous_abs)).continuousOn)
      exact (hc.congr fun s hs => by unfold deltaOpFun; rw [if_neg (not_lt.mpr hs.2)]).intervalIntegrable_of_Icc (by unfold loC; norm_num)
    have hD_r : IntervalIntegrable (deltaOpFun (pwP wt st) bR) volume 0 (1 / (2 * bR)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      have hc : ContinuousOn (fun s => κC * s * (FFun (pwP wt st) (edgesReal s bR).2.1 - FFun (pwP wt st) (edgesReal s bR).1 -
          FFun (pwP wt st) rC + FFun (pwP wt st) (min rC (edgesReal s bR).2.2.2)) / 2 -
          κC ^ 2 * ((quadIntReal (edgesReal s bR).1 / 2 + quadIntReal (min rC (edgesReal s bR).2.2.2) + χPosC) * s ^ 2 + mMixC * |s|)) (Icc 0 (1 / (2 * bR))) :=
        (ContinuousOn.div_const ((continuousOn_const.mul continuousOn_id).mul
          ((((hF_c.comp hU_c.continuousOn fun s hs => (hEd_in s ⟨le_trans (by unfold loC; norm_num) hs.1, hs.2⟩).2.1).sub
             (hF_c.comp hA_c.continuousOn fun s hs => (hEd_in s ⟨le_trans (by unfold loC; norm_num) hs.1, hs.2⟩).1)).sub continuousOn_const).add
             (hF_c.comp hE0_c.continuousOn fun s hs => ⟨le_min (by unfold LC rC; norm_num) (hEd_in s ⟨le_trans (by unfold loC; norm_num) hs.1, hs.2⟩).2.2.2.1, le_trans (min_le_left _ _) (by unfold rC RC; norm_num)⟩))) _).sub
        (continuousOn_const.mul ((((((hq_c.comp hA_c).div_const _).add (hq_c.comp hE0_c)).add continuous_const).mul (continuous_pow 2)).add (continuous_const.mul continuous_abs)).continuousOn)
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs => by unfold deltaOpFun; rw [if_pos hs.1]) measurableSet_Ioc
    exact (hbase_c.intervalIntegrable_of_Icc hlo_hi).add (hD_l.trans hD_r)
  have h5sum :
      (∫ s in (qToReal x0Q)..(qToReal x1Q), RstarFun (pwP wt st) bR s) +
      (∫ s in (qToReal x1Q)..(qToReal x2Q), RstarFun (pwP wt st) bR s) +
      (∫ s in (qToReal x2Q)..(qToReal x3Q), RstarFun (pwP wt st) bR s) +
      (∫ s in (qToReal x3Q)..(qToReal x4Q), RstarFun (pwP wt st) bR s) +
      (∫ s in (qToReal x4Q)..(qToReal x5Q), RstarFun (pwP wt st) bR s) =
      ∫ s in loC..(1 / (2 * bR)), RstarFun (pwP wt st) bR s := by
    rw [hx0.2, hx1.2, hx2.2, hx3.2, hx4.2, hx5.2]
    have hi_sub : ∀ a c : ℝ, loC ≤ a → a ≤ c → c ≤ 1 / (2 * bR) →
        IntervalIntegrable (fun s => RstarFun (pwP wt st) bR s) volume a c := fun a c ha hac hc' =>
      hR_int.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le (a := loC) (b := 1 / (2 * bR)) (x := a) ha (le_trans hac hc'))
        (Set.mem_uIcc_of_le (a := loC) (b := 1 / (2 * bR)) (x := c) (le_trans ha hac) hc'))
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub _ _ (le_refl _) hord5.1.le (by linarith only [hord5.2.1, hord5.2.2.1, hord5.2.2.2.1, hord5.2.2.2.2]))
      (hi_sub _ _ hord5.1.le hord5.2.1.le (by linarith only [hord5.2.2.1, hord5.2.2.2.1, hord5.2.2.2.2]))
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub _ _ (le_refl _) (by linarith only [hord5.1, hord5.2.1]) (by linarith only [hord5.2.2.1, hord5.2.2.2.1, hord5.2.2.2.2]))
      (hi_sub _ _ (by linarith only [hord5.1, hord5.2.1]) hord5.2.2.1.le (by linarith only [hord5.2.2.2.1, hord5.2.2.2.2]))
    have s3 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub _ _ (le_refl _) (by linarith only [hord5.1, hord5.2.1, hord5.2.2.1]) (by linarith only [hord5.2.2.2.1, hord5.2.2.2.2]))
      (hi_sub _ _ (by linarith only [hord5.1, hord5.2.1, hord5.2.2.1]) hord5.2.2.2.1.le hord5.2.2.2.2.le)
    have s4 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub _ _ (le_refl _) (by linarith only [hord5.1, hord5.2.1, hord5.2.2.1, hord5.2.2.2.1]) hord5.2.2.2.2.le)
      (hi_sub _ _ (by linarith only [hord5.1, hord5.2.1, hord5.2.2.1, hord5.2.2.2.1]) hord5.2.2.2.2.le (le_refl _))
    linarith only [s1, s2, s3, s4]
  set areaQ : QInt := QInt.red ⟨(st.get 15 (firstC + 220) - st.get 15 firstC) * 768, 2 * nC * unitC * 647⟩
  have harea_pos : qPos areaQ := qRed_pos (by unfold qPos nC unitC; norm_num)
  have harea_val : qToReal areaQ = BC * (pwP wt st mCutC - pwP wt st (1 / (2 * BC))) := by
    rw [qRed_toReal (by unfold qPos nC unitC; norm_num)]
    have hf1 : gridPt firstIdx = 1 / (2 * BC) := by unfold gridPt firstIdx LC nGrid BC; norm_num
    have hf2 : gridPt (firstIdx + 220) = mCutC := by unfold gridPt firstIdx LC nGrid mCutC BC TC; norm_num
    have hP1 : pwP wt st (1 / (2 * BC)) = (st.get 15 firstC : ℝ) / (2 * (nGrid : ℝ) * (wUnit : ℝ)) := by
      rw [← hf1]
      have hci := cellIdx_gridPt (show firstIdx < lastIdx by unfold firstIdx lastIdx; norm_num)
      unfold pwP; rw [hci]; unfold cellPolyP; simp [firstC, firstIdx]
    have hP2 : pwP wt st mCutC = (st.get 15 (firstC + 220) : ℝ) / (2 * (nGrid : ℝ) * (wUnit : ℝ)) := by
      rw [← hf2]
      have hci := cellIdx_gridPt (show firstIdx + 220 < lastIdx by unfold firstIdx lastIdx; norm_num)
      unfold pwP; rw [hci]; unfold cellPolyP; simp [firstC, firstIdx]
    rw [hP1, hP2]; unfold qToReal BC; push_cast; rw [hn_eq, hu_eq]; ring
  have hareaSub1 := qSub_spec harea_pos hc.2.2.2.2.2.2.2.1.1
  have hareaSub2 := qSub_spec hareaSub1.1 hc.2.2.1.1
  have hareaDiv := qDiv_spec hareaSub2.1 hbQ.1 hbQ_ne
  have hmass0 := qAdd_spec hc.2.2.2.2.2.2.1.1 hareaDiv.1
  have hm1 := qAdd_spec hmass0.1 hsub1.1
  have hm2 := qAdd_spec hm1.1 hsub2.1
  have hm3 := qAdd_spec hm2.1 hsub3.1
  have hm4 := qAdd_spec hm3.1 hsub4.1
  have hm5 := qAdd_spec hm4.1 hsub5.1
  have h3m5 := qMul_spec h3.1 hm5.1
  have hEval := qDiv_spec h3m5.1 h4.1 (by decide)
  have hLHS := qMul_spec hc.2.2.2.2.2.2.2.2.1.1 hhK_pos
  have hle := (qLe_iff hLHS.1 hEval.1).mp hchk
  rw [hLHS.2, hc.2.2.2.2.2.2.2.2.1.2, hhK_val,
      hEval.2, h3m5.2, hm5.2, hm4.2, hm3.2, hm2.2, hm1.2, hmass0.2,
      hareaDiv.2, hareaSub2.2, hareaSub1.2,
      hsub1.2, hsub2.2, hsub3.2, hsub4.2, hsub5.2, harea_val, hbQ_val,
      hc.2.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.1.2, hc.2.2.1.2, h3.2, h4.2] at hle
  unfold GHatFun; dsimp only
  have h5sum' : (1 / lamC) * (∫ s in (qToReal x0Q)..(qToReal x1Q), RstarFun (pwP wt st) bR s) +
      (1 / lamC) * (∫ s in (qToReal x1Q)..(qToReal x2Q), RstarFun (pwP wt st) bR s) +
      (1 / lamC) * (∫ s in (qToReal x2Q)..(qToReal x3Q), RstarFun (pwP wt st) bR s) +
      (1 / lamC) * (∫ s in (qToReal x3Q)..(qToReal x4Q), RstarFun (pwP wt st) bR s) +
      (1 / lamC) * (∫ s in (qToReal x4Q)..(qToReal x5Q), RstarFun (pwP wt st) bR s) =
      (1 / lamC) * (∫ s in loC..(1 / (2 * bR)), RstarFun (pwP wt st) bR s) := by
    rw [← h5sum]; ring
  push_cast at hle
  rw [show bFun (markKnot m) = bR from rfl]
  linarith only [hle, h5sum']

/-! ### Master `witnessHyp_of_certs` Constructor -/

set_option maxHeartbeats 800000 in
/-- Discharges all 21 fields of `WitnessHyp (pwW wt) (pwP wt st) (pwH wt st s2t) (pwJ wt st s2t s3t)`
from the pure-kernel finite boolean certificates! -/
theorem witnessHyp_of_certs {wt st s2t s3t : NTree}
    (hpref : ∀ i, i + 1 < lastC →
      let u := wAt wt i; let v := wAt wt (i + 1)
      st.get 15 (i + 1) = st.get 15 i + u + v ∧
      s2t.get 15 (i + 1) = s2t.get 15 i + 3 * st.get 15 i + 2 * u + v ∧
      s3t.get 15 (i + 1) = s3t.get 15 i + 4 * s2t.get 15 i + 6 * st.get 15 i + 3 * u + v)
    (hwrow : ∀ i, i < lastC → checkWRowBridge i (wAt wt i) (wAt wt (i + 1)) = true)
    (hmarkP : checkMarkPieces wt = true)
    (hsp_end : checkSProxyEndpointQ wt ⟨-3019, 7500⟩ = true ∧
               checkSProxyEndpointQ wt ⟨-32859671, 135870000⟩ = true)
    (hbp : checkBreakpointQ wt st ⟨-263329, 1048576⟩ = true ∧
           checkBreakpointQ wt st ⟨263329, 2097152⟩ = true)
    (hord : ∀ i, i ≤ firstC → checkOrdNode wt st i = true)
    (hknots : ∀ m, m ≤ 20 → checkMarkKnot wt st s2t s3t m = true) :
    WitnessHyp (pwW wt) (pwP wt st) (pwH wt st s2t) (pwJ wt st s2t s3t) := by
  have hWP := piecewise_continuous_and_integral
    (f := pwW wt) (F := pwP wt st) (pf := cellPolyW wt) (pF := cellPolyP wt st)
    (fun i hi x hx => ⟨(pw_agree_on_cell hpref hi hx).1, (pw_agree_on_cell hpref hi hx).2.1⟩)
    (fun i _ x => (cellPoly_derivs wt st s2t s3t i x).1)
    (fun i _ => by unfold cellPolyW; fun_prop)
  have hPH := piecewise_continuous_and_integral
    (f := pwP wt st) (F := pwH wt st s2t) (pf := cellPolyP wt st) (pF := cellPolyH wt st s2t)
    (fun i hi x hx => ⟨(pw_agree_on_cell hpref hi hx).2.1, (pw_agree_on_cell hpref hi hx).2.2.1⟩)
    (fun i _ x => (cellPoly_derivs wt st s2t s3t i x).2.1)
    (fun i _ => by unfold cellPolyP; fun_prop)
  have hHJ := piecewise_continuous_and_integral
    (f := pwH wt st s2t) (F := pwJ wt st s2t s3t) (pf := cellPolyH wt st s2t) (pF := cellPolyJ wt st s2t s3t)
    (fun i hi x hx => ⟨(pw_agree_on_cell hpref hi hx).2.2.1, (pw_agree_on_cell hpref hi hx).2.2.2⟩)
    (fun i _ x => (cellPoly_derivs wt st s2t s3t i x).2.2)
    (fun i _ => by unfold cellPolyH; fun_prop)
  have hn_pos : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
  have hu_pos : (0 : ℝ) < (wUnit : ℝ) := by unfold wUnit; norm_num
  have hn_eq : (nC : ℝ) = (nGrid : ℝ) := by unfold nC nGrid; norm_num
  have hu_eq : (unitC : ℝ) = (wUnit : ℝ) := by unfold unitC wUnit; norm_num
  -- Unpack `checkWRowBridge` into clean real inequalities for every `i < lastIdx`!
  have hrow_props : ∀ i < lastIdx,
      (3 : ℝ) / 20 ≤ wVal wt i ∧ wVal wt i ≤ 1 ∧
      -(3 : ℝ) / 1000 ≤ (wVal wt (i + 1) - wVal wt i) * (nGrid : ℝ) ∧
      (wVal wt (i + 1) - wVal wt i) * (nGrid : ℝ) ≤ (108 : ℝ) / 100 ∧
      (18432 ≤ i → (4 : ℝ) / 5 ≤ wVal wt i) ∧
      (22860 ≤ i → wVal wt i = 1) ∧
      (2395 ≤ i → i < 6346 → wVal wt i ≤ (42 : ℝ) / 100 ∧
        (wVal wt (i + 1) - wVal wt i) * (nGrid : ℝ) ≤ b0C + b1C * gridPt i) ∧
      (2374 ≤ i → i < 2747 → wVal wt i ≤ (26 : ℝ) / 100) ∧
      (5104 ≤ i → i < 5774 →
        let sK := (gridPt i - loC) / gC
        |SFun (pwW wt) sK - (α0C + α1C * sK)| ≤ (8499 : ℝ) / 100000000) := by
    intro i hi
    have hr := hwrow i (by unfold lastC lastIdx at *; omega)
    unfold checkWRowBridge at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    have h1R : 3 * (wUnit : ℝ) ≤ 20 * (wAt wt i : ℝ) := by rw [← hu_eq]; exact_mod_cast h1
    have h2R : (wAt wt i : ℝ) ≤ (wUnit : ℝ) := by rw [← hu_eq]; exact_mod_cast h2
    have h3R : -3 * (wUnit : ℝ) ≤ 1000 * (nGrid : ℝ) * ((wAt wt (i + 1) : ℝ) - (wAt wt i : ℝ)) := by
      rw [← hu_eq, ← hn_eq]; exact_mod_cast h3
    have h4R : 100 * (nGrid : ℝ) * ((wAt wt (i + 1) : ℝ) - (wAt wt i : ℝ)) ≤ 108 * (wUnit : ℝ) := by
      rw [← hu_eq, ← hn_eq]; exact_mod_cast h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold wVal; rw [div_le_div_iff₀ (by norm_num) hu_pos]; linarith
    · unfold wVal; rw [div_le_one hu_pos]; exact h2R
    · unfold wVal; rw [show ((wAt wt (i + 1) : ℝ) / (wUnit : ℝ) - (wAt wt i : ℝ) / (wUnit : ℝ)) * (nGrid : ℝ) =
        ((nGrid : ℝ) * ((wAt wt (i + 1) : ℝ) - (wAt wt i : ℝ))) / (wUnit : ℝ) by ring,
        div_le_div_iff₀ (by norm_num) hu_pos]; linarith
    · unfold wVal; rw [show ((wAt wt (i + 1) : ℝ) / (wUnit : ℝ) - (wAt wt i : ℝ) / (wUnit : ℝ)) * (nGrid : ℝ) =
        ((nGrid : ℝ) * ((wAt wt (i + 1) : ℝ) - (wAt wt i : ℝ))) / (wUnit : ℝ) by ring,
        div_le_div_iff₀ hu_pos (by norm_num)]; linarith
    · intro h18; simp only [h18, ↓reduceIte, decide_eq_true_eq] at h5
      have h5R : 4 * (wUnit : ℝ) ≤ 5 * (wAt wt i : ℝ) := by rw [← hu_eq]; exact_mod_cast h5
      unfold wVal; rw [div_le_div_iff₀ (by norm_num) hu_pos]; linarith
    · intro h22; simp only [h22, ↓reduceIte, decide_eq_true_eq] at h6
      have h6R : (wAt wt i : ℝ) = (wUnit : ℝ) := by rw [← hu_eq]; exact_mod_cast h6
      unfold wVal; rw [h6R, div_self hu_pos.ne']
    · intro ha hb
      simp only [ha, hb, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h7
      have h7a : 100 * (wAt wt i : ℝ) ≤ 42 * (wUnit : ℝ) := by rw [← hu_eq]; exact_mod_cast h7.1
      have h7b : 100 * (nGrid : ℝ) * (nGrid : ℝ) * ((wAt wt (i + 1) : ℝ) - (wAt wt i : ℝ)) ≤
          (130 * (nGrid : ℝ) + 85 * ((i : ℝ) - 12288)) * (wUnit : ℝ) := by
        rw [← hu_eq, ← hn_eq]; exact_mod_cast h7.2
      constructor
      · unfold wVal; rw [div_le_div_iff₀ hu_pos (by norm_num)]; linarith
      · unfold wVal b0C b1C gridPt LC
        have h12 : (12288 : ℝ) = (nGrid : ℝ) / 2 := by unfold nGrid; norm_num
        rw [h12] at h7b
        have hmul := (div_le_iff₀ hu_pos).mpr (show (nGrid : ℝ) * ((wAt wt (i + 1) : ℝ) - (wAt wt i : ℝ)) ≤
          ((130 : ℝ) / 100 + (85 : ℝ) / 100 * (-1 / 2 + (i : ℝ) / (nGrid : ℝ))) * (wUnit : ℝ) by
            field_simp [hn_pos.ne']; nlinarith only [h7b])
        have hrew : ((wAt wt (i + 1) : ℝ) / (wUnit : ℝ) - (wAt wt i : ℝ) / (wUnit : ℝ)) * (nGrid : ℝ) =
            (nGrid : ℝ) * ((wAt wt (i + 1) : ℝ) - (wAt wt i : ℝ)) / (wUnit : ℝ) := by ring
        rw [hrew]; exact hmul
    · intro ha hb
      simp only [ha, hb, and_self, ↓reduceIte, decide_eq_true_eq] at h8
      have h8R : 100 * (wAt wt i : ℝ) ≤ 26 * (wUnit : ℝ) := by rw [← hu_eq]; exact_mod_cast h8
      unfold wVal; rw [div_le_div_iff₀ hu_pos (by norm_num)]; linarith
    · intro ha hb
      simp only [ha, hb, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h9
      have hSP_pos : (0 : ℝ) < (D_SP : ℝ) := by unfold D_SP; norm_num
      have hloR : -((SP_tol : ℝ) / (D_SP : ℝ)) ≤
          ((SP_w : ℝ) / (D_SP : ℝ)) * (wAt wt i : ℝ) + ((SP_0 : ℝ) / (D_SP : ℝ)) +
          ((SP_1 : ℝ) / (D_SP : ℝ)) * ((i : ℝ) - 4096) + ((SP_2 : ℝ) / (D_SP : ℝ)) * ((i : ℝ) - 4096) ^ 2 := by
        have h1 : (-(SP_tol : ℝ)) ≤ (SP_w : ℝ) * (wAt wt i : ℝ) + (SP_0 : ℝ) +
            (SP_1 : ℝ) * ((i : ℝ) - 4096) + (SP_2 : ℝ) * ((i : ℝ) - 4096) * ((i : ℝ) - 4096) := by
          exact_mod_cast h9.1
        have := div_le_div_of_nonneg_right h1 hSP_pos.le
        ring_nf at this ⊢; linarith
      have hhiR : ((SP_w : ℝ) / (D_SP : ℝ)) * (wAt wt i : ℝ) + ((SP_0 : ℝ) / (D_SP : ℝ)) +
          ((SP_1 : ℝ) / (D_SP : ℝ)) * ((i : ℝ) - 4096) + ((SP_2 : ℝ) / (D_SP : ℝ)) * ((i : ℝ) - 4096) ^ 2 ≤
          (SP_tol : ℝ) / (D_SP : ℝ) := by
        have h1 : (SP_w : ℝ) * (wAt wt i : ℝ) + (SP_0 : ℝ) +
            (SP_1 : ℝ) * ((i : ℝ) - 4096) + (SP_2 : ℝ) * ((i : ℝ) - 4096) * ((i : ℝ) - 4096) ≤ (SP_tol : ℝ) := by
          exact_mod_cast h9.2
        have := div_le_div_of_nonneg_right h1 hSP_pos.le
        ring_nf at this ⊢; linarith
      have hci := cellIdx_gridPt hi
      have hWi : pwW wt (gridPt i) = (wAt wt i : ℝ) / (wUnit : ℝ) := by
        unfold pwW; rw [hci]; unfold cellPolyW; simp
      have hgsK : gC * ((gridPt i - loC) / gC) + loC = gridPt i := by
        have hg_ne : gC ≠ 0 := by unfold gC; norm_num
        field_simp [hg_ne]; ring
      have hsK_eq : (gridPt i - loC) / gC = (-(4529 : ℝ) / 18874368) * ((i : ℝ) - 4096) := by
        unfold gridPt LC loC gC nGrid; ring
      have htol_eq : (SP_tol : ℝ) / (D_SP : ℝ) = (8499 : ℝ) / 100000000 := by unfold SP_tol D_SP; norm_num
      have hsw : (SP_w : ℝ) / (D_SP : ℝ) = 1 / (2 * lamC * (wUnit : ℝ)) := by unfold SP_w D_SP lamC wUnit; norm_num
      have hs0 : (SP_0 : ℝ) / (D_SP : ℝ) = -α0C := by unfold SP_0 D_SP α0C; norm_num
      have hs1 : (SP_1 : ℝ) / (D_SP : ℝ) = (κC * p1C / (2 * lamC) - α1C) * (-(4529 : ℝ) / 18874368) := by
        unfold SP_1 D_SP κC p1C α0C α1C lamC; norm_num
      have hs2 : (SP_2 : ℝ) / (D_SP : ℝ) = (κC * p2C / (2 * lamC)) * (-(4529 : ℝ) / 18874368) ^ 2 := by
        unfold SP_2 D_SP κC p2C α1C gC lamC; norm_num
      have herr_eq : SFun (pwW wt) ((gridPt i - loC) / gC) - (α0C + α1C * ((gridPt i - loC) / gC)) =
          ((SP_w : ℝ) / (D_SP : ℝ)) * (wAt wt i : ℝ) + ((SP_0 : ℝ) / (D_SP : ℝ)) +
          ((SP_1 : ℝ) / (D_SP : ℝ)) * ((i : ℝ) - 4096) + ((SP_2 : ℝ) / (D_SP : ℝ)) * ((i : ℝ) - 4096) ^ 2 := by
        unfold SFun; rw [hgsK, hWi, hsK_eq, hsw, hs0, hs1, hs2]; ring
      dsimp only; rw [herr_eq, ← htol_eq]; exact abs_le.mpr ⟨hloR, hhiR⟩
  -- Helper: `wVal wt lastIdx = 1`
  have hwLast : wVal wt lastIdx = 1 := by
    unfold wVal wAt lastC lastIdx; rw [if_neg (lt_irrefl _), hu_eq, div_self hu_pos.ne']
  -- Helper: locate cell `i < lastIdx` containing any `x ∈ [LC, RC]`
  have hcell_of_mem : ∀ x ∈ Icc LC RC, ∃ i < lastIdx, x ∈ Icc (gridPt i) (gridPt (i + 1)) := by
    intro x hx
    by_cases htop : x = RC
    · refine ⟨lastIdx - 1, by unfold lastIdx; omega, ?_⟩
      rw [htop, ← gridPt_last, show lastIdx - 1 + 1 = lastIdx by unfold lastIdx; omega]
      exact ⟨gridPt_mono (by unfold lastIdx; omega), le_refl _⟩
    · set i := Nat.floor ((x - LC) * (nGrid : ℝ))
      have hi1 : gridPt i ≤ x := by
        unfold gridPt; have := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hx.1) hn_pos.le)
        linarith [(div_le_iff₀ hn_pos).mpr this]
      have hi2 : x < gridPt (i + 1) := by
        unfold gridPt; push_cast; have := Nat.lt_floor_add_one ((x - LC) * (nGrid : ℝ))
        linarith [(lt_div_iff₀ hn_pos).mpr (by linarith : (x - LC) * (nGrid : ℝ) < (i : ℝ) + 1)]
      have hilt : i < lastIdx := by
        by_contra hge; push Not at hge
        have : RC ≤ gridPt i := by rw [← gridPt_last]; exact gridPt_mono hge
        exact htop (le_antisymm hx.2 (le_trans this hi1))
      exact ⟨i, hilt, hi1, hi2.le⟩
  -- Convex combination helper on cell `i < lastIdx`
  have hcell_val : ∀ i < lastIdx, ∀ x ∈ Icc (gridPt i) (gridPt (i + 1)),
      pwW wt x = (1 - (x - gridPt i) * (nGrid : ℝ)) * wVal wt i + ((x - gridPt i) * (nGrid : ℝ)) * wVal wt (i + 1) ∧
      0 ≤ (x - gridPt i) * (nGrid : ℝ) ∧ (x - gridPt i) * (nGrid : ℝ) ≤ 1 := by
    intro i hi x hx
    rw [(pw_agree_on_cell hpref hi hx).1]; unfold cellPolyW wVal
    have hlen : (gridPt (i + 1) - gridPt i) * (nGrid : ℝ) = 1 := by
      unfold gridPt; push_cast; field_simp [hn_pos.ne']; ring
    refine ⟨by ring, mul_nonneg (sub_nonneg.mpr hx.1) hn_pos.le, by nlinarith [hx.2, hlen]⟩
  -- Piecewise-linear slope telescoping helper
  have hslope_tele : ∀ (a b mLo mHi : ℝ), LC ≤ a → b ≤ RC →
      (∀ i < lastIdx, ∀ x ∈ Icc (gridPt i) (gridPt (i + 1)), a < x → x < b →
        mLo ≤ (wVal wt (i + 1) - wVal wt i) * (nGrid : ℝ) ∧ (wVal wt (i + 1) - wVal wt i) * (nGrid : ℝ) ≤ mHi) →
      ∀ x y, a ≤ x → x ≤ y → y ≤ b → mLo * (y - x) ≤ pwW wt y - pwW wt x ∧ pwW wt y - pwW wt x ≤ mHi * (y - x) := by
    intro a b mLo mHi haL hbR hcell_sl x y hax hxy hyb
    -- Use `hWP.2.2`: `pwW y - pwW x = ∫ s in x..y, cellSlope(s)` — or direct induction on cell index `j - i`!
    -- Direct induction on `k := cellIdx y - cellIdx x` (even simpler: induction on `j : ℕ` for `y ∈ [gridPt j, gridPt (j+1)]`)!
    have hstep : ∀ i < lastIdx, ∀ u v, gridPt i ≤ u → u ≤ v → v ≤ gridPt (i + 1) →
        a ≤ u → v ≤ b → mLo * (v - u) ≤ pwW wt v - pwW wt u ∧ pwW wt v - pwW wt u ≤ mHi * (v - u) := by
      intro i hi u v hu1 huv hv2 hau hvb
      by_cases heq : u = v
      · subst heq; simp
      have hlt : u < v := lt_of_le_of_ne huv heq
      let mid := (u + v) / 2
      have hmid_in : mid ∈ Icc (gridPt i) (gridPt (i + 1)) := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      have hsl := hcell_sl i hi mid hmid_in (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith)
      have hwu := (pw_agree_on_cell hpref hi ⟨hu1, le_trans huv hv2⟩).1
      have hwv := (pw_agree_on_cell hpref hi ⟨le_trans hu1 huv, hv2⟩).1
      have hdiff : pwW wt v - pwW wt u = ((wVal wt (i + 1) - wVal wt i) * (nGrid : ℝ)) * (v - u) := by
        rw [hwu, hwv]; unfold cellPolyW wVal; ring
      rw [hdiff]; constructor <;> nlinarith
    obtain ⟨ix, hix_lt, hix_mem⟩ := hcell_of_mem x ⟨le_trans haL hax, le_trans (le_trans hxy hyb) hbR⟩
    obtain ⟨iy, hiy_lt, hiy_mem⟩ := hcell_of_mem y ⟨le_trans haL (le_trans hax hxy), le_trans hyb hbR⟩
    have hind : ∀ d : ℕ, ∀ i j : ℕ, j = i + d → i < lastIdx → j < lastIdx →
        ∀ u v, u ∈ Icc (gridPt i) (gridPt (i + 1)) → v ∈ Icc (gridPt j) (gridPt (j + 1)) →
        a ≤ u → u ≤ v → v ≤ b →
        mLo * (v - u) ≤ pwW wt v - pwW wt u ∧ pwW wt v - pwW wt u ≤ mHi * (v - u) := by
      intro d
      induction d with
      | zero =>
        intro i j hj hi _ u v hu hv hau huv hvb
        rw [hj, Nat.add_zero] at hv; exact hstep i hi u v hu.1 huv hv.2 hau hvb
      | succ d ih =>
        intro i j hj hi hj_lt u v hu hv hau huv hvb
        have hi1 : i + 1 < lastIdx := by omega
        have h1 := hstep i hi u (gridPt (i + 1)) hu.1 hu.2 (le_refl _) hau (le_trans (le_trans (gridPt_mono (by omega : i + 1 ≤ j)) hv.1) hvb)
        have h2 := ih (i + 1) j (by omega) hi1 hj_lt (gridPt (i + 1)) v
          ⟨le_refl _, gridPt_mono (Nat.le_succ _)⟩ hv
          (le_trans hau hu.2) (le_trans (gridPt_mono (by omega : i + 1 ≤ j)) hv.1) hvb
        constructor <;> linarith
    by_cases hij : ix ≤ iy
    · exact hind (iy - ix) ix iy (by omega) hix_lt hiy_lt x y hix_mem hiy_mem hax hxy hyb
    · have hgt : iy + 1 ≤ ix := by omega
      have hx_eq_y : x = y := le_antisymm hxy (le_trans hiy_mem.2 (le_trans (gridPt_mono hgt) hix_mem.1))
      subst hx_eq_y; simp
  -- Build `WitnessHyp`!
  refine {
    W_cont := hWP.1
    P_cont := hWP.2.1
    H_cont := hPH.2.1
    J_cont := hHJ.2.1
    integral_W := hWP.2.2
    integral_P := hPH.2.2
    integral_H := hHJ.2.2
    W_bounds := by
      intro x hx
      obtain ⟨i, hi, hxm⟩ := hcell_of_mem x hx
      obtain ⟨hval, ht0, ht1⟩ := hcell_val i hi x hxm
      have hri := hrow_props i hi
      have hri1 : (3 : ℝ) / 20 ≤ wVal wt (i + 1) ∧ wVal wt (i + 1) ≤ 1 := by
        by_cases h1 : i + 1 < lastIdx
        · exact ⟨(hrow_props (i + 1) h1).1, (hrow_props (i + 1) h1).2.1⟩
        · have : i + 1 = lastIdx := by omega
          rw [this, hwLast]; constructor <;> norm_num
      rw [hval]; constructor <;> nlinarith
    W_slope := by
      intro x y hx hxy hy
      exact hslope_tele LC RC (-(3 : ℝ) / 1000) ((108 : ℝ) / 100) (le_refl _) (le_refl _)
        (fun i hi _ _ _ _ => ⟨(hrow_props i hi).2.2.1, (hrow_props i hi).2.2.2.1⟩) x y hx hxy hy
    W_ge_45 := by
      intro x hx
      have h14 : gridPt 18432 = 1 / 4 := by unfold gridPt LC nGrid; norm_num
      obtain ⟨i, hi, hxm⟩ := hcell_of_mem x ⟨by unfold LC; linarith [hx.1], hx.2⟩
      by_cases h18 : 18432 ≤ i
      · obtain ⟨hval, ht0, ht1⟩ := hcell_val i hi x hxm
        have h1 := (hrow_props i hi).2.2.2.2.1 h18
        have h2 : (4 : ℝ) / 5 ≤ wVal wt (i + 1) := by
          by_cases hlt : i + 1 < lastIdx
          · exact (hrow_props (i + 1) hlt).2.2.2.2.1 (by omega)
          · rw [show i + 1 = lastIdx by omega, hwLast]; norm_num
        rw [hval]; nlinarith
      · have hle : i + 1 ≤ 18432 := by omega
        have hxeq : x = gridPt 18432 := le_antisymm (le_trans hxm.2 (gridPt_mono hle)) (by rw [h14]; exact hx.1)
        rw [hxeq]
        have h18_lt : 18432 < lastIdx := by unfold lastIdx; norm_num
        have hci := cellIdx_gridPt h18_lt
        have : pwW wt (gridPt 18432) = wVal wt 18432 := by unfold pwW; rw [hci]; unfold cellPolyW wVal; simp
        rw [this]; exact (hrow_props 18432 h18_lt).2.2.2.2.1 (le_refl _)
    W_eq_one := by
      intro x hx
      have hmcut : gridPt 22860 = mCutC := by unfold gridPt mCutC LC nGrid BC TC; norm_num
      obtain ⟨i, hi, hxm⟩ := hcell_of_mem x ⟨by linarith [hx.1, show LC < mCutC by unfold LC mCutC BC TC; norm_num], hx.2⟩
      by_cases h22 : 22860 ≤ i
      · obtain ⟨hval, _, _⟩ := hcell_val i hi x hxm
        have h1 := (hrow_props i hi).2.2.2.2.2.1 h22
        have h2 : wVal wt (i + 1) = 1 := by
          by_cases hlt : i + 1 < lastIdx
          · exact (hrow_props (i + 1) hlt).2.2.2.2.2.1 (by omega)
          · rw [show i + 1 = lastIdx by omega, hwLast]
        rw [hval, h1, h2]; ring
      · have hle : i + 1 ≤ 22860 := by omega
        have hxeq : x = gridPt 22860 := le_antisymm (le_trans hxm.2 (gridPt_mono hle)) (by rw [hmcut]; exact hx.1)
        rw [hxeq]
        have h22_lt : 22860 < lastIdx := by unfold lastIdx; norm_num
        have hci := cellIdx_gridPt h22_lt
        have : pwW wt (gridPt 22860) = wVal wt 22860 := by unfold pwW; rw [hci]; unfold cellPolyW wVal; simp
        rw [this]; exact (hrow_props 22860 h22_lt).2.2.2.2.2.1 (le_refl _)
    W_le_42 := by
      intro x hx
      have hlo_g : gridPt 2395 < A_loC := by rw [A_loC_eq]; unfold gridPt LC nGrid; norm_num
      have hhi_g : A_hiC < gridPt 6345 := by rw [A_hiC_eq]; unfold gridPt LC nGrid; norm_num
      obtain ⟨i, hi, hxm⟩ := hcell_of_mem x (A_box_sub_Icc hx)
      have hi1 : 2395 ≤ i := by
        by_contra hlt; push Not at hlt
        have : gridPt (i + 1) ≤ gridPt 2395 := gridPt_mono (by omega)
        linarith [hxm.2, hx.1]
      have hi2 : i < 6345 := by
        by_contra hge; push Not at hge
        have : gridPt 6345 ≤ gridPt i := gridPt_mono hge
        linarith [hxm.1, hx.2]
      obtain ⟨hval, ht0, ht1⟩ := hcell_val i hi x hxm
      have h1 := ((hrow_props i hi).2.2.2.2.2.2.1 hi1 (by omega)).1
      have h2 := ((hrow_props (i + 1) (by unfold lastIdx; omega)).2.2.2.2.2.2.1 (by omega) (by omega)).1
      rw [hval]; nlinarith
    W_affine_slope := by
      intro x y hx hxy hy
      have hlo_g : gridPt 2395 < A_loC := by rw [A_loC_eq]; unfold gridPt LC nGrid; norm_num
      have hhi_g : A_hiC < gridPt 6346 := by rw [A_hiC_eq]; unfold gridPt LC nGrid; norm_num
      have hb1 : 0 < b1C := by unfold b1C; norm_num
      refine (hslope_tele A_loC y (-(3 : ℝ) / 1000) (b0C + b1C * y)
        (by rw [A_loC_eq]; unfold LC; norm_num) (le_trans hy (by rw [A_hiC_eq]; unfold RC; norm_num)) ?_ x y hx hxy (le_refl y)).2
      intro i hi z hzm hza hzy
      have hi1 : 2395 ≤ i := by
        by_contra hlt; push Not at hlt
        have : gridPt (i + 1) ≤ gridPt 2395 := gridPt_mono (by omega)
        linarith [hzm.2]
      have hi2 : i < 6346 := by
        by_contra hge; push Not at hge
        have : gridPt 6346 ≤ gridPt i := gridPt_mono hge
        linarith [hzm.1]
      refine ⟨(hrow_props i hi).2.2.1, ?_⟩
      have haff := ((hrow_props i hi).2.2.2.2.2.2.1 hi1 hi2).2
      have hgi_le_y : gridPt i ≤ y := le_trans hzm.1 hzy.le
      nlinarith
    W_chi_le := by
      intro x hx
      have hlo_eq : gridPt 2374 = Ac_loC := by unfold gridPt Ac_loC; rfl
      have hhi_eq : gridPt 2746 = Ac_hiC := by unfold gridPt Ac_hiC; rfl
      obtain ⟨i, hi, hxm⟩ := hcell_of_mem x (Ac_box_sub_Icc hx)
      by_cases h2746 : x = Ac_hiC
      · rw [h2746, ← hhi_eq]
        have hlt : 2746 < lastIdx := by unfold lastIdx; norm_num
        have hci := cellIdx_gridPt hlt
        have : pwW wt (gridPt 2746) = wVal wt 2746 := by unfold pwW; rw [hci]; unfold cellPolyW wVal; simp
        rw [this]; exact (hrow_props 2746 hlt).2.2.2.2.2.2.2.1 (by omega) (by omega)
      · have hx_lt : x < gridPt 2746 := by rw [hhi_eq]; exact lt_of_le_of_ne hx.2 h2746
        by_cases h2374 : x = Ac_loC
        · rw [h2374, ← hlo_eq]
          have hlt : 2374 < lastIdx := by unfold lastIdx; norm_num
          have hci := cellIdx_gridPt hlt
          have : pwW wt (gridPt 2374) = wVal wt 2374 := by unfold pwW; rw [hci]; unfold cellPolyW wVal; simp
          rw [this]; exact (hrow_props 2374 hlt).2.2.2.2.2.2.2.1 (by omega) (by omega)
        · have hx_gt : gridPt 2374 < x := by rw [hlo_eq]; exact lt_of_le_of_ne hx.1 (Ne.symm h2374)
          have hi1 : 2374 ≤ i := by
            by_contra hlt; push Not at hlt
            linarith [hxm.2, gridPt_mono (by omega : i + 1 ≤ 2374)]
          have hi2 : i < 2746 := by
            by_contra hge; push Not at hge
            linarith [hxm.1, gridPt_mono hge]
          obtain ⟨hval, ht0, ht1⟩ := hcell_val i hi x hxm
          have h1 := (hrow_props i hi).2.2.2.2.2.2.2.1 hi1 (by omega)
          have h2 := (hrow_props (i + 1) (by unfold lastIdx; omega)).2.2.2.2.2.2.2.1 (by omega) (by omega)
          rw [hval]; nlinarith
    S_proxy := by
      -- Exact continuum linear S-proxy via grid breakpoints `k ∈ [5104, 5773]` + endpoints `A_loC, A_hiC` + quadratic sag `< 1/10^8`!
      intro s hs
      have hg_neg : gC < 0 := gC_bounds.2.trans (by norm_num)
      have hg_ne : gC ≠ 0 := hg_neg.ne
      -- Unpack endpoints from `hsp_end`!
      have hend_spec : ∀ q : QInt, qPos q → qToReal q ∈ Icc A_loC A_hiC →
          checkSProxyEndpointQ wt q = true →
          |SFun (pwW wt) (qToReal q) - (α0C + α1C * qToReal q)| ≤ (8499 : ℝ) / 100000000 := by
        intro q hq hqin hchk
        have hc := qConst_vals; have h2 := qOfInt_spec 2
        have h1 := qMul_spec hc.2.1.1 hq; have h2' := qAdd_spec h1.1 hc.2.2.2.2.2.1.1
        have hval : qToReal (qG * q + qLo) = gC * qToReal q + loC := by rw [h2'.2, h1.2, hc.2.1.2, hc.2.2.2.2.2.1.2]
        have hbox := gs_lo_in_A_box (A_box_sub_Icc hqin).1 (le_trans hqin.2 (by rw [A_hiC_eq]; unfold rC; norm_num))
        have hwq := evalWQ_spec (wt := wt) h2'.1 (by rw [hval]; exact (A_box_sub_Icc hbox).1)
          (by rw [hval]; linarith [hbox.2, show A_hiC < RC by rw [A_hiC_eq]; unfold RC; norm_num])
        have hp2q := qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hq
        have hp12 := qAdd_spec hc.2.2.2.2.2.2.2.2.2.2.2.1.1 hp2q.1
        have hkq := qMul_spec (qMul_spec hc.2.2.2.1.1 hq).1 hp12.1
        have hsN := qAdd_spec hwq.1 hkq.1
        have h2lam := qMul_spec h2.1 hc.2.2.2.2.2.2.2.2.1.1
        have hsVal := qDiv_spec hsN.1 h2lam.1 (by decide)
        have hlin := qAdd_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hq).1
        have hdiff := qAbs_spec (qSub_spec hsVal.1 hlin.1).1
        unfold checkSProxyEndpointQ at hchk
        have hle := (qLe_iff hdiff.1 (by unfold qPos; norm_num : qPos ⟨8499, 100000000⟩)).mp hchk
        rw [hdiff.2, (qSub_spec hsVal.1 hlin.1).2, hsVal.2, hsN.2, hwq.2, hval,
            hkq.2, (qMul_spec hc.2.2.2.1.1 hq).2, hp12.2, hp2q.2, h2lam.2, h2.2,
            hlin.2, (qMul_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hq).2,
            hc.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.2.2.1.2,
            hc.2.2.2.2.2.2.2.2.2.2.2.2.1.2, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
            hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2] at hle
        simpa [SFun, qToReal] using hle
      have hAlo_err : |SFun (pwW wt) A_loC - (α0C + α1C * A_loC)| ≤ (8499 : ℝ) / 100000000 := by
        have hq : qToReal ⟨-3019, 7500⟩ = A_loC := by rw [A_loC_eq]; unfold qToReal; norm_num
        rw [← hq]; exact hend_spec _ (by unfold qPos; norm_num) (by rw [hq]; exact ⟨le_refl _, by rw [A_loC_eq, A_hiC_eq]; norm_num⟩) hsp_end.1
      have hAhi_err : |SFun (pwW wt) A_hiC - (α0C + α1C * A_hiC)| ≤ (8499 : ℝ) / 100000000 := by
        have hq : qToReal ⟨-32859671, 135870000⟩ = A_hiC := by rw [A_hiC_eq]; unfold qToReal; norm_num
        rw [← hq]; exact hend_spec _ (by unfold qPos; norm_num) (by rw [hq]; exact ⟨by rw [A_loC_eq, A_hiC_eq]; norm_num, le_refl _⟩) hsp_end.2
      -- Locate cell `k` containing `y := gC * s + loC ∈ [gC * A_hiC + loC, gC * A_loC + loC]`
      set y := gC * s + loC
      have hy_lo : gC * A_hiC + loC ≤ y := by nlinarith [hs.2]
      have hy_hi : y ≤ gC * A_loC + loC := by nlinarith [hs.1]
      have hk_bds : gridPt 5103 < gC * A_hiC + loC ∧ gC * A_hiC + loC < gridPt 5104 ∧
          gridPt 5773 < gC * A_loC + loC ∧ gC * A_loC + loC < gridPt 5774 := by
        rw [A_loC_eq, A_hiC_eq]; unfold gridPt LC loC gC nGrid; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
      obtain ⟨k, hk_lt, hkm⟩ := hcell_of_mem y ⟨by linarith [hk_bds.1, show LC < gridPt 5103 by unfold gridPt LC nGrid; norm_num],
                                                 by linarith [hk_bds.2.2.2, show gridPt 5774 < RC by unfold gridPt LC RC nGrid; norm_num]⟩
      have hk1 : 5103 ≤ k := by
        by_contra hlt; push Not at hlt
        linarith [hkm.2, gridPt_mono (by omega : k + 1 ≤ 5103)]
      have hk2 : k ≤ 5773 := by
        by_contra hgt; push Not at hgt
        linarith [hkm.1, gridPt_mono (by omega : 5774 ≤ k)]
      -- On `[u, v] = [max A_loC ((gridPt (k+1) - loC)/gC), min A_hiC ((gridPt k - loC)/gC)]`:
      set u := max A_loC ((gridPt (k + 1) - loC) / gC)
      set v := min A_hiC ((gridPt k - loC) / gC)
      have hs_u : u ≤ s := max_le hs.1 (by
        have : gC * s ≤ gridPt (k + 1) - loC := by linarith [hkm.2]
        exact (div_le_iff_of_neg hg_neg).mpr (by linarith))
      have hs_v : s ≤ v := le_min hs.2 (by
        have : gridPt k - loC ≤ gC * s := by linarith [hkm.1]
        exact (le_div_iff_of_neg hg_neg).mpr (by linarith))
      have huv : u ≤ v := le_trans hs_u hs_v
      have hlen : v - u ≤ 1 / ((-gC) * (nGrid : ℝ)) := by
        have h1 : v ≤ (gridPt k - loC) / gC := min_le_right _ _
        have h2 : (gridPt (k + 1) - loC) / gC ≤ u := le_max_right _ _
        have hdiff : (gridPt k - loC) / gC - (gridPt (k + 1) - loC) / gC = 1 / ((-gC) * (nGrid : ℝ)) := by
          unfold gridPt; push_cast; field_simp [hg_ne, hn_pos.ne']; ring
        linarith
      -- Both endpoints `u, v` satisfy `|err| ≤ 8499 / 10^8`!
      have hu_err : |SFun (pwW wt) u - (α0C + α1C * u)| ≤ (8499 : ℝ) / 100000000 := by
        rcases max_choice A_loC ((gridPt (k + 1) - loC) / gC) with hEq | hEq
        · change u = A_loC at hEq; rw [hEq]; exact hAlo_err
        · change u = (gridPt (k + 1) - loC) / gC at hEq; rw [hEq]
          have hk1_lo : 5104 ≤ k + 1 := by omega
          have hk1_hi : k + 1 < 5774 := by
            by_contra hge; push Not at hge
            have h5774 : k + 1 = 5774 := by omega
            have : (gridPt 5774 - loC) / gC < A_loC := by
              rw [div_lt_iff_of_neg hg_neg]; linarith [hk_bds.2.2.2]
            dsimp only [u] at hEq; rw [h5774] at hEq; have := le_max_left A_loC ((gridPt 5774 - loC) / gC); linarith
          exact (hrow_props (k + 1) (by unfold lastIdx; omega)).2.2.2.2.2.2.2.2 hk1_lo hk1_hi
      have hv_err : |SFun (pwW wt) v - (α0C + α1C * v)| ≤ (8499 : ℝ) / 100000000 := by
        rcases min_choice A_hiC ((gridPt k - loC) / gC) with hEq | hEq
        · change v = A_hiC at hEq; rw [hEq]; exact hAhi_err
        · change v = (gridPt k - loC) / gC at hEq; rw [hEq]
          have hk_lo : 5104 ≤ k := by
            by_contra hlt; push Not at hlt
            have h5103 : k = 5103 := by omega
            have : A_hiC < (gridPt 5103 - loC) / gC := by
              rw [lt_div_iff_of_neg hg_neg]; linarith [hk_bds.1]
            dsimp only [v] at hEq; rw [h5103] at hEq; have := min_le_left A_hiC ((gridPt 5103 - loC) / gC); linarith
          exact (hrow_props k hk_lt).2.2.2.2.2.2.2.2 hk_lo (by omega)
      -- On `[u, v]`, `err(t) = c0 + c1 * t + c2 * t^2` with `c2 = κC * p2C / (2 * lamC)`, so quadratic sag ≤ `|c2|/4 * (v-u)^2 ≤ 1/10^8`!
      have hquad : ∀ t ∈ Icc u v,
          SFun (pwW wt) t - (α0C + α1C * t) =
            ((wAt wt k : ℝ) / (wUnit : ℝ) + ((wAt wt (k + 1) : ℝ) - (wAt wt k : ℝ)) / (wUnit : ℝ) * ((loC - gridPt k) * (nGrid : ℝ))) / (2 * lamC) - α0C +
            ((((wAt wt (k + 1) : ℝ) - (wAt wt k : ℝ)) / (wUnit : ℝ) * (gC * (nGrid : ℝ)) + κC * p1C) / (2 * lamC) - α1C) * t +
            (κC * p2C / (2 * lamC)) * t ^ 2 := by
        intro t ht
        have hgt_in : gC * t + loC ∈ Icc (gridPt k) (gridPt (k + 1)) := by
          have h1 : t ≤ (gridPt k - loC) / gC := le_trans ht.2 (min_le_right _ _)
          have h2 : (gridPt (k + 1) - loC) / gC ≤ t := le_trans (le_max_right _ _) ht.1
          exact ⟨by have := (le_div_iff_of_neg hg_neg).mp h1; linarith,
                 by have := (div_le_iff_of_neg hg_neg).mp h2; linarith⟩
        unfold SFun; rw [(pw_agree_on_cell hpref hk_lt hgt_in).1]; unfold cellPolyW; ring
      set c2 : ℝ := κC * p2C / (2 * lamC)
      set E : ℝ → ℝ := fun t => SFun (pwW wt) t - (α0C + α1C * t)
      by_cases huv_eq : u = v
      · have : s = u := le_antisymm (huv_eq ▸ hs_v) hs_u
        rw [this]; linarith
      have huv_pos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv huv_eq)
      have hquad_id : E s - ((v - s) * E u + (s - u) * E v) / (v - u) = -c2 * (s - u) * (v - s) := by
        dsimp only [E]
        rw [hquad s ⟨hs_u, hs_v⟩, hquad u ⟨le_refl _, huv⟩, hquad v ⟨huv, le_refl _⟩]
        dsimp only [c2]; field_simp [huv_pos.ne']; ring
      have hsag : |(-c2) * (s - u) * (v - s)| ≤ (1 : ℝ) / 100000000 := by
        have hprod : (s - u) * (v - s) ≤ (v - u) ^ 2 / 4 := by nlinarith [sq_nonneg ((s - u) - (v - s))]
        have hprod_nn : 0 ≤ (s - u) * (v - s) := mul_nonneg (sub_nonneg.mpr hs_u) (sub_nonneg.mpr hs_v)
        have hvu2 : (v - u) ^ 2 ≤ (1 / ((-gC) * (nGrid : ℝ))) ^ 2 := pow_le_pow_left₀ huv_pos.le hlen 2
        have hc2_pos : 0 < c2 := by dsimp only [c2]; unfold κC p2C α1C gC lamC; norm_num
        have hnum : c2 * ((1 / ((-gC) * (nGrid : ℝ))) ^ 2 / 4) ≤ 1 / 100000000 := by
          dsimp only [c2]; unfold κC p2C α1C gC lamC nGrid; norm_num
        rw [show (-c2) * (s - u) * (v - s) = -(c2 * ((s - u) * (v - s))) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg hc2_pos.le hprod_nn)]
        nlinarith
      have hlin_bd : |((v - s) * E u + (s - u) * E v) / (v - u)| ≤ (8499 : ℝ) / 100000000 := by
        rw [abs_div, abs_of_pos huv_pos, div_le_iff₀ huv_pos]
        have htri := abs_add_le ((v - s) * E u) ((s - u) * E v)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs_v), abs_mul, abs_of_nonneg (sub_nonneg.mpr hs_u)] at htri
        nlinarith only [hu_err, hv_err, htri, hs_u, hs_v, huv_pos]
      have hfinal : |E s| ≤ |((v - s) * E u + (s - u) * E v) / (v - u)| + |(-c2) * (s - u) * (v - s)| := by
        have : E s = ((v - s) * E u + (s - u) * E v) / (v - u) + (-c2) * (s - u) * (v - s) := by linarith [hquad_id]
        rw [this]; exact abs_add_le _ _
      dsimp only [E] at hfinal; linarith
    W_affine_cell := by
      intro i hi x hx
      rw [(pw_agree_on_cell hpref hi hx).1,
          (pw_agree_on_cell hpref hi ⟨le_refl _, gridPt_mono (Nat.le_succ i)⟩).1,
          (pw_agree_on_cell hpref hi ⟨gridPt_mono (Nat.le_succ i), le_refl _⟩).1]
      unfold cellPolyW
      have hlen : (gridPt (i + 1) - gridPt i) * (nGrid : ℝ) = 1 := by
        unfold gridPt; push_cast; field_simp [hn_pos.ne']; ring
      rw [sub_self, zero_mul, hlen]; ring
    H_mark_affine_piece := by
      intro p hp
      have hp_lt : p < 20 := by unfold nPieces at hp; omega
      have hmp := checkRange_spec hmarkP (Nat.zero_le p) hp_lt (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmp
      set base := firstIdx + 11 * p
      have hbase_eq : firstC + 11 * p = base := rfl
      rw [hbase_eq] at hmp
      set u0 : ℝ := (wAt wt base : ℝ) / (wUnit : ℝ)
      set u1 : ℝ := (wAt wt (base + 11) : ℝ) / (wUnit : ℝ)
      set m : ℝ := (u1 - u0) / (TC / 20)
      refine ⟨m, ?_, ?_⟩
      · have h16 : (16 * 20 * 5176 : ℝ) * ((wAt wt (base + 11) : ℝ) - (wAt wt base : ℝ)) ≤ 55 * (wUnit : ℝ) := by
          rw [← hu_eq]; exact_mod_cast hmp.1
        dsimp only [m, u0, u1]; unfold TC
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (55 : ℝ) / 5176 / 20)]
        have : ((wAt wt (base + 11) : ℝ) / (wUnit : ℝ) - (wAt wt base : ℝ) / (wUnit : ℝ)) =
            ((wAt wt (base + 11) : ℝ) - (wAt wt base : ℝ)) / (wUnit : ℝ) := by ring
        rw [this, div_le_iff₀ hu_pos]; linarith
      · -- Check `H_mark (pwW wt) t = pwW wt (1/(2*BC) + t/BC)` is affine on `[markKnot p, markKnot (p + 1)]`!
        intro t ht
        have hknot_x : ∀ k : ℕ, 1 / (2 * BC) + markKnot k / BC = gridPt (firstIdx + 11 * k) := fun k => by
          unfold markKnot gridPt TC BC firstIdx nGrid nPieces LC; push_cast; ring
        have hsub_x : ∀ r : ℕ, r ≤ 11 → wVal wt (base + r) = u0 + ((r : ℝ) / 11) * (u1 - u0) := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0; dsimp only [u0]; unfold wVal; simp
          by_cases hr11 : r = 11
          · subst hr11; dsimp only [u0, u1]; unfold wVal; ring
          · have hchk := checkRange_spec hmp.2 (by omega : 1 ≤ r) (by omega : r < 11) (by omega)
            rw [decide_eq_true_eq] at hchk
            have hR : 11 * ((wAt wt (base + r) : ℝ) - (wAt wt base : ℝ)) =
                (r : ℝ) * ((wAt wt (base + 11) : ℝ) - (wAt wt base : ℝ)) := by exact_mod_cast hchk
            dsimp only [u0, u1]; unfold wVal
            have : (wAt wt (base + r) : ℝ) / (wUnit : ℝ) - (wAt wt base : ℝ) / (wUnit : ℝ) =
                ((r : ℝ) / 11) * ((wAt wt (base + 11) : ℝ) / (wUnit : ℝ) - (wAt wt base : ℝ) / (wUnit : ℝ)) := by
              field_simp [hu_pos.ne']; linarith
            linarith
        set x := 1 / (2 * BC) + t / BC
        have hx1 : gridPt base ≤ x := by
          rw [← hknot_x p]; dsimp only [x]; have hB : 0 < BC := by unfold BC; norm_num
          linarith [div_le_div_of_nonneg_right ht.1 hB.le]
        have hx2 : x ≤ gridPt (base + 11) := by
          have : gridPt (base + 11) = 1 / (2 * BC) + markKnot (p + 1) / BC := by
            rw [hknot_x (p + 1)]; dsimp only [base]; congr 1
          rw [this]; dsimp only [x]; have hB : 0 < BC := by unfold BC; norm_num
          linarith [div_le_div_of_nonneg_right ht.2 hB.le]
        -- Locate subcell `r ∈ [0, 10]` containing `x ∈ [gridPt (base + r), gridPt (base + r + 1)]`
        have hx_in_Icc : x ∈ Icc LC RC := ⟨le_trans (by rw [← gridPt_zero]; exact gridPt_mono (Nat.zero_le base)) hx1,
          le_trans hx2 (by rw [← gridPt_last]; exact gridPt_mono (by dsimp only [base]; unfold firstIdx lastIdx; omega))⟩
        obtain ⟨i, hi, hxm⟩ := hcell_of_mem x hx_in_Icc
        have hpw_eq : pwW wt x = u0 + ((x - gridPt base) * (nGrid : ℝ) / 11) * (u1 - u0) := by
          by_cases htop_b : x = gridPt (base + 11)
          · rw [htop_b]
            have hlt11 : base + 11 < lastIdx := by dsimp only [base]; unfold firstIdx lastIdx; omega
            have hci := cellIdx_gridPt hlt11
            have hval11 : pwW wt (gridPt (base + 11)) = u1 := by unfold pwW; rw [hci]; unfold cellPolyW; dsimp only [u1]; simp
            rw [hval11]; have hlen11 : (gridPt (base + 11) - gridPt base) * (nGrid : ℝ) = 11 := by
              unfold gridPt; push_cast; field_simp [hn_pos.ne']; ring
            rw [hlen11]; ring
          by_cases hbot_b : x = gridPt base
          · rw [hbot_b]
            have hlt0 : base < lastIdx := by dsimp only [base]; unfold firstIdx lastIdx; omega
            have hci := cellIdx_gridPt hlt0
            unfold pwW; rw [hci]; unfold cellPolyW; dsimp only [u0]; simp
          · have hi_ge : base ≤ i := by
              by_contra hlt; push Not at hlt
              have : x ≤ gridPt base := le_trans hxm.2 (gridPt_mono (by omega : i + 1 ≤ base))
              exact hbot_b (le_antisymm this hx1)
            have hi_lt : i < base + 11 := by
              by_contra hge; push Not at hge
              have : gridPt (base + 11) ≤ x := le_trans (gridPt_mono hge) hxm.1
              exact htop_b (le_antisymm hx2 this)
            set r := i - base
            have hir : i = base + r := by omega
            obtain ⟨hval, _, _⟩ := hcell_val i hi x hxm
            rw [hir] at hval hxm
            rw [hval, hsub_x r (by omega), show base + r + 1 = base + (r + 1) by omega, hsub_x (r + 1) (by omega)]
            have hdiff : (x - gridPt (base + r)) * (nGrid : ℝ) = (x - gridPt base) * (nGrid : ℝ) - (r : ℝ) := by
              unfold gridPt; push_cast; field_simp [hn_pos.ne']; ring
            rw [hdiff]; push_cast; ring
        have hHp : H_mark (pwW wt) (markKnot p) = u0 := by
          unfold H_mark; rw [hknot_x p]
          change pwW wt (gridPt base) = u0
          have hlt0 : base < lastIdx := by dsimp only [base]; unfold firstIdx lastIdx; omega
          have hci := cellIdx_gridPt hlt0
          unfold pwW; rw [hci]; unfold cellPolyW; dsimp only [u0]; simp
        rw [hHp]; unfold H_mark; change pwW wt x = u0 + m * (t - markKnot p)
        rw [hpw_eq]; dsimp only [m, x]
        have hratio : (1 / (2 * BC) + t / BC - gridPt base) * (nGrid : ℝ) / 11 = (t - markKnot p) / (TC / 20) := by
          rw [← hknot_x p]; unfold TC BC nGrid; ring
        rw [hratio]; ring
    ord_nodes := fun i hi => checkOrdNode_implies_ineq hi (hord i (by unfold firstC firstIdx at *; omega))
    bp_star := by
      have hq : qToReal ⟨-263329, 1048576⟩ = xStarC := by unfold qToReal xStarC; norm_num
      have hqp : qPos ⟨-263329, 1048576⟩ := by unfold qPos; norm_num
      have hW_sp := evalWQ_spec (wt := wt) hqp (by rw [hq]; unfold LC xStarC; norm_num) (by rw [hq]; unfold RC xStarC; norm_num)
      have hR_sp := evalRstarQ_spec (wt := wt) (st := st) hqp (by rw [hq]; unfold LC xStarC; norm_num) (by rw [hq]; unfold BC xStarC; norm_num)
      have hc := qConst_vals
      have hm_pos : qPos ⟨250, 100 * 8 * nC * nC⟩ := by unfold qPos nC; norm_num
      have hlhs := qAdd_spec (qMul_spec hc.2.2.2.2.2.2.2.2.1.1 hW_sp.1).1 hm_pos
      have hle := (qLe_iff hlhs.1 hR_sp.1).mp hbp.1
      rw [hlhs.2, (qMul_spec hc.2.2.2.2.2.2.2.2.1.1 hW_sp.1).2, hW_sp.2, hR_sp.2,
          hc.2.2.2.2.2.2.2.2.1.2, hq] at hle
      have hm_eq : qToReal ⟨250, 100 * 8 * nC * nC⟩ = curvUBC / (8 * (nGrid : ℝ) ^ 2) := by
        unfold qToReal curvUBC nC nGrid; norm_num
      rw [hm_eq] at hle; exact hle
    bp_dstar := by
      have hq : qToReal ⟨263329, 2097152⟩ = xDStarC := by unfold qToReal xDStarC; norm_num
      have hqp : qPos ⟨263329, 2097152⟩ := by unfold qPos; norm_num
      have hW_sp := evalWQ_spec (wt := wt) hqp (by rw [hq]; unfold LC xDStarC; norm_num) (by rw [hq]; unfold RC xDStarC; norm_num)
      have hR_sp := evalRstarQ_spec (wt := wt) (st := st) hqp (by rw [hq]; unfold LC xDStarC; norm_num) (by rw [hq]; unfold BC xDStarC; norm_num)
      have hc := qConst_vals
      have hm_pos : qPos ⟨250, 100 * 8 * nC * nC⟩ := by unfold qPos nC; norm_num
      have hlhs := qAdd_spec (qMul_spec hc.2.2.2.2.2.2.2.2.1.1 hW_sp.1).1 hm_pos
      have hle := (qLe_iff hlhs.1 hR_sp.1).mp hbp.2
      rw [hlhs.2, (qMul_spec hc.2.2.2.2.2.2.2.2.1.1 hW_sp.1).2, hW_sp.2, hR_sp.2,
          hc.2.2.2.2.2.2.2.2.1.2, hq] at hle
      have hm_eq : qToReal ⟨250, 100 * 8 * nC * nC⟩ = curvUBC / (8 * (nGrid : ℝ) ^ 2) := by
        unfold qToReal curvUBC nC nGrid; norm_num
      rw [hm_eq] at hle; exact hle
    mark_knots := mark_knots_of_certs hWP.2.1 hPH.2.1 hPH.2.2 hHJ.2.2 hknots
  }

end RowMemoryBehrend
