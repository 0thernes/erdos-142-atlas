-- SPDX-License-Identifier: Apache-2.0
import PlanarNotch.Core

/-!
# Theorems 1 & 2: All-β ∈ (1/12, 1/8] Uniform Gap / Reduced-Notch Exponential Lower Bound
# and Full-Domain Impossibility

Modular top-level proof architecture (zero deep `let`-nesting, zero stack blowup) proving
`all_beta_uniform_gap_exponential_proof` and `all_beta_full_domain_impossibility_proof`
across the ENTIRE continuous parameter regime `β ∈ (1/12, 1/8]` via the universal linear
anchor window `[a_lo(β), a_hi(β)] = [(9/10) M(β), (19/20) M(β)]` where `M(β) = (12β - 1) / 20`.
-/

namespace PlanarNotch.UniformGap

open PlanarNotch.Palomar
open PlanarNotch.Core

noncomputable section

/-- Universal anchor window scale `M(β) = (12β - 1) / 20`. -/
def anchorM (β : ℝ) : ℝ := (12 * β - 1) / 20

/-- Key all-`β ∈ (1/12, 1/8]` quadratic positivity lemma guaranteeing `c1 > 0` uniformly across
the entire interval `(1/12, 1/8]` (including the exact endpoint `β = 1/8` where `2 - 16β = 0`). -/
theorem c1_poly_pos (β : ℝ) (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8) :
    let a_lo := (9 / 10 : ℝ) * anchorM β
    1 / 100 ≤ (1 + 8 * a_lo) * (2 - 16 * β + 16 * a_lo) - 4 * (β - a_lo) := by
  dsimp only [anchorM]
  have ht0 : 0 ≤ 1 / 8 - β := by linarith
  have hpoly :
      (1 + 8 * ((9 / 10 : ℝ) * ((12 * β - 1) / 20))) *
        (2 - 16 * β + 16 * ((9 / 10 : ℝ) * ((12 * β - 1) / 20))) -
        4 * (β - (9 / 10 : ℝ) * ((12 * β - 1) / 20)) =
      37 / 2500 + (5606 / 625) * (1 / 8 - β) - (19872 / 625) * (1 / 8 - β) ^ 2 := by
    ring
  rw [hpoly]
  have ht_ub : 1 / 8 - β ≤ 1 / 24 := by linarith
  nlinarith only [ht0, ht_ub]

/-- Strict convex combination of 3 strict inequalities. -/
theorem convex3_lt {a0 a1 a2 b0 b1 b2 c1 c2 : ℝ}
    (h0 : a0 < b0) (h1 : a1 < b1) (h2 : a2 < b2)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc12 : c1 + c2 ≤ 1) :
    (1 - c1 - c2) * a0 + c1 * a1 + c2 * a2 < (1 - c1 - c2) * b0 + c1 * b1 + c2 * b2 := by
  set d := min (b0 - a0) (min (b1 - a1) (b2 - a2))
  have hd_pos : 0 < d := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have h0' : d ≤ b0 - a0 := min_le_left _ _
  have h1' : d ≤ b1 - a1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2' : d ≤ b2 - a2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hc0 : 0 ≤ 1 - c1 - c2 := by linarith
  nlinarith only [hd_pos, h0', h1', h2', hc0, hc1, hc2]

/-- Membership of a left-half low point `(s, t)` (`0 ≤ s < 1/2`) in `L_β`. -/
theorem inL_left {β s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 4)
    (hs0 : 0 ≤ s) (hs_half : s < 1 / 2)
    (hlo : t - 1 / 4 + β ≤ s) (hhi : s < t + β) :
    inL β (s, t) := by
  refine ⟨ht0, ht1, hs0, by linarith, ?_⟩
  simp only [hs_half, ↓reduceIte]
  exact ⟨max_le hs0 hlo, hhi⟩

/-- Membership of a right-half low point `(s + 1/2, t)` (`0 ≤ s < 1/2`) in `L_β`. -/
theorem inL_right {β s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 4)
    (hs0 : 0 ≤ s) (hs_half : s < 1 / 2)
    (hlo : t - 1 / 4 + β ≤ s) (hhi : s < t + β) :
    inL β (s + 1 / 2, t) := by
  refine ⟨ht0, ht1, by linarith, by linarith, ?_⟩
  have hnot : ¬ (s + 1 / 2 < 1 / 2) := by linarith
  simp only [hnot, ↓reduceIte, add_sub_cancel_right]
  exact ⟨max_le hs0 hlo, hhi⟩

/-- Convexity of the left half of `L_β`. -/
theorem inL_left_tri {β : ℝ} {v0 v1 v2 : Pt}
    (h0 : 0 ≤ v0.2 ∧ v0.2 < 1 / 4 ∧ 0 ≤ v0.1 ∧ v0.1 < 1 / 2 ∧ v0.2 - 1 / 4 + β ≤ v0.1 ∧ v0.1 < v0.2 + β)
    (h1 : 0 ≤ v1.2 ∧ v1.2 < 1 / 4 ∧ 0 ≤ v1.1 ∧ v1.1 < 1 / 2 ∧ v1.2 - 1 / 4 + β ≤ v1.1 ∧ v1.1 < v1.2 + β)
    (h2 : 0 ≤ v2.2 ∧ v2.2 < 1 / 4 ∧ 0 ≤ v2.1 ∧ v2.1 < 1 / 2 ∧ v2.2 - 1 / 4 + β ≤ v2.1 ∧ v2.1 < v2.2 + β)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc12 : c1 + c2 ≤ 1) :
    inL β ((1 - c1 - c2) * v0.1 + c1 * v1.1 + c2 * v2.1,
           (1 - c1 - c2) * v0.2 + c1 * v1.2 + c2 * v2.2) := by
  have hc0 : 0 ≤ 1 - c1 - c2 := by linarith
  apply inL_left
  · nlinarith only [hc0, hc1, hc2, h0.1, h1.1, h2.1]
  · have h := convex3_lt h0.2.1 h1.2.1 h2.2.1 hc1 hc2 hc12; linarith
  · nlinarith only [hc0, hc1, hc2, h0.2.2.1, h1.2.2.1, h2.2.2.1]
  · have h := convex3_lt h0.2.2.2.1 h1.2.2.2.1 h2.2.2.2.1 hc1 hc2 hc12; linarith
  · nlinarith only [hc0, hc1, hc2, h0.2.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.2.1]
  · have h := convex3_lt h0.2.2.2.2.2 h1.2.2.2.2.2 h2.2.2.2.2.2 hc1 hc2 hc12; linarith

/-- Convexity of the right half of `L_β`. -/
theorem inL_right_tri {β : ℝ} {v0 v1 v2 : Pt}
    (h0 : 0 ≤ v0.2 ∧ v0.2 < 1 / 4 ∧ 0 ≤ v0.1 ∧ v0.1 < 1 / 2 ∧ v0.2 - 1 / 4 + β ≤ v0.1 ∧ v0.1 < v0.2 + β)
    (h1 : 0 ≤ v1.2 ∧ v1.2 < 1 / 4 ∧ 0 ≤ v1.1 ∧ v1.1 < 1 / 2 ∧ v1.2 - 1 / 4 + β ≤ v1.1 ∧ v1.1 < v1.2 + β)
    (h2 : 0 ≤ v2.2 ∧ v2.2 < 1 / 4 ∧ 0 ≤ v2.1 ∧ v2.1 < 1 / 2 ∧ v2.2 - 1 / 4 + β ≤ v2.1 ∧ v2.1 < v2.2 + β)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc12 : c1 + c2 ≤ 1) :
    inL β ((1 - c1 - c2) * v0.1 + c1 * v1.1 + c2 * v2.1 + 1 / 2,
           (1 - c1 - c2) * v0.2 + c1 * v1.2 + c2 * v2.2) := by
  have hc0 : 0 ≤ 1 - c1 - c2 := by linarith
  apply inL_right
  · nlinarith only [hc0, hc1, hc2, h0.1, h1.1, h2.1]
  · have h := convex3_lt h0.2.1 h1.2.1 h2.2.1 hc1 hc2 hc12; linarith
  · nlinarith only [hc0, hc1, hc2, h0.2.2.1, h1.2.2.1, h2.2.2.1]
  · have h := convex3_lt h0.2.2.2.1 h1.2.2.2.1 h2.2.2.2.1 hc1 hc2 hc12; linarith
  · nlinarith only [hc0, hc1, hc2, h0.2.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.2.1]
  · have h := convex3_lt h0.2.2.2.2.2 h1.2.2.2.2.2 h2.2.2.2.2.2 hc1 hc2 hc12; linarith

/-- Convexity of the high strip `H_β ∩ {t ≥ 1/4 + g}`. -/
theorem inH_gap_tri {β g : ℝ} {v0 v1 v2 : Pt}
    (h0 : inH β v0 ∧ 1 / 4 + g ≤ v0.2)
    (h1 : inH β v1 ∧ 1 / 4 + g ≤ v1.2)
    (h2 : inH β v2 ∧ 1 / 4 + g ≤ v2.2)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc12 : c1 + c2 ≤ 1) :
    inH β ((1 - c1 - c2) * v0.1 + c1 * v1.1 + c2 * v2.1,
           (1 - c1 - c2) * v0.2 + c1 * v1.2 + c2 * v2.2) ∧
    1 / 4 + g ≤ (1 - c1 - c2) * v0.2 + c1 * v1.2 + c2 * v2.2 := by
  have hc0 : 0 ≤ 1 - c1 - c2 := by linarith
  rcases h0 with ⟨⟨h0t0, h0t1, h0s0, h0s1⟩, h0g⟩
  rcases h1 with ⟨⟨h1t0, h1t1, h1s0, h1s1⟩, h1g⟩
  rcases h2 with ⟨⟨h2t0, h2t1, h2s0, h2s1⟩, h2g⟩
  have h0s0a := (max_le_iff.mp h0s0).1
  have h0s0b := (max_le_iff.mp h0s0).2
  have h1s0a := (max_le_iff.mp h1s0).1
  have h1s0b := (max_le_iff.mp h1s0).2
  have h2s0a := (max_le_iff.mp h2s0).1
  have h2s0b := (max_le_iff.mp h2s0).2
  refine ⟨⟨by nlinarith only [hc0, hc1, hc2, h0t0, h1t0, h2t0],
           by have h := convex3_lt h0t1 h1t1 h2t1 hc1 hc2 hc12; linarith,
           max_le (by nlinarith only [hc0, hc1, hc2, h0s0a, h1s0a, h2s0a])
                  (by nlinarith only [hc0, hc1, hc2, h0s0b, h1s0b, h2s0b]),
           by have h := convex3_lt h0s1 h1s1 h2s1 hc1 hc2 hc12; linarith⟩,
          by nlinarith only [hc0, hc1, hc2, h0g, h1g, h2g]⟩

/-- Segment from `(α, 0)` to `(0, 1/8 + g)` lies entirely inside the left half of `L_β`. -/
theorem seg_ptH_P0_inL {β g α w : ℝ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8) (hg0 : 0 ≤ g) (hg_ub : g ≤ 1 / 16) (hβg : β + g ≤ 1 / 8)
    (hα0 : 0 < α) (hαβ : α < β) (hα40 : α ≤ 1 / 40)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    inL β (segPt (ptH α) (0, 1 / 8 + g) w) := by
  simp only [segPt, ptH, mul_zero, add_zero, zero_add]
  apply inL_left
  · nlinarith only [hw0, hg0]
  · nlinarith only [hw0, hw1, hg_ub]
  · nlinarith only [hw1, hα0]
  · nlinarith only [hw0, hw1, hα0, hα40]
  · nlinarith only [hw0, hw1, hα0, hβg, hβ_hi]
  · nlinarith only [hw0, hw1, hα0, hαβ, hg0, hβ_lo]

/-! ## Modular Helper Lemmas for Theorem 1 (Zero Stack Blowup!) -/

private lemma anchor_sites_uniform {β g lam α : ℝ} {f : Pt → ℝ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8) (hg_ub : g ≤ 1 / 16)
    (hα_lo : (9 / 10) * anchorM β ≤ α) (hα_hi : α ≤ (19 / 20) * anchorM β)
    (hLaw : MidpointLaw (UniformRetained β g lam) f) :
    let S := UniformRetained β g lam
    ptH α ∈ S ∧ ptHbar α ∈ S ∧ ptA α ∈ S ∧ ptA' α ∈ S ∧ ptB α ∈ S ∧
    ptD1 α ∈ S ∧ ptD1bar α ∈ S ∧ ptD2 α ∈ S ∧
    f (ptA α) ≤ f (ptH α) ∧ f (ptB α) ≤ f (ptH α) ∧ f (ptA' α) ≤ f (ptH α) ∧
    f (ptD1 α) ≤ f (ptH α) ∧ f (ptD2 α) ≤ f (ptH α) ∧ f (ptD1bar α) = f (ptD1 α) := by
  dsimp only
  simp only [anchorM] at hα_lo hα_hi
  have hh : ptH α ∈ UniformRetained β g lam :=
    Or.inl (inL_left (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith))
  have hhb : ptHbar α ∈ UniformRetained β g lam :=
    Or.inl (inL_right (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith))
  have hA : ptA α ∈ UniformRetained β g lam :=
    Or.inr (Or.inl ⟨⟨by simp only [ptA]; norm_num, by simp only [ptA]; norm_num,
      max_le (by simp only [ptA]; linarith) (by simp only [ptA]; linarith), by simp only [ptA]; linarith⟩,
      by simp only [ptA]; linarith⟩)
  have hA' : ptA' α ∈ UniformRetained β g lam :=
    Or.inr (Or.inl ⟨⟨by simp only [ptA']; norm_num, by simp only [ptA']; norm_num,
      max_le (by simp only [ptA']; linarith) (by simp only [ptA']; linarith), by simp only [ptA']; linarith⟩,
      by simp only [ptA']; linarith⟩)
  have hB : ptB α ∈ UniformRetained β g lam :=
    Or.inr (Or.inl ⟨⟨by simp only [ptB]; norm_num, by simp only [ptB]; norm_num,
      max_le (by simp only [ptB]; linarith) (by simp only [ptB]; linarith), by simp only [ptB]; linarith⟩,
      by simp only [ptB]; linarith⟩)
  have hD1 : ptD1 α ∈ UniformRetained β g lam :=
    Or.inl (inL_left (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith))
  have hD1b : ptD1bar α ∈ UniformRetained β g lam :=
    Or.inl (inL_right (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith))
  have hD2 : ptD2 α ∈ UniformRetained β g lam :=
    Or.inl (inL_left (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith))
  have hcyc := cyclic_anchor_bound hLaw α (0, 0) (by simpa [addPt] using hh) (by simpa [addPt] using hhb)
    (by simpa [addPt] using hA) (by simpa [addPt] using hA') (by simpa [addPt] using hB)
    (by simpa [addPt] using hD1) (by simpa [addPt] using hD2)
  have heq_D1b : f (ptD1bar α) = f (ptD1 α) := half_period_eq_s hLaw hD1 hD1b
  simp only [addPt, add_zero] at hcyc
  exact ⟨hh, hhb, hA, hA', hB, hD1, hD1b, hD2, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1,
         hcyc.2.2.2.2.1, hcyc.2.2.2.2.2, heq_D1b⟩

private lemma uniform_P0_le {β g lam α K : ℝ} {f : Pt → ℝ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hg0 : 0 ≤ g) (hg_M : g ≤ anchorM β / 256) (hβg : β + g ≤ 1 / 8)
    (hα_lo : (9 / 10) * anchorM β ≤ α) (hα_hi : α ≤ (19 / 20) * anchorM β)
    (hLaw : MidpointLaw (UniformRetained β g lam) f)
    (hOsc : OscBounded (UniformRetained β g lam) f K) :
    f (0, 1 / 8 + g) ≤ f (ptH α) := by
  have hg16 : g ≤ 1 / 16 := by simp only [anchorM] at hg_M; linarith
  obtain ⟨hh, hhb, _, _, _, _, hD1b, _, hfA, hfB, hfA', hfD1, _, heq_D1b⟩ :=
    anchor_sites_uniform hβ_lo hβ_hi hg16 hα_lo hα_hi hLaw
  simp only [anchorM] at hg_M hα_lo hα_hi
  have hP0_S : (0, 1 / 8 + g) ∈ UniformRetained β g lam :=
    Or.inl (inL_left (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith))
  let T : Pt := (5 / 12 - 3 * α, 1 / 3 + 4 * g)
  let W : Pt := (1 / 2 - α, 1 / 4 + 2 * g)
  have hc1_pos : 0 ≤ 16 * α - 4 * g := by linarith
  have hc2_pos : 0 ≤ 12 * g := by linarith
  have hc12_le : (16 * α - 4 * g) + (12 * g) ≤ 1 := by linarith
  have hA_H : inH β (ptA α) ∧ 1 / 4 + g ≤ (ptA α).2 :=
    ⟨⟨by simp only [ptA]; norm_num, by simp only [ptA]; norm_num,
      max_le (by simp only [ptA]; linarith) (by simp only [ptA]; linarith), by simp only [ptA]; linarith⟩,
     by simp only [ptA]; linarith⟩
  have hA'_H : inH β (ptA' α) ∧ 1 / 4 + g ≤ (ptA' α).2 :=
    ⟨⟨by simp only [ptA']; norm_num, by simp only [ptA']; norm_num,
      max_le (by simp only [ptA']; linarith) (by simp only [ptA']; linarith), by simp only [ptA']; linarith⟩,
     by simp only [ptA']; linarith⟩
  have hB_H : inH β (ptB α) ∧ 1 / 4 + g ≤ (ptB α).2 :=
    ⟨⟨by simp only [ptB]; norm_num, by simp only [ptB]; norm_num,
      max_le (by simp only [ptB]; linarith) (by simp only [ptB]; linarith), by simp only [ptB]; linarith⟩,
     by simp only [ptB]; linarith⟩
  have hT_eq : T = ((1 - (16 * α - 4 * g) - (12 * g)) * (ptA' α).1 + (16 * α - 4 * g) * (ptA α).1 + (12 * g) * (ptB α).1,
                    (1 - (16 * α - 4 * g) - (12 * g)) * (ptA' α).2 + (16 * α - 4 * g) * (ptA α).2 + (12 * g) * (ptB α).2) := by
    ext <;> simp only [T, ptA, ptA', ptB] <;> ring
  have hfT : f T ≤ f (ptH α) := by
    rw [hT_eq]
    apply triangle_convex_le hLaw hOsc _ hfA' hfA hfB hc1_pos hc2_pos hc12_le
    intro c1 c2 hc1 hc2 hc12
    exact Or.inr (Or.inl (inH_gap_tri hA'_H hA_H hB_H hc1 hc2 hc12))
  have hT_S : T ∈ UniformRetained β g lam :=
    hT_eq ▸ Or.inr (Or.inl (inH_gap_tri hA'_H hA_H hB_H hc1_pos hc2_pos hc12_le))
  have hW_S : W ∈ UniformRetained β g lam :=
    Or.inr (Or.inl ⟨⟨by simp only [W]; linarith, by simp only [W]; linarith,
      max_le (by simp only [W]; linarith) (by simp only [W]; linarith), by simp only [W]; linarith⟩,
      by simp only [W]; linarith⟩)
  have hfW : f W ≤ f (ptH α) :=
    midpoint_le_bound hLaw hD1b hW_S hT_S 0 0
      (by simp only [ptD1bar, T, W, Int.cast_zero, add_zero]; ring)
      (by simp only [ptD1bar, T, W, Int.cast_zero, add_zero]; ring)
      (by linarith only [heq_D1b, hfD1]) hfT
  have heq_hb : f (ptHbar α) = f (ptH α) := half_period_eq_s hLaw hh hhb
  exact midpoint_le_bound hLaw hhb hP0_S hW_S 1 0
    (by simp only [ptHbar, W, Int.cast_one]; ring)
    (by simp only [ptHbar, W, Int.cast_zero, add_zero]; ring)
    (by linarith only [heq_hb]) hfW

private lemma uniform_Z_le {β g lam α τ K : ℝ} {f : Pt → ℝ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8) (hg_ub : g ≤ 1 / 16)
    (hα_lo : (9 / 10) * anchorM β ≤ α) (hα_hi : α ≤ (19 / 20) * anchorM β)
    (hτ_lo : 1 / 12 < τ) (hτ_lt_β : τ < β)
    (hτ_ub_lo : τ ≤ (β - (9 / 10) * anchorM β) / (1 + 8 * ((9 / 10) * anchorM β)) + 1 / 10000)
    (hZ_S : (β - τ, 1 / 2 - τ) ∈ UniformRetained β g lam)
    (hLaw : MidpointLaw (UniformRetained β g lam) f)
    (hOsc : OscBounded (UniformRetained β g lam) f K) :
    f (β - τ, 1 / 2 - τ) ≤ f (ptH α) := by
  obtain ⟨_, _, _, _, hBα, _, _, _, _, hfBα, _, hfD1α, hfD2α, _⟩ :=
    anchor_sites_uniform hβ_lo hβ_hi hg_ub hα_lo hα_hi hLaw
  set a_lo : ℝ := (9 / 10) * anchorM β
  have h18_pos : 0 < 1 + 8 * a_lo := by simp only [a_lo, anchorM]; linarith
  have h18_ub : 1 + 8 * a_lo ≤ 2 := by simp only [a_lo, anchorM]; linarith
  have hpoly : 1 / 100 ≤ (1 + 8 * a_lo) * (2 - 16 * β + 16 * a_lo) - 4 * (β - a_lo) :=
    c1_poly_pos β hβ_lo hβ_hi
  let c2 : ℝ := 8 * (2 * (β - τ) - 2 * α + τ)
  let c1 : ℝ := (2 - 12 * τ) - c2
  have hc12 : c1 + c2 ≤ 1 := by simp only [c1]; linarith
  have hc2 : 0 ≤ c2 := by simp only [c2, anchorM] at hα_hi ⊢; linarith
  have hc1 : 0 ≤ c1 := by
    have hc1_form : c1 = 2 - 16 * β - 4 * τ + 16 * α := by simp only [c1, c2]; ring
    rw [hc1_form]
    have hfrac : (1 + 8 * a_lo) * (2 - 16 * β - 4 * ((β - a_lo) / (1 + 8 * a_lo)) + 16 * a_lo) =
        (1 + 8 * a_lo) * (2 - 16 * β + 16 * a_lo) - 4 * (β - a_lo) := by
      field_simp [h18_pos.ne']; ring
    have h1 : 1 / 200 ≤ 2 - 16 * β - 4 * ((β - a_lo) / (1 + 8 * a_lo)) + 16 * a_lo := by
      nlinarith only [hpoly, h18_pos, h18_ub, hfrac]
    linarith only [h1, hτ_ub_lo, hα_lo]
  have hα0 : 0 < α := by simp only [a_lo, anchorM] at hα_lo; linarith
  have hαβ : α < β := by simp only [anchorM] at hα_hi; linarith
  have hα40 : α ≤ 1 / 40 := by simp only [anchorM] at hα_hi; linarith
  have hαD2 : α < β - 1 / 24 := by simp only [anchorM] at hα_hi; linarith
  have hv0 : 0 ≤ (ptH α).2 ∧ (ptH α).2 < 1 / 4 ∧ 0 ≤ (ptH α).1 ∧ (ptH α).1 < 1 / 2 ∧
      (ptH α).2 - 1 / 4 + β ≤ (ptH α).1 ∧ (ptH α).1 < (ptH α).2 + β := by
    simp only [ptH]; exact ⟨le_rfl, by norm_num, hα0.le, by linarith, by linarith, by linarith⟩
  have hv1 : 0 ≤ (ptD1 α).2 ∧ (ptD1 α).2 < 1 / 4 ∧ 0 ≤ (ptD1 α).1 ∧ (ptD1 α).1 < 1 / 2 ∧
      (ptD1 α).2 - 1 / 4 + β ≤ (ptD1 α).1 ∧ (ptD1 α).1 < (ptD1 α).2 + β := by
    simp only [ptD1]; exact ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith⟩
  have hv2 : 0 ≤ (ptD2 α).2 ∧ (ptD2 α).2 < 1 / 4 ∧ 0 ≤ (ptD2 α).1 ∧ (ptD2 α).1 < 1 / 2 ∧
      (ptD2 α).2 - 1 / 4 + β ≤ (ptD2 α).1 ∧ (ptD2 α).1 < (ptD2 α).2 + β := by
    simp only [ptD2]; exact ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith⟩
  let x : Pt := (2 * (β - τ) + 1 / 6 - α, 1 / 3 - 2 * τ)
  let xbar : Pt := (2 * (β - τ) + 1 / 6 - α + 1 / 2, 1 / 3 - 2 * τ)
  have hx_eq : x = ((1 - c1 - c2) * (ptH α).1 + c1 * (ptD1 α).1 + c2 * (ptD2 α).1,
                    (1 - c1 - c2) * (ptH α).2 + c1 * (ptD1 α).2 + c2 * (ptD2 α).2) := by
    ext <;> simp only [x, ptH, ptD1, ptD2, c1, c2] <;> ring
  have hx_S : x ∈ UniformRetained β g lam := hx_eq ▸ Or.inl (inL_left_tri hv0 hv1 hv2 hc1 hc2 hc12)
  have hxbar_S : xbar ∈ UniformRetained β g lam := by
    have hxbar_eq : xbar = ((1 - c1 - c2) * (ptH α).1 + c1 * (ptD1 α).1 + c2 * (ptD2 α).1 + 1 / 2,
                            (1 - c1 - c2) * (ptH α).2 + c1 * (ptD1 α).2 + c2 * (ptD2 α).2) := by
      ext <;> simp only [xbar, ptH, ptD1, ptD2, c1, c2] <;> ring
    exact hxbar_eq ▸ Or.inl (inL_right_tri hv0 hv1 hv2 hc1 hc2 hc12)
  have hfx : f x ≤ f (ptH α) := by
    rw [hx_eq]
    exact triangle_convex_le hLaw hOsc (fun w1 w2 hw1 hw2 hw12 => Or.inl (inL_left_tri hv0 hv1 hv2 hw1 hw2 hw12))
      le_rfl hfD1α hfD2α hc1 hc2 hc12
  have hfxbar : f xbar = f x := half_period_eq_s hLaw hx_S hxbar_S
  exact midpoint_le_bound hLaw hxbar_S hZ_S hBα 1 0
    (by simp only [xbar, ptB, Int.cast_one]; ring)
    (by simp only [xbar, ptB, Int.cast_zero, add_zero]; ring)
    (by linarith only [hfxbar, hfx]) hfBα

private lemma uniform_stage_step {β g lam η ai α0 K : ℝ} {f : Pt → ℝ}
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hg0 : 0 ≤ g) (hβg : β + g ≤ 1 / 8)
    (hlam1 : lam ≤ 1) (hη0 : 0 < η) (hη_ge : g + (1 - lam) ≤ η)
    (hη_M : η ≤ anchorM β / 256)
    (hai_lo : (9 / 10) * anchorM β ≤ ai) (hai_hi : ai ≤ (19 / 20) * anchorM β)
    (hai1_lo : (9 / 10) * anchorM β ≤ ai + η) (hai1_hi : ai + η ≤ (19 / 20) * anchorM β)
    (hα0_lo : (9 / 10) * anchorM β ≤ α0) (hα0_hi : α0 ≤ (19 / 20) * anchorM β)
    (hm_ai : f (ptH α0) ≤ f (ptH ai))
    (hLaw : MidpointLaw (UniformRetained β g lam) f)
    (hOsc : OscBounded (UniformRetained β g lam) f K) :
    2 * (f (ptH (ai + η)) - f (ptH α0)) + 1 / 36 ≤ f (ptH ai) - f (ptH α0) := by
  set S := UniformRetained β g lam
  set M := anchorM β
  set a_lo : ℝ := (9 / 10) * M
  have hM_pos : 0 < M := by simp only [M, anchorM]; linarith
  have hM_le : M ≤ 1 / 40 := by simp only [M, anchorM]; linarith
  have hg_le : g ≤ η := by linarith
  have hlam_ge : 1 - η ≤ lam := by linarith
  have hai0 : 0 < ai := by simp only [a_lo] at hai_lo; linarith only [hai_lo, hM_pos]
  have haiβ : ai < β := by simp only [M, anchorM] at hai_hi; linarith
  have hai40 : ai ≤ 1 / 40 := by linarith only [hai_hi, hM_le]
  let r : ℝ := 1 / 8 + g
  have hr_pos : 0 < r := by simp only [r]; linarith only [hg0]
  have hr_lo : 1 / 8 ≤ r := by simp only [r]; linarith only [hg0]
  have hden_pos : 0 < 1 + ai / r := by positivity
  let τ : ℝ := (β - ai - 2 * η) / (1 + ai / r)
  let ν : ℝ := 1 - 8 * τ
  let ν' : ℝ := 1 - τ / r
  let X : Pt := (ν' * ai, 1 / 2 + τ)
  let Y : Pt := (ν' * ai, τ)
  let Z : Pt := (β - τ, 1 / 2 - τ)
  have hτ_gt_12 : 1 / 12 < τ := by
    rw [show τ = (β - ai - 2 * η) / (1 + ai / r) from rfl, lt_div_iff₀ hden_pos]
    have har : ai / r ≤ 8 * ai := by rw [div_le_iff₀ hr_pos]; nlinarith only [hai0, hr_lo]
    have h12 : 12 * (β - ai - 2 * η) - (1 + 8 * ai) = 20 * M - 20 * ai - 24 * η := by
      simp only [M, anchorM]; ring
    linarith only [har, h12, hai_hi, hη_M, hM_pos]
  have hτ_lt_β : τ < β := by
    rw [show τ = (β - ai - 2 * η) / (1 + ai / r) from rfl, div_lt_iff₀ hden_pos]
    have hpos_ar : 0 < ai / r := div_pos hai0 hr_pos
    nlinarith only [hpos_ar, hβ_lo, hai0, hη0]
  have hτ_lt_18 : τ < 1 / 8 := by linarith only [hτ_lt_β, hβ_hi]
  have hβτ_id : β - τ = (2 - ν') * ai + 2 * η := by
    have hmul : τ * (1 + ai / r) = β - ai - 2 * η := div_mul_cancel₀ _ hden_pos.ne'
    have h1 : τ * (1 + ai / r) = τ + (τ / r) * ai := by ring
    simp only [ν']; linarith only [hmul, h1]
  have hν_ge : 1 / 4 < ν := by
    have h18g_le : 1 + 8 * g ≤ 1001 / 1000 := by linarith only [hg_le, hη_M, hM_le]
    have har_ge : (79 / 10) * a_lo ≤ ai / r := by
      rw [le_div_iff₀ hr_pos]
      have hlo_pos : 0 < a_lo := by simp only [a_lo]; linarith only [hM_pos]
      have hr_eq : r = (1 + 8 * g) / 8 := by simp only [r]; ring
      nlinarith only [hai_lo, h18g_le, hr_eq, hlo_pos]
    have hτ_ub : τ < 3 / 32 := by
      rw [show τ = (β - ai - 2 * η) / (1 + ai / r) from rfl, div_lt_iff₀ hden_pos]
      have hlin : β - a_lo < (3 / 32) * (1 + (79 / 10) * a_lo) := by
        simp only [a_lo, M, anchorM]; linarith only [hβ_lo, hβ_hi]
      linarith only [hlin, hai_lo, har_ge, hη0]
    simp only [ν]; linarith only [hτ_ub]
  have hν'_sub_ν : ν' - ν = 8 * g * τ / r := by
    simp only [ν', ν, r]; field_simp [hr_pos.ne']; ring
  have hν'_ge_ν : ν ≤ ν' := by
    rw [← sub_nonneg, hν'_sub_ν]
    exact div_nonneg (by nlinarith only [hg0, hτ_gt_12]) hr_pos.le
  have hν'_sub_le : ν' - ν ≤ 8 * g := by
    rw [hν'_sub_ν, div_le_iff₀ hr_pos]; nlinarith only [hg0, hτ_lt_18, hr_lo]
  have hν'_le_1 : ν' ≤ 1 := by
    have : 0 ≤ τ / r := div_nonneg (by linarith only [hτ_gt_12]) hr_pos.le
    simp only [ν']; linarith only [this]
  have hν'_pos : 0 < ν' := by linarith only [hν_ge, hν'_ge_ν]
  -- X ∈ S:
  have hX_S : X ∈ S := by
    right; right
    refine ⟨by simp only [X]; linarith only [hτ_gt_12], by simp only [X]; linarith only [hτ_lt_β],
            by simp only [X]; exact mul_nonneg hν'_pos.le hai0.le, ?_⟩
    simp only [X, add_sub_cancel_left, G]
    have h18τ_pos : 0 < 1 + 8 * τ := by linarith only [hτ_gt_12]
    rw [mul_div_assoc', lt_div_iff₀ h18τ_pos]
    have hid : lam * ((β - τ) * (1 - 8 * τ)) - ν' * ai * (1 + 8 * τ) =
        2 * lam * ν * η - ai * (2 * (ν' - ν) + (1 - lam) * ν * (2 - ν')) := by
      have h1 : 1 - 8 * τ = ν := rfl
      have h2 : 1 + 8 * τ = 2 - ν := by simp only [ν]; ring
      rw [h1, h2, hβτ_id]; ring
    have hterm1 : (49 / 100) * η ≤ 2 * lam * ν * η := by
      have hlam_big : 99 / 100 ≤ lam := by linarith only [hlam_ge, hη_M, hM_le]
      have hlv : 49 / 200 ≤ lam * ν := by nlinarith only [hlam_big, hν_ge]
      nlinarith only [hlv, hη0]
    have hterm2 : ai * (2 * (ν' - ν) + (1 - lam) * ν * (2 - ν')) ≤ (2 / 5) * η := by
      have hν1 : ν ≤ 1 := by simp only [ν]; linarith only [hτ_gt_12]
      have hν_prod : ν * (2 - ν') ≤ 2 := by nlinarith only [hν1, hν_ge, hν'_pos, hν'_le_1]
      have hpart : (1 - lam) * (ν * (2 - ν')) ≤ 2 * (1 - lam) := by nlinarith only [hlam1, hν_prod]
      have hbr : 2 * (ν' - ν) + (1 - lam) * ν * (2 - ν') ≤ 16 * η := by
        linarith only [hν'_sub_le, hpart, hη_ge, hg0, hlam1]
      have hbr_nn : 0 ≤ 2 * (ν' - ν) + (1 - lam) * ν * (2 - ν') := by
        have : 0 ≤ (1 - lam) * ν * (2 - ν') :=
          mul_nonneg (mul_nonneg (by linarith only [hlam1]) (by linarith only [hν_ge])) (by linarith only [hν'_le_1])
        linarith only [hν'_ge_ν, this]
      nlinarith only [hai0, hai40, hbr, hbr_nn, hη0]
    linarith only [hid, hterm1, hterm2, hη0]
  -- f(X) = f(Y) ≤ f(ptH ai):
  have hY_eq : Y = segPt (ptH ai) (0, 1 / 8 + g) (τ / r) := by
    ext
    · simp only [Y, segPt, ptH, ν']; ring
    · simp only [Y, segPt, ptH, mul_zero, zero_add]
      have hr_eq : (1 / 8 + g) = r := rfl
      rw [hr_eq]; field_simp [hr_pos.ne']
  have hτr0 : 0 ≤ τ / r := div_nonneg (by linarith only [hτ_gt_12]) hr_pos.le
  have hτr1 : τ / r ≤ 1 := (div_le_one hr_pos).mpr (by linarith only [hτ_lt_18, hr_lo])
  have hseg_inL : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → segPt (ptH ai) (0, 1 / 8 + g) w ∈ S := fun w hw0 hw1 =>
    Or.inl (seg_ptH_P0_inL hβ_lo hβ_hi hg0 (by linarith only [hg_le, hη_M, hM_le]) hβg hai0 haiβ hai40 hw0 hw1)
  have hY_S : Y ∈ S := hY_eq ▸ hseg_inL (τ / r) hτr0 hτr1
  have hfP0 : f (0, 1 / 8 + g) ≤ f (ptH α0) :=
    uniform_P0_le hβ_lo hβ_hi hg0 (by linarith only [hg_le, hη_M]) hβg hα0_lo hα0_hi hLaw hOsc
  have hfY : f Y ≤ f (ptH ai) :=
    hY_eq ▸ segment_convex_le hLaw hOsc hseg_inL le_rfl (le_trans hfP0 hm_ai) hτr0 hτr1
  have hfX : f X ≤ f (ptH ai) := by
    have hXY : X = (Y.1, Y.2 + 1 / 2) := by ext <;> simp only [X, Y] <;> ring
    have heq : f X = f Y := by rw [hXY]; exact half_period_eq_t hLaw hY_S (hXY ▸ hX_S)
    linarith only [heq, hfY]
  -- Z ∈ S and f(Z) ≤ f(ptH α0):
  have hZ_S : Z ∈ S := by
    right; left
    refine ⟨⟨by simp only [Z]; linarith only [hτ_lt_18], by simp only [Z]; linarith only [hτ_gt_12],
             max_le (by simp only [Z]; linarith only [hτ_lt_β]) (by simp only [Z]; linarith only [hτ_lt_β]),
             by simp only [Z]; linarith only [hτ_gt_12, hβ_hi]⟩,
            by simp only [Z]; linarith only [hτ_lt_18, hg_le, hη_M, hM_le]⟩
  have hτ_ub_lo : τ ≤ (β - a_lo) / (1 + 8 * a_lo) + 1 / 10000 := by
    have h18_pos : 0 < 1 + 8 * a_lo := by simp only [a_lo]; linarith only [hM_pos]
    have hgap_ar : 8 * a_lo - ai / r ≤ 2 * η := by
      have har_eq : (1 + 8 * g) * (ai / r) = 8 * ai := by simp only [r]; field_simp [hr_pos.ne']
      have har_ub : ai / r ≤ 8 * ai := by rw [div_le_iff₀ hr_pos]; nlinarith only [hai0, hr_lo]
      nlinarith only [har_eq, har_ub, hai_lo, hai40, hg0, hg_le]
    have hcross : (β - ai - 2 * η) * (1 + 8 * a_lo) ≤
        (β - a_lo) * (1 + ai / r) + (1 / 10000) * (1 + 8 * a_lo) * (1 + ai / r) := by
      have hβa : 0 ≤ β - a_lo := by simp only [a_lo, M, anchorM]; linarith only [hβ_lo, hβ_hi]
      have hβa_ub : β - a_lo ≤ 1 / 8 := by simp only [a_lo]; linarith only [hβ_hi, hM_pos]
      have h1 : (β - ai - 2 * η) * (1 + 8 * a_lo) ≤ (β - a_lo) * (1 + 8 * a_lo) := by
        nlinarith only [hai_lo, hη0, h18_pos]
      have h2 : (β - a_lo) * (8 * a_lo - ai / r) ≤ (β - a_lo) * (2 * η) := by nlinarith only [hβa, hgap_ar]
      have h3 : (β - a_lo) * (2 * η) ≤ (1 / 10000) * (1 + 8 * a_lo) * (1 + ai / r) := by
        have har_nn : 0 ≤ ai / r := div_nonneg hai0.le hr_pos.le
        have h18_ge1 : 1 ≤ 1 + 8 * a_lo := by simp only [a_lo]; linarith only [hM_pos]
        have hprod : 1 ≤ (1 + 8 * a_lo) * (1 + ai / r) := by nlinarith only [h18_ge1, har_nn]
        nlinarith only [hβa_ub, hη0, hη_M, hM_le, hprod]
      linarith only [h1, h2, h3]
    rw [show τ = (β - ai - 2 * η) / (1 + ai / r) from rfl]
    have hcomb : ((β - a_lo) + (1 / 10000) * (1 + 8 * a_lo)) / (1 + 8 * a_lo) =
        (β - a_lo) / (1 + 8 * a_lo) + 1 / 10000 := by
      rw [add_div, mul_div_cancel_right₀ _ h18_pos.ne']
    rw [← hcomb, div_le_div_iff₀ hden_pos h18_pos]
    linarith only [hcross]
  have hfZ : f Z ≤ f (ptH α0) :=
    uniform_Z_le hβ_lo hβ_hi (by linarith only [hg_le, hη_M, hM_le]) hα0_lo hα0_hi
      hτ_gt_12 hτ_lt_β hτ_ub_lo hZ_S hLaw hOsc
  have hh1_S : ptH (ai + η) ∈ S :=
    (anchor_sites_uniform hβ_lo hβ_hi (by linarith only [hg_le, hη_M, hM_le]) hai1_lo hai1_hi hLaw).1
  have hlaw_step := hLaw X (ptH (ai + η)) Z hX_S hh1_S hZ_S 0 1
    (by simp only [X, Z, ptH, Int.cast_zero, add_zero]; linarith only [hβτ_id])
    (by simp only [X, Z, ptH, Int.cast_one]; ring)
  have hdist : 1 / 36 ≤ (X.1 - Z.1) ^ 2 + (X.2 - Z.2) ^ 2 := by
    have hx2z2 : X.2 - Z.2 = 2 * τ := by simp only [X, Z]; ring
    rw [hx2z2]
    have hsq1 : 0 ≤ (X.1 - Z.1) ^ 2 := sq_nonneg _
    nlinarith only [hsq1, hτ_gt_12]
  linarith only [hlaw_step, hdist, hfX, hfZ]

/-- **Theorem 1 Proof (All-`β ∈ (1/12, 1/8]` Uniform Gap & Reduced-Notch Exponential Lower Bound):** -/
theorem all_beta_uniform_gap_exponential_proof
    (β g lam η K : ℝ) (f : Pt → ℝ)
    (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8)
    (hg0 : 0 ≤ g) (hβg : β + g ≤ 1 / 8)
    (_hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη0 : 0 < η) (hη_ge : g + (1 - lam) ≤ η)
    (hη_le : η ≤ (12 * β - 1) / 5120)
    (hLaw : MidpointLaw (UniformRetained β g lam) f)
    (hOsc : OscBounded (UniformRetained β g lam) f K) :
    ((2 : ℝ) ^ chainLen β η - 1) / 36 ≤ K := by
  set M := anchorM β
  have hη_M : η ≤ M / 256 := by simp only [M, anchorM]; linarith
  have hg16 : g ≤ 1 / 16 := by simp only [M, anchorM] at hη_M; linarith
  set a_lo : ℝ := (9 / 10) * M
  set a_hi : ℝ := (19 / 20) * M
  set n : ℕ := chainLen β η
  let a : ℕ → ℝ := fun i => a_lo + (i : ℝ) * η
  have ha_bounds : ∀ i ≤ n, a_lo ≤ a i ∧ a i ≤ a_hi := by
    intro i hi
    have hiR : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    have hn_le : (n : ℝ) ≤ (12 * β - 1) / (800 * η) := Nat.floor_le (div_nonneg (by linarith) (by linarith))
    have hnη : (n : ℝ) * η ≤ M / 40 := by
      have h1 : (n : ℝ) * η ≤ ((12 * β - 1) / (800 * η)) * η := mul_le_mul_of_nonneg_right hn_le hη0.le
      have h2 : ((12 * β - 1) / (800 * η)) * η = M / 40 := by
        simp only [M, anchorM]; field_simp [hη0.ne']; ring
      linarith
    have hiη : (i : ℝ) * η ≤ M / 40 := le_trans (mul_le_mul_of_nonneg_right hiR hη0.le) hnη
    refine ⟨by simp only [a]; nlinarith only [hη0, Nat.cast_nonneg (α := ℝ) i],
            by simp only [a, a_lo, a_hi]; linarith⟩
  let idxSet : Finset ℕ := Finset.range (n + 1)
  have hne : idxSet.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image idxSet (fun i => f (ptH (a i))) hne
  have hi0_le : i0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi0_mem)
  have hm_le : ∀ i ≤ n, f (ptH (a i0)) ≤ f (ptH (a i)) :=
    fun i hi => hi0_min i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hstage : ∀ i < n, 2 * (f (ptH (a (i + 1))) - f (ptH (a i0))) + 1 / 36 ≤ f (ptH (a i)) - f (ptH (a i0)) := by
    intro i hi
    have hstep_eq : a (i + 1) = a i + η := by simp only [a]; push_cast; ring
    rw [hstep_eq]
    exact uniform_stage_step hβ_lo hβ_hi hg0 hβg hlam1 hη0 hη_ge hη_M
      (ha_bounds i (by omega)).1 (ha_bounds i (by omega)).2
      (hstep_eq ▸ (ha_bounds (i + 1) (by omega)).1) (hstep_eq ▸ (ha_bounds (i + 1) (by omega)).2)
      (ha_bounds i0 hi0_le).1 (ha_bounds i0 hi0_le).2 (hm_le i (by omega)) hLaw hOsc
  have htel := telescoping_exp n (fun i => f (ptH (a i))) (f (ptH (a i0))) hstage (by linarith only [hm_le n le_rfl])
  have hh0_S : ptH (a 0) ∈ UniformRetained β g lam :=
    (anchor_sites_uniform hβ_lo hβ_hi hg16 (ha_bounds 0 (Nat.zero_le n)).1 (ha_bounds 0 (Nat.zero_le n)).2 hLaw).1
  have hhi0_S : ptH (a i0) ∈ UniformRetained β g lam :=
    (anchor_sites_uniform hβ_lo hβ_hi hg16 (ha_bounds i0 hi0_le).1 (ha_bounds i0 hi0_le).2 hLaw).1
  have hosc := hOsc (ptH (a 0)) (ptH (a i0)) hh0_S hhi0_S
  linarith only [htel, hosc]

/-- **Theorem 2 Proof (All-`β ∈ (1/12, 1/8]` Full-Domain Impossibility):** -/
theorem all_beta_full_domain_impossibility_proof
    (β : ℝ) (hβ_lo : 1 / 12 < β) (hβ_hi : β ≤ 1 / 8) :
    ¬ ∃ (f : Pt → ℝ) (K : ℝ), MidpointLaw (R β) f ∧ OscBounded (R β) f K := by
  rintro ⟨f, K, hLaw, hOsc⟩
  have hR_eq : UniformRetained β 0 1 = R β := by
    ext p
    simp only [UniformRetained, R, Set.mem_ofPred_eq, add_zero, one_mul]
    constructor
    · rintro (hL | ⟨hH, _⟩ | hN)
      · exact Or.inl hL
      · exact Or.inr (Or.inl hH)
      · exact Or.inr (Or.inr hN)
    · rintro (hL | hH | hN)
      · exact Or.inl hL
      · exact Or.inr (Or.inl ⟨hH, hH.1⟩)
      · exact Or.inr (Or.inr hN)
  rw [← hR_eq] at hLaw hOsc
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (36 * K + 2) 10)
  let η : ℝ := min ((12 * β - 1) / 5120) ((12 * β - 1) / (800 * (N0 : ℝ)))
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hN0.le)
  have h12β : 0 < 12 * β - 1 := by linarith
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le : η ≤ (12 * β - 1) / 5120 := min_le_left _ _
  have hbound := all_beta_uniform_gap_exponential_proof β 0 1 η K f hβ_lo hβ_hi le_rfl (by linarith)
    (by norm_num) le_rfl hη_pos (by linarith) hη_le hLaw hOsc
  have hN0_le_chain : N0 ≤ chainLen β η := by
    apply Nat.le_floor
    have hle2 : η ≤ (12 * β - 1) / (800 * (N0 : ℝ)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hle2 (show (0 : ℝ) ≤ 800 * (N0 : ℝ) by positivity)
    have hcancel : 800 * (N0 : ℝ) * ((12 * β - 1) / (800 * (N0 : ℝ))) = 12 * β - 1 := by
      field_simp [hN0_pos.ne']
    linarith
  have hpow_ge : (N0 : ℝ) < (2 : ℝ) ^ chainLen β η := by
    have h1 : N0 < 2 ^ N0 := Nat.lt_two_pow_self
    have h2 : 2 ^ N0 ≤ 2 ^ chainLen β η := Nat.pow_le_pow_right (by decide) hN0_le_chain
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hK_lt : 36 * K + 2 < (N0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN0
  linarith

end

end PlanarNotch.UniformGap
