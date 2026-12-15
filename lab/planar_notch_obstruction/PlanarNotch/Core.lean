-- SPDX-License-Identifier: Apache-2.0
import PlanarNotch.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max

noncomputable section

/-!
# Core Midpoint-Potential Machinery for `PlanarNotch`

Proves:
1. Elementary consequences of `MidpointLaw`: half-period invariance (`half_period_eq_s`,
   `half_period_eq_t`), midpoint convexity (`midpoint_le`, `midpoint_le_bound`), and the
   cyclic anchor comparisons (`cyclic_anchor_bound`) valid under any uniform shift `u`.
2. Archimedean segment & triangle convexity (`segment_convex_le`, `triangle_convex_le`)
   for full-domain and uniform-gap theorems (Theorems 1–2).
3. Telescoping exponential recurrence (`telescoping_exp`).
4. Finite dyadic engines for Theorem 3 (arbitrary measurable deletions):
   - Greedy 3-vertex dyadic halving tree (`baryTreeNodes`, `baryTree_grid`, `baryTree_hull`,
     `baryTree_le`) covering both `T ∈ [A, A']` and `x ∈ conv(h, D₁, D₂)` in `Dℤ²`.
   - Exact `d`-step binary expansion walk (`binWalkPt`, `binWalk_end`, `binWalk_grid`,
     `binWalk_hull`, `binWalk_le`) controlling `Y_i = (u, τ)` from `{h_{i,0}, h_{i,ρ}, P_0, P_ρ}`
     in `ρℤ² ⊆ Dℤ²`.
-/

namespace PlanarNotch.Core

open PlanarNotch.Palomar

/-- Translate a point `v` by `u`. -/
def addPt (v u : Pt) : Pt := (v.1 + u.1, v.2 + u.2)

/-- Convex combination `(1 - w) * p + w * q`. -/
def segPt (p q : Pt) (w : ℝ) : Pt :=
  ((1 - w) * p.1 + w * q.1, (1 - w) * p.2 + w * q.2)

/-- Midpoint of `p` and `q`. -/
def midPt (p q : Pt) : Pt := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

/-- Membership in the uniform integer grid `Dℤ × Dℤ`. -/
def OnGrid (D : ℝ) (p : Pt) : Prop :=
  ∃ kx ky : ℤ, p.1 = (kx : ℝ) * D ∧ p.2 = (ky : ℝ) * D

/-! ## 1. Elementary Midpoint-Potential Rules -/

theorem midpoint_le {S : Set Pt} {f : Pt → ℝ} (hLaw : MidpointLaw S f)
    {x y z : Pt} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (i j : ℤ) (hs : x.1 + z.1 = 2 * y.1 + (i : ℝ)) (ht : x.2 + z.2 = 2 * y.2 + (j : ℝ)) :
    2 * f y ≤ f x + f z := by
  have h := hLaw x y z hx hy hz i j hs ht
  have hsq : 0 ≤ (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 := by positivity
  linarith

theorem midpoint_le_bound {S : Set Pt} {f : Pt → ℝ} (hLaw : MidpointLaw S f)
    {x y z : Pt} {M : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (i j : ℤ) (hs : x.1 + z.1 = 2 * y.1 + (i : ℝ)) (ht : x.2 + z.2 = 2 * y.2 + (j : ℝ))
    (hfx : f x ≤ M) (hfz : f z ≤ M) : f y ≤ M := by
  have h := midpoint_le hLaw hx hy hz i j hs ht
  linarith

theorem half_period_eq_s {S : Set Pt} {f : Pt → ℝ} (hLaw : MidpointLaw S f)
    {s t : ℝ} (h1 : (s, t) ∈ S) (h2 : (s + 1 / 2, t) ∈ S) :
    f (s + 1 / 2, t) = f (s, t) := by
  have hle1 : 2 * f (s + 1 / 2, t) ≤ f (s, t) + f (s, t) :=
    midpoint_le hLaw h1 h2 h1 (-1) 0 (by push_cast; ring) (by push_cast; ring)
  have hle2 : 2 * f (s, t) ≤ f (s + 1 / 2, t) + f (s + 1 / 2, t) :=
    midpoint_le hLaw h2 h1 h2 1 0 (by push_cast; ring) (by push_cast; ring)
  linarith

theorem half_period_eq_t {S : Set Pt} {f : Pt → ℝ} (hLaw : MidpointLaw S f)
    {s t : ℝ} (h1 : (s, t) ∈ S) (h2 : (s, t + 1 / 2) ∈ S) :
    f (s, t + 1 / 2) = f (s, t) := by
  have hle1 : 2 * f (s, t + 1 / 2) ≤ f (s, t) + f (s, t) :=
    midpoint_le hLaw h1 h2 h1 0 (-1) (by push_cast; ring) (by push_cast; ring)
  have hle2 : 2 * f (s, t) ≤ f (s, t + 1 / 2) + f (s, t + 1 / 2) :=
    midpoint_le hLaw h2 h1 h2 0 1 (by push_cast; ring) (by push_cast; ring)
  linarith

/-! ## 2. Cyclic Anchor Comparisons (Valid Under Any Uniform Shift `u`) -/

def ptH (a : ℝ) : Pt := (a, 0)
def ptHbar (a : ℝ) : Pt := (a + 1 / 2, 0)
def ptA (a : ℝ) : Pt := (a + 1 / 6, 1 / 3)
def ptA' (a : ℝ) : Pt := (a + 5 / 12, 1 / 3)
def ptB (a : ℝ) : Pt := (a + 1 / 3, 2 / 3)
def ptD1 (a : ℝ) : Pt := (a + 1 / 12, 1 / 6)
def ptD1bar (a : ℝ) : Pt := (a + 1 / 12 + 1 / 2, 1 / 6)
def ptD2 (a : ℝ) : Pt := (a + 5 / 24, 1 / 6)
def ptD2bar (a : ℝ) : Pt := (a + 5 / 24 + 1 / 2, 1 / 6)

theorem cyclic_anchor_bound {S : Set Pt} {f : Pt → ℝ} (hLaw : MidpointLaw S f)
    (a : ℝ) (u : Pt)
    (hh : addPt (ptH a) u ∈ S) (hhb : addPt (ptHbar a) u ∈ S)
    (hA : addPt (ptA a) u ∈ S) (hA' : addPt (ptA' a) u ∈ S)
    (hB : addPt (ptB a) u ∈ S)
    (hD1 : addPt (ptD1 a) u ∈ S) (hD2 : addPt (ptD2 a) u ∈ S) :
    f (addPt (ptHbar a) u) = f (addPt (ptH a) u) ∧
    f (addPt (ptA a) u) ≤ f (addPt (ptH a) u) ∧
    f (addPt (ptB a) u) ≤ f (addPt (ptH a) u) ∧
    f (addPt (ptA' a) u) ≤ f (addPt (ptH a) u) ∧
    f (addPt (ptD1 a) u) ≤ f (addPt (ptH a) u) ∧
    f (addPt (ptD2 a) u) ≤ f (addPt (ptH a) u) := by
  have heq_hb : f (addPt (ptHbar a) u) = f (addPt (ptH a) u) := by
    have h1 : addPt (ptHbar a) u = ((ptH a).1 + u.1 + 1 / 2, (ptH a).2 + u.2) := by
      simp [addPt, ptH, ptHbar]; ring
    rw [h1]
    exact half_period_eq_s hLaw hh (h1 ▸ hhb)
  have hAB : 2 * f (addPt (ptA a) u) ≤ f (addPt (ptH a) u) + f (addPt (ptB a) u) :=
    midpoint_le hLaw hh hA hB 0 0 (by simp [addPt, ptH, ptA, ptB]; ring)
      (by simp [addPt, ptH, ptA, ptB]; ring)
  have hBA : 2 * f (addPt (ptB a) u) ≤ f (addPt (ptHbar a) u) + f (addPt (ptA a) u) :=
    midpoint_le hLaw hhb hB hA 0 (-1) (by simp [addPt, ptHbar, ptA, ptB]; ring)
      (by simp [addPt, ptHbar, ptA, ptB]; ring)
  have hfA : f (addPt (ptA a) u) ≤ f (addPt (ptH a) u) := by linarith
  have hfB : f (addPt (ptB a) u) ≤ f (addPt (ptH a) u) := by linarith
  have hfA' : f (addPt (ptA' a) u) ≤ f (addPt (ptH a) u) := by
    have h := midpoint_le hLaw hhb hA' hB 0 0 (by simp [addPt, ptHbar, ptA', ptB]; ring)
      (by simp [addPt, ptHbar, ptA', ptB]; ring)
    linarith
  have hfD1 : f (addPt (ptD1 a) u) ≤ f (addPt (ptH a) u) := by
    have h := midpoint_le hLaw hh hD1 hA 0 0 (by simp [addPt, ptH, ptD1, ptA]; ring)
      (by simp [addPt, ptH, ptD1, ptA]; ring)
    linarith
  have hfD2 : f (addPt (ptD2 a) u) ≤ f (addPt (ptH a) u) := by
    have h := midpoint_le hLaw hh hD2 hA' 0 0 (by simp [addPt, ptH, ptD2, ptA']; ring)
      (by simp [addPt, ptH, ptD2, ptA']; ring)
    linarith
  exact ⟨heq_hb, hfA, hfB, hfA', hfD1, hfD2⟩

/-! ## 3. Archimedean Segment & Triangle Convexity (for Theorems 1 & 2) -/

theorem segment_convex_le {S : Set Pt} {f : Pt → ℝ} {K M : ℝ}
    (hLaw : MidpointLaw S f) (hOsc : OscBounded S f K)
    {p q : Pt} (hseg : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → segPt p q w ∈ S)
    (hfp : f p ≤ M) (hfq : f q ≤ M)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    f (segPt p q w) ≤ M := by
  have hpS : p ∈ S := by
    have h := hseg 0 (by norm_num) (by norm_num)
    simpa [segPt] using h
  have hstep : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (segPt p q t) ≤ M + K / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      intro t ht0 ht1
      have hosc := hOsc (segPt p q t) p (hseg t ht0 ht1) hpS
      simp only [pow_zero, div_one]
      linarith
    | succ m ih =>
      intro t ht0 ht1
      by_cases hle : t ≤ 1 / 2
      · have h2t0 : 0 ≤ 2 * t := by linarith
        have h2t1 : 2 * t ≤ 1 := by linarith
        have hmid : 2 * f (segPt p q t) ≤ f p + f (segPt p q (2 * t)) :=
          midpoint_le hLaw hpS (hseg t ht0 ht1) (hseg (2 * t) h2t0 h2t1) 0 0
            (by simp [segPt]; ring) (by simp [segPt]; ring)
        have hih := ih (2 * t) h2t0 h2t1
        have hpow : K / (2 : ℝ) ^ (m + 1) = (K / (2 : ℝ) ^ m) / 2 := by
          rw [pow_succ]; ring
        linarith
      · have h2t0 : 0 ≤ 2 * t - 1 := by linarith
        have h2t1 : 2 * t - 1 ≤ 1 := by linarith
        have hqS : q ∈ S := by
          have h := hseg 1 (by norm_num) (by norm_num)
          simpa [segPt] using h
        have hmid : 2 * f (segPt p q t) ≤ f q + f (segPt p q (2 * t - 1)) :=
          midpoint_le hLaw hqS (hseg t ht0 ht1) (hseg (2 * t - 1) h2t0 h2t1) 0 0
            (by simp [segPt]; ring) (by simp [segPt]; ring)
        have hih := ih (2 * t - 1) h2t0 h2t1
        have hpow : K / (2 : ℝ) ^ (m + 1) = (K / (2 : ℝ) ^ m) / 2 := by
          rw [pow_succ]; ring
        linarith
  by_contra hgt
  push Not at hgt
  have hd_pos : 0 < f (segPt p q w) - M := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (f (segPt p q w) - M))
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
    have hnat : m < 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hKlt : K < (2 : ℝ) ^ m * (f (segPt p q w) - M) := by
    have h1 : K / (f (segPt p q w) - M) < (2 : ℝ) ^ m := lt_trans hm h2m
    exact (div_lt_iff₀ hd_pos).mp h1
  have hbound := hstep m w hw0 hw1
  have h2 : f (segPt p q w) - M ≤ K / (2 : ℝ) ^ m := by linarith
  have h3 : (2 : ℝ) ^ m * (f (segPt p q w) - M) ≤ K := by
    have := (le_div_iff₀ hpow_pos).mp h2
    linarith
  linarith

theorem triangle_convex_le {S : Set Pt} {f : Pt → ℝ} {K M : ℝ}
    (hLaw : MidpointLaw S f) (hOsc : OscBounded S f K)
    {v0 v1 v2 : Pt}
    (htri : ∀ c1 c2 : ℝ, 0 ≤ c1 → 0 ≤ c2 → c1 + c2 ≤ 1 →
      ((1 - c1 - c2) * v0.1 + c1 * v1.1 + c2 * v2.1,
       (1 - c1 - c2) * v0.2 + c1 * v1.2 + c2 * v2.2) ∈ S)
    (hf0 : f v0 ≤ M) (hf1 : f v1 ≤ M) (hf2 : f v2 ≤ M)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc12 : c1 + c2 ≤ 1) :
    f ((1 - c1 - c2) * v0.1 + c1 * v1.1 + c2 * v2.1,
       (1 - c1 - c2) * v0.2 + c1 * v1.2 + c2 * v2.2) ≤ M := by
  by_cases hsum : c1 + c2 = 0
  · have h1 : c1 = 0 := by linarith
    have h2 : c2 = 0 := by linarith
    subst h1; subst h2
    simpa using hf0
  · have hpos : 0 < c1 + c2 := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    let r : ℝ := c2 / (c1 + c2)
    have hr0 : 0 ≤ r := div_nonneg hc2 hpos.le
    have hr1 : r ≤ 1 := (div_le_one hpos).mpr (by linarith)
    let q : Pt := segPt v1 v2 r
    have hfq : f q ≤ M := by
      apply segment_convex_le hLaw hOsc _ hf1 hf2 hr0 hr1
      intro w hw0 hw1
      have h := htri (1 - w) w (by linarith) hw0 (by linarith)
      convert h using 2 <;> simp [segPt] <;> ring
    have htarget :
        ((1 - c1 - c2) * v0.1 + c1 * v1.1 + c2 * v2.1,
         (1 - c1 - c2) * v0.2 + c1 * v1.2 + c2 * v2.2) = segPt v0 q (c1 + c2) := by
      ext <;> (simp [segPt, q, r]; field_simp [hpos.ne']; ring)
    rw [htarget]
    apply segment_convex_le hLaw hOsc _ hf0 hfq hpos.le hc12
    intro w hw0 hw1
    have h := htri (w * (1 - r)) (w * r) (by nlinarith) (by nlinarith) (by nlinarith)
    convert h using 2 <;> simp [segPt, q] <;> ring

/-! ## 4. Telescoping Exponential Recurrence -/

theorem telescoping_exp (n : ℕ) (M : ℕ → ℝ) (m : ℝ)
    (hstep : ∀ i : ℕ, i < n → 2 * (M (i + 1) - m) + 1 / 36 ≤ M i - m)
    (hbot : 0 ≤ M n - m) :
    ((2 : ℝ) ^ n - 1) / 36 ≤ M 0 - m := by
  suffices h : ∀ k : ℕ, k ≤ n →
      ((2 : ℝ) ^ (n - k) - 1) / 36 ≤ M k - m by
    simpa using h 0 (Nat.zero_le n)
  intro k hk
  -- Induct on j = n - k
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have hsub : n - k = j := by omega
  rw [hsub]
  clear hsub hk
  induction j generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    norm_num
    linarith
  | succ j ih =>
    have hklt : k < n := by omega
    have hnext := ih (k + 1) (by omega)
    have hs := hstep k hklt
    rw [pow_succ]
    linarith

/-! ## 5. Finite Dyadic Engine A: Greedy 3-Vertex Halving Tree -/

/-- Exact rational barycentric point `(n0 * v0 + n1 * v1 + n2 * v2) / 2^d`. -/
noncomputable def baryPt (v0 v1 v2 : Pt) (d n0 n1 n2 : ℕ) : Pt :=
  (((n0 : ℝ) * v0.1 + (n1 : ℝ) * v1.1 + (n2 : ℝ) * v2.1) / (2 : ℝ) ^ d,
   ((n0 : ℝ) * v0.2 + (n1 : ℝ) * v1.2 + (n2 : ℝ) * v2.2) / (2 : ℝ) ^ d)

/-- Finite list of all witness nodes in the greedy 3-vertex dyadic halving tree of depth `d`
(at most `O(d)` nodes, NEVER exponential!). -/
noncomputable def baryTreeList (v0 v1 v2 : Pt) : ℕ → ℕ → ℕ → ℕ → List Pt
  | 0, n0, n1, _ =>
      if n0 = 1 then [v0] else if n1 = 1 then [v1] else [v2]
  | d + 1, n0, n1, n2 =>
      let half := 2 ^ d
      if n0 = 2 * half then [v0]
      else if n1 = 2 * half then [v1]
      else if n2 = 2 * half then [v2]
      else
        let a0 := min n0 half
        let a1 := min n1 (half - a0)
        let a2 := half - a0 - a1
        let b0 := n0 - a0
        let b1 := n1 - a1
        let b2 := n2 - a2
        baryPt v0 v1 v2 (d + 1) n0 n1 n2 ::
          (baryTreeList v0 v1 v2 d a0 a1 a2 ++ baryTreeList v0 v1 v2 d b0 b1 b2)

theorem baryPt_mem_baryTreeList (v0 v1 v2 : Pt) :
    ∀ d n0 n1 n2 : ℕ, n0 + n1 + n2 = 2 ^ d →
      baryPt v0 v1 v2 d n0 n1 n2 ∈ baryTreeList v0 v1 v2 d n0 n1 n2 := by
  intro d
  induction d with
  | zero =>
    intro n0 n1 n2 hsum
    simp only [pow_zero] at hsum
    unfold baryTreeList baryPt
    have hcase : (n0 = 1 ∧ n1 = 0 ∧ n2 = 0) ∨ (n0 = 0 ∧ n1 = 1 ∧ n2 = 0) ∨ (n0 = 0 ∧ n1 = 0 ∧ n2 = 1) := by
      omega
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  | succ d _ =>
    intro n0 n1 n2 hsum
    unfold baryTreeList
    dsimp only
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    split_ifs with h0 h1 h2'
    · have : n1 = 0 ∧ n2 = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      simp [baryPt, h0, pow_succ]
      have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
      ext <;> field_simp [hpos]
    · have : n0 = 0 ∧ n2 = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      simp [baryPt, h1, pow_succ]
      have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
      ext <;> field_simp [hpos]
    · have : n0 = 0 ∧ n1 = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      simp [baryPt, h2', pow_succ]
      have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
      ext <;> field_simp [hpos]
    · exact List.mem_cons_self ..

/-- Every node in `baryTreeList` is a rational convex combination of `v0, v1, v2` with
dyadic denominator dividing `2^d`. -/
theorem baryTreeList_spec (v0 v1 v2 : Pt) :
    ∀ d n0 n1 n2 : ℕ, n0 + n1 + n2 = 2 ^ d →
      ∀ w ∈ baryTreeList v0 v1 v2 d n0 n1 n2,
        ∃ m0 m1 m2 : ℕ, m0 + m1 + m2 = 2 ^ d ∧ w = baryPt v0 v1 v2 d m0 m1 m2 := by
  intro d
  induction d with
  | zero =>
    intro n0 n1 n2 hsum w hw
    simp only [pow_zero] at hsum
    unfold baryTreeList at hw
    split_ifs at hw with h0 h1
    · rw [List.mem_singleton.mp hw]
      exact ⟨1, 0, 0, by omega, by simp [baryPt]⟩
    · rw [List.mem_singleton.mp hw]
      exact ⟨0, 1, 0, by omega, by simp [baryPt]⟩
    · rw [List.mem_singleton.mp hw]
      exact ⟨0, 0, 1, by omega, by simp [baryPt]⟩
  | succ d ih =>
    intro n0 n1 n2 hsum w hw
    unfold baryTreeList at hw
    dsimp only at hw
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    split_ifs at hw with h0 h1 h2'
    · rw [List.mem_singleton.mp hw]
      refine ⟨2 ^ (d + 1), 0, 0, by omega, ?_⟩
      ext <;> simp [baryPt]
    · rw [List.mem_singleton.mp hw]
      refine ⟨0, 2 ^ (d + 1), 0, by omega, ?_⟩
      ext <;> simp [baryPt]
    · rw [List.mem_singleton.mp hw]
      refine ⟨0, 0, 2 ^ (d + 1), by omega, ?_⟩
      ext <;> simp [baryPt]
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact ⟨n0, n1, n2, hsum, rfl⟩
      · let half := 2 ^ d
        let a0 := min n0 half
        let a1 := min n1 (half - a0)
        let a2 := half - a0 - a1
        let b0 := n0 - a0
        let b1 := n1 - a1
        let b2 := n2 - a2
        have ha_sum : a0 + a1 + a2 = 2 ^ d := by omega
        have hb_sum : b0 + b1 + b2 = 2 ^ d := by omega
        rcases List.mem_append.mp hmem with hL | hR
        · obtain ⟨m0, m1, m2, hm, rfl⟩ := ih a0 a1 a2 ha_sum w hL
          refine ⟨2 * m0, 2 * m1, 2 * m2, by omega, ?_⟩
          have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
          ext <;> simp [baryPt, pow_succ] <;> field_simp [hpos]
        · obtain ⟨m0, m1, m2, hm, rfl⟩ := ih b0 b1 b2 hb_sum w hR
          refine ⟨2 * m0, 2 * m1, 2 * m2, by omega, ?_⟩
          have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
          ext <;> simp [baryPt, pow_succ] <;> field_simp [hpos]

/-- Finite midpoint upper bound on `baryPt`: uses ONLY the finite list `baryTreeList`! -/
theorem baryTree_le {S : Set Pt} {f : Pt → ℝ} (hLaw : MidpointLaw S f)
    {v0 v1 v2 u : Pt} {M : ℝ}
    (hf0 : f (addPt v0 u) ≤ M) (hf1 : f (addPt v1 u) ≤ M) (hf2 : f (addPt v2 u) ≤ M) :
    ∀ d n0 n1 n2 : ℕ, n0 + n1 + n2 = 2 ^ d →
      (∀ w ∈ baryTreeList v0 v1 v2 d n0 n1 n2, addPt w u ∈ S) →
      f (addPt (baryPt v0 v1 v2 d n0 n1 n2) u) ≤ M := by
  intro d
  induction d with
  | zero =>
    intro n0 n1 n2 hsum _
    simp only [pow_zero] at hsum
    have hcase : (n0 = 1 ∧ n1 = 0 ∧ n2 = 0) ∨ (n0 = 0 ∧ n1 = 1 ∧ n2 = 0) ∨ (n0 = 0 ∧ n1 = 0 ∧ n2 = 1) := by
      omega
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simpa [baryPt, addPt]
  | succ d ih =>
    intro n0 n1 n2 hsum hmem
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    let half := 2 ^ d
    by_cases h0 : n0 = 2 * half
    · have : n1 = 0 ∧ n2 = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      have hpt : baryPt v0 v1 v2 (d + 1) (2 * half) 0 0 = v0 := by
        have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
        ext <;> simp [baryPt, half, pow_succ] <;> field_simp [hpos] <;> ring
      rw [h0, hpt]; exact hf0
    · by_cases h1 : n1 = 2 * half
      · have : n0 = 0 ∧ n2 = 0 := by omega
        rcases this with ⟨rfl, rfl⟩
        have hpt : baryPt v0 v1 v2 (d + 1) 0 (2 * half) 0 = v1 := by
          have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
          ext <;> simp [baryPt, half, pow_succ] <;> field_simp [hpos] <;> ring
        rw [h1, hpt]; exact hf1
      · by_cases h2' : n2 = 2 * half
        · have : n0 = 0 ∧ n1 = 0 := by omega
          rcases this with ⟨rfl, rfl⟩
          have hpt : baryPt v0 v1 v2 (d + 1) 0 0 (2 * half) = v2 := by
            have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
            ext <;> simp [baryPt, half, pow_succ] <;> field_simp [hpos] <;> ring
          rw [h2', hpt]; exact hf2
        · let a0 := min n0 half
          let a1 := min n1 (half - a0)
          let a2 := half - a0 - a1
          let b0 := n0 - a0
          let b1 := n1 - a1
          let b2 := n2 - a2
          have ha_sum : a0 + a1 + a2 = 2 ^ d := by omega
          have hb_sum : b0 + b1 + b2 = 2 ^ d := by omega
          have hmem_unfold :
              baryTreeList v0 v1 v2 (d + 1) n0 n1 n2 =
                baryPt v0 v1 v2 (d + 1) n0 n1 n2 ::
                  (baryTreeList v0 v1 v2 d a0 a1 a2 ++ baryTreeList v0 v1 v2 d b0 b1 b2) := by
            conv_lhs => unfold baryTreeList
            simp only [half, h0, h1, h2', ↓reduceIte, a0, a1, a2, b0, b1, b2]
          have hmem_top : addPt (baryPt v0 v1 v2 (d + 1) n0 n1 n2) u ∈ S :=
            hmem _ (by rw [hmem_unfold]; exact List.mem_cons_self ..)
          have hmem_a : ∀ w ∈ baryTreeList v0 v1 v2 d a0 a1 a2, addPt w u ∈ S :=
            fun w hw => hmem w (by rw [hmem_unfold]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hw))
          have hmem_b : ∀ w ∈ baryTreeList v0 v1 v2 d b0 b1 b2, addPt w u ∈ S :=
            fun w hw => hmem w (by rw [hmem_unfold]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hw))
          have hfa := ih a0 a1 a2 ha_sum hmem_a
          have hfb := ih b0 b1 b2 hb_sum hmem_b
          have haS : addPt (baryPt v0 v1 v2 d a0 a1 a2) u ∈ S :=
            hmem_a _ (baryPt_mem_baryTreeList v0 v1 v2 d a0 a1 a2 ha_sum)
          have hbS : addPt (baryPt v0 v1 v2 d b0 b1 b2) u ∈ S :=
            hmem_b _ (baryPt_mem_baryTreeList v0 v1 v2 d b0 b1 b2 hb_sum)
          have hadd0 : (a0 : ℝ) + (b0 : ℝ) = (n0 : ℝ) := by exact_mod_cast (show a0 + b0 = n0 by omega)
          have hadd1 : (a1 : ℝ) + (b1 : ℝ) = (n1 : ℝ) := by exact_mod_cast (show a1 + b1 = n1 by omega)
          have hadd2 : (a2 : ℝ) + (b2 : ℝ) = (n2 : ℝ) := by exact_mod_cast (show a2 + b2 = n2 by omega)
          have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
          apply midpoint_le_bound hLaw haS hmem_top hbS 0 0 _ _ hfa hfb
          · simp only [addPt, baryPt, Int.cast_zero, add_zero, pow_succ]
            field_simp [hpos]
            rw [← hadd0, ← hadd1, ← hadd2]; ring
          · simp only [addPt, baryPt, Int.cast_zero, add_zero, pow_succ]
            field_simp [hpos]
            rw [← hadd0, ← hadd1, ← hadd2]; ring

/-! ## 6. Finite Dyadic Engine B: Exact `d`-Step Binary Walk for `Y_i` -/

/-- The vertex selected at step `r` (`0 ≤ r < d`, LSB first) of the binary walk for `Y_i`:
`v(r) = ((1 - c_r) * a + b_r * ρ, c_r / 8)` ∈ `{h_{i,0}, h_{i,ρ}, P_0, P_ρ}`. -/
noncomputable def binWalkVert (a ρ : ℝ) (cBits bBits r : ℕ) : Pt :=
  let ck : ℝ := ((cBits / 2 ^ r) % 2 : ℕ)
  let bk : ℝ := ((bBits / 2 ^ r) % 2 : ℕ)
  ((1 - ck) * a + bk * ρ, ck / 8)

/-- Sequence `y_d, y_{d-1}, ..., y_0` indexed forward by `m = 0..d` (`binWalkPt ... 0 = (a, 0)`,
`binWalkPt ... (m + 1) = (binWalkVert ... m + binWalkPt ... m) / 2`). -/
noncomputable def binWalkPt (a ρ : ℝ) (cBits bBits : ℕ) : ℕ → Pt
  | 0 => (a, 0)
  | m + 1 => midPt (binWalkVert a ρ cBits bBits m) (binWalkPt a ρ cBits bBits m)

/-- Exact closed form of `binWalkPt` after `m` steps:
`y_{d-m} = ((1 - (cBits mod 2^m) / 2^m) * a + ((bBits mod 2^m) / 2^m) * ρ, (cBits mod 2^m) / (8 * 2^m))`. -/
theorem binWalkPt_formula (a ρ : ℝ) (cBits bBits : ℕ) :
    ∀ m : ℕ,
      binWalkPt a ρ cBits bBits m =
        ((1 - ((cBits % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m) * a +
           (((bBits % 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m) * ρ,
         ((cBits % 2 ^ m : ℕ) : ℝ) / (8 * (2 : ℝ) ^ m)) := by
  intro m
  induction m with
  | zero =>
    simp [binWalkPt, Nat.mod_one]
  | succ m ih =>
    unfold binWalkPt
    rw [ih]
    have hmod_step : ∀ x : ℕ, x % 2 ^ (m + 1) = (x / 2 ^ m) % 2 * 2 ^ m + x % 2 ^ m := by
      intro x
      have h1 := Nat.div_add_mod x (2 ^ m)
      have h2 := Nat.div_add_mod (x / 2 ^ m) 2
      have h3 : x = 2 ^ (m + 1) * ((x / 2 ^ m) / 2) + ((x / 2 ^ m) % 2 * 2 ^ m + x % 2 ^ m) := by
        calc x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := h1.symm
          _ = 2 ^ m * (2 * ((x / 2 ^ m) / 2) + (x / 2 ^ m) % 2) + x % 2 ^ m := by rw [h2]
          _ = 2 ^ (m + 1) * ((x / 2 ^ m) / 2) + ((x / 2 ^ m) % 2 * 2 ^ m + x % 2 ^ m) := by
                rw [pow_succ]; ring
      have hlt : (x / 2 ^ m) % 2 * 2 ^ m + x % 2 ^ m < 2 ^ (m + 1) := by
        have hlt1 : (x / 2 ^ m) % 2 ≤ 1 := by omega
        have hlt2 : x % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
        have hmul : (x / 2 ^ m) % 2 * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ hlt1
        rw [pow_succ]; omega
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hcR : ((cBits % 2 ^ (m + 1) : ℕ) : ℝ) =
        (((cBits / 2 ^ m) % 2 : ℕ) : ℝ) * (2 : ℝ) ^ m + ((cBits % 2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hmod_step cBits
    have hbR : ((bBits % 2 ^ (m + 1) : ℕ) : ℝ) =
        (((bBits / 2 ^ m) % 2 : ℕ) : ℝ) * (2 : ℝ) ^ m + ((bBits % 2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hmod_step bBits
    have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
    ext
    · rw [hcR, hbR]
      simp only [midPt, binWalkVert, pow_succ]
      field_simp [hpos]; ring
    · rw [hcR]
      simp only [midPt, binWalkVert, pow_succ]
      field_simp [hpos]

/-- Every `binWalkVert` is literally one of `(a, 0), (a + ρ, 0), (0, 1/8), (ρ, 1/8)`. -/
theorem binWalkVert_mem (a ρ : ℝ) (cBits bBits r : ℕ) :
    binWalkVert a ρ cBits bBits r = (a, 0) ∨
    binWalkVert a ρ cBits bBits r = (a + ρ, 0) ∨
    binWalkVert a ρ cBits bBits r = (0, 1 / 8) ∨
    binWalkVert a ρ cBits bBits r = (ρ, 1 / 8) := by
  unfold binWalkVert
  have hc : (cBits / 2 ^ r) % 2 = 0 ∨ (cBits / 2 ^ r) % 2 = 1 := by omega
  have hb : (bBits / 2 ^ r) % 2 = 0 ∨ (bBits / 2 ^ r) % 2 = 1 := by omega
  rcases hc with hc | hc <;> rcases hb with hb | hb <;> simp [hc, hb]

/-- Grid invariance of the binary walk: if the endpoint `binWalkPt ... d` AND the four
vertices `(a, 0), (a + ρ, 0), (0, 1/8), (ρ, 1/8)` lie on `OnGrid ρ`, then EVERY
intermediate point `binWalkPt ... m` (`m ≤ d`) lies on `OnGrid ρ`! -/
theorem binWalkPt_onGrid (a ρ : ℝ) (cBits bBits d : ℕ)
    (ha : OnGrid ρ (a, 0)) (hP0 : OnGrid ρ (0, 1 / 8))
    (hEnd : OnGrid ρ (binWalkPt a ρ cBits bBits d)) :
    ∀ m ≤ d, OnGrid ρ (binWalkPt a ρ cBits bBits m) := by
  have hρ_self : OnGrid ρ (ρ, 0) := ⟨1, 0, by simp, by simp⟩
  have hVert : ∀ r : ℕ, OnGrid ρ (binWalkVert a ρ cBits bBits r) := by
    intro r
    rcases binWalkVert_mem a ρ cBits bBits r with h | h | h | h <;> rw [h]
    · exact ha
    · obtain ⟨kx, ky, hkx, hky⟩ := ha
      exact ⟨kx + 1, ky, by push_cast; linarith, by linarith⟩
    · exact hP0
    · obtain ⟨kx, ky, hkx, hky⟩ := hP0
      exact ⟨kx + 1, ky, by push_cast; linarith, by linarith⟩
  intro m hm
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hm
  induction j generalizing m with
  | zero =>
    have : m = d := by omega
    subst this; exact hEnd
  | succ j ih =>
    have hnext := ih (m + 1) (by omega) (by omega)
    obtain ⟨nx, ny, hnx, hny⟩ := hnext
    obtain ⟨vx, vy, hvx, hvy⟩ := hVert m
    -- Since binWalkPt (m + 1) = (binWalkVert m + binWalkPt m) / 2,
    -- binWalkPt m = 2 * binWalkPt (m + 1) - binWalkVert m!
    refine ⟨2 * nx - vx, 2 * ny - vy, ?_, ?_⟩
    · have h1 : (binWalkPt a ρ cBits bBits (m + 1)).1 =
          ((binWalkVert a ρ cBits bBits m).1 + (binWalkPt a ρ cBits bBits m).1) / 2 := rfl
      push_cast; linarith
    · have h1 : (binWalkPt a ρ cBits bBits (m + 1)).2 =
          ((binWalkVert a ρ cBits bBits m).2 + (binWalkPt a ρ cBits bBits m).2) / 2 := rfl
      push_cast; linarith

/-- Finite midpoint upper bound along the binary walk `binWalkPt ... 0 .. d`. -/
theorem binWalk_le {S : Set Pt} {f : Pt → ℝ} (hLaw : MidpointLaw S f)
    {a ρ M : ℝ} {cBits bBits d : ℕ} {u : Pt}
    (hh0 : f (addPt (a, 0) u) ≤ M) (hh1 : f (addPt (a + ρ, 0) u) ≤ M)
    (hP0 : f (addPt (0, 1 / 8) u) ≤ M) (hP1 : f (addPt (ρ, 1 / 8) u) ≤ M)
    (hVertS : addPt (a, 0) u ∈ S ∧ addPt (a + ρ, 0) u ∈ S ∧
              addPt (0, 1 / 8) u ∈ S ∧ addPt (ρ, 1 / 8) u ∈ S)
    (hWalkS : ∀ m ≤ d, addPt (binWalkPt a ρ cBits bBits m) u ∈ S) :
    f (addPt (binWalkPt a ρ cBits bBits d) u) ≤ M := by
  have hgo : ∀ m ≤ d, f (addPt (binWalkPt a ρ cBits bBits m) u) ≤ M := by
    intro m
    induction m with
    | zero => intro _; simpa [binWalkPt] using hh0
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hv_bound : addPt (binWalkVert a ρ cBits bBits m) u ∈ S ∧
          f (addPt (binWalkVert a ρ cBits bBits m) u) ≤ M := by
        rcases binWalkVert_mem a ρ cBits bBits m with h | h | h | h <;> rw [h]
        · exact ⟨hVertS.1, hh0⟩
        · exact ⟨hVertS.2.1, hh1⟩
        · exact ⟨hVertS.2.2.1, hP0⟩
        · exact ⟨hVertS.2.2.2, hP1⟩
      apply midpoint_le_bound hLaw hv_bound.1 (hWalkS (m + 1) hm) (hWalkS m (by omega))
        0 0 _ _ hv_bound.2 hprev
      · simp [addPt, binWalkPt, midPt]; ring
      · simp [addPt, binWalkPt, midPt]; ring
  exact hgo d le_rfl

end PlanarNotch.Core
