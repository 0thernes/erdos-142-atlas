/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-8 Crowns — Pillar 1 Final (`Wave8Crowns/Gowers1998R4Z.lean`):
**UNCONDITIONAL ZERO-MATHLIB GOWERS (1998) QUANTITATIVE `r₄([N])` OVER `ℤ` (`OP-10`):**
Zero Mathlib, zero `Real`, zero `Complex`, zero square roots, zero `sorry`, zero custom axioms!

Architecture (3-Stage Zero-Square-Root `L²`-Preserving Partition + Density Increment):
1. `partition_interval_ap`: Exact 1D AP block partitioning on `[0, N_len)` with step `d` and length `L_sub`,
   preserving pairwise disjointness, coverage up to `≤ d * L_sub` tail points, and `L²` mass.
2. `drop_small_phase_l2`: Exact-rational `L²` phase-removal lemma via `χ_sub_one_normSq_le`.
3. Stage A (`quad_corr_to_linear_blocks`): Global quadratic-phase removal via `heilbronn_quadratic_recurrence`.
4. Stage B (`linear_blocks_to_real_blocks`): Per-block linear-phase removal via `dirichlet_1d_mod`.
5. Stage C (`real_blocks_to_integer_ap_increment`): Unwrapping `g(t) = f((t * w₁) % P)` via `dirichlet_1d_mod`,
   `L² → L¹` (zero square roots), universal `4 * Δ` boundary collar bound, and `rSum_l1_concentration`
   yielding an explicit genuine integer AP `Q* ⊆ [0, N)` with density increment `≥ 1 / (4 * K_C)`.
6. `gowers_1998_r4_integers_unconditional`: Exact density-increment induction proving
   `∃ C K, 1 ≤ C ∧ 1 ≤ K ∧ ∀ N A, 2 ≤ N → isFourAPFreeZ N A → 0 < A.length → Nat.log2 (Nat.log2 N) ≤ C * (N / A.length + 1) ^ K`,
   plus the explicit double-exponential integer 4-AP density-zero corollary `gowers_1998_r4_density_zero`.
-/
import BalancedWeighted
import Wave8Crowns.GowersU3InverseZ
import Wave8Crowns.HeilbronnAndBertrand

namespace M03.WeightedR4

open Wave8Crowns
open Wave8Crowns.RationalFourier
open Wave8Crowns.RationalDFT
open Wave8Crowns.BohrSets
open Wave8Crowns.AdditiveCore
open Wave8Crowns.BertrandPrimes
open Wave8Crowns.Heilbronn
open Wave8Crowns.FourierHelpers
open Wave8Crowns.BSGAndRuzsaModel
open Wave8Crowns.GowersU3InverseZ
open M03.Weighted

/-! ### Section 1: Exact 1D AP Partitioning & Permutation Algebra -/

/-- Exact `gSum` permutation invariance. -/
theorem gSum_perm_eqv {α : Type} {l₁ l₂ : List α} (hperm : l₁.Perm l₂) (f : α → GaussRat) :
    gSum l₁ f ≈g gSum l₂ f := by
  induction hperm with
  | nil => exact GaussRat.eqv_refl _
  | cons x _ ih => simp only [gSum]; exact GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih
  | swap x y xs =>
    simp only [gSum]
    exact GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.add_assoc_eqv _ _ _))
      (GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.add_comm_eqv _ _) (GaussRat.eqv_refl _))
        (GaussRat.add_assoc_eqv _ _ _))
  | trans _ _ ih1 ih2 => exact GaussRat.eqv_trans ih1 ih2

theorem gSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → GaussRat) :
    gSum (l.flatMap g) f ≈g gSum l (fun a => gSum (g a) f) := by
  induction l with
  | nil => simp [gSum]; exact GaussRat.eqv_refl _
  | cons a as ih =>
    simp only [List.flatMap_cons, gSum]
    exact GaussRat.eqv_trans (gSum_append (g a) (as.flatMap g) f)
      (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih)

private theorem gSum_map_local {α β : Type} (l : List α) (σ : α → β) (f : β → GaussRat) :
    gSum (l.map σ) f = gSum l (fun x => f (σ x)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, gSum, ih]

theorem rSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → QRat) :
    rSum (l.flatMap g) f ≈q rSum l (fun a => rSum (g a) f) := by
  induction l with
  | nil => simp [rSum]; exact QRat.eqv_refl _
  | cons a as ih =>
    simp only [List.flatMap_cons, rSum]
    exact QRat.eqv_trans (rSum_append (g a) (as.flatMap g) f)
      (QRat.eqv_add_congr (QRat.eqv_refl _) ih)

theorem length_flatMap_const {α β : Type} (l : List α) (g : α → List β) (k : Nat)
    (hg : ∀ a ∈ l, (g a).length = k) :
    (l.flatMap g).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hg a (by simp), ih (fun x hx => hg x (by simp [hx])), Nat.add_mul, Nat.one_mul]
    omega

theorem list_nodup_flatMap {α β : Type} {l : List α} {g : α → List β}
    (hl : l.Nodup) (hg : ∀ a ∈ l, (g a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ g a, x ∉ g b) :
    (l.flatMap g).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨hna, hnd⟩ := List.nodup_cons.mp hl
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hg a (by simp),
      ih hnd (fun x hx => hg x (by simp [hx]))
        (fun x hx y hy hne z hz => hdisj x (by simp [hx]) y (by simp [hy]) hne z hz),
      fun x hx y hy heq => ?_⟩
    subst heq
    rw [List.mem_flatMap] at hy
    obtain ⟨b, hb, hxb⟩ := hy
    have hne : a ≠ b := fun h => hna (h ▸ hb)
    exact hdisj a (by simp) b (by simp [hb]) hne x hx hxb

/-- Starting indices of disjoint AP blocks of step `d` and length `L_sub` inside `[0, N_len)`. -/
def apStarts (N_len d L_sub : Nat) : List Nat :=
  (List.range d).flatMap (fun rem =>
    (List.range ((N_len - rem) / (d * L_sub))).map (fun b => rem + b * (d * L_sub)))

/-- Points of one AP block `{s + u * d : u < L_sub}`. -/
def apBlock (s d L_sub : Nat) : List Nat :=
  (List.range L_sub).map (fun u => s + u * d)

/-- All points covered by `apStarts N_len d L_sub`. -/
def apPoints (N_len d L_sub : Nat) : List Nat :=
  (apStarts N_len d L_sub).flatMap (fun s => apBlock s d L_sub)

/-- Uncovered remainder points of `[0, N_len)` not in `apPoints N_len d L_sub`. -/
def apRem (N_len d L_sub : Nat) : List Nat :=
  (List.range N_len).filter (fun x =>
    decide (N_len < (x % d) + (x / d / L_sub + 1) * (d * L_sub)))

private theorem apStarts_mem_iff {N_len d L_sub s : Nat} (_hd : 1 ≤ d) (_hL : 1 ≤ L_sub) :
    s ∈ apStarts N_len d L_sub ↔
    ∃ rem b, rem < d ∧ b < (N_len - rem) / (d * L_sub) ∧ s = rem + b * (d * L_sub) := by
  unfold apStarts
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨rem, hrem, b, hb, rfl⟩; exact ⟨rem, b, hrem, hb, rfl⟩
  · rintro ⟨rem, b, hrem, hb, rfl⟩; exact ⟨rem, hrem, b, hb, rfl⟩

private theorem apStarts_nodup {N_len d L_sub : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L_sub) :
    (apStarts N_len d L_sub).Nodup := by
  have hdL : 0 < d * L_sub := Nat.mul_pos hd hL
  unfold apStarts
  apply list_nodup_flatMap List.nodup_range
  · intro rem _
    exact List.nodup_range.map (f := fun b => rem + b * (d * L_sub))
      (fun b₁ b₂ hne heq => by
        have h1 : b₁ * (d * L_sub) = b₂ * (d * L_sub) := by omega
        exact hne (Nat.eq_of_mul_eq_mul_right hdL h1))
  · intro r₁ hr₁ r₂ hr₂ hne x hx₁ hx₂
    rw [List.mem_range] at hr₁ hr₂
    rw [List.mem_map] at hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := hx₁
    obtain ⟨b₂, _, heq⟩ := hx₂
    have hmod1 : (r₁ + b₁ * (d * L_sub)) % d = r₁ := by
      have hmul : b₁ * (d * L_sub) = (b₁ * L_sub) * d := by grind
      rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁]
    have hmod2 : (r₂ + b₂ * (d * L_sub)) % d = r₂ := by
      have hmul : b₂ * (d * L_sub) = (b₂ * L_sub) * d := by grind
      rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₂]
    have : r₁ = r₂ := by rw [← hmod1, ← heq, hmod2]
    exact hne this

private theorem apPoints_nodup {N_len d L_sub : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L_sub) :
    (apPoints N_len d L_sub).Nodup := by
  have hdL : 0 < d * L_sub := Nat.mul_pos hd hL
  unfold apPoints
  apply list_nodup_flatMap (apStarts_nodup hd hL)
  · intro s _
    unfold apBlock
    exact List.nodup_range.map (f := fun u => s + u * d)
      (fun u₁ u₂ hne heq => by
        have h1 : u₁ * d = u₂ * d := by omega
        exact hne (Nat.eq_of_mul_eq_mul_right hd h1))
  · intro s₁ hs₁ s₂ hs₂ hne x hx₁ hx₂
    obtain ⟨r₁, b₁, hr₁, _, rfl⟩ := (apStarts_mem_iff hd hL).mp hs₁
    obtain ⟨r₂, b₂, hr₂, _, rfl⟩ := (apStarts_mem_iff hd hL).mp hs₂
    unfold apBlock at hx₁ hx₂
    rw [List.mem_map] at hx₁ hx₂
    obtain ⟨u₁, hu₁, rfl⟩ := hx₁
    obtain ⟨u₂, hu₂, heq⟩ := hx₂
    rw [List.mem_range] at hu₁ hu₂
    have hrew1 : r₁ + b₁ * (d * L_sub) + u₁ * d = r₁ + (b₁ * L_sub + u₁) * d := by grind
    have hrew2 : r₂ + b₂ * (d * L_sub) + u₂ * d = r₂ + (b₂ * L_sub + u₂) * d := by grind
    rw [hrew1] at heq; rw [hrew2] at heq
    have hm1 : (r₁ + (b₁ * L_sub + u₁) * d) % d = r₁ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁]
    have hm2 : (r₂ + (b₂ * L_sub + u₂) * d) % d = r₂ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₂]
    have hr_eq : r₁ = r₂ := by rw [← hm1, ← heq, hm2]
    subst hr_eq
    have hq_eq : b₁ * L_sub + u₁ = b₂ * L_sub + u₂ :=
      Nat.eq_of_mul_eq_mul_right hd (by omega)
    have hq1 : (b₁ * L_sub + u₁) / L_sub = b₁ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hu₁, Nat.zero_add]
    have hq2 : (b₂ * L_sub + u₂) / L_sub = b₂ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hu₂, Nat.zero_add]
    have hb_eq : b₁ = b₂ := by rw [← hq1, hq_eq, hq2]
    subst hb_eq
    exact hne rfl

private theorem apPoints_mem_iff {N_len d L_sub x : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L_sub) :
    x ∈ apPoints N_len d L_sub ↔
    x < N_len ∧ (x % d) + (x / d / L_sub + 1) * (d * L_sub) ≤ N_len := by
  have hdL : 0 < d * L_sub := Nat.mul_pos hd hL
  unfold apPoints
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨rem, b, hrem, hb, rfl⟩ := (apStarts_mem_iff hd hL).mp hs
    unfold apBlock at hx; rw [List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx; rw [List.mem_range] at hu
    have hb1 : (b + 1) * (d * L_sub) ≤ N_len - rem := by
      have h1 : b + 1 ≤ (N_len - rem) / (d * L_sub) := hb
      exact Nat.le_trans (Nat.mul_le_mul_right (d * L_sub) h1) (Nat.div_mul_le_self (N_len - rem) (d * L_sub))
    have hrew : rem + b * (d * L_sub) + u * d = rem + (b * L_sub + u) * d := by grind
    have hmod : (rem + b * (d * L_sub) + u * d) % d = rem := by
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
    have hdiv1 : (rem + b * (d * L_sub) + u * d) / d = b * L_sub + u := by
      rw [hrew, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hrem, Nat.zero_add]
    have hdiv2 : (b * L_sub + u) / L_sub = b := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hu, Nat.zero_add]
    rw [hmod, hdiv1, hdiv2]
    have hu_lt : u * d < d * L_sub := by
      have : u + 1 ≤ L_sub := hu
      have h1 := Nat.mul_le_mul_right d this
      rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.mul_comm d L_sub]; omega
    have hbd_le : rem + (b + 1) * (d * L_sub) ≤ N_len := by
      have hrem_le : rem ≤ N_len := by
        by_cases hgt : N_len < rem
        · have : N_len - rem = 0 := by omega
          rw [this, Nat.zero_div] at hb; omega
        · omega
      omega
    have hlt_N : rem + b * (d * L_sub) + u * d < N_len := by
      have : (b + 1) * (d * L_sub) = b * (d * L_sub) + d * L_sub := by rw [Nat.add_mul, Nat.one_mul]
      omega
    exact ⟨hlt_N, hbd_le⟩
  · rintro ⟨hxN, hle⟩
    let rem := x % d
    let q := x / d
    let b := q / L_sub
    let u := q % L_sub
    have hrem : rem < d := Nat.mod_lt x hd
    have hu : u < L_sub := Nat.mod_lt q hL
    have hb_mul : (b + 1) * (d * L_sub) ≤ N_len - rem := by
      dsimp only [b, q, rem]; omega
    have hb_lt : b < (N_len - rem) / (d * L_sub) := by
      have h1 : b + 1 ≤ (N_len - rem) / (d * L_sub) := (Nat.le_div_iff_mul_le hdL).mpr hb_mul
      omega
    refine ⟨rem + b * (d * L_sub), (apStarts_mem_iff hd hL).mpr ⟨rem, b, hrem, hb_lt, rfl⟩, ?_⟩
    unfold apBlock; rw [List.mem_map]
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    have hq_eq : L_sub * b + u = q := Nat.div_add_mod q L_sub
    have hx_eq : d * q + rem = x := Nat.div_add_mod x d
    grind

/-- Exact permutation decomposition `List.range N_len ~ apPoints N_len d L_sub ++ apRem N_len d L_sub`. -/
theorem range_perm_apPoints_append_apRem {N_len d L_sub : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L_sub) :
    (List.range N_len).Perm (apPoints N_len d L_sub ++ apRem N_len d L_sub) := by
  have hnd_rem : (apRem N_len d L_sub).Nodup := List.Pairwise.filter _ List.nodup_range
  have hnd_rhs : (apPoints N_len d L_sub ++ apRem N_len d L_sub).Nodup := by
    rw [List.nodup_append]
    refine ⟨apPoints_nodup hd hL, hnd_rem, fun x hx y hy heq => ?_⟩
    subst heq
    have h1 := ((apPoints_mem_iff hd hL).mp hx).2
    unfold apRem at hy; rw [List.mem_filter] at hy
    have h2 : N_len < x % d + (x / d / L_sub + 1) * (d * L_sub) := by simpa using hy.2
    omega
  rw [List.perm_ext_iff_of_nodup List.nodup_range hnd_rhs]
  intro x
  rw [List.mem_range, List.mem_append, apPoints_mem_iff hd hL]
  unfold apRem; rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · intro hx
    by_cases hle : x % d + (x / d / L_sub + 1) * (d * L_sub) ≤ N_len
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr ⟨hx, by omega⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

theorem apPoints_length_eq {N_len d L_sub : Nat} :
    (apPoints N_len d L_sub).length = (apStarts N_len d L_sub).length * L_sub := by
  unfold apPoints
  apply length_flatMap_const
  intro s _; unfold apBlock; rw [List.length_map, List.length_range]

theorem apStarts_mul_le {N_len d L_sub : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L_sub) :
    (apStarts N_len d L_sub).length * L_sub ≤ N_len := by
  have hp := (range_perm_apPoints_append_apRem (N_len := N_len) hd hL).length_eq
  rw [List.length_range, List.length_append, apPoints_length_eq] at hp
  omega

theorem apRem_length_le {N_len d L_sub : Nat} (_hd : 1 ≤ d) (_hL : 1 ≤ L_sub) :
    (apRem N_len d L_sub).length ≤ d * L_sub := by
  -- Every `x ∈ apRem` satisfies `N_len - d * L_sub ≤ x < N_len`, so `x ↦ x - (N_len - d * L_sub)` embeds into `List.range (d * L_sub)`!
  have hsub : ∀ x ∈ apRem N_len d L_sub, N_len - d * L_sub ≤ x ∧ x < N_len := by
    intro x hx
    unfold apRem at hx; rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
    have ⟨hxN, hgt⟩ := hx
    refine ⟨?_, hxN⟩
    have hq_eq : L_sub * (x / d / L_sub) + (x / d % L_sub) = x / d := Nat.div_add_mod (x / d) L_sub
    have hx_eq : d * (x / d) + x % d = x := Nat.div_add_mod x d
    have hle_x : x % d + (x / d / L_sub) * (d * L_sub) ≤ x := by
      have h1 : L_sub * (x / d / L_sub) ≤ x / d := by omega
      have h2 : d * (L_sub * (x / d / L_sub)) ≤ d * (x / d) := Nat.mul_le_mul_left d h1
      have h3 : (x / d / L_sub) * (d * L_sub) = d * (L_sub * (x / d / L_sub)) := by grind
      omega
    have hstep : (x / d / L_sub + 1) * (d * L_sub) = (x / d / L_sub) * (d * L_sub) + d * L_sub := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hlen := length_le_of_inj_into
    (l₁ := apRem N_len d L_sub) (l₂ := List.range (d * L_sub))
    (fun x => x - (N_len - d * L_sub))
    (List.Pairwise.filter _ List.nodup_range)
    (fun x hx => List.mem_range.mpr (by have := hsub x hx; omega))
    (fun x hx y hy heq => by have h1 := hsub x hx; have h2 := hsub y hy; omega)
  rwa [List.length_range] at hlen

/-- **Generic 1D AP Partition `L²` Preservation Lemma (`partition_interval_ap`):**
    Partitions `[0, N_len)` into `S = apStarts N_len d L_sub` disjoint APs of step `d` and length `L_sub`,
    with `|S| * L_sub ≤ N_len` and remainder size `≤ d * L_sub`:
    `|∑_{x < N_len} h(x)|² ≤ 2 * |S| * ∑_{s ∈ S} |∑_{u < L_sub} h(s + u d)|² + 2 * (d * L_sub)²`! -/
theorem partition_interval_ap {N_len d L_sub : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L_sub)
    (h : Nat → GaussRat) (hh : ∀ x, x < N_len → (h x).normSq ≤ QRat.one) :
    let S := apStarts N_len d L_sub
    (gSum (List.range N_len) h).normSq ≤
      QRat.ofNat (2 * S.length) * rSum S (fun s => (gSum (List.range L_sub) (fun u => h (s + u * d))).normSq) +
      QRat.ofNat (2 * (d * L_sub) * (d * L_sub)) := by
  dsimp only
  let S := apStarts N_len d L_sub
  let main := gSum S (fun s => gSum (List.range L_sub) (fun u => h (s + u * d)))
  let rem := gSum (apRem N_len d L_sub) h
  have hsplit : gSum (List.range N_len) h ≈g main + rem := by
    have s1 := gSum_perm_eqv (range_perm_apPoints_append_apRem (N_len := N_len) hd hL) h
    have s2 := gSum_append (apPoints N_len d L_sub) (apRem N_len d L_sub) h
    have s3 : gSum (apPoints N_len d L_sub) h ≈g main := by
      unfold apPoints
      have a1 := gSum_flatMap S (fun s => apBlock s d L_sub) h
      have a2 : gSum S (fun s => gSum (apBlock s d L_sub) h) ≈g main :=
        gSum_eqv_congr S fun s _ => by
          unfold apBlock; rw [gSum_map_local]; exact GaussRat.eqv_refl _
      exact GaussRat.eqv_trans a1 a2
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 (GaussRat.eqv_add_congr s3 (GaussRat.eqv_refl _)))
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) (normSq_add_le_two main rem)
  have hcs_main := normSq_gSum_le_rSum S (fun s => gSum (List.range L_sub) (fun u => h (s + u * d)))
  have hcs_rem : rem.normSq ≤ QRat.ofNat ((d * L_sub) * (d * L_sub)) := by
    have hc := normSq_gSum_le_rSum (apRem N_len d L_sub) h
    have ht : ∀ x ∈ apRem N_len d L_sub, (h x).normSq ≤ QRat.one := fun x hx => by
      unfold apRem at hx; exact hh x (List.mem_range.mp (List.mem_filter.mp hx).1)
    have hsum := rSum_le_of_le_const (apRem N_len d L_sub) ht
    have h1 := QRat.le_trans hc (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (apRem N_len d L_sub).length) hsum)
    have hlen := apRem_length_le (N_len := N_len) hd hL
    exact QRat.le_trans h1 (by
      unfold QRat.ofNat QRat.one
      change (((apRem N_len d L_sub).length : Int) * (((apRem N_len d L_sub).length : Int) * 1)) * 1 ≤
        (((d * L_sub) * (d * L_sub) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have hm := Int.ofNat_le.mpr (Nat.mul_le_mul hlen hlen); simp only [Int.natCast_mul] at hm; grind)
  have hcomb := QRat.le_trans htri (QRat.add_le_add
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hcs_main)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hcs_rem))
  have hre1 : QRat.ofInt 2 * (QRat.ofNat S.length * rSum S (fun s => (gSum (List.range L_sub) (fun u => h (s + u * d))).normSq)) ≈q
      QRat.ofNat (2 * S.length) * rSum S (fun s => (gSum (List.range L_sub) (fun u => h (s + u * d))).normSq) := by
    unfold QRat.eqv QRat.ofInt QRat.ofNat; let R := rSum S (fun s => (gSum (List.range L_sub) (fun u => h (s + u * d))).normSq)
    change (2 * ((S.length : Int) * R.num)) * ((1 * R.den : Nat) : Int) =
      (((2 * S.length : Nat) : Int) * R.num) * ((1 * (1 * R.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hre2 : QRat.ofInt 2 * QRat.ofNat ((d * L_sub) * (d * L_sub)) ≈q QRat.ofNat (2 * (d * L_sub) * (d * L_sub)) := by
    unfold QRat.eqv QRat.ofInt QRat.ofNat
    change (2 * (((d * L_sub) * (d * L_sub) : Nat) : Int)) * 1 = ((2 * (d * L_sub) * (d * L_sub) : Nat) : Int) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right hcomb (QRat.eqv_add_congr hre1 hre2)

/-! ### Section 2: Exact-Rational `L²` Phase-Removal Helpers -/

/-- Exact `|χ(a + b + c) - χ(a) * (χ(b) * χ(c))|² ≤ 8 * |ω^P - 1|²`. -/
private theorem χ_add3_approx {P E : Nat} (hP : 3 ≤ P) (R : RatRootOfUnity P E) (a b c : Nat) :
    (χ R.ω P (a + b + c) - χ R.ω P a * (χ R.ω P b * χ R.ω P c)).normSq ≤
    QRat.ofNat 8 * (R.ω.pow P - GaussRat.one).normSq := by
  have hPpos : 1 ≤ P := by omega
  have hrew : a + b + c = a + (b + c) := Nat.add_assoc a b c
  rw [hrew]
  let p1 := χ R.ω P (a + (b + c)) - χ R.ω P a * χ R.ω P (b + c)
  let p2 := χ R.ω P a * (χ R.ω P (b + c) - χ R.ω P b * χ R.ω P c)
  have hsp : χ R.ω P (a + (b + c)) - χ R.ω P a * (χ R.ω P b * χ R.ω P c) ≈g p1 + p2 := by
    have h1 := GaussRat.mul_sub_eqv (χ R.ω P a) (χ R.ω P (b + c)) (χ R.ω P b * χ R.ω P c)
    have qtel : ∀ x y m : QRat, x - y ≈q (x - m) + (m - y) := by
      intro x y m; unfold QRat.eqv
      change (x.num * (y.den : Int) - y.num * (x.den : Int)) * (((x.den * m.den) * (m.den * y.den) : Nat) : Int) =
        ((x.num * (m.den : Int) - m.num * (x.den : Int)) * ((m.den * y.den : Nat) : Int) +
         (m.num * (y.den : Int) - y.num * (m.den : Int)) * ((x.den * m.den : Nat) : Int)) * ((x.den * y.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    let Mχ := χ R.ω P a * χ R.ω P (b + c)
    have hmid : χ R.ω P (a + (b + c)) - χ R.ω P a * (χ R.ω P b * χ R.ω P c) ≈g
        p1 + (Mχ - χ R.ω P a * (χ R.ω P b * χ R.ω P c)) :=
      ⟨qtel _ _ Mχ.re, qtel _ _ Mχ.im⟩
    exact GaussRat.eqv_trans hmid (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.eqv_symm h1))
  have hp1 : p1.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := χ_add_approx R.unit P hPpos a (b + c)
  have hp2 : p2.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := by
    have hm := normSq_mul (χ R.ω P a) (χ R.ω P (b + c) - χ R.ω P b * χ R.ω P c)
    have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P a) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
    exact QRat.le_of_eqv_left h1 (χ_add_approx R.unit P hPpos b c)
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) (normSq_add_le_two p1 p2)
  have hcomb := QRat.add_le_add
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hp1)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hp2)
  have h48 : QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq + QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq ≤
      QRat.ofNat 8 * (R.ω.pow P - GaussRat.one).normSq := by
    have hnn := GaussRat.normSq_nonneg (R.ω.pow P - GaussRat.one)
    let W := (R.ω.pow P - GaussRat.one).normSq
    have hWd := QRat.den_int_pos W
    change (0 : Int) * (W.den : Int) ≤ W.num * 1 at hnn
    change ((2 * W.num) * ((1 * W.den : Nat) : Int) + (2 * W.num) * ((1 * W.den : Nat) : Int)) * ((1 * W.den : Nat) : Int) ≤
      (8 * W.num) * (((1 * W.den) * (1 * W.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hpos := Int.mul_nonneg (by omega : (0 : Int) ≤ W.num) (Int.mul_nonneg (Int.le_of_lt hWd) (Int.le_of_lt hWd))
    grind
  exact QRat.le_trans htri (QRat.le_trans hcomb h48)

/-- Exact-rational `L²` phase-removal lemma (`drop_small_phase_single`):
    Given unit-bounded `v : Nat → GaussRat`, constant phase `a`, base phase `b : Nat → Nat`,
    and small phase `φ : Nat → Nat` with `distMod P (φ u) ≤ Δ` for all `u < L_sub`:
    `P² * |∑_{u < L_sub} v u * χ(a + b u + φ u)|² ≤
      2 * P² * |∑_{u < L_sub} v u * χ(b u)|² + L_sub² * (2048 * Δ² + 40 * P² / E²)`! -/
private theorem drop_small_phase_single {P E L_sub Δ : Nat} (hP : 128 ≤ P) (R : RatRootOfUnity P E)
    (v : Nat → GaussRat) (hv : ∀ u, u < L_sub → (v u).normSq ≤ QRat.one)
    (a : Nat) (b φ : Nat → Nat) (hφ : ∀ u, u < L_sub → distMod P (φ u) ≤ Δ) :
    let T := gSum (List.range L_sub) (fun u => v u * χ R.ω P (a + b u + φ u))
    let T' := gSum (List.range L_sub) (fun u => v u * χ R.ω P (b u))
    QRat.ofNat (P * P) * T.normSq ≤
      QRat.ofNat (2 * P * P) * T'.normSq +
      QRat.ofNat (2048 * L_sub * L_sub * Δ * Δ) +
      QRat.ofNat (40 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
  dsimp only
  let T := gSum (List.range L_sub) (fun u => v u * χ R.ω P (a + b u + φ u))
  let T' := gSum (List.range L_sub) (fun u => v u * χ R.ω P (b u))
  let cT' := χ R.ω P a * T'
  have hcT'_norm : cT'.normSq ≈q T'.normSq :=
    QRat.eqv_trans (normSq_mul (χ R.ω P a) T')
      (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P a) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
  have hsplit : T ≈g cT' + (T - cT') := by
    have qtel : ∀ x y : QRat, x ≈q y + (x - y) := by
      intro x y; unfold QRat.eqv
      change x.num * ((y.den * (x.den * y.den) : Nat) : Int) =
        (y.num * ((x.den * y.den : Nat) : Int) + (x.num * (y.den : Int) - y.num * (x.den : Int)) * (y.den : Int)) * (x.den : Int)
      simp only [Int.natCast_mul]; grind
    exact ⟨qtel _ _, qtel _ _⟩
  have htri : T.normSq ≤ QRat.ofInt 2 * T'.normSq + QRat.ofInt 2 * (T - cT').normSq :=
    QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit)
      (QRat.le_of_eqv_right (normSq_add_le_two cT' (T - cT'))
        (QRat.eqv_add_congr (QRat.eqv_mul_congr (QRat.eqv_refl _) hcT'_norm) (QRat.eqv_refl _)))
  -- Bound `P² * (T - cT').normSq ≤ L_sub² * (1024 Δ² + 20 P² |ω^P - 1|²)`!
  have hdiff_bd : QRat.ofNat (P * P) * (T - cT').normSq ≤
      QRat.ofNat (1024 * L_sub * L_sub * Δ * Δ) +
      QRat.ofNat (20 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
    have hcT'_exp : cT' ≈g gSum (List.range L_sub) (fun u => v u * (χ R.ω P a * χ R.ω P (b u))) := by
      have s1 := GaussRat.eqv_symm (gSum_mul_left (List.range L_sub) (χ R.ω P a) (fun u => v u * χ R.ω P (b u)))
      refine GaussRat.eqv_trans s1 (gSum_eqv_congr (List.range L_sub) fun u _ => ?_)
      have a1 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (χ R.ω P a) (v u) (χ R.ω P (b u)))
      have a2 := GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv (χ R.ω P a) (v u)) (GaussRat.eqv_refl (χ R.ω P (b u)))
      exact GaussRat.eqv_trans a1 (GaussRat.eqv_trans a2 (GaussRat.mul_assoc_eqv (v u) (χ R.ω P a) (χ R.ω P (b u))))
    have hsub : T - cT' ≈g gSum (List.range L_sub) (fun u =>
        v u * (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u))) := by
      have s1 := GaussRat.eqv_sub_congr (GaussRat.eqv_refl T) hcT'_exp
      have s2 := GaussRat.eqv_symm (gSum_sub (List.range L_sub)
        (fun u => v u * χ R.ω P (a + b u + φ u))
        (fun u => v u * (χ R.ω P a * χ R.ω P (b u))))
      have s3 := gSum_eqv_congr (List.range L_sub) fun u _ =>
        GaussRat.eqv_symm (GaussRat.mul_sub_eqv (v u) (χ R.ω P (a + b u + φ u)) (χ R.ω P a * χ R.ω P (b u)))
      exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
    have hcs := normSq_gSum_le_rSum (List.range L_sub) (fun u =>
      v u * (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u)))
    rw [List.length_range] at hcs
    have hpt : ∀ u ∈ List.range L_sub,
        QRat.ofNat (P * P) * (v u * (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u))).normSq ≤
        QRat.ofNat (1024 * Δ * Δ) + QRat.ofNat (20 * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      intro u hu
      have huL := List.mem_range.mp hu
      -- Split `χ(a + b u + φ u) - χ(a) χ(b u) = (χ(a + b u + φ u) - χ(a) (χ(b u) χ(φ u))) + (χ(a) χ(b u)) * (χ(φ u) - 1)`!
      let e1 := χ R.ω P (a + b u + φ u) - χ R.ω P a * (χ R.ω P (b u) * χ R.ω P (φ u))
      let e2 := (χ R.ω P a * χ R.ω P (b u)) * (χ R.ω P (φ u) - GaussRat.one)
      have hsp_u : χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u) ≈g e1 + e2 := by
        have h1 := GaussRat.mul_sub_eqv (χ R.ω P a * χ R.ω P (b u)) (χ R.ω P (φ u)) GaussRat.one
        have h2 := GaussRat.eqv_sub_congr (GaussRat.mul_assoc_eqv (χ R.ω P a) (χ R.ω P (b u)) (χ R.ω P (φ u)))
          (GaussRat.mul_one_eqv (χ R.ω P a * χ R.ω P (b u)))
        have he2 : e2 ≈g χ R.ω P a * (χ R.ω P (b u) * χ R.ω P (φ u)) - χ R.ω P a * χ R.ω P (b u) :=
          GaussRat.eqv_trans h1 h2
        have qtel : ∀ x y m : QRat, x - y ≈q (x - m) + (m - y) := by
          intro x y m; unfold QRat.eqv
          change (x.num * (y.den : Int) - y.num * (x.den : Int)) * (((x.den * m.den) * (m.den * y.den) : Nat) : Int) =
            ((x.num * (m.den : Int) - m.num * (x.den : Int)) * ((m.den * y.den : Nat) : Int) +
             (m.num * (y.den : Int) - y.num * (m.den : Int)) * ((x.den * m.den : Nat) : Int)) * ((x.den * y.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        let Mχ := χ R.ω P a * (χ R.ω P (b u) * χ R.ω P (φ u))
        have hmid : χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u) ≈g
            e1 + (Mχ - χ R.ω P a * χ R.ω P (b u)) := ⟨qtel _ _ Mχ.re, qtel _ _ Mχ.im⟩
        exact GaussRat.eqv_trans hmid (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.eqv_symm he2))
      have he1 : e1.normSq ≤ QRat.ofNat 8 * (R.ω.pow P - GaussRat.one).normSq := χ_add3_approx (by omega) R a (b u) (φ u)
      have he2_eq : e2.normSq ≈q (χ R.ω P (φ u) - GaussRat.one).normSq := by
        have hm1 := normSq_mul (χ R.ω P a * χ R.ω P (b u)) (χ R.ω P (φ u) - GaussRat.one)
        have hm2 := QRat.eqv_trans (normSq_mul (χ R.ω P a) (χ R.ω P (b u)))
          (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P a) (χ_normSq R.unit P (b u))) (by decide : QRat.one * QRat.one ≈q QRat.one))
        exact QRat.eqv_trans hm1 (QRat.eqv_trans (QRat.eqv_mul_congr hm2 (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
      have htri_u := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp_u) (normSq_add_le_two e1 e2)
      have hdrop_v : (v u * (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u))).normSq ≤
          (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u)).normSq := by
        have hm := normSq_mul (v u) (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u))
        have h1 := QRat.mul_le_mul_of_nonneg_right (hv u huL) (GaussRat.normSq_nonneg (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u)))
        exact QRat.le_of_eqv_left hm (QRat.le_of_eqv_right h1 (QRat.one_mul_eqv _))
      have hP2_mul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) (QRat.le_trans hdrop_v htri_u)
      have hχφ := χ_sub_one_normSq_le hP R (hφ u huL)
      have hP2_e1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 * P * P)) he1
      have hP2_e2 := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2)
        (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (P * P))) he2_eq) hχφ)
      have hre_lhs : QRat.ofNat (P * P) * (QRat.ofInt 2 * e1.normSq + QRat.ofInt 2 * e2.normSq) ≈q
          QRat.ofNat (2 * P * P) * e1.normSq + QRat.ofInt 2 * (QRat.ofNat (P * P) * e2.normSq) := by
        have s1 := QRat.mul_add_eqv (QRat.ofNat (P * P)) (QRat.ofInt 2 * e1.normSq) (QRat.ofInt 2 * e2.normSq)
        have s2 : QRat.ofNat (P * P) * (QRat.ofInt 2 * e1.normSq) ≈q QRat.ofNat (2 * P * P) * e1.normSq := by
          unfold QRat.eqv QRat.ofNat QRat.ofInt; let W := e1.normSq
          change (((P * P : Nat) : Int) * (2 * W.num)) * ((1 * W.den : Nat) : Int) =
            (((2 * P * P : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have s3 : QRat.ofNat (P * P) * (QRat.ofInt 2 * e2.normSq) ≈q QRat.ofInt 2 * (QRat.ofNat (P * P) * e2.normSq) := by
          unfold QRat.eqv QRat.ofNat QRat.ofInt; let W := e2.normSq
          change (((P * P : Nat) : Int) * (2 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
            (2 * (((P * P : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans s1 (QRat.eqv_add_congr s2 s3)
      have hcomb := QRat.le_trans (QRat.le_of_eqv_right hP2_mul hre_lhs) (QRat.add_le_add hP2_e1 hP2_e2)
      have hre_rhs : QRat.ofNat (2 * P * P) * (QRat.ofNat 8 * (R.ω.pow P - GaussRat.one).normSq) +
          QRat.ofInt 2 * (QRat.ofNat (512 * Δ * Δ) + QRat.ofNat (2 * P * P) * (R.ω.pow P - GaussRat.one).normSq) ≈q
          QRat.ofNat (1024 * Δ * Δ) + QRat.ofNat (20 * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
        unfold QRat.eqv QRat.ofNat QRat.ofInt; let W := (R.ω.pow P - GaussRat.one).normSq
        change ((((2 * P * P : Nat) : Int) * (8 * W.num)) * ((1 * (1 * (1 * W.den)) : Nat) : Int) +
            (2 * (((512 * Δ * Δ : Nat) : Int) * ((1 * W.den : Nat) : Int) + (((2 * P * P : Nat) : Int) * W.num) * 1)) *
            ((1 * (1 * W.den) : Nat) : Int)) * ((1 * (1 * W.den) : Nat) : Int) =
          (((1024 * Δ * Δ : Nat) : Int) * ((1 * W.den : Nat) : Int) + (((20 * P * P : Nat) : Int) * W.num) * 1) *
            (((1 * (1 * W.den)) * (1 * (1 * (1 * W.den))) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right hcomb hre_rhs
    have hsum := rSum_le_of_le_const (List.range L_sub) hpt
    rw [List.length_range] at hsum
    have hpull := rSum_mul_left (List.range L_sub) (QRat.ofNat (P * P))
      (fun u => (v u * (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u))).normSq)
    have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P))
      (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsub) hcs)
    have h2 : QRat.ofNat (P * P) * (QRat.ofNat L_sub * rSum (List.range L_sub) (fun u =>
        (v u * (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u))).normSq)) ≈q
        QRat.ofNat L_sub * (QRat.ofNat (P * P) * rSum (List.range L_sub) (fun u =>
        (v u * (χ R.ω P (a + b u + φ u) - χ R.ω P a * χ R.ω P (b u))).normSq)) := by
      exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _)) (QRat.mul_assoc_eqv _ _ _))
    have h3 := QRat.le_trans (QRat.le_of_eqv_right h1 h2)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L_sub) (QRat.le_of_eqv_left (QRat.eqv_symm hpull) hsum))
    have hre_fin : QRat.ofNat L_sub * (QRat.ofNat L_sub * (QRat.ofNat (1024 * Δ * Δ) +
          QRat.ofNat (20 * P * P) * (R.ω.pow P - GaussRat.one).normSq)) ≈q
        QRat.ofNat (1024 * L_sub * L_sub * Δ * Δ) +
          QRat.ofNat (20 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change ((L_sub : Int) * ((L_sub : Int) * (((1024 * Δ * Δ : Nat) : Int) * ((1 * W.den : Nat) : Int) +
          (((20 * P * P : Nat) : Int) * W.num) * 1))) * ((1 * (1 * W.den) : Nat) : Int) =
        (((1024 * L_sub * L_sub * Δ * Δ : Nat) : Int) * ((1 * W.den : Nat) : Int) +
          (((20 * L_sub * L_sub * P * P : Nat) : Int) * W.num) * 1) * ((1 * (1 * (1 * (1 * W.den))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right h3 hre_fin
  have hmul_tri := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) htri
  have hre_tri : QRat.ofNat (P * P) * (QRat.ofInt 2 * T'.normSq + QRat.ofInt 2 * (T - cT').normSq) ≈q
      QRat.ofNat (2 * P * P) * T'.normSq + QRat.ofInt 2 * (QRat.ofNat (P * P) * (T - cT').normSq) := by
    have s1 := QRat.mul_add_eqv (QRat.ofNat (P * P)) (QRat.ofInt 2 * T'.normSq) (QRat.ofInt 2 * (T - cT').normSq)
    have s2 : QRat.ofNat (P * P) * (QRat.ofInt 2 * T'.normSq) ≈q QRat.ofNat (2 * P * P) * T'.normSq := by
      unfold QRat.eqv QRat.ofNat QRat.ofInt; let W := T'.normSq
      change (((P * P : Nat) : Int) * (2 * W.num)) * ((1 * W.den : Nat) : Int) =
        (((2 * P * P : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have s3 : QRat.ofNat (P * P) * (QRat.ofInt 2 * (T - cT').normSq) ≈q
        QRat.ofInt 2 * (QRat.ofNat (P * P) * (T - cT').normSq) := by
      unfold QRat.eqv QRat.ofNat QRat.ofInt; let W := (T - cT').normSq
      change (((P * P : Nat) : Int) * (2 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
        (2 * (((P * P : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans s1 (QRat.eqv_add_congr s2 s3)
  have hcomb := QRat.le_trans (QRat.le_of_eqv_right hmul_tri hre_tri)
    (QRat.add_le_add (QRat.le_refl _) (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hdiff_bd))
  have hre_fin : QRat.ofNat (2 * P * P) * T'.normSq + QRat.ofInt 2 * (QRat.ofNat (1024 * L_sub * L_sub * Δ * Δ) +
        QRat.ofNat (20 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq) ≈q
      QRat.ofNat (2 * P * P) * T'.normSq + QRat.ofNat (2048 * L_sub * L_sub * Δ * Δ) +
        QRat.ofNat (40 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
    have s1 : QRat.ofInt 2 * (QRat.ofNat (1024 * L_sub * L_sub * Δ * Δ) +
          QRat.ofNat (20 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq) ≈q
        QRat.ofNat (2048 * L_sub * L_sub * Δ * Δ) +
          QRat.ofNat (40 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      unfold QRat.eqv QRat.ofInt QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change (2 * (((1024 * L_sub * L_sub * Δ * Δ : Nat) : Int) * ((1 * W.den : Nat) : Int) +
          (((20 * L_sub * L_sub * P * P : Nat) : Int) * W.num) * 1)) * ((1 * (1 * W.den) : Nat) : Int) =
        (((2048 * L_sub * L_sub * Δ * Δ : Nat) : Int) * ((1 * W.den : Nat) : Int) +
          (((40 * L_sub * L_sub * P * P : Nat) : Int) * W.num) * 1) * ((1 * (1 * (1 * W.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) s1) (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
  exact QRat.le_of_eqv_right hcomb hre_fin

/-- Exact `distMod P (x * k) ≤ k * distMod P x`. -/
private theorem distMod_mul_le {P : Nat} (hP : 0 < P) (x k : Nat) :
    distMod P (x * k) ≤ k * distMod P x := by
  induction k with
  | zero => simp [distMod_zero]
  | succ m ih =>
    have h1 : x * (m + 1) = x * m + x := by grind
    rw [h1]
    have h2 := distMod_addMod_le hP (x * m) x
    unfold addMod at h2; rw [distMod_mod] at h2
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Reusable `L²` algebra reduction: if `L_in * P ≤ K * ∑_{q ∈ F} |S_q|²` (`|F| * L_in ≤ P`)
    and each `|S_q|² ≤ 2 * |S_q'| * ∑_{r ∈ S_q'} |T_{q, r}|² + 2 * (M_step * L_sub)²`
    with `|S_q'| * L_sub ≤ L_in` and `4 * K * M_step * L_sub ≤ L_in`, then
    `L_sub * P ≤ (4 * K) * ∑_{q ∈ F} ∑_{r ∈ S_q'} |T_{q, r}|²`! -/
private theorem l2_partition_reduce {α : Type} {P L_in L_sub M_step K : Nat}
    (hLin : 1 ≤ L_in) (_hLsub : 1 ≤ L_sub) (hK : 1 ≤ K)
    (hrem_ok : 4 * K * M_step * L_sub ≤ L_in)
    (F : List α) (hF_le : F.length * L_in ≤ P)
    (lhs_v : α → QRat) (rhs_v : α → QRat) (cnt : α → Nat)
    (hcnt_le : ∀ q ∈ F, cnt q * L_sub ≤ L_in)
    (hrhs_nn : ∀ q ∈ F, QRat.zero ≤ rhs_v q)
    (hstart : QRat.ofNat (L_in * P) ≤ QRat.ofNat K * rSum F lhs_v)
    (hstep : ∀ q ∈ F, lhs_v q ≤ QRat.ofNat (2 * cnt q) * rhs_v q + QRat.ofNat (2 * (M_step * L_sub) * (M_step * L_sub))) :
    QRat.ofNat (L_sub * P) ≤ QRat.ofNat (4 * K) * rSum F rhs_v := by
  -- Multiply each `hstep q` by `L_sub` and replace `cnt q * L_sub ≤ L_in`!
  have hmul_q : ∀ q ∈ F, QRat.ofNat L_sub * lhs_v q ≤
      QRat.ofNat (2 * L_in) * rhs_v q + QRat.ofNat (2 * L_sub * (M_step * L_sub) * (M_step * L_sub)) := by
    intro q hq
    have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L_sub) (hstep q hq)
    have h2 : QRat.ofNat L_sub * (QRat.ofNat (2 * cnt q) * rhs_v q + QRat.ofNat (2 * (M_step * L_sub) * (M_step * L_sub))) ≈q
        QRat.ofNat (2 * (cnt q * L_sub)) * rhs_v q + QRat.ofNat (2 * L_sub * (M_step * L_sub) * (M_step * L_sub)) := by
      have s1 := QRat.mul_add_eqv (QRat.ofNat L_sub) (QRat.ofNat (2 * cnt q) * rhs_v q) (QRat.ofNat (2 * (M_step * L_sub) * (M_step * L_sub)))
      have s2 : QRat.ofNat L_sub * (QRat.ofNat (2 * cnt q) * rhs_v q) ≈q QRat.ofNat (2 * (cnt q * L_sub)) * rhs_v q := by
        unfold QRat.eqv QRat.ofNat; let R := rhs_v q
        change ((L_sub : Int) * (((2 * cnt q : Nat) : Int) * R.num)) * ((1 * R.den : Nat) : Int) =
          (((2 * (cnt q * L_sub) : Nat) : Int) * R.num) * ((1 * (1 * R.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have s3 : QRat.ofNat L_sub * QRat.ofNat (2 * (M_step * L_sub) * (M_step * L_sub)) ≈q
          QRat.ofNat (2 * L_sub * (M_step * L_sub) * (M_step * L_sub)) := by
        unfold QRat.eqv QRat.ofNat
        change ((L_sub : Int) * ((2 * (M_step * L_sub) * (M_step * L_sub) : Nat) : Int)) * 1 =
          ((2 * L_sub * (M_step * L_sub) * (M_step * L_sub) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans s1 (QRat.eqv_add_congr s2 s3)
    have hcnt_q : QRat.ofNat (2 * (cnt q * L_sub)) ≤ QRat.ofNat (2 * L_in) := by
      unfold QRat.ofNat; change ((2 * (cnt q * L_sub) : Nat) : Int) * 1 ≤ ((2 * L_in : Nat) : Int) * 1
      have := Nat.mul_le_mul_left 2 (hcnt_le q hq); omega
    exact QRat.le_trans (QRat.le_of_eqv_right h1 h2)
      (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_right hcnt_q (hrhs_nn q hq)) (QRat.le_refl _))
  have hsum := rSum_le_rSum F hmul_q
  have hL_pull := rSum_mul_left F (QRat.ofNat L_sub) lhs_v
  have hR_add := rSum_add F (fun q => QRat.ofNat (2 * L_in) * rhs_v q)
    (fun _ => QRat.ofNat (2 * L_sub * (M_step * L_sub) * (M_step * L_sub)))
  have hR_p1 := rSum_mul_left F (QRat.ofNat (2 * L_in)) rhs_v
  have hR_p2 := rSum_const F (QRat.ofNat (2 * L_sub * (M_step * L_sub) * (M_step * L_sub)))
  have hcomb1 := QRat.le_of_eqv_left (QRat.eqv_symm hL_pull)
    (QRat.le_of_eqv_right hsum (QRat.eqv_trans hR_add (QRat.eqv_add_congr hR_p1 hR_p2)))
  have hcomb2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg K) hcomb1
  have hstart_mul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L_sub) hstart
  have hchain : QRat.ofNat L_sub * QRat.ofNat (L_in * P) ≤
      QRat.ofNat K * (QRat.ofNat (2 * L_in) * rSum F rhs_v +
        QRat.ofNat F.length * QRat.ofNat (2 * L_sub * (M_step * L_sub) * (M_step * L_sub))) := by
    have hsw : QRat.ofNat L_sub * (QRat.ofNat K * rSum F lhs_v) ≈q QRat.ofNat K * (QRat.ofNat L_sub * rSum F lhs_v) :=
      QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _)) (QRat.mul_assoc_eqv _ _ _))
    exact QRat.le_trans (QRat.le_of_eqv_right hstart_mul hsw) hcomb2
  -- Key integer bound: `4 * K * |F| * L_sub * (M_step * L_sub)² ≤ L_sub * L_in * P`!
  have herr_nat : 4 * K * F.length * L_sub * (M_step * L_sub) * (M_step * L_sub) ≤ L_sub * L_in * P := by
    have hsq : 4 * K * (M_step * L_sub) * (M_step * L_sub) ≤ L_in * L_in := by
      have h1 : M_step * L_sub ≤ L_in := by
        have ha : 1 ≤ 4 * K := by omega
        have hb := Nat.mul_le_mul_right (M_step * L_sub) ha
        have hc : 4 * K * (M_step * L_sub) = 4 * K * M_step * L_sub := by grind
        omega
      have h2 := Nat.mul_le_mul hrem_ok h1; grind
    have h1 := Nat.mul_le_mul_left (F.length * L_sub) hsq
    have h2 : F.length * L_sub * (L_in * L_in) ≤ L_sub * L_in * P := by
      have ha := Nat.mul_le_mul_left (L_sub * L_in) hF_le; grind
    have h3 : 4 * K * F.length * L_sub * (M_step * L_sub) * (M_step * L_sub) =
        F.length * L_sub * (4 * K * (M_step * L_sub) * (M_step * L_sub)) := by grind
    omega
  let R := rSum F rhs_v
  change ((L_sub : Int) * ((L_in * P : Nat) : Int)) * ((1 * ((1 * R.den) * (1 * 1)) : Nat) : Int) ≤
    ((K : Int) * ((((2 * L_in : Nat) : Int) * R.num) * ((1 * 1 : Nat) : Int) +
      ((F.length : Int) * ((2 * L_sub * (M_step * L_sub) * (M_step * L_sub) : Nat) : Int)) * ((1 * R.den : Nat) : Int))) * ((1 * 1 : Nat) : Int) at hchain
  change ((L_sub * P : Nat) : Int) * ((1 * R.den : Nat) : Int) ≤ (((4 * K : Nat) : Int) * R.num) * 1
  have hRd := QRat.den_int_pos R
  have hLin_pos : (0 : Int) < (L_in : Int) := by omega
  have herr_i : (4 * (K : Int) * (F.length : Int) * (L_sub : Int) * ((M_step * L_sub : Nat) : Int) * ((M_step * L_sub : Nat) : Int)) ≤
      (L_sub : Int) * (L_in : Int) * (P : Int) := by
    have := Int.ofNat_le.mpr herr_nat; simp only [Int.natCast_mul] at this ⊢; grind
  simp only [Int.natCast_mul, Int.natCast_one] at hchain herr_i ⊢
  have hm := Int.mul_le_mul_of_nonneg_right herr_i (Int.le_of_lt hRd)
  have hstep_i : (L_in : Int) * (((L_sub : Int) * (P : Int)) * (R.den : Int)) ≤
      (L_in : Int) * ((4 * (K : Int)) * R.num) := by grind
  have hres := Int.le_of_mul_le_mul_left hstep_i hLin_pos; grind

/-- Reusable `L²` phase-drop aggregation over a list `F`:
    If `L_sub * P ≤ K * ∑_{q ∈ F} |T_q|²` (`|F| * L_sub ≤ P`), `P² |T_q|² ≤ 2 P² |T'_q|² + 2048 L_sub² Δ² + 40 L_sub² P² |ω^P - 1|²`,
    `8192 * K * Δ² ≤ P²` (via `128 * K * Δ ≤ P`), and `256 * K ≤ E²`, then
    `L_sub * P ≤ (4 * K) * ∑_{q ∈ F} |T'_q|²`! -/
private theorem l2_phase_drop_reduce {α : Type} {P E L_sub Δ K : Nat}
    (hP : 128 ≤ P) (hE : 1 ≤ E) (_hLsub : 1 ≤ L_sub) (hK : 1 ≤ K)
    (R : RatRootOfUnity P E)
    (hΔ_ok : 128 * K * Δ ≤ P) (hE_ok : 16 * K ≤ E)
    (F : List α) (hF_le : F.length * L_sub ≤ P)
    (lhs_v rhs_v : α → QRat)
    (hstart : QRat.ofNat (L_sub * P) ≤ QRat.ofNat K * rSum F lhs_v)
    (hstep : ∀ q ∈ F, QRat.ofNat (P * P) * lhs_v q ≤
      QRat.ofNat (2 * P * P) * rhs_v q + QRat.ofNat (2048 * L_sub * L_sub * Δ * Δ) +
      QRat.ofNat (40 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq) :
    QRat.ofNat (L_sub * P) ≤ QRat.ofNat (4 * K) * rSum F rhs_v := by
  have hsum := rSum_le_rSum F hstep
  have hL_pull := rSum_mul_left F (QRat.ofNat (P * P)) lhs_v
  have hR_add1 := rSum_add F (fun q => QRat.ofNat (2 * P * P) * rhs_v q + QRat.ofNat (2048 * L_sub * L_sub * Δ * Δ))
    (fun _ => QRat.ofNat (40 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq)
  have hR_add2 := rSum_add F (fun q => QRat.ofNat (2 * P * P) * rhs_v q)
    (fun _ => QRat.ofNat (2048 * L_sub * L_sub * Δ * Δ))
  have hR_p1 := rSum_mul_left F (QRat.ofNat (2 * P * P)) rhs_v
  have hR_p2 := rSum_const F (QRat.ofNat (2048 * L_sub * L_sub * Δ * Δ))
  have hR_p3 := rSum_const F (QRat.ofNat (40 * L_sub * L_sub * P * P) * (R.ω.pow P - GaussRat.one).normSq)
  have hcomb1 := QRat.le_of_eqv_left (QRat.eqv_symm hL_pull)
    (QRat.le_of_eqv_right hsum (QRat.eqv_trans hR_add1 (QRat.eqv_add_congr (QRat.eqv_trans hR_add2 (QRat.eqv_add_congr hR_p1 hR_p2)) hR_p3)))
  -- Bound the `ω^P - 1` term using `E² |ω^P - 1|² ≤ 1` and `256 * K ≤ E²`!
  have hW_le : QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq ≤ QRat.one := R.pow_P_close
  have hmul_E2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (K * (E * E))) hcomb1
  have hstart_mul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P * (E * E))) hstart
  -- Note `K * E² * (|F| * 2048 L_sub² Δ² + |F| * 40 L_sub² P² W) ≤ (1/2) * L_sub * P³ * E²`!
  have herr1 : 4 * K * F.length * (2048 * L_sub * L_sub * Δ * Δ) ≤ L_sub * P * (P * P) := by
    have hsq : 8192 * K * Δ * Δ ≤ P * P := by
      have h1 := Nat.mul_le_mul hΔ_ok hΔ_ok
      have h2 : 8192 * K * Δ * Δ ≤ (128 * K * Δ) * (128 * K * Δ) := by
        have hK2 : K ≤ K * K := Nat.le_mul_of_pos_right K hK
        have ha := Nat.mul_le_mul (by decide : 8192 ≤ 128 * 128) hK2
        have hb := Nat.mul_le_mul_right (Δ * Δ) ha; grind
      exact Nat.le_trans h2 h1
    have h1 := Nat.mul_le_mul hF_le hsq
    have h2 := Nat.mul_le_mul_left L_sub h1
    have h3 : 4 * K * F.length * (2048 * L_sub * L_sub * Δ * Δ) = L_sub * (F.length * L_sub * (8192 * K * Δ * Δ)) := by grind
    have h4 : L_sub * (P * (P * P)) = L_sub * P * (P * P) := by grind
    omega
  have herr2 : 4 * K * F.length * (40 * L_sub * L_sub * P * P) ≤ L_sub * P * (P * P) * (E * E) := by
    have hE2 : 160 * K ≤ E * E := by
      have h1 := Nat.mul_le_mul hE_ok hE_ok
      have hK2 : K ≤ K * K := Nat.le_mul_of_pos_right K hK
      have h2 := Nat.mul_le_mul (by decide : 160 ≤ 16 * 16) hK2; grind
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hF_le hE2) (Nat.le_refl (L_sub * (P * P)))
    have h2 : 4 * K * F.length * (40 * L_sub * L_sub * P * P) = (F.length * L_sub * (160 * K)) * (L_sub * (P * P)) := by grind
    have h3 : (P * (E * E)) * (L_sub * (P * P)) = L_sub * P * (P * P) * (E * E) := by grind
    omega
  -- Reduce to exact `Int` inequality and cancel `P * P * (E * E) > 0`!
  let L := rSum F lhs_v; let RS := rSum F rhs_v; let W := (R.ω.pow P - GaussRat.one).normSq
  have hW_nn : (0 : Int) ≤ W.num := by
    have h := GaussRat.normSq_nonneg (R.ω.pow P - GaussRat.one); change (0 : Int) * (W.den : Int) ≤ W.num * 1 at h; omega
  have hLd := QRat.den_int_pos L; have hRd := QRat.den_int_pos RS; have hWd := QRat.den_int_pos W
  have hP2E2_pos : (0 : Int) < ((P * P : Nat) : Int) * ((E * E : Nat) : Int) :=
    Int.mul_pos (by have : 0 < P * P := Nat.mul_pos (by omega) (by omega); omega)
                (by have : 0 < E * E := Nat.mul_pos hE hE; omega)
  change ((L_sub * P : Nat) : Int) * ((1 * L.den : Nat) : Int) ≤ ((K : Int) * L.num) * 1 at hstart
  change (((P * P : Nat) : Int) * L.num) * ((((1 * RS.den) * 1) * (1 * (1 * W.den)) : Nat) : Int) ≤
    ((((((2 * P * P : Nat) : Int) * RS.num) * 1 + ((F.length : Int) * ((2048 * L_sub * L_sub * Δ * Δ : Nat) : Int)) * ((1 * RS.den : Nat) : Int)) *
      ((1 * (1 * W.den) : Nat) : Int) +
      ((F.length : Int) * (((40 * L_sub * L_sub * P * P : Nat) : Int) * W.num)) * (((1 * RS.den) * 1 : Nat) : Int)) * ((1 * L.den : Nat) : Int)) at hcomb1
  change (((E * E : Nat) : Int) * W.num) * 1 ≤ 1 * ((1 * W.den : Nat) : Int) at hW_le
  change ((L_sub * P : Nat) : Int) * ((1 * RS.den : Nat) : Int) ≤ (((4 * K : Nat) : Int) * RS.num) * 1
  simp only [Int.natCast_mul, Int.natCast_one] at hstart hcomb1 hW_le ⊢
  have hE2_nn : (0 : Int) ≤ (E : Int) * (E : Int) := Int.mul_nonneg (Int.natCast_nonneg E) (Int.natCast_nonneg E)
  have hP2_nn : (0 : Int) ≤ (P : Int) * (P : Int) := Int.mul_nonneg (Int.natCast_nonneg P) (Int.natCast_nonneg P)
  have hK_nn : (0 : Int) ≤ (K : Int) := Int.natCast_nonneg K
  have h1 := Int.mul_le_mul_of_nonneg_left hstart (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (Int.mul_nonneg hP2_nn hE2_nn)) (Int.mul_nonneg (Int.le_of_lt hRd) (Int.le_of_lt hWd)))
  have h2 := Int.mul_le_mul_of_nonneg_left hcomb1 (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (Int.mul_nonneg hK_nn hE2_nn))
  have h3 := Int.mul_le_mul_of_nonneg_left hW_le (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (Int.mul_nonneg hK_nn (Int.natCast_nonneg F.length)))
    (Int.mul_nonneg (Int.natCast_nonneg (40 * L_sub * L_sub * P * P)) (Int.mul_nonneg (Int.le_of_lt hRd) (Int.le_of_lt hLd))))
  have he1 : (4 * (K : Int) * (F.length : Int) * (2048 * (L_sub : Int) * (L_sub : Int) * (Δ : Int) * (Δ : Int))) ≤
      (L_sub : Int) * (P : Int) * ((P : Int) * (P : Int)) := by
    have := Int.ofNat_le.mpr herr1; simp only [Int.natCast_mul] at this; grind
  have he2 : (4 * (K : Int) * (F.length : Int) * (40 * (L_sub : Int) * (L_sub : Int) * (P : Int) * (P : Int))) ≤
      (L_sub : Int) * (P : Int) * ((P : Int) * (P : Int)) * ((E : Int) * (E : Int)) := by
    have := Int.ofNat_le.mpr herr2; simp only [Int.natCast_mul] at this; grind
  have hm1 := Int.mul_le_mul_of_nonneg_right he1 (Int.mul_nonneg hE2_nn (Int.mul_nonneg (Int.le_of_lt hRd) (Int.mul_nonneg (Int.le_of_lt hWd) (Int.le_of_lt hLd))))
  have hm2 := Int.mul_le_mul_of_nonneg_right he2 (Int.mul_nonneg (Int.le_of_lt hRd) (Int.mul_nonneg (Int.le_of_lt hWd) (Int.le_of_lt hLd)))
  have hstep_i : (((P * P : Nat) : Int) * ((E * E : Nat) : Int)) * ((((L_sub : Int) * (P : Int)) * (RS.den : Int)) * ((W.den : Int) * (L.den : Int))) ≤
      (((P * P : Nat) : Int) * ((E * E : Nat) : Int)) * (((4 * (K : Int)) * RS.num) * ((W.den : Int) * (L.den : Int))) := by
    simp only [Int.natCast_mul] at h3 ⊢; grind
  have hc1 := Int.le_of_mul_le_mul_left hstep_i hP2E2_pos
  have hc2 := Int.le_of_mul_le_mul_right hc1 (Int.mul_pos hWd hLd); grind

/-! ### Section 3: Stages A, B, C — From Local Quadratic Correlation to Integer AP Density Increment -/

/-- A progression block `(start, step)` on `[0, P)` with `L` points `start + u * step < P`. -/
structure ProgBlock where
  start : Nat
  step : Nat
  freq : Nat
  deriving DecidableEq

/-- All raw indices in `[0, P)` covered by a list of `ProgBlock`s of uniform length `L`. -/
def blocksPoints (L : Nat) (F : List ProgBlock) : List Nat :=
  F.flatMap (fun b => (List.range L).map (fun u => b.start + u * b.step))

/-- **Stage A (`quad_corr_to_linear_blocks`):**
    Removes the global quadratic phase `c_neg` via `heilbronn_quadratic_recurrence` + `partition_interval_ap`
    + `drop_small_phase_single`, producing pairwise-disjoint linear-phase blocks `ℱ₁` of length `L₁`
    with uniform step `d₁` (`1 ≤ d₁ ≤ M₂`)! -/
private theorem quad_corr_to_linear_blocks {P E L L₁ K₂ M₂ K_q c_neg : Nat}
    (hP : 128 ≤ P) (hE : 1 ≤ E) (hL : 1 ≤ L) (hL₁ : 1 ≤ L₁) (hKq : 1 ≤ K_q)
    (hK₂ : 2 ≤ K₂) (hM₂ : 2 ^ 64 * K₂ ^ 8 ≤ M₂)
    (hrem_A : 4 * K_q * M₂ * L₁ ≤ L) (hphase_A : 512 * K_q * (L₁ * L₁) ≤ K₂)
    (hE_A : 64 * K_q ≤ E)
    (R : RatRootOfUnity P E)
    (g : Nat → QRat) (hg : ∀ t, qAbs (g t) ≤ QRat.one)
    (β : Nat → Nat)
    (hQ : QRat.ofNat (L * P) ≤ QRat.ofNat K_q *
      rSum (List.range (P / L)) (fun j =>
        (gSum (List.range L) (fun u =>
          ofReal g (j * L + u) * χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))).normSq)) :
    ∃ (d₁ : Nat) (F₁ : List ProgBlock),
      1 ≤ d₁ ∧ d₁ ≤ M₂ ∧
      (blocksPoints L₁ F₁).Nodup ∧
      (∀ x ∈ blocksPoints L₁ F₁, x < P) ∧
      (∀ b ∈ F₁, b.step = d₁) ∧
      F₁.length * L₁ ≤ P ∧
      P - F₁.length * L₁ ≤ L + (P / L) * (d₁ * L₁) ∧
      QRat.ofNat (L₁ * P) ≤ QRat.ofNat (16 * K_q) *
        rSum F₁ (fun b => (gSum (List.range L₁) (fun u => ofReal g (b.start + u * d₁) * χ R.ω P (b.freq * u))).normSq) := by
  have hPpos : 0 < P := by omega
  obtain ⟨d₁, hd₁_1, hd₁_M₂, hheil⟩ := heilbronn_quadratic_recurrence (by omega : 3 ≤ P) c_neg hK₂ hM₂
  let M := P / L
  have hML : M * L ≤ P := Nat.div_mul_le_self P L
  let S := apStarts L d₁ L₁
  have hS_le : S.length * L₁ ≤ L := apStarts_mul_le hd₁_1 hL₁
  let F₁ : List ProgBlock :=
    (List.range M).flatMap (fun j =>
      S.map (fun s =>
        let s₀ := j * L + s
        ⟨s₀, d₁, (2 * c_neg * s₀ * d₁ + β j * d₁) % P⟩))
  have hF₁_len : F₁.length = M * S.length := by
    dsimp only [F₁]
    have h := length_flatMap_const (List.range M)
      (fun j => S.map (fun s => (⟨j * L + s, d₁, (2 * c_neg * (j * L + s) * d₁ + β j * d₁) % P⟩ : ProgBlock)))
      S.length (fun j _ => List.length_map ..)
    rwa [List.length_range] at h
  have hF₁_le : F₁.length * L₁ ≤ P := by
    rw [hF₁_len, Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left M hS_le) hML
  have hF₁_step : ∀ b ∈ F₁, b.step = d₁ := by
    intro b hb; dsimp only [F₁] at hb
    rw [List.mem_flatMap] at hb; obtain ⟨_, _, hm⟩ := hb
    rw [List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; rfl
  -- Prove `blocksPoints L₁ F₁` is `Nodup`, bounded `< P`, and covers all but `≤ L + M * (d₁ * L₁)` points of `[0, P)`!
  have hpts_eq : blocksPoints L₁ F₁ = (List.range M).flatMap (fun j => (apPoints L d₁ L₁).map (fun x => j * L + x)) := by
    unfold blocksPoints F₁ apPoints apBlock
    have aux_m : ∀ (l : List Nat),
        (l.flatMap (fun j => S.map (fun s => (⟨j * L + s, d₁, (2 * c_neg * (j * L + s) * d₁ + β j * d₁) % P⟩ : ProgBlock)))).flatMap
          (fun b => (List.range L₁).map (fun u => b.start + u * b.step)) =
        l.flatMap (fun j => (S.flatMap (fun s => (List.range L₁).map (fun u => s + u * d₁))).map (fun x => j * L + x)) := by
      intro l; induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.flatMap_cons, List.flatMap_append, ih]
        congr 1
        have aux_s : ∀ (ls : List Nat),
            (ls.map (fun s => (⟨j * L + s, d₁, (2 * c_neg * (j * L + s) * d₁ + β j * d₁) % P⟩ : ProgBlock))).flatMap
              (fun b => (List.range L₁).map (fun u => b.start + u * b.step)) =
            (ls.flatMap (fun s => (List.range L₁).map (fun u => s + u * d₁))).map (fun x => j * L + x) := by
          intro ls; induction ls with
          | nil => simp
          | cons s ss ihs =>
            simp only [List.map_cons, List.flatMap_cons, List.map_append, ihs]
            congr 1; simp only [List.map_map]; apply List.map_congr_left
            intro u _; simp [Nat.add_assoc]
        exact aux_s S
    exact aux_m (List.range M)
  have hpts_nd : (blocksPoints L₁ F₁).Nodup := by
    rw [hpts_eq]
    apply list_nodup_flatMap List.nodup_range
    · intro j _
      exact (apPoints_nodup hd₁_1 hL₁).map (f := fun x => j * L + x) (fun _ _ hne heq => hne (by omega))
    · intro j₁ hj₁ j₂ hj₂ hne x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      obtain ⟨x₁, hx₁p, rfl⟩ := hx₁
      obtain ⟨x₂, hx₂p, heq⟩ := hx₂
      have hx₁L := ((apPoints_mem_iff hd₁_1 hL₁).mp hx₁p).1
      have hx₂L := ((apPoints_mem_iff hd₁_1 hL₁).mp hx₂p).1
      have hdiv1 : (j₁ * L + x₁) / L = j₁ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hx₁L, Nat.zero_add]
      have hdiv2 : (j₂ * L + x₂) / L = j₂ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hx₂L, Nat.zero_add]
      exact hne (by rw [← hdiv1, ← heq, hdiv2])
  have hpts_lt : ∀ x ∈ blocksPoints L₁ F₁, x < P := by
    rw [hpts_eq]; intro x hx
    rw [List.mem_flatMap] at hx; obtain ⟨j, hj, hm⟩ := hx
    rw [List.mem_range] at hj; rw [List.mem_map] at hm; obtain ⟨y, hy, rfl⟩ := hm
    have hyL := ((apPoints_mem_iff hd₁_1 hL₁).mp hy).1
    have hj1 : (j + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hj1; omega
  have hcov_gap : P - F₁.length * L₁ ≤ L + M * (d₁ * L₁) := by
    have hrem_P : P - M * L < L := by
      dsimp only [M]; have hd := Nat.div_add_mod P L; have hm := Nat.mod_lt P hL; rw [Nat.mul_comm] at hd; omega
    have hperm_len := (range_perm_apPoints_append_apRem (N_len := L) hd₁_1 hL₁).length_eq
    rw [List.length_range, List.length_append, apPoints_length_eq] at hperm_len
    have hrem_L : L - S.length * L₁ ≤ d₁ * L₁ := by
      dsimp only [S]; have h := apRem_length_le (N_len := L) hd₁_1 hL₁; omega
    have hM_gap : M * L - M * (S.length * L₁) ≤ M * (d₁ * L₁) := by
      rw [← Nat.mul_sub_left_distrib]; exact Nat.mul_le_mul_left M hrem_L
    rw [hF₁_len, Nat.mul_assoc]; omega
  -- Step A1: Apply `partition_interval_ap` + `l2_partition_reduce` on each `j < M`!
  have hg_ns : ∀ t, (ofReal g t).normSq ≤ QRat.one := fun t => by
    have hsq := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv (g t)))
      (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) (hg t)) (by decide : QRat.one * QRat.one ≈q QRat.one))
    have hof : (ofReal g t).normSq ≈q g t * g t := by
      unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let a := g t
      change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
        (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hof hsq
  let blkSum : Nat → Nat → GaussRat := fun j s =>
    gSum (List.range L₁) (fun u =>
      ofReal g (j * L + (s + u * d₁)) *
        χ R.ω P (c_neg * ((j * L + (s + u * d₁)) * (j * L + (s + u * d₁))) + β j * (j * L + (s + u * d₁))))
  have hpart_j : ∀ j ∈ List.range M,
      (gSum (List.range L) (fun u =>
        ofReal g (j * L + u) * χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))).normSq ≤
      QRat.ofNat (2 * S.length) * rSum S (fun s => (blkSum j s).normSq) +
      QRat.ofNat (2 * (M₂ * L₁) * (M₂ * L₁)) := by
    intro j _
    have hp := partition_interval_ap (N_len := L) hd₁_1 hL₁
      (fun u => ofReal g (j * L + u) * χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))
      (fun u _ => by
        have hm := normSq_mul (ofReal g (j * L + u)) (χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))
        have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P _)) (QRat.mul_one_eqv _))
        exact QRat.le_of_eqv_left h1 (hg_ns _))
    have hM2_le : QRat.ofNat (2 * (d₁ * L₁) * (d₁ * L₁)) ≤ QRat.ofNat (2 * (M₂ * L₁) * (M₂ * L₁)) := by
      unfold QRat.ofNat
      change ((2 * (d₁ * L₁) * (d₁ * L₁) : Nat) : Int) * 1 ≤ ((2 * (M₂ * L₁) * (M₂ * L₁) : Nat) : Int) * 1
      have h1 := Nat.mul_le_mul_right L₁ hd₁_M₂
      have h2 := Nat.mul_le_mul h1 h1
      have h3 := Nat.mul_le_mul_left 2 h2; grind
    exact QRat.le_trans hp (QRat.add_le_add (QRat.le_refl _) hM2_le)
  have hpart_tot := l2_partition_reduce hL hL₁ hKq hrem_A (List.range M) (by rw [List.length_range]; exact hML)
    (fun j => (gSum (List.range L) (fun u =>
      ofReal g (j * L + u) * χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))).normSq)
    (fun j => rSum S (fun s => (blkSum j s).normSq))
    (fun _ => S.length)
    (fun _ _ => hS_le)
    (fun j _ => rSum_nonneg S fun _ _ => GaussRat.normSq_nonneg _)
    hQ hpart_j
  -- Re-express `rSum (List.range M) (fun j => rSum S (fun s => (blkSum j s).normSq))` over `F₁`!
  -- Wait: attach `β_j` into the block, OR notice we just apply `drop_small_phase_single` directly on `(j, s)` pairs!
  let pairsJS : List (Nat × Nat) := (List.range M).flatMap (fun j => S.map (fun s => (j, s)))
  have hpairs_len : pairsJS.length = M * S.length := by
    dsimp only [pairsJS]
    have h := length_flatMap_const (List.range M) (fun j => S.map (fun s => (j, s))) S.length (fun _ _ => List.length_map ..)
    rwa [List.length_range] at h
  have hpairs_eq : rSum (List.range M) (fun j => rSum S (fun s => (blkSum j s).normSq)) ≈q
      rSum pairsJS (fun js => (blkSum js.1 js.2).normSq) := by
    dsimp only [pairsJS]
    exact QRat.eqv_symm (QRat.eqv_trans (rSum_flatMap (List.range M) (fun j => S.map (fun s => (j, s))) (fun js => (blkSum js.1 js.2).normSq))
      (rSum_eqv_congr (List.range M) fun j _ => by rw [rSum_map]; exact QRat.eqv_refl _))
  -- Step A2: Drop quadratic phase `(c_neg * d₁²) * u²` on every `(j, s) ∈ pairsJS`!
  let Δ_A := L₁ * L₁ * distMod P (c_neg * d₁ * d₁)
  have hΔ_A_ok : 128 * (4 * K_q) * Δ_A ≤ P := by
    have h1 : 128 * (4 * K_q) * Δ_A = (512 * K_q * (L₁ * L₁)) * distMod P (c_neg * d₁ * d₁) := by dsimp only [Δ_A]; grind
    rw [h1]; exact Nat.le_trans (Nat.mul_le_mul_right _ hphase_A) hheil
  let linSum : Nat × Nat → GaussRat := fun js =>
    let s₀ := js.1 * L + js.2
    gSum (List.range L₁) (fun u =>
      ofReal g (s₀ + u * d₁) * χ R.ω P (((2 * c_neg * s₀ * d₁ + β js.1 * d₁) % P) * u))
  have hdrop_js : ∀ js ∈ pairsJS,
      QRat.ofNat (P * P) * (blkSum js.1 js.2).normSq ≤
      QRat.ofNat (2 * P * P) * (linSum js).normSq +
      QRat.ofNat (2048 * L₁ * L₁ * Δ_A * Δ_A) +
      QRat.ofNat (40 * L₁ * L₁ * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
    intro js _
    let j := js.1; let s := js.2; let s₀ := j * L + s
    let a₀ := c_neg * (s₀ * s₀) + β j * s₀
    let b_f : Nat → Nat := fun u => ((2 * c_neg * s₀ * d₁ + β j * d₁) % P) * u
    let φ_f : Nat → Nat := fun u => (c_neg * d₁ * d₁) * (u * u)
    have hblk_eq : blkSum j s = gSum (List.range L₁) (fun u => ofReal g (s₀ + u * d₁) * χ R.ω P (a₀ + b_f u + φ_f u)) := by
      dsimp only [blkSum]
      have harg : ∀ u : Nat,
          ofReal g (j * L + (s + u * d₁)) *
            χ R.ω P (c_neg * ((j * L + (s + u * d₁)) * (j * L + (s + u * d₁))) + β j * (j * L + (s + u * d₁))) =
          ofReal g (s₀ + u * d₁) * χ R.ω P (a₀ + b_f u + φ_f u) := by
        intro u
        have hs0 : j * L + (s + u * d₁) = s₀ + u * d₁ := by dsimp only [s₀]; omega
        rw [hs0]; congr 1
        unfold χ; congr 1
        have hexp : c_neg * ((s₀ + u * d₁) * (s₀ + u * d₁)) + β j * (s₀ + u * d₁) =
            a₀ + (2 * c_neg * s₀ * d₁ + β j * d₁) * u + φ_f u := by
          dsimp only [a₀, φ_f]; grind
        rw [hexp]
        dsimp only [b_f]
        calc (a₀ + (2 * c_neg * s₀ * d₁ + β j * d₁) * u + φ_f u) % P
            = (((a₀ + (2 * c_neg * s₀ * d₁ + β j * d₁) * u) % P) + φ_f u) % P := (Nat.mod_add_mod ..).symm
          _ = (((a₀ + (2 * c_neg * s₀ * d₁ + β j * d₁) % P * u) % P) + φ_f u) % P := by
              congr 2; rw [Nat.add_mod a₀, ← Nat.mod_mul_mod, ← Nat.add_mod a₀]
          _ = (a₀ + (2 * c_neg * s₀ * d₁ + β j * d₁) % P * u + φ_f u) % P := Nat.mod_add_mod ..
      have hgen : ∀ l : List Nat, gSum l (fun u => ofReal g (j * L + (s + u * d₁)) *
            χ R.ω P (c_neg * ((j * L + (s + u * d₁)) * (j * L + (s + u * d₁))) + β j * (j * L + (s + u * d₁)))) =
          gSum l (fun u => ofReal g (s₀ + u * d₁) * χ R.ω P (a₀ + b_f u + φ_f u)) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => simp only [gSum, harg x, ih]
      exact hgen (List.range L₁)
    rw [hblk_eq]
    have hφ_bd : ∀ u, u < L₁ → distMod P (φ_f u) ≤ Δ_A := fun u hu => by
      have h1 := distMod_mul_le hPpos (c_neg * d₁ * d₁) (u * u)
      have h2 : u * u ≤ L₁ * L₁ := Nat.mul_le_mul (Nat.le_of_lt hu) (Nat.le_of_lt hu)
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
    exact drop_small_phase_single hP R (fun u => ofReal g (s₀ + u * d₁)) (fun u _ => hg_ns _) a₀ b_f φ_f hφ_bd
  have hdrop_tot := l2_phase_drop_reduce hP hE hL₁ (by omega : 1 ≤ 4 * K_q) R hΔ_A_ok (by omega)
    pairsJS (by rw [hpairs_len, Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left M hS_le) hML)
    (fun js => (blkSum js.1 js.2).normSq) (fun js => (linSum js).normSq)
    (QRat.le_of_eqv_right hpart_tot (QRat.eqv_mul_congr (QRat.eqv_refl _) hpairs_eq)) hdrop_js
  have hsum_F₁ : rSum pairsJS (fun js => (linSum js).normSq) =
      rSum F₁ (fun b => (gSum (List.range L₁) (fun u => ofReal g (b.start + u * d₁) * χ R.ω P (b.freq * u))).normSq) := by
    have hF₁_map : F₁ = pairsJS.map (fun js =>
        ⟨js.1 * L + js.2, d₁, (2 * c_neg * (js.1 * L + js.2) * d₁ + β js.1 * d₁) % P⟩) := by
      dsimp only [F₁, pairsJS]
      have aux : ∀ l : List Nat,
          l.flatMap (fun j => S.map (fun s => (⟨j * L + s, d₁, (2 * c_neg * (j * L + s) * d₁ + β j * d₁) % P⟩ : ProgBlock))) =
          (l.flatMap (fun j => S.map (fun s => (j, s)))).map
            (fun js => ⟨js.1 * L + js.2, d₁, (2 * c_neg * (js.1 * L + js.2) * d₁ + β js.1 * d₁) % P⟩) := by
        intro l; induction l with
        | nil => simp
        | cons j js ih => simp [List.flatMap_cons, List.map_append, List.map_map, ih]
      exact aux (List.range M)
    rw [hF₁_map, rSum_map]
  rw [hsum_F₁] at hdrop_tot
  have h16 : 4 * (4 * K_q) = 16 * K_q := by grind
  rw [h16] at hdrop_tot
  exact ⟨d₁, F₁, hd₁_1, hd₁_M₂, hpts_nd, hpts_lt, hF₁_step, hF₁_le, hcov_gap, hdrop_tot⟩

/-- **Stage B (`linear_blocks_to_real_blocks`):**
    Kills the per-block linear phase `b.freq` on EVERY `b ∈ F₁` via `dirichlet_1d_mod` +
    `partition_interval_ap` + `drop_small_phase_single`, producing pairwise-disjoint REAL (`QRat`)
    progression blocks `F₂` of length `L₂` with `b.step = d₁ * d₂` (`1 ≤ d₂ ≤ M₁`)! -/
private theorem linear_blocks_to_real_blocks {P E L₁ L₂ M₁ M₂ K_A : Nat}
    (hP : 128 ≤ P) (hE : 1 ≤ E) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hM₁ : 1 ≤ M₁) (hKA : 1 ≤ K_A)
    (hrem_B : 4 * K_A * M₁ * L₂ ≤ L₁) (hphase_B : 512 * K_A * L₂ ≤ M₁) (hE_B : 64 * K_A ≤ E)
    (R : RatRootOfUnity P E)
    (g : Nat → QRat) (hg : ∀ t, qAbs (g t) ≤ QRat.one)
    (d₁ : Nat) (hd₁_1 : 1 ≤ d₁) (_hd₁_M₂ : d₁ ≤ M₂)
    (F₁ : List ProgBlock)
    (hF₁_nd : (blocksPoints L₁ F₁).Nodup)
    (hF₁_lt : ∀ x ∈ blocksPoints L₁ F₁, x < P)
    (hF₁_step : ∀ b ∈ F₁, b.step = d₁)
    (hF₁_le : F₁.length * L₁ ≤ P)
    (hL₁_lb : QRat.ofNat (L₁ * P) ≤ QRat.ofNat K_A *
      rSum F₁ (fun b => (gSum (List.range L₁) (fun u => ofReal g (b.start + u * d₁) * χ R.ω P (b.freq * u))).normSq)) :
    ∃ (F₂ : List ProgBlock),
      (blocksPoints L₂ F₂).Nodup ∧
      (∀ x ∈ blocksPoints L₂ F₂, x < P) ∧
      (∀ b ∈ F₂, ∃ d₂, 1 ≤ d₂ ∧ d₂ ≤ M₁ ∧ b.step = d₁ * d₂) ∧
      F₂.length * L₂ ≤ F₁.length * L₁ ∧
      F₁.length * L₁ - F₂.length * L₂ ≤ F₁.length * (M₁ * L₂) ∧
      QRat.ofNat (L₂ * P) ≤ QRat.ofNat (16 * K_A) *
        rSum F₂ (fun b =>
          rSum (List.range L₂) (fun t => g (b.start + t * b.step)) *
          rSum (List.range L₂) (fun t => g (b.start + t * b.step))) := by
  have hPpos : 0 < P := by omega
  -- Choose `d₂(γ)` deterministically via `Classical.choose` on `dirichlet_1d_mod`, then abstract as opaque `d₂_of`!
  have hd₂_ex : ∃ d₂_of : Nat → Nat, ∀ γ, 1 ≤ d₂_of γ ∧ d₂_of γ ≤ M₁ ∧ M₁ * distMod P (γ * d₂_of γ) ≤ P :=
    ⟨fun γ => (dirichlet_1d_mod hPpos γ hM₁).choose, fun γ => (dirichlet_1d_mod hPpos γ hM₁).choose_spec⟩
  obtain ⟨d₂_of, hd₂_spec⟩ := hd₂_ex
  let subBlocks : ProgBlock → List ProgBlock := fun b =>
    let d₂ := d₂_of b.freq
    (apStarts L₁ d₂ L₂).map (fun u₀ => ⟨b.start + u₀ * d₁, d₁ * d₂, b.freq⟩)
  let F₂ : List ProgBlock := F₁.flatMap subBlocks
  -- Show `blocksPoints L₂ F₂` is a `Nodup` sublist/subset of `blocksPoints L₁ F₁`!
  have hsub_pts_nd : ∀ b ∈ F₁, (blocksPoints L₂ (subBlocks b)).Nodup := by
    intro b _
    let d₂ := d₂_of b.freq
    have hd₂ := hd₂_spec b.freq
    have hrew : blocksPoints L₂ (subBlocks b) = (apPoints L₁ d₂ L₂).map (fun x => b.start + x * d₁) := by
      unfold blocksPoints subBlocks apPoints apBlock
      have aux : ∀ ls : List Nat,
          (ls.map (fun u₀ => (⟨b.start + u₀ * d₁, d₁ * d₂, b.freq⟩ : ProgBlock))).flatMap
            (fun q => (List.range L₂).map (fun t => q.start + t * q.step)) =
          (ls.flatMap (fun u₀ => (List.range L₂).map (fun t => u₀ + t * d₂))).map (fun x => b.start + x * d₁) := by
        intro ls; induction ls with
        | nil => simp
        | cons u₀ us ih =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
          congr 1; simp only [List.map_map]; apply List.map_congr_left
          intro t _; simp; grind
      exact aux (apStarts L₁ d₂ L₂)
    rw [hrew]
    exact (apPoints_nodup hd₂.1 hL₂).map (f := fun x => b.start + x * d₁)
      (fun x₁ x₂ hne heq => hne (Nat.eq_of_mul_eq_mul_right hd₁_1 (by omega)))
  have hsub_pts_in : ∀ b ∈ F₁, ∀ x ∈ blocksPoints L₂ (subBlocks b), x ∈ (List.range L₁).map (fun u => b.start + u * b.step) := by
    intro b hb x hx
    rw [hF₁_step b hb]
    let d₂ := d₂_of b.freq
    have hd₂ := hd₂_spec b.freq
    have hrew : blocksPoints L₂ (subBlocks b) = (apPoints L₁ d₂ L₂).map (fun y => b.start + y * d₁) := by
      unfold blocksPoints subBlocks apPoints apBlock
      have aux : ∀ ls : List Nat,
          (ls.map (fun u₀ => (⟨b.start + u₀ * d₁, d₁ * d₂, b.freq⟩ : ProgBlock))).flatMap
            (fun q => (List.range L₂).map (fun t => q.start + t * q.step)) =
          (ls.flatMap (fun u₀ => (List.range L₂).map (fun t => u₀ + t * d₂))).map (fun y => b.start + y * d₁) := by
        intro ls; induction ls with
        | nil => simp
        | cons u₀ us ih =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
          congr 1; simp only [List.map_map]; apply List.map_congr_left
          intro t _; simp; grind
      exact aux (apStarts L₁ d₂ L₂)
    rw [hrew, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact List.mem_map.mpr ⟨y, List.mem_range.mpr ((apPoints_mem_iff hd₂.1 hL₂).mp hy).1, rfl⟩
  -- Since `blocksPoints L₁ F₁` is `Nodup`, distinct `b₁ ≠ b₂` in `F₁` have disjoint `(List.range L₁).map (b.start + · * b.step)`!
  have hF₁_nd_blocks : F₁.Nodup := by
    have hgen : ∀ l : List ProgBlock, (l.flatMap (fun b => (List.range L₁).map (fun u => b.start + u * b.step))).Nodup →
        (∀ b ∈ l, b.step = d₁) → l.Nodup := by
      intro l; induction l with
      | nil => intros; simp
      | cons a as ih =>
        intro hnd hst
        simp only [List.flatMap_cons, List.nodup_append] at hnd
        refine List.nodup_cons.mpr ⟨fun ha_mem => ?_, ih hnd.2.1 (fun b hb => hst b (by simp [hb]))⟩
        have h0_in : a.start ∈ (List.range L₁).map (fun u => a.start + u * a.step) :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr hL₁, by simp⟩
        have h0_in2 : a.start ∈ as.flatMap (fun b => (List.range L₁).map (fun u => b.start + u * b.step)) :=
          List.mem_flatMap.mpr ⟨a, ha_mem, h0_in⟩
        exact hnd.2.2 a.start h0_in a.start h0_in2 rfl
    exact hgen F₁ hF₁_nd hF₁_step
  have hF₁_disj : ∀ b₁ ∈ F₁, ∀ b₂ ∈ F₁, b₁ ≠ b₂ →
      ∀ x ∈ (List.range L₁).map (fun u => b₁.start + u * b₁.step),
        x ∉ (List.range L₁).map (fun u => b₂.start + u * b₂.step) := by
    have hgen : ∀ l : List ProgBlock, (l.flatMap (fun b => (List.range L₁).map (fun u => b.start + u * b.step))).Nodup →
        ∀ b₁ ∈ l, ∀ b₂ ∈ l, b₁ ≠ b₂ →
          ∀ x ∈ (List.range L₁).map (fun u => b₁.start + u * b₁.step),
            x ∉ (List.range L₁).map (fun u => b₂.start + u * b₂.step) := by
      intro l; induction l with
      | nil => intro _ _ h; simp at h
      | cons a as ih =>
        intro hnd b₁ hb₁ b₂ hb₂ hne x hx₁ hx₂
        simp only [List.flatMap_cons, List.nodup_append] at hnd
        simp only [List.mem_cons] at hb₁ hb₂
        rcases hb₁ with rfl | hb₁' <;> rcases hb₂ with rfl | hb₂'
        · exact hne rfl
        · exact hnd.2.2 x hx₁ x (List.mem_flatMap.mpr ⟨b₂, hb₂', hx₂⟩) rfl
        · exact hnd.2.2 x hx₂ x (List.mem_flatMap.mpr ⟨b₁, hb₁', hx₁⟩) rfl
        · exact ih hnd.2.1 b₁ hb₁' b₂ hb₂' hne x hx₁ hx₂
    exact hgen F₁ hF₁_nd
  have hF₂_pts_eq : blocksPoints L₂ F₂ = F₁.flatMap (fun b => blocksPoints L₂ (subBlocks b)) := by
    unfold blocksPoints F₂
    have aux : ∀ l : List ProgBlock,
        (l.flatMap subBlocks).flatMap (fun q => (List.range L₂).map (fun t => q.start + t * q.step)) =
        l.flatMap (fun b => (subBlocks b).flatMap (fun q => (List.range L₂).map (fun t => q.start + t * q.step))) := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    exact aux F₁
  have hF₂_nd : (blocksPoints L₂ F₂).Nodup := by
    rw [hF₂_pts_eq]
    apply list_nodup_flatMap hF₁_nd_blocks hsub_pts_nd
    intro b₁ hb₁ b₂ hb₂ hne x hx₁ hx₂
    exact hF₁_disj b₁ hb₁ b₂ hb₂ hne x (hsub_pts_in b₁ hb₁ x hx₁) (hsub_pts_in b₂ hb₂ x hx₂)
  have hF₂_lt : ∀ x ∈ blocksPoints L₂ F₂, x < P := by
    rw [hF₂_pts_eq]; intro x hx
    rw [List.mem_flatMap] at hx; obtain ⟨b, hb, hxb⟩ := hx
    exact hF₁_lt x (List.mem_flatMap.mpr ⟨b, hb, hsub_pts_in b hb x hxb⟩)
  have hF₂_step : ∀ q ∈ F₂, ∃ d₂, 1 ≤ d₂ ∧ d₂ ≤ M₁ ∧ q.step = d₁ * d₂ := by
    intro q hq; dsimp only [F₂] at hq
    rw [List.mem_flatMap] at hq; obtain ⟨b, _, hqb⟩ := hq
    dsimp only [subBlocks] at hqb; rw [List.mem_map] at hqb; obtain ⟨_, _, rfl⟩ := hqb
    exact ⟨d₂_of b.freq, (hd₂_spec b.freq).1, (hd₂_spec b.freq).2.1, rfl⟩
  have hF₂_cov : F₂.length * L₂ ≤ F₁.length * L₁ ∧ F₁.length * L₁ - F₂.length * L₂ ≤ F₁.length * (M₁ * L₂) := by
    have haux : ∀ l : List ProgBlock,
        (l.flatMap subBlocks).length * L₂ ≤ l.length * L₁ ∧
        l.length * L₁ - (l.flatMap subBlocks).length * L₂ ≤ l.length * (M₁ * L₂) := by
      intro l; induction l with
      | nil => simp
      | cons b bs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hd₂ := hd₂_spec b.freq
        have hlen_b : (subBlocks b).length = (apStarts L₁ (d₂_of b.freq) L₂).length := List.length_map ..
        have hle_b : (subBlocks b).length * L₂ ≤ L₁ := by rw [hlen_b]; exact apStarts_mul_le hd₂.1 hL₂
        have hgap_b : L₁ - (subBlocks b).length * L₂ ≤ M₁ * L₂ := by
          have hp := (range_perm_apPoints_append_apRem (N_len := L₁) hd₂.1 hL₂).length_eq
          rw [List.length_range, List.length_append, apPoints_length_eq] at hp
          have hr := apRem_length_le (N_len := L₁) hd₂.1 hL₂
          have hM := Nat.mul_le_mul_right L₂ hd₂.2.1
          rw [hlen_b]; omega
        omega
    exact haux F₁
  -- Step B1: Apply `partition_interval_ap` + `l2_partition_reduce` on each `b ∈ F₁`!
  have hg_ns : ∀ t, (ofReal g t).normSq ≤ QRat.one := fun t => by
    have hsq := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv (g t)))
      (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) (hg t)) (by decide : QRat.one * QRat.one ≈q QRat.one))
    have hof : (ofReal g t).normSq ≈q g t * g t := by
      unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let a := g t
      change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
        (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hof hsq
  let subSum : ProgBlock → Nat → GaussRat := fun b u₀ =>
    let d₂ := d₂_of b.freq
    gSum (List.range L₂) (fun t =>
      ofReal g (b.start + (u₀ + t * d₂) * d₁) * χ R.ω P (b.freq * (u₀ + t * d₂)))
  have hpart_b : ∀ b ∈ F₁,
      (gSum (List.range L₁) (fun u => ofReal g (b.start + u * d₁) * χ R.ω P (b.freq * u))).normSq ≤
      QRat.ofNat (2 * (apStarts L₁ (d₂_of b.freq) L₂).length) *
        rSum (apStarts L₁ (d₂_of b.freq) L₂) (fun u₀ => (subSum b u₀).normSq) +
      QRat.ofNat (2 * (M₁ * L₂) * (M₁ * L₂)) := by
    intro b _
    have hd₂ := hd₂_spec b.freq
    have hp := partition_interval_ap (N_len := L₁) hd₂.1 hL₂
      (fun u => ofReal g (b.start + u * d₁) * χ R.ω P (b.freq * u))
      (fun u _ => by
        have hm := normSq_mul (ofReal g (b.start + u * d₁)) (χ R.ω P (b.freq * u))
        have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P _)) (QRat.mul_one_eqv _))
        exact QRat.le_of_eqv_left h1 (hg_ns _))
    have hM1_le : QRat.ofNat (2 * (d₂_of b.freq * L₂) * (d₂_of b.freq * L₂)) ≤ QRat.ofNat (2 * (M₁ * L₂) * (M₁ * L₂)) := by
      unfold QRat.ofNat
      change ((2 * (d₂_of b.freq * L₂) * (d₂_of b.freq * L₂) : Nat) : Int) * 1 ≤ ((2 * (M₁ * L₂) * (M₁ * L₂) : Nat) : Int) * 1
      have h1 := Nat.mul_le_mul_right L₂ hd₂.2.1
      have h2 := Nat.mul_le_mul h1 h1
      have h3 := Nat.mul_le_mul_left 2 h2; grind
    exact QRat.le_trans hp (QRat.add_le_add (QRat.le_refl _) hM1_le)
  have hpart_tot := l2_partition_reduce hL₁ hL₂ hKA hrem_B F₁ hF₁_le
    (fun b => (gSum (List.range L₁) (fun u => ofReal g (b.start + u * d₁) * χ R.ω P (b.freq * u))).normSq)
    (fun b => rSum (apStarts L₁ (d₂_of b.freq) L₂) (fun u₀ => (subSum b u₀).normSq))
    (fun b => (apStarts L₁ (d₂_of b.freq) L₂).length)
    (fun b _ => apStarts_mul_le (hd₂_spec b.freq).1 hL₂)
    (fun b _ => rSum_nonneg _ fun _ _ => GaussRat.normSq_nonneg _)
    hL₁_lb hpart_b
  -- Flatten over `F₂`!
  -- Wait: attach `u₀` via `pairsBU := F₁.flatMap (fun b => (apStarts L₁ (d₂_of b.freq) L₂).map (fun u₀ => (b, u₀)))`!
  let pairsBU : List (ProgBlock × Nat) := F₁.flatMap (fun b => (apStarts L₁ (d₂_of b.freq) L₂).map (fun u₀ => (b, u₀)))
  have hpairs_len : pairsBU.length = F₂.length := by
    dsimp only [pairsBU, F₂, subBlocks]
    have aux : ∀ l : List ProgBlock,
        (l.flatMap (fun b => (apStarts L₁ (d₂_of b.freq) L₂).map (fun u₀ => (b, u₀)))).length =
        (l.flatMap (fun b => (apStarts L₁ (d₂_of b.freq) L₂).map (fun u₀ => (⟨b.start + u₀ * d₁, d₁ * d₂_of b.freq, b.freq⟩ : ProgBlock)))).length := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.length_append, List.length_map, ih]
    exact aux F₁
  have hpairs_eq : rSum F₁ (fun b => rSum (apStarts L₁ (d₂_of b.freq) L₂) (fun u₀ => (subSum b u₀).normSq)) ≈q
      rSum pairsBU (fun bu => (subSum bu.1 bu.2).normSq) := by
    have hfl := rSum_flatMap F₁
      (fun b => (apStarts L₁ (d₂_of b.freq) L₂).map (fun u₀ => (b, u₀)))
      (fun bu => (subSum bu.1 bu.2).normSq)
    have hmp : rSum F₁ (fun b => rSum ((apStarts L₁ (d₂_of b.freq) L₂).map (fun u₀ => (b, u₀))) (fun bu => (subSum bu.1 bu.2).normSq)) ≈q
        rSum F₁ (fun b => rSum (apStarts L₁ (d₂_of b.freq) L₂) (fun u₀ => (subSum b u₀).normSq)) :=
      rSum_eqv_congr F₁ fun b _ => by
        have h := rSum_map (apStarts L₁ (d₂_of b.freq) L₂) (fun u₀ => (b, u₀)) (fun bu => (subSum bu.1 bu.2).normSq)
        rw [h]; exact QRat.eqv_refl _
    exact QRat.eqv_symm (QRat.eqv_trans hfl hmp)
  -- Step B2: Drop linear phase `(b.freq * d₂) * t` using `drop_small_phase_single` with `b_f := fun _ => 0`!
  let Δ_B := L₂ * (P / M₁)
  have hΔ_B_ok : 128 * (4 * K_A) * Δ_B ≤ P := by
    have h1 : 128 * (4 * K_A) * Δ_B = (512 * K_A * L₂) * (P / M₁) := by dsimp only [Δ_B]; grind
    rw [h1]; exact Nat.le_trans (Nat.mul_le_mul_right _ hphase_B) (Nat.mul_div_le P M₁)
  let realSum : ProgBlock × Nat → GaussRat := fun bu =>
    gSum (List.range L₂) (fun t => ofReal g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq)) * χ R.ω P 0)
  have hdrop_bu : ∀ bu ∈ pairsBU,
      QRat.ofNat (P * P) * (subSum bu.1 bu.2).normSq ≤
      QRat.ofNat (2 * P * P) * (realSum bu).normSq +
      QRat.ofNat (2048 * L₂ * L₂ * Δ_B * Δ_B) +
      QRat.ofNat (40 * L₂ * L₂ * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
    intro bu _
    let b := bu.1; let u₀ := bu.2; let d₂ := d₂_of b.freq
    have hd₂ := hd₂_spec b.freq
    have hsub_eq : subSum b u₀ =
        gSum (List.range L₂) (fun t =>
          ofReal g (b.start + u₀ * d₁ + t * (d₁ * d₂)) * χ R.ω P (b.freq * u₀ + 0 + (b.freq * d₂) * t)) := by
      dsimp only [subSum]
      have harg : ∀ t : Nat,
          ofReal g (b.start + (u₀ + t * d₂) * d₁) * χ R.ω P (b.freq * (u₀ + t * d₂)) =
          ofReal g (b.start + u₀ * d₁ + t * (d₁ * d₂)) * χ R.ω P (b.freq * u₀ + 0 + (b.freq * d₂) * t) := by
        intro t
        have ha1 : b.start + (u₀ + t * d₂) * d₁ = b.start + u₀ * d₁ + t * (d₁ * d₂) := by grind
        have ha2 : b.freq * (u₀ + t * d₂) = b.freq * u₀ + 0 + (b.freq * d₂) * t := by grind
        rw [ha1, ha2]
      have hgen : ∀ l : List Nat,
          gSum l (fun t => ofReal g (b.start + (u₀ + t * d₂) * d₁) * χ R.ω P (b.freq * (u₀ + t * d₂))) =
          gSum l (fun t => ofReal g (b.start + u₀ * d₁ + t * (d₁ * d₂)) * χ R.ω P (b.freq * u₀ + 0 + (b.freq * d₂) * t)) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => simp only [gSum, harg x, ih]
      exact hgen (List.range L₂)
    rw [hsub_eq]
    have hφ_bd : ∀ t, t < L₂ → distMod P ((b.freq * d₂) * t) ≤ Δ_B := fun t ht => by
      have h1 := distMod_mul_le hPpos (b.freq * d₂) t
      have hdist_le : distMod P (b.freq * d₂) ≤ P / M₁ := by
        have h := hd₂.2.2; rw [Nat.mul_comm] at h; exact (Nat.le_div_iff_mul_le hM₁).mpr h
      exact Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_of_lt ht) hdist_le)
    exact drop_small_phase_single hP R
      (fun t => ofReal g (b.start + u₀ * d₁ + t * (d₁ * d₂))) (fun t _ => hg_ns _)
      (b.freq * u₀) (fun _ => 0) (fun t => (b.freq * d₂) * t) hφ_bd
  have hdrop_tot := l2_phase_drop_reduce hP hE hL₂ (by omega : 1 ≤ 4 * K_A) R hΔ_B_ok (by omega)
    pairsBU (by rw [hpairs_len]; exact Nat.le_trans hF₂_cov.1 hF₁_le)
    (fun bu => (subSum bu.1 bu.2).normSq) (fun bu => (realSum bu).normSq)
    (QRat.le_of_eqv_right hpart_tot (QRat.eqv_mul_congr (QRat.eqv_refl _) hpairs_eq)) hdrop_bu
  -- Convert `realSum bu` (`χ R.ω P 0 = GaussRat.one`) to exact real `rSum` squared on `F₂`!
  have hreal_sq : ∀ bu : ProgBlock × Nat, (realSum bu).normSq ≈q
      rSum (List.range L₂) (fun t => g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))) *
      rSum (List.range L₂) (fun t => g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))) := by
    intro bu
    have hχ0 : χ R.ω P 0 = GaussRat.one := by unfold χ; simp [GaussRat.pow]
    have hg_eq : realSum bu ≈g ⟨rSum (List.range L₂) (fun t => g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))), QRat.zero⟩ := by
      dsimp only [realSum]
      have s1 : realSum bu ≈g gSum (List.range L₂) (fun t => ofReal g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))) :=
        gSum_eqv_congr (List.range L₂) fun t _ => by rw [hχ0]; exact GaussRat.mul_one_eqv _
      have s2 : ∀ l : List Nat, gSum l (fun t => ofReal g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))) ≈g
          ⟨rSum l (fun t => g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))), QRat.zero⟩ := by
        intro l; induction l with
        | nil => exact GaussRat.eqv_refl _
        | cons x xs ih =>
          simp only [gSum, rSum, ofReal]
          exact ⟨QRat.eqv_add_congr (QRat.eqv_refl _) ih.1,
            QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih.2) (QRat.add_zero_eqv _)⟩
      exact GaussRat.eqv_trans s1 (s2 (List.range L₂))
    have hns := GaussRat.normSq_eqv_congr hg_eq
    have hof : (⟨rSum (List.range L₂) (fun t => g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))), QRat.zero⟩ : GaussRat).normSq ≈q
        rSum (List.range L₂) (fun t => g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))) *
        rSum (List.range L₂) (fun t => g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq))) := by
      unfold GaussRat.normSq QRat.zero QRat.eqv
      let a := rSum (List.range L₂) (fun t => g (bu.1.start + bu.2 * d₁ + t * (d₁ * d₂_of bu.1.freq)))
      change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
        (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans hns hof
  have hF₂_map : F₂ = pairsBU.map (fun bu => ⟨bu.1.start + bu.2 * d₁, d₁ * d₂_of bu.1.freq, bu.1.freq⟩) := by
    dsimp only [F₂, pairsBU, subBlocks]
    have aux : ∀ l : List ProgBlock,
        l.flatMap (fun b => (apStarts L₁ (d₂_of b.freq) L₂).map (fun u₀ => (⟨b.start + u₀ * d₁, d₁ * d₂_of b.freq, b.freq⟩ : ProgBlock))) =
        (l.flatMap (fun b => (apStarts L₁ (d₂_of b.freq) L₂).map (fun u₀ => (b, u₀)))).map
          (fun bu => ⟨bu.1.start + bu.2 * d₁, d₁ * d₂_of bu.1.freq, bu.1.freq⟩) := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.map_append, List.map_map, ih]
    exact aux F₁
  have hsum_eq : rSum pairsBU (fun bu => (realSum bu).normSq) ≈q
      rSum F₂ (fun b => rSum (List.range L₂) (fun t => g (b.start + t * b.step)) *
        rSum (List.range L₂) (fun t => g (b.start + t * b.step))) := by
    rw [hF₂_map, rSum_map]; exact rSum_eqv_congr pairsBU fun bu _ => hreal_sq bu
  have hfin := QRat.le_of_eqv_right hdrop_tot (QRat.eqv_mul_congr (QRat.eqv_refl _) hsum_eq)
  have h16 : 4 * (4 * K_A) = 16 * K_A := by grind
  rw [h16] at hfin
  exact ⟨F₂, hF₂_nd, hF₂_lt, hF₂_step, hF₂_cov.1, hF₂_cov.2, hfin⟩

/-- **Stage C (`real_blocks_to_integer_ap_increment`):**
    Unwraps `g(t) = f((t * w₁) % P)` via `dirichlet_1d_mod` + `partition_interval_ap` +
    `L² → L¹` + universal `4 * Δ` collar bound + `rSum_l1_concentration`!
    Returns a genuine integer AP `{a* + u * step* : u < L_out} ⊆ [0, N)` (`1 ≤ step*`)
    with `rSum (List.range L_out) (fun u => f (a* + u * step*)) ≥ L_out / (4 * K_C)`! -/
private theorem real_blocks_to_integer_ap_increment
    {N P L₂ L_out M₀ M₁ M₂ K_B w₁ d₁ : Nat}
    (hP_prime : IsPrimeNat P) (hP_gt : 4 * N < P) (hN : 32 ≤ N)
    (hL₂ : 1 ≤ L₂) (hLout : 1 ≤ L_out) (hM₀ : 1 ≤ M₀) (hKB : 1 ≤ K_B)
    (hw₁_1 : 1 ≤ w₁) (hw₁_lt : w₁ < P)
    (hd₁_1 : 1 ≤ d₁) (hd₁_M₂ : d₁ ≤ M₂)
    (hM₀_ltP : M₀ < P) (hM₁_ltP : M₁ < P) (hM₂_ltP : M₂ < P)
    (hrem_C : 4 * K_B * M₀ * L_out ≤ L₂)
    (hcollar_ok : 64 * (4 * K_B) * L_out ≤ M₀)
    (f : Nat → QRat)
    (hf_bd : ∀ x, x < P → qAbs (f x) ≤ QRat.one)
    (hf_ext : ∀ x, N ≤ x → x < P → f x ≈q QRat.zero)
    (hf_mean : rSum (List.range P) f ≈q QRat.zero)
    (F₂ : List ProgBlock)
    (hF₂_nd : (blocksPoints L₂ F₂).Nodup)
    (hF₂_lt : ∀ x ∈ blocksPoints L₂ F₂, x < P)
    (hF₂_step : ∀ b ∈ F₂, ∃ d₂, 1 ≤ d₂ ∧ d₂ ≤ M₁ ∧ b.step = d₁ * d₂)
    (hF₂_le : F₂.length * L₂ ≤ P)
    (hU_ok : (P - F₂.length * L₂) + F₂.length * (M₀ * L_out) ≤ P / (16 * K_B))
    (hL₂_lb : QRat.ofNat (L₂ * P) ≤ QRat.ofNat K_B *
      rSum F₂ (fun b =>
        rSum (List.range L₂) (fun t => f (((b.start + t * b.step) * w₁) % P)) *
        rSum (List.range L₂) (fun t => f (((b.start + t * b.step) * w₁) % P)))) :
    let K_C := 4 * K_B
    ∃ (a_star step_star : Nat),
      1 ≤ step_star ∧ a_star + (L_out - 1) * step_star < N ∧
      QRat.ofNat L_out ≤ QRat.ofNat (4 * K_C) *
        rSum (List.range L_out) (fun u => f (a_star + u * step_star)) := by
  dsimp only
  have hPpos : 0 < P := by omega
  let K_C := 4 * K_B
  -- For each `b ∈ F₂`, pick `r₀ := (dirichlet_1d_mod hPpos ((b.step * w₁) % P) hM₀).choose`!
  let w_eff : ProgBlock → Nat := fun b => (b.step * w₁) % P
  let r₀_of : ProgBlock → Nat := fun b => (dirichlet_1d_mod hPpos (w_eff b) hM₀).choose
  have hr₀_spec : ∀ b, 1 ≤ r₀_of b ∧ r₀_of b ≤ M₀ ∧ M₀ * distMod P (w_eff b * r₀_of b) ≤ P :=
    fun b => (dirichlet_1d_mod hPpos (w_eff b) hM₀).choose_spec
  -- Show `step(b) := distMod P (w_eff b * r₀_of b) ≥ 1` for every `b ∈ F₂` (since `P` is prime)!
  have hstep_pos : ∀ b ∈ F₂, 1 ≤ distMod P (w_eff b * r₀_of b) := by
    intro b hb
    obtain ⟨d₂, hd₂_1, hd₂_M₁, hbstep⟩ := hF₂_step b hb
    have hr₀ := hr₀_spec b
    have hnot0 : (w_eff b * r₀_of b) % P ≠ 0 := by
      intro h0
      rcases prime_mod_mul_eq_zero hP_prime h0 with hw0 | hr0
      · dsimp only [w_eff] at hw0; rw [Nat.mod_mod] at hw0
        rcases prime_mod_mul_eq_zero hP_prime hw0 with hbs0 | hw10
        · rw [hbstep] at hbs0
          rcases prime_mod_mul_eq_zero hP_prime hbs0 with hd10 | hd20
          · rw [Nat.mod_eq_of_lt (by omega)] at hd10; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hd20; omega
        · rw [Nat.mod_eq_of_lt hw₁_lt] at hw10; omega
      · rw [Nat.mod_eq_of_lt (by omega : r₀_of b < P)] at hr0; omega
    unfold distMod
    have hlt := Nat.mod_lt (w_eff b * r₀_of b) hPpos
    omega
  -- Build final forward mod-`P` progressions `(a_Q, step_Q)` for every `b ∈ F₂`, `t₀ ∈ apStarts L₂ (r₀_of b) L_out`!
  -- If `((w_eff b * r₀_of b) % P) ≤ P - ((w_eff b * r₀_of b) % P)`: forward from `((b.start + t₀ * b.step) * w₁) % P`.
  -- Otherwise (`(w_eff b * r₀_of b) % P = P - step`): reverse order so it is STILL forward with `+ u * step`!
  let mkFinal : ProgBlock → Nat → Nat × Nat := fun b t₀ =>
    let q := (w_eff b * r₀_of b) % P
    let st := distMod P (w_eff b * r₀_of b)
    let x0 := ((b.start + t₀ * b.step) * w₁) % P
    if q = st then (x0, st)
    else ((x0 + (L_out - 1) * q) % P, st)
  let subFin : ProgBlock → List (Nat × Nat) := fun b =>
    (apStarts L₂ (r₀_of b) L_out).map (mkFinal b)
  let F₃ : List (Nat × Nat) := F₂.flatMap subFin
  -- Every `Q = (a_Q, st_Q) ∈ F₃` has `a_Q < P`, `1 ≤ st_Q`, `M₀ * st_Q ≤ P`, and its forward point list
  -- `finBlock Q := (List.range L_out).map (fun u => (Q.1 + u * Q.2) % P)` is a permutation of
  -- `rawBlock b t₀ := (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P)`!
  let finBlock : Nat × Nat → List Nat := fun Q => (List.range L_out).map (fun u => (Q.1 + u * Q.2) % P)
  have hmk_perm : ∀ b ∈ F₂, ∀ t₀ : Nat,
      (finBlock (mkFinal b t₀)).Perm
        ((List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P)) := by
    intro b _ t₀
    let q := (w_eff b * r₀_of b) % P
    let st := distMod P (w_eff b * r₀_of b)
    let x0 := ((b.start + t₀ * b.step) * w₁) % P
    have hpt_eq : ∀ u : Nat, ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P = (x0 + u * q) % P := by
      intro u; dsimp only [x0, q, w_eff]
      calc ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P
          = ((b.start + t₀ * b.step) * w₁ + u * ((b.step * w₁) * r₀_of b)) % P := by congr 1; grind
        _ = (((b.start + t₀ * b.step) * w₁) % P + (u * ((b.step * w₁) * r₀_of b)) % P) % P := Nat.add_mod ..
        _ = (((b.start + t₀ * b.step) * w₁) % P + (u * (((b.step * w₁) % P * r₀_of b) % P)) % P) % P := by
            congr 2
            calc (u * ((b.step * w₁) * r₀_of b)) % P
                = (u * (((b.step * w₁) * r₀_of b) % P)) % P := (Nat.mul_mod_mod ..).symm
              _ = (u * (((b.step * w₁) % P * r₀_of b) % P)) % P := by rw [Nat.mod_mul_mod]
        _ = ((((b.start + t₀ * b.step) * w₁) % P) + u * (((b.step * w₁) % P * r₀_of b) % P)) % P := (Nat.add_mod_mod ..)
    have hmap_rew : (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P) =
        (List.range L_out).map (fun u => (x0 + u * q) % P) := by
      apply List.map_congr_left; intro u _; exact hpt_eq u
    rw [hmap_rew]
    dsimp only [finBlock, mkFinal]
    split
    · rename_i hfq
      have hqst_eq : q = st := hfq
      have hrew : (List.range L_out).map (fun u => (x0 + u * st) % P) =
          (List.range L_out).map (fun u => (x0 + u * q) % P) := by
        apply List.map_congr_left; intro u _; rw [hqst_eq]
      rw [hrew]
    · rename_i hfq
      -- Since `st = min q (P - q)` and `q ≠ st`, we have `st = P - q`, so `q + st = P`!
      have hq_lt : q < P := Nat.mod_lt _ hPpos
      have hqst : q + st = P := by
        have hne : q ≠ st := hfq
        dsimp only [st, distMod, q] at hne ⊢
        have : min q (P - q) = P - q := by
          by_cases hle : q ≤ P - q
          · rw [Nat.min_eq_left hle] at hne; exact absurd rfl hne
          · exact Nat.min_eq_right (by omega)
        omega
      -- Reversing `List.range L_out`: `u ↦ L_out - 1 - u` is a permutation of `List.range L_out`!
      have hrev_perm : ((List.range L_out).map (fun u => L_out - 1 - u)).Perm (List.range L_out) := by
        have hnd1 : ((List.range L_out).map (fun u => L_out - 1 - u)).Nodup := by
          have aux : ∀ l : List Nat, l.Nodup → (∀ u ∈ l, u < L_out) → (l.map (fun u => L_out - 1 - u)).Nodup := by
            intro l; induction l with
            | nil => intros; simp
            | cons a as ih =>
              intro hnd hlt
              have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd' (fun y hy => hlt y (by simp [hy]))⟩
              rw [List.mem_map] at hm; obtain ⟨y, hy, heq⟩ := hm
              have ha := hlt a (by simp); have hy' := hlt y (by simp [hy])
              have : a = y := by omega
              subst this; exact hna hy
          exact aux (List.range L_out) List.nodup_range (fun u hu => List.mem_range.mp hu)
        rw [List.perm_ext_iff_of_nodup hnd1 List.nodup_range]
        intro v; simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨u, hu, rfl⟩; omega
        · intro hv; exact ⟨L_out - 1 - v, by omega, by omega⟩
      have hmap_rev := hrev_perm.map (fun u => (x0 + u * q) % P)
      rw [List.map_map] at hmap_rev
      have hfun_eq : (List.range L_out).map (fun u => ((x0 + (L_out - 1) * q) % P + u * st) % P) =
          (List.range L_out).map ((fun u => (x0 + u * q) % P) ∘ (fun u => L_out - 1 - u)) := by
        apply List.map_congr_left; intro u hu; rw [List.mem_range] at hu
        simp only [Function.comp]
        have h1 : ((x0 + (L_out - 1) * q) % P + u * st) % P = (x0 + (L_out - 1 - u) * q + u * (q + st)) % P := by
          rw [Nat.mod_add_mod]; congr 1
          have hsub : L_out - 1 = (L_out - 1 - u) + u := by omega
          have hmul : (L_out - 1) * q = (L_out - 1 - u) * q + u * q := by
            conv => lhs; rw [hsub]
            rw [Nat.add_mul]
          grind
        rw [h1, hqst, Nat.add_mul_mod_self_right]
      rw [hfun_eq]; exact hmap_rev
  -- Prove ALL points of `F₃` (`F₃.flatMap finBlock`) are `Nodup` and `< P` (since `t ↦ (t * w₁) % P` is injective mod `P`!)!
  have hF₃_raw_nd : (F₂.flatMap (fun b => (apStarts L₂ (r₀_of b) L_out).flatMap
      (fun t₀ => (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P)))).Nodup := by
    -- Factor out `x ↦ (x * w₁) % P` from `F₂`'s sub-points inside `blocksPoints L₂ F₂`!
    let rawPts : List Nat := F₂.flatMap (fun b => (apPoints L₂ (r₀_of b) L_out).map (fun t => b.start + t * b.step))
    have hraw_eq : F₂.flatMap (fun b => (apStarts L₂ (r₀_of b) L_out).flatMap
        (fun t₀ => (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P))) =
        rawPts.map (fun x => (x * w₁) % P) := by
      dsimp only [rawPts]; unfold apPoints apBlock
      have aux_b : ∀ l : List ProgBlock,
          l.flatMap (fun b => (apStarts L₂ (r₀_of b) L_out).flatMap
            (fun t₀ => (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P))) =
          (l.flatMap (fun b => ((apStarts L₂ (r₀_of b) L_out).flatMap
            (fun t₀ => (List.range L_out).map (fun u => t₀ + u * r₀_of b))).map (fun t => b.start + t * b.step))).map
            (fun x => (x * w₁) % P) := by
        intro l; induction l with
        | nil => simp
        | cons b bs ih =>
          simp only [List.flatMap_cons, List.map_append, ih]
          congr 1
          have aux_s : ∀ ls : List Nat,
              ls.flatMap (fun t₀ => (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P)) =
              ((ls.flatMap (fun t₀ => (List.range L_out).map (fun u => t₀ + u * r₀_of b))).map (fun t => b.start + t * b.step)).map
                (fun x => (x * w₁) % P) := by
            intro ls; induction ls with
            | nil => simp
            | cons t₀ ts iht =>
              simp only [List.flatMap_cons, List.map_append, iht]
              congr 1; simp only [List.map_map]; rfl
          exact aux_s (apStarts L₂ (r₀_of b) L_out)
      exact aux_b F₂
    have hraw_nd : rawPts.Nodup ∧ ∀ x ∈ rawPts, x < P := by
      have hF₂_nd_b : F₂.Nodup := by
        have hgen : ∀ l : List ProgBlock, (l.flatMap (fun b => (List.range L₂).map (fun t => b.start + t * b.step))).Nodup → l.Nodup := by
          intro l; induction l with
          | nil => intros; simp
          | cons a as ih =>
            intro hnd; simp only [List.flatMap_cons, List.nodup_append] at hnd
            refine List.nodup_cons.mpr ⟨fun ha => ?_, ih hnd.2.1⟩
            have h0 : a.start ∈ (List.range L₂).map (fun t => a.start + t * a.step) :=
              List.mem_map.mpr ⟨0, List.mem_range.mpr hL₂, by simp⟩
            exact hnd.2.2 a.start h0 a.start (List.mem_flatMap.mpr ⟨a, ha, h0⟩) rfl
        exact hgen F₂ hF₂_nd
      have hF₂_disj : ∀ b₁ ∈ F₂, ∀ b₂ ∈ F₂, b₁ ≠ b₂ →
          ∀ x ∈ (List.range L₂).map (fun t => b₁.start + t * b₁.step),
            x ∉ (List.range L₂).map (fun t => b₂.start + t * b₂.step) := by
        have hgen : ∀ l : List ProgBlock, (l.flatMap (fun b => (List.range L₂).map (fun t => b.start + t * b.step))).Nodup →
            ∀ b₁ ∈ l, ∀ b₂ ∈ l, b₁ ≠ b₂ →
              ∀ x ∈ (List.range L₂).map (fun t => b₁.start + t * b₁.step),
                x ∉ (List.range L₂).map (fun t => b₂.start + t * b₂.step) := by
          intro l; induction l with
          | nil => intro _ _ h; simp at h
          | cons a as ih =>
            intro hnd b₁ hb₁ b₂ hb₂ hne x hx₁ hx₂
            simp only [List.flatMap_cons, List.nodup_append] at hnd
            simp only [List.mem_cons] at hb₁ hb₂
            rcases hb₁ with rfl | hb₁' <;> rcases hb₂ with rfl | hb₂'
            · exact hne rfl
            · exact hnd.2.2 x hx₁ x (List.mem_flatMap.mpr ⟨b₂, hb₂', hx₂⟩) rfl
            · exact hnd.2.2 x hx₂ x (List.mem_flatMap.mpr ⟨b₁, hb₁', hx₁⟩) rfl
            · exact ih hnd.2.1 b₁ hb₁' b₂ hb₂' hne x hx₁ hx₂
        exact hgen F₂ hF₂_nd
      have hsub_in : ∀ b ∈ F₂, ∀ x ∈ (apPoints L₂ (r₀_of b) L_out).map (fun t => b.start + t * b.step),
          x ∈ (List.range L₂).map (fun t => b.start + t * b.step) := fun b _ x hx => by
        rw [List.mem_map] at hx; obtain ⟨t, ht, rfl⟩ := hx
        exact List.mem_map.mpr ⟨t, List.mem_range.mpr ((apPoints_mem_iff (hr₀_spec b).1 hLout).mp ht).1, rfl⟩
      constructor
      · dsimp only [rawPts]
        apply list_nodup_flatMap hF₂_nd_b
        · intro b hb
          obtain ⟨d₂, hd₂_1, _, hbstep⟩ := hF₂_step b hb
          have hst_pos : 0 < b.step := by rw [hbstep]; exact Nat.mul_pos hd₁_1 hd₂_1
          exact (apPoints_nodup (hr₀_spec b).1 hLout).map (f := fun t => b.start + t * b.step)
            (fun t₁ t₂ hne heq => hne (Nat.eq_of_mul_eq_mul_right hst_pos (by omega)))
        · intro b₁ hb₁ b₂ hb₂ hne x hx₁ hx₂
          exact hF₂_disj b₁ hb₁ b₂ hb₂ hne x (hsub_in b₁ hb₁ x hx₁) (hsub_in b₂ hb₂ x hx₂)
      · intro x hx; dsimp only [rawPts] at hx
        rw [List.mem_flatMap] at hx; obtain ⟨b, hb, hxb⟩ := hx
        exact hF₂_lt x (List.mem_flatMap.mpr ⟨b, hb, hsub_in b hb x hxb⟩)
    -- `x ↦ (x * w₁) % P` is injective on `[0, P)` because `P` is prime and `1 ≤ w₁ < P`!
    rw [hraw_eq]
    obtain ⟨w₁_inv, _, _, hw₁_inv⟩ := exists_nat_inv_mod_prime hP_prime hw₁_1 hw₁_lt
    have aux_inj : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < P) → (l.map (fun x => (x * w₁) % P)).Nodup := by
      intro l; induction l with
      | nil => intros; simp
      | cons a as ih =>
        intro hnd hlt
        have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd' (fun y hy => hlt y (by simp [hy]))⟩
        rw [List.mem_map] at hm; obtain ⟨y, hy, heq⟩ := hm
        have haP := hlt a (by simp); have hyP := hlt y (by simp [hy])
        have hrec : ∀ z < P, (((z * w₁) % P) * w₁_inv) % P = z := fun z hz => by
          rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod z, hw₁_inv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hz]
        have : y = a := by rw [← hrec y hyP, heq, hrec a haP]
        subst this; exact hna hy
    exact aux_inj rawPts hraw_nd.1 hraw_nd.2
  -- Show `(F₃.flatMap finBlock).Perm (raw-mod-P points)`, hence `(F₃.flatMap finBlock).Nodup`!
  have hF₃_pts_perm : (F₃.flatMap finBlock).Perm
      (F₂.flatMap (fun b => (apStarts L₂ (r₀_of b) L_out).flatMap
        (fun t₀ => (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P)))) := by
    dsimp only [F₃, subFin]
    have aux_b : ∀ l : List ProgBlock, (∀ b ∈ l, b ∈ F₂) →
        ((l.flatMap (fun b => (apStarts L₂ (r₀_of b) L_out).map (mkFinal b))).flatMap finBlock).Perm
          (l.flatMap (fun b => (apStarts L₂ (r₀_of b) L_out).flatMap
            (fun t₀ => (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P)))) := by
      intro l; induction l with
      | nil => intros; simp
      | cons b bs ih =>
        intro hl
        simp only [List.flatMap_cons, List.flatMap_append]
        apply List.Perm.append _ (ih (fun x hx => hl x (by simp [hx])))
        have aux_s : ∀ ls : List Nat,
            ((ls.map (mkFinal b)).flatMap finBlock).Perm
              (ls.flatMap (fun t₀ => (List.range L_out).map (fun u => ((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P))) := by
          intro ls; induction ls with
          | nil => simp
          | cons t₀ ts iht =>
            simp only [List.map_cons, List.flatMap_cons]
            exact List.Perm.append (hmk_perm b (hl b (by simp)) t₀) iht
        exact aux_s (apStarts L₂ (r₀_of b) L_out)
    exact aux_b F₂ (fun _ h => h)
  have hF₃_pts_nd : (F₃.flatMap finBlock).Nodup :=
    (List.Perm.nodup_iff hF₃_pts_perm).mpr hF₃_raw_nd
  have hF₃_pts_lt : ∀ x ∈ F₃.flatMap finBlock, x < P := by
    intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨Q, _, hxQ⟩ := hx
    dsimp only [finBlock] at hxQ; rw [List.mem_map] at hxQ; obtain ⟨_, _, rfl⟩ := hxQ
    exact Nat.mod_lt _ hPpos
  have hF₃_spec : ∀ Q ∈ F₃, Q.1 < P ∧ 1 ≤ Q.2 ∧ M₀ * Q.2 ≤ P := by
    intro Q hQ; dsimp only [F₃, subFin] at hQ
    rw [List.mem_flatMap] at hQ; obtain ⟨b, hb, hm⟩ := hQ
    rw [List.mem_map] at hm; obtain ⟨t₀, _, rfl⟩ := hm
    dsimp only [mkFinal]
    have hst1 := hstep_pos b hb; have hstM := (hr₀_spec b).2.2
    split
    · exact ⟨Nat.mod_lt _ hPpos, hst1, hstM⟩
    · exact ⟨Nat.mod_lt _ hPpos, hst1, hstM⟩
  have hF₃_cov : F₃.length * L_out ≤ F₂.length * L₂ ∧ F₂.length * L₂ - F₃.length * L_out ≤ F₂.length * (M₀ * L_out) := by
    dsimp only [F₃, subFin]
    have aux : ∀ l : List ProgBlock,
        (l.flatMap (fun b => (apStarts L₂ (r₀_of b) L_out).map (mkFinal b))).length * L_out ≤ l.length * L₂ ∧
        l.length * L₂ - (l.flatMap (fun b => (apStarts L₂ (r₀_of b) L_out).map (mkFinal b))).length * L_out ≤ l.length * (M₀ * L_out) := by
      intro l; induction l with
      | nil => simp
      | cons b bs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hr := hr₀_spec b
        have hle := apStarts_mul_le (N_len := L₂) hr.1 hLout
        have hp := (range_perm_apPoints_append_apRem (N_len := L₂) hr.1 hLout).length_eq
        rw [List.length_range, List.length_append, apPoints_length_eq] at hp
        have hrem := apRem_length_le (N_len := L₂) hr.1 hLout
        have hM := Nat.mul_le_mul_right L_out hr.2.1
        omega
    exact aux F₂
  -- Step C1: Apply `partition_interval_ap` (on real `ofReal`!) + `l2_partition_reduce`!
  let vQ : Nat × Nat → QRat := fun Q => rSum (finBlock Q) f
  have hpart_b : ∀ b ∈ F₂,
      rSum (List.range L₂) (fun t => f (((b.start + t * b.step) * w₁) % P)) *
        rSum (List.range L₂) (fun t => f (((b.start + t * b.step) * w₁) % P)) ≤
      QRat.ofNat (2 * (apStarts L₂ (r₀_of b) L_out).length) *
        rSum (subFin b) (fun Q => vQ Q * vQ Q) +
      QRat.ofNat (2 * (M₀ * L_out) * (M₀ * L_out)) := by
    intro b hb
    have hr := hr₀_spec b
    have hre_ns : ∀ (l : List Nat) (h : Nat → QRat),
        (gSum l (fun x => ofReal h x)).normSq ≈q rSum l h * rSum l h := by
      intro l h
      have hs : gSum l (fun x => ofReal h x) ≈g ⟨rSum l h, QRat.zero⟩ := by
        induction l with
        | nil => exact GaussRat.eqv_refl _
        | cons x xs ih =>
          simp only [gSum, rSum, ofReal]
          exact ⟨QRat.eqv_add_congr (QRat.eqv_refl _) ih.1,
            QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih.2) (QRat.add_zero_eqv _)⟩
      have hof : (⟨rSum l h, QRat.zero⟩ : GaussRat).normSq ≈q rSum l h * rSum l h := by
        unfold GaussRat.normSq QRat.zero QRat.eqv; let a := rSum l h
        change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
          (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans (GaussRat.normSq_eqv_congr hs) hof
    have hp := partition_interval_ap (N_len := L₂) hr.1 hLout
      (fun t => ofReal (fun t => f (((b.start + t * b.step) * w₁) % P)) t)
      (fun t _ => by
        let a := f (((b.start + t * b.step) * w₁) % P)
        have hsq : a * a ≤ QRat.one := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv a))
          (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg a) (hf_bd _ (Nat.mod_lt _ hPpos))) (by decide : QRat.one * QRat.one ≈q QRat.one))
        have hof : (ofReal (fun t => f (((b.start + t * b.step) * w₁) % P)) t).normSq ≈q a * a := by
          unfold ofReal GaussRat.normSq QRat.zero QRat.eqv
          change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
            (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv_left hof hsq)
    have hsub_eq : rSum (apStarts L₂ (r₀_of b) L_out) (fun t₀ =>
          (gSum (List.range L_out) (fun u => ofReal (fun t => f (((b.start + t * b.step) * w₁) % P)) (t₀ + u * r₀_of b))).normSq) ≈q
        rSum (subFin b) (fun Q => vQ Q * vQ Q) := by
      dsimp only [subFin]; rw [rSum_map]
      apply rSum_eqv_congr (apStarts L₂ (r₀_of b) L_out); intro t₀ _
      have h1 := hre_ns (List.range L_out) (fun u => f (((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P))
      have h2 : rSum (List.range L_out) (fun u => f (((b.start + (t₀ + u * r₀_of b) * b.step) * w₁) % P)) ≈q vQ (mkFinal b t₀) := by
        dsimp only [vQ]
        have hp_r := rSum_perm_eqv (hmk_perm b hb t₀).symm f
        rwa [rSum_map] at hp_r
      exact QRat.eqv_trans h1 (QRat.eqv_mul_congr h2 h2)
    have hM0_le : QRat.ofNat (2 * (r₀_of b * L_out) * (r₀_of b * L_out)) ≤ QRat.ofNat (2 * (M₀ * L_out) * (M₀ * L_out)) := by
      unfold QRat.ofNat
      change ((2 * (r₀_of b * L_out) * (r₀_of b * L_out) : Nat) : Int) * 1 ≤ ((2 * (M₀ * L_out) * (M₀ * L_out) : Nat) : Int) * 1
      have h1 := Nat.mul_le_mul_right L_out hr.2.1; have h2 := Nat.mul_le_mul h1 h1
      have h3 := Nat.mul_le_mul_left 2 h2; grind
    exact QRat.le_trans
      (QRat.le_of_eqv_left (QRat.eqv_symm (hre_ns (List.range L₂) (fun t => f (((b.start + t * b.step) * w₁) % P)))) hp)
      (QRat.add_le_add (QRat.le_of_eqv_right (QRat.le_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hsub_eq)) hM0_le)
  have hC_l2 := l2_partition_reduce hL₂ hLout hKB hrem_C F₂ hF₂_le
    (fun b => rSum (List.range L₂) (fun t => f (((b.start + t * b.step) * w₁) % P)) *
      rSum (List.range L₂) (fun t => f (((b.start + t * b.step) * w₁) % P)))
    (fun b => rSum (subFin b) (fun Q => vQ Q * vQ Q))
    (fun b => (apStarts L₂ (r₀_of b) L_out).length)
    (fun b _ => apStarts_mul_le (hr₀_spec b).1 hLout)
    (fun b _ => rSum_nonneg _ fun _ _ => QRat.sq_nonneg _)
    hL₂_lb hpart_b
  have hC_l2_F3 : QRat.ofNat (L_out * P) ≤ QRat.ofNat K_C * rSum F₃ (fun Q => vQ Q * vQ Q) :=
    QRat.le_of_eqv_right hC_l2 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_flatMap F₂ subFin _)))
  -- Step C2: `L² → L¹` (zero square roots!): `|vQ Q| ≤ L_out` ⇒ `P ≤ K_C * ∑_{Q ∈ F₃} |vQ Q|`!
  have hvQ_bd : ∀ Q : Nat × Nat, qAbs (vQ Q) ≤ QRat.ofNat L_out := fun Q => by
    have h1 := rSum_qAbs_ge_qAbs_rSum (finBlock Q) f
    have h2 := rSum_le_of_le_const (f := fun x => qAbs (f x)) (M := QRat.one) (finBlock Q) (fun x hx => by
      dsimp only [finBlock] at hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx
      exact hf_bd _ (Nat.mod_lt _ hPpos))
    have hlen : (finBlock Q).length = L_out := by unfold finBlock; rw [List.length_map, List.length_range]
    rw [hlen] at h2
    exact QRat.le_trans h1 (QRat.le_of_eqv_right h2 (QRat.mul_one_eqv _))
  have hC_l1 : QRat.ofNat P ≤ QRat.ofNat K_C * rSum F₃ (fun Q => qAbs (vQ Q)) := by
    have hsq_le : ∀ Q ∈ F₃, vQ Q * vQ Q ≤ QRat.ofNat L_out * qAbs (vQ Q) := fun Q _ =>
      QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv (vQ Q)))
        (QRat.mul_le_mul_of_nonneg_right (hvQ_bd Q) (qAbs_nonneg _))
    have h1 := QRat.le_trans hC_l2_F3 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg K_C)
      (QRat.le_of_eqv_right (rSum_le_rSum F₃ hsq_le) (rSum_mul_left F₃ (QRat.ofNat L_out) _)))
    let S1 := rSum F₃ (fun Q => qAbs (vQ Q))
    change ((L_out * P : Nat) : Int) * ((1 * (1 * S1.den) : Nat) : Int) ≤
      ((K_C : Int) * ((L_out : Int) * S1.num)) * 1 at h1
    change (P : Int) * ((1 * S1.den : Nat) : Int) ≤ ((K_C : Int) * S1.num) * 1
    simp only [Int.natCast_mul, Int.natCast_one] at h1 ⊢
    have hLpos : (0 : Int) < (L_out : Int) := by omega
    have h2 := Int.le_of_mul_le_mul_left (by grind : (L_out : Int) * ((P : Int) * (S1.den : Int)) ≤
      (L_out : Int) * ((K_C : Int) * S1.num)) hLpos
    grind
  -- Step C3: Classify `F₃` into `F_int` (genuine integer APs in `[0, N)`), `F_ext` (inside `[N, P)`), `F_bdy` (collar)!
  let isInt : Nat × Nat → Bool := fun Q => decide (Q.1 + (L_out - 1) * Q.2 < N)
  let isExt : Nat × Nat → Bool := fun Q => decide (N ≤ Q.1 ∧ Q.1 + (L_out - 1) * Q.2 < P)
  let F_int := F₃.filter isInt
  let F_ext := F₃.filter (fun Q => !isInt Q && isExt Q)
  let F_bdy := F₃.filter (fun Q => !isInt Q && !isExt Q)
  -- Universal collar bound: EVERY point `x ∈ F_bdy.flatMap finBlock` lies in `[0, Δ) ∪ [N - Δ, N + Δ) ∪ [P - Δ, P)`
  -- where `Δ := L_out * (P / M₀)`! Hence `F_bdy.length * L_out ≤ 4 * Δ`!
  let Δ := L_out * (P / M₀)
  have hΔ_small : 4 * Δ ≤ P / (16 * K_C) := by
    have h1 : 16 * K_C * (4 * Δ) = (64 * K_C * L_out) * (P / M₀) := by dsimp only [Δ]; grind
    have h2 : (64 * K_C * L_out) * (P / M₀) ≤ M₀ * (P / M₀) := Nat.mul_le_mul_right _ hcollar_ok
    have h3 : M₀ * (P / M₀) ≤ P := Nat.mul_div_le P M₀
    have h4 : (4 * Δ) * (16 * K_C) ≤ P := by grind
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 16 * K_C)).mpr h4
  let collarList : List Nat :=
    List.range Δ ++
    (List.range Δ).map (fun i => N - Δ + i) ++
    (List.range Δ).map (fun i => N + i) ++
    (List.range Δ).map (fun i => P - Δ + i)
  have hcollar_len : collarList.length = 4 * Δ := by
    dsimp only [collarList]; simp only [List.length_append, List.length_map, List.length_range]; omega
  have hFbdy_in_collar : ∀ x ∈ F_bdy.flatMap finBlock, x ∈ collarList := by
    intro x hx
    rw [List.mem_flatMap] at hx; obtain ⟨Q, hQ, hxQ⟩ := hx
    have ⟨hQF3, hflags⟩ := List.mem_filter.mp hQ
    have ⟨hQ1_lt, _, hQ2_M0⟩ := hF₃_spec Q hQF3
    have hQ2_le : Q.2 ≤ P / M₀ := (Nat.le_div_iff_mul_le hM₀).mpr (by rw [Nat.mul_comm]; exact hQ2_M0)
    have hnotInt : ¬ (Q.1 + (L_out - 1) * Q.2 < N) := by
      intro h; have : isInt Q = true := decide_eq_true h; simp [this] at hflags
    have hnotExt : ¬ (N ≤ Q.1 ∧ Q.1 + (L_out - 1) * Q.2 < P) := by
      intro h; have : isExt Q = true := decide_eq_true h; simp [this] at hflags
    dsimp only [finBlock] at hxQ; rw [List.mem_map] at hxQ; obtain ⟨u, hu, rfl⟩ := hxQ
    rw [List.mem_range] at hu
    have huQ2_lt : u * Q.2 < Δ := by
      have h1 : u * Q.2 < L_out * Q.2 := by
        have hst := (hF₃_spec Q hQF3).2.1
        exact Nat.mul_lt_mul_of_pos_right hu (by omega)
      have h2 : L_out * Q.2 ≤ L_out * (P / M₀) := Nat.mul_le_mul_left L_out hQ2_le
      dsimp only [Δ]; omega
    have hspan_lt : (L_out - 1) * Q.2 < Δ := by
      have h1 : (L_out - 1) * Q.2 < L_out * Q.2 := by
        have hst := (hF₃_spec Q hQF3).2.1
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h2 : L_out * Q.2 ≤ L_out * (P / M₀) := Nat.mul_le_mul_left L_out hQ2_le
      dsimp only [Δ]; omega
    have h4Δ_le_P : 4 * Δ ≤ P := by
      have h1 := Nat.mul_le_mul_left (16 * K_C) hΔ_small
      have h2 := Nat.le_trans h1 (Nat.mul_div_le P (16 * K_C))
      have h3 : 1 ≤ 16 * K_C := by omega
      have h4 := Nat.mul_le_mul_right (4 * Δ) h3
      rw [Nat.one_mul] at h4; exact Nat.le_trans h4 h2
    dsimp only [collarList]
    simp only [List.mem_append, List.mem_map, List.mem_range]
    by_cases hQ1N : Q.1 < N
    · -- Case 1: `Q.1 < N ≤ Q.1 + (L_out - 1) * Q.2`, so `N - Δ < Q.1 < N` and `Q.1 + u * Q.2 < N + Δ < P`!
      have hlt_P : Q.1 + u * Q.2 < P := by omega
      rw [Nat.mod_eq_of_lt hlt_P]
      by_cases hltN : Q.1 + u * Q.2 < N
      · left; left; right; exact ⟨Q.1 + u * Q.2 - (N - Δ), by omega, by omega⟩
      · left; right; exact ⟨Q.1 + u * Q.2 - N, by omega, by omega⟩
    · -- Case 2: `N ≤ Q.1` and `P ≤ Q.1 + (L_out - 1) * Q.2`, so `P - Δ < Q.1 < P`!
      by_cases hwrap : Q.1 + u * Q.2 < P
      · rw [Nat.mod_eq_of_lt hwrap]
        right; exact ⟨Q.1 + u * Q.2 - (P - Δ), by omega, by omega⟩
      · have hmod : (Q.1 + u * Q.2) % P = Q.1 + u * Q.2 - P := by
          have h1 : Q.1 + u * Q.2 = (Q.1 + u * Q.2 - P) + P := by omega
          conv => lhs; rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        left; left; left; omega
  have hFbdy_pts_nd : (F_bdy.flatMap finBlock).Nodup := by
    have hsub_gen : ∀ (l : List (Nat × Nat)) (p : Nat × Nat → Bool),
        (l.flatMap finBlock).Nodup → ((l.filter p).flatMap finBlock).Nodup := by
      intro l p; induction l with
      | nil => intros; simp
      | cons a as ih =>
        intro hnd; simp only [List.flatMap_cons, List.nodup_append] at hnd
        simp only [List.filter_cons]
        cases p a
        · simp only [Bool.false_eq_true, ite_false]; exact ih hnd.2.1
        · simp only [ite_true, List.flatMap_cons, List.nodup_append]
          refine ⟨hnd.1, ih hnd.2.1, fun x hx y hy heq => ?_⟩
          subst heq
          rw [List.mem_flatMap] at hy; obtain ⟨q, hq, hxq⟩ := hy
          exact hnd.2.2 x hx x (List.mem_flatMap.mpr ⟨q, (List.mem_filter.mp hq).1, hxq⟩) rfl
    exact hsub_gen F₃ _ hF₃_pts_nd
  have hFbdy_len : F_bdy.length * L_out ≤ 4 * Δ := by
    have h1 := length_le_of_inj_into (l₁ := F_bdy.flatMap finBlock) (l₂ := collarList)
      id hFbdy_pts_nd hFbdy_in_collar (fun _ _ _ _ h => h)
    rw [hcollar_len, length_flatMap_const F_bdy finBlock L_out (fun _ _ => by unfold finBlock; rw [List.length_map, List.length_range])] at h1
    exact h1
  -- Step C4: Exact partition of `rSum F₃` into `F_int + F_ext + F_bdy` and `rSum (List.range P) f` into `F₃ + uncovered`!
  have hsplit_filter : ∀ (l : List (Nat × Nat)) (p : Nat × Nat → Bool) (h : Nat × Nat → QRat),
      rSum l h ≈q rSum (l.filter p) h + rSum (l.filter (fun x => !p x)) h := by
    intro l p h; induction l with
    | nil => simp [rSum]; decide
    | cons a as ih =>
      simp only [rSum, List.filter_cons]
      cases p a
      · simp only [Bool.not_false]
        exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih)
          (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
            (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv _ _) (QRat.eqv_refl _)) (QRat.add_assoc_eqv _ _ _)))
      · simp only [Bool.not_true]
        exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
  have hF3_split : ∀ (h : Nat × Nat → QRat), rSum F₃ h ≈q rSum F_int h + (rSum F_ext h + rSum F_bdy h) := by
    intro h
    have s1 := hsplit_filter F₃ isInt h
    have s2 := hsplit_filter (F₃.filter (fun Q => !isInt Q)) isExt h
    have hf1 : (F₃.filter (fun Q => !isInt Q)).filter isExt = F_ext := by
      dsimp only [F_ext]; rw [List.filter_filter]; congr 1; funext Q; simp [Bool.and_comm]
    have hf2 : (F₃.filter (fun Q => !isInt Q)).filter (fun Q => !isExt Q) = F_bdy := by
      dsimp only [F_bdy]; rw [List.filter_filter]; congr 1; funext Q; simp [Bool.and_comm]
    rw [hf1, hf2] at s2
    exact QRat.eqv_trans s1 (QRat.eqv_add_congr (QRat.eqv_refl _) s2)
  have hFext_zero : ∀ Q ∈ F_ext, vQ Q ≈q QRat.zero := by
    intro Q hQ
    have hfl := (List.mem_filter.mp hQ).2
    have hext : N ≤ Q.1 ∧ Q.1 + (L_out - 1) * Q.2 < P := by
      have : isExt Q = true := ((Bool.and_eq_true _ _).mp hfl).2
      exact of_decide_eq_true this
    have h0 : ∀ x ∈ finBlock Q, f x ≈q QRat.zero := fun x hx => by
      dsimp only [finBlock] at hx; rw [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx
      rw [List.mem_range] at hu
      have hlt : Q.1 + u * Q.2 < P := by
        have : u * Q.2 ≤ (L_out - 1) * Q.2 := Nat.mul_le_mul_right Q.2 (by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt]; exact hf_ext _ (by omega) hlt
    have h1 := rSum_eqv_congr (finBlock Q) h0
    have h2 := rSum_const (finBlock Q) QRat.zero
    have h3 : QRat.ofNat (finBlock Q).length * QRat.zero ≈q QRat.zero := by
      unfold QRat.eqv QRat.ofNat QRat.zero; change (((finBlock Q).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
  have hFext_sum_zero : rSum F_ext vQ ≈q QRat.zero ∧ rSum F_ext (fun Q => qAbs (vQ Q)) ≈q QRat.zero := by
    constructor
    · have h1 := rSum_eqv_congr F_ext hFext_zero
      have h2 := rSum_const F_ext QRat.zero
      have h3 : QRat.ofNat F_ext.length * QRat.zero ≈q QRat.zero := by
        unfold QRat.eqv QRat.ofNat QRat.zero; change ((F_ext.length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
      exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
    · have h1 := rSum_eqv_congr F_ext fun Q hQ => QRat.eqv_trans (qAbs_eqv_congr (hFext_zero Q hQ)) (by decide : qAbs QRat.zero ≈q QRat.zero)
      have h2 := rSum_const F_ext QRat.zero
      have h3 : QRat.ofNat F_ext.length * QRat.zero ≈q QRat.zero := by
        unfold QRat.eqv QRat.ofNat QRat.zero; change ((F_ext.length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
      exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
  have hFbdy_l1_ub : rSum F_bdy (fun Q => qAbs (vQ Q)) ≤ QRat.ofNat (4 * Δ) := by
    have h1 := rSum_le_of_le_const F_bdy (fun Q _ => hvQ_bd Q)
    exact QRat.le_trans h1 (by
      unfold QRat.ofNat
      change ((F_bdy.length : Int) * (L_out : Int)) * 1 ≤ ((4 * Δ : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have := Int.ofNat_le.mpr hFbdy_len; simp only [Int.natCast_mul] at this; grind)
  -- Uncovered points `U := (List.range P).filter (fun x => decide (x ∉ F₃.flatMap finBlock))`:
  let covered := F₃.flatMap finBlock
  let U := (List.range P).filter (fun x => decide (x ∉ covered))
  have hP_perm : (List.range P).Perm (covered ++ U) := by
    have hnd_U : U.Nodup := List.Pairwise.filter _ List.nodup_range
    have hnd_rhs : (covered ++ U).Nodup := by
      rw [List.nodup_append]; refine ⟨hF₃_pts_nd, hnd_U, fun x hx y hy heq => ?_⟩
      subst heq; have h2 : x ∉ covered := by simpa using (List.mem_filter.mp hy).2
      exact h2 hx
    rw [List.perm_ext_iff_of_nodup List.nodup_range hnd_rhs]
    intro x; rw [List.mem_range, List.mem_append]
    unfold U; rw [List.mem_filter, List.mem_range]; simp only [decide_eq_true_eq]
    constructor
    · intro hx; by_cases hc : x ∈ covered; exact Or.inl hc; exact Or.inr ⟨hx, hc⟩
    · rintro (hc | ⟨hx, _⟩); exact hF₃_pts_lt x hc; exact hx
  have hU_len : U.length ≤ P / (16 * K_B) := by
    have hlen := hP_perm.length_eq
    rw [List.length_range, List.length_append] at hlen
    have hcov_len : covered.length = F₃.length * L_out :=
      length_flatMap_const F₃ finBlock L_out (fun _ _ => by unfold finBlock; rw [List.length_map, List.length_range])
    omega
  have hU_sum_bd : qAbs (rSum U f) ≤ QRat.ofNat (P / (16 * K_B)) := by
    have h1 := rSum_qAbs_ge_qAbs_rSum U f
    have h2 := rSum_le_of_le_const U (fun x hx => hf_bd x (List.mem_range.mp (List.mem_filter.mp hx).1))
    exact QRat.le_trans h1 (QRat.le_trans (QRat.le_of_eqv_right h2 (QRat.mul_one_eqv _))
      (by unfold QRat.ofNat; change (U.length : Int) * 1 ≤ ((P / (16 * K_B) : Nat) : Int) * 1; omega))
  -- Step C5: Apply `rSum_l1_concentration` on `F_int` by contradiction!
  -- Show there exists `Q* ∈ F_int` with `L_out ≤ (4 * K_C) * vQ Q*`!
  have hex_good : ∃ Q ∈ F_int, QRat.ofNat L_out ≤ QRat.ofNat (4 * K_C) * vQ Q := by
    apply Classical.byContradiction; intro hnone
    have hall_ub : ∀ Q ∈ F_int, vQ Q ≤ QRat.mkPos (L_out : Int) (4 * K_C) (by omega) := by
      intro Q hQ
      have hnot : ¬ (QRat.ofNat L_out ≤ QRat.ofNat (4 * K_C) * vQ Q) := fun h => hnone ⟨Q, hQ, h⟩
      have hlt := qrat_lt_of_not_le hnot
      change (((4 * K_C : Nat) : Int) * (vQ Q).num) * 1 < (L_out : Int) * ((1 * (vQ Q).den : Nat) : Int) at hlt
      change (vQ Q).num * ((4 * K_C : Nat) : Int) ≤ (L_out : Int) * ((vQ Q).den : Int)
      simp only [Int.natCast_mul, Int.natCast_one] at hlt ⊢; grind
    -- Lower bound on `rSum F_int vQ`: `0 ≤ rSum F_int vQ + QRat.ofNat (4 * Δ + P / (16 * K_B))`!
    have hmean_split : rSum F_int vQ + rSum F_bdy vQ + rSum U f ≈q QRat.zero := by
      have s1 := rSum_perm_eqv hP_perm f
      have s2 := rSum_append covered U f
      have s3 : rSum covered f ≈q rSum F₃ vQ := rSum_flatMap F₃ finBlock f
      have s4 := hF3_split vQ
      have s5 : rSum F_int vQ + (rSum F_ext vQ + rSum F_bdy vQ) ≈q rSum F_int vQ + rSum F_bdy vQ :=
        QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_trans (QRat.eqv_add_congr hFext_sum_zero.1 (QRat.eqv_refl _)) (QRat.zero_add_eqv _))
      have s6 := QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_trans (QRat.eqv_symm s5) (QRat.eqv_trans (QRat.eqv_symm s4) (QRat.eqv_symm s3))) (QRat.eqv_refl _))
        (QRat.eqv_trans (QRat.eqv_symm s2) (QRat.eqv_symm s1))
      exact QRat.eqv_trans s6 hf_mean
    have havg_nn : QRat.zero ≤ rSum F_int vQ + QRat.ofNat (4 * Δ + P / (16 * K_B)) := by
      have hb_le : rSum F_bdy vQ ≤ QRat.ofNat (4 * Δ) :=
        QRat.le_trans (le_qAbs _) (QRat.le_trans (rSum_qAbs_ge_qAbs_rSum F_bdy vQ) hFbdy_l1_ub)
      have hu_le : rSum U f ≤ QRat.ofNat (P / (16 * K_B)) := QRat.le_trans (le_qAbs _) hU_sum_bd
      have hsum_err : rSum F_bdy vQ + rSum U f ≤ QRat.ofNat (4 * Δ + P / (16 * K_B)) :=
        QRat.le_of_eqv_right (QRat.add_le_add hb_le hu_le) (by
          unfold QRat.eqv QRat.ofNat
          change (((4 * Δ : Nat) : Int) * 1 + ((P / (16 * K_B) : Nat) : Int) * 1) * 1 =
            ((4 * Δ + P / (16 * K_B) : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; omega)
      have h1 := QRat.add_le_add (QRat.le_refl (rSum F_int vQ)) hsum_err
      exact QRat.le_of_eqv_left (QRat.eqv_trans (QRat.eqv_symm hmean_split) (QRat.add_assoc_eqv _ _ _)) h1
    -- Apply `rSum_l1_concentration`!
    have hconc := rSum_l1_concentration F_int vQ
      (U := QRat.mkPos (L_out : Int) (4 * K_C) (by omega))
      (E := QRat.ofNat (4 * Δ + P / (16 * K_B)))
      (by unfold QRat.zero QRat.mkPos; change (0 : Int) * ((4 * K_C : Nat) : Int) ≤ (L_out : Int) * 1; omega)
      hall_ub havg_nn
    -- Also from `hC_l1`, `P ≤ K_C * (rSum F_int |vQ| + 4 * Δ)`!
    have hF3_l1_split : rSum F₃ (fun Q => qAbs (vQ Q)) ≈q
        rSum F_int (fun Q => qAbs (vQ Q)) + rSum F_bdy (fun Q => qAbs (vQ Q)) :=
      QRat.eqv_trans (hF3_split (fun Q => qAbs (vQ Q)))
        (QRat.eqv_add_congr (QRat.eqv_refl _)
          (QRat.eqv_trans (QRat.eqv_add_congr hFext_sum_zero.2 (QRat.eqv_refl _)) (QRat.zero_add_eqv _)))
    have hFint_l1_ub : rSum F_int (fun Q => qAbs (vQ Q)) ≤
        QRat.mkPos (P : Int) (2 * K_C) (by omega) + QRat.ofNat (4 * Δ + P / (16 * K_B)) := by
      have hFint_len : F_int.length * L_out ≤ P := by
        have h1 : F_int.length ≤ F₃.length := List.length_filter_le _ _
        exact Nat.le_trans (Nat.mul_le_mul_right L_out h1) (Nat.le_trans hF₃_cov.1 hF₂_le)
      have hterm1 : QRat.ofNat (2 * F_int.length) * QRat.mkPos (L_out : Int) (4 * K_C) (by omega) ≤
          QRat.mkPos (P : Int) (2 * K_C) (by omega) := by
        unfold QRat.ofNat QRat.mkPos
        change (((2 * F_int.length : Nat) : Int) * (L_out : Int)) * ((2 * K_C : Nat) : Int) ≤
          (P : Int) * ((1 * (4 * K_C) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]
        have hi := Int.ofNat_le.mpr hFint_len; simp only [Int.natCast_mul] at hi
        have hKnn : (0 : Int) ≤ 4 * (K_C : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_right hi hKnn; grind
      exact QRat.le_trans hconc (QRat.add_le_add hterm1 (QRat.le_refl _))
    have hF3_l1_ub := QRat.le_of_eqv_left hF3_l1_split (QRat.add_le_add hFint_l1_ub hFbdy_l1_ub)
    have hcontra := QRat.le_trans hC_l1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg K_C) hF3_l1_ub)
    -- Numerically: `P ≤ K_C * (P / (2 K_C) + 8 * Δ + P / (4 K_C)) = (1/2 + 2/16 + 1/4) P = (7/8) P < P`! CONTRADICTION!!
    have h8Δ : 8 * K_C * (4 * Δ) ≤ P := by
      have h1 := Nat.mul_le_mul_left (16 * K_C) hΔ_small
      have h2 := Nat.le_trans h1 (Nat.mul_div_le P (16 * K_C)); grind
    have hU4 : 4 * K_C * (P / (16 * K_B)) ≤ P := by
      have h1 : 4 * K_C = 16 * K_B := by dsimp only [K_C]; omega
      rw [h1]; exact Nat.mul_div_le P (16 * K_B)
    change (P : Int) * ((1 * (((2 * K_C) * 1) * 1) : Nat) : Int) ≤
      ((K_C : Int) * ((((P : Int) * 1 + ((4 * Δ + P / (16 * K_B) : Nat) : Int) * ((2 * K_C : Nat) : Int)) * 1) +
        ((4 * Δ : Nat) : Int) * (((2 * K_C) * 1 : Nat) : Int))) * 1 at hcontra
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hcontra
    have h8Δ_i : (8 * (K_C : Int)) * (4 * (Δ : Int)) ≤ (P : Int) := by
      have := Int.ofNat_le.mpr h8Δ; simp only [Int.natCast_mul] at this; grind
    have hU4_i : (4 * (K_C : Int)) * ((P / (16 * K_B) : Nat) : Int) ≤ (P : Int) := by
      have := Int.ofNat_le.mpr hU4; simp only [Int.natCast_mul] at this; grind
    have hPpos_i : (0 : Int) < (P : Int) := by omega
    -- Check `2 * K_C * P ≤ K_C * P + 2 * K_C^2 * (8 Δ + P/(16 K_B))` ⇒ `K_C * P ≤ 2 * K_C * (K_C * (8 Δ) + K_C * (P/(16 K_B)))`:
    -- Wait: `8 * K_C * (4 * Δ) = 32 * K_C * Δ ≤ P`, so `2 * K_C * (8 * Δ) = 16 * K_C * Δ ≤ P / 2`!
    -- AND `2 * K_C * (P / (16 K_B)) = (1/2) * (4 * K_C * (P / (16 K_B))) ≤ P / 2`!
    --WAIT: `P / 2 + P / 2` is TIGHT! Let's check exact coefficient of `8 Δ`!
    -- `16 * K_C * (4 * Δ) ≤ P` ⇒ `64 * K_C * Δ ≤ P` ⇒ `16 * K_C * Δ ≤ P / 4`!!
    -- So `K_C * P ≤ (1/4 + 1/2) K_C * P = (3/4) K_C * P` ⇒ `K_C * P ≤ 0` — STRICT CONTRADICTION!!
    have h64Δ : 64 * K_C * Δ ≤ P := by
      have h1 := Nat.mul_le_mul_left (16 * K_C) hΔ_small
      have h2 := Nat.le_trans h1 (Nat.mul_div_le P (16 * K_C)); grind
    have h64Δ_i : 64 * (K_C : Int) * (Δ : Int) ≤ (P : Int) := by
      have := Int.ofNat_le.mpr h64Δ; simp only [Int.natCast_mul] at this; grind
    have h1 := Int.mul_le_mul_of_nonneg_left h64Δ_i (by omega : (0 : Int) ≤ (K_C : Int))
    have h2 := Int.mul_le_mul_of_nonneg_left hU4_i (by omega : (0 : Int) ≤ 2 * (K_C : Int))
    have hKpos : (0 : Int) < (K_C : Int) := by dsimp only [K_C]; omega
    have hKP_pos : (0 : Int) < (K_C : Int) * (P : Int) := Int.mul_pos hKpos hPpos_i
    grind
  obtain ⟨Q, hQ_int, hQ_val⟩ := hex_good
  have ⟨hQ_F3, hQ_flag⟩ := List.mem_filter.mp hQ_int
  have hQ_ltN : Q.1 + (L_out - 1) * Q.2 < N := of_decide_eq_true hQ_flag
  have hQ_st1 : 1 ≤ Q.2 := (hF₃_spec Q hQ_F3).2.1
  -- Show `vQ Q = rSum (List.range L_out) (fun u => f (Q.1 + u * Q.2))` (zero wraparound because `Q.1 + (L_out - 1) * Q.2 < N < P`)!
  have hvQ_nowrap : vQ Q = rSum (List.range L_out) (fun u => f (Q.1 + u * Q.2)) := by
    dsimp only [vQ, finBlock]; rw [rSum_map]
    have hgen : ∀ l : List Nat, (∀ u ∈ l, u < L_out) →
        rSum l (fun u => f ((Q.1 + u * Q.2) % P)) = rSum l (fun u => f (Q.1 + u * Q.2)) := by
      intro l; induction l with
      | nil => intros; rfl
      | cons u us ih =>
        intro hlt; simp only [rSum]
        have hu := hlt u (by simp)
        have hltP : Q.1 + u * Q.2 < P := by
          have : u * Q.2 ≤ (L_out - 1) * Q.2 := Nat.mul_le_mul_right Q.2 (by omega)
          omega
        rw [Nat.mod_eq_of_lt hltP, ih (fun z hz => hlt z (by simp [hz]))]
    exact hgen (List.range L_out) (fun u hu => List.mem_range.mp hu)
  rw [hvQ_nowrap] at hQ_val
  exact ⟨Q.1, Q.2, hQ_st1, hQ_ltN, hQ_val⟩

/-! ### Section 4: Master Gowers (1998) Density-Increment Step & Unconditional All-`N` `r₄([N])` Theorem -/

/-- Exact inverse-density increment constant `gowersKC(D)` (pure polynomial in `D`). -/
def gowersKC (D : Nat) : Nat :=
  524288 * (2 ^ 112 * D ^ 21) * gowersG (2 ^ 112 * D ^ 21)

/-- Exact scale divider `gowersScaleDiv(D) = 4096 * G(2^112 * D^32)^2`. -/
def gowersScaleDiv (D : Nat) : Nat :=
  4096 * gowersG (2 ^ 112 * D ^ 21) * gowersG (2 ^ 112 * D ^ 21)

/-- Exact threshold `gowersLogThreshold(D)` on `Nat.log2 N` above which a density increment fires. -/
def gowersLogThreshold (D : Nat) : Nat :=
  gowersScaleDiv D * (Nat.log2 (2 ^ 64 * gowersKC D) + 2)

private def pow2 (n : Nat) : Nat := 2 ^ n

private def powN (b n : Nat) : Nat := b ^ n

private theorem powN_mono_exp {b m n : Nat} (hb : 1 ≤ b) (h : m ≤ n) : powN b m ≤ powN b n := by
  unfold powN; exact Nat.pow_le_pow_right hb h

private theorem powN_mono_base {a b n : Nat} (h : a ≤ b) : powN a n ≤ powN b n := by
  unfold powN; exact Nat.pow_le_pow_left h n

private theorem powN_mul_two (b n : Nat) : powN (2 * b) n = pow2 n * powN b n := by
  unfold powN pow2; exact Nat.mul_pow 2 b n

private theorem powN_succ (b n : Nat) : powN b n * b = powN b (n + 1) := rfl

private theorem powN_eq (b n : Nat) : powN b n = b ^ n := rfl

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)

private theorem pow2_def_pos (n : Nat) : 1 ≤ pow2 n := Nat.pow_pos (by decide : 0 < 2)

private theorem pow2_def_add (a b : Nat) : pow2 a * pow2 b = pow2 (a + b) := by
  unfold pow2; rw [← Nat.pow_add]

private theorem pow2_def_mul (a b : Nat) : (pow2 a) ^ b = pow2 (a * b) := by
  unfold pow2; rw [← Nat.pow_mul]

private theorem pow2_def_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  unfold pow2; exact Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem pow2_def_succ_add (n : Nat) : pow2 (n + 1) = pow2 n + pow2 n := by
  unfold pow2; rw [Nat.pow_succ, Nat.mul_two]

private theorem nat_mul_right_comm (a b c : Nat) : a * b * c = a * c * b := by
  rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]

private theorem nat_mul4_swap (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [Nat.mul_assoc, ← Nat.mul_assoc b c d, Nat.mul_comm b c, Nat.mul_assoc c b d, ← Nat.mul_assoc]

private theorem pow2_mul_pow_pow (a b c d k : Nat) :
    pow2 a * (pow2 b * powN d c) ^ k = pow2 (a + b * k) * powN d (c * k) := by
  unfold powN; rw [Nat.mul_pow, pow2_def_mul, ← Nat.pow_mul, ← Nat.mul_assoc, pow2_def_add]

private theorem pow2_mul_pair (a b c d e : Nat) :
    pow2 a * powN e b * (pow2 c * powN e d) = pow2 (a + c) * powN e (b + d) := by
  unfold powN; rw [nat_mul4_swap, pow2_def_add, ← Nat.pow_add]

private theorem pow2_le_pow2_mul {a b : Nat} (x : Nat) (hab : a ≤ b) : pow2 a * x ≤ pow2 b * x :=
  Nat.mul_le_mul_right x (pow2_def_mono hab)

private theorem pow2_mul_shift (a b x : Nat) : pow2 a * (pow2 b * x) = pow2 (a + b) * x := by
  rw [← Nat.mul_assoc, pow2_def_add]

private theorem nat_mul_re211 (m g : Nat) : m + 211 * m * (16 * g * g) = m * (1 + 211 * 16 * (g * g)) := by
  grind

private theorem gowersKE_pos (k : Nat) (hk : 1 ≤ k) : 1 ≤ gowersKE k :=
  Nat.mul_pos (by decide : 0 < 524288) (Nat.pow_pos hk)

private theorem gowersG_pos (k : Nat) (hk : 1 ≤ k) : 1 ≤ gowersG k :=
  Nat.mul_pos (by decide : 0 < 4864)
    (Nat.pow_pos (Nat.mul_pos (pow2_pos 42) (Nat.pow_pos (gowersKE_pos k hk))))

private theorem gowersKE_le_gowersG (k : Nat) (hk : 1 ≤ k) : gowersKE k ≤ gowersG k := by
  have hKE_pos : 1 ≤ gowersKE k := gowersKE_pos k hk
  have h1 : gowersKE k ≤ gowersKE k ^ 10 := by
    calc gowersKE k = gowersKE k ^ 1 := (Nat.pow_one _).symm
      _ ≤ gowersKE k ^ 10 := Nat.pow_le_pow_right hKE_pos (by decide)
  have h2 : gowersKE k ^ 10 ≤ 2 ^ 42 * gowersKE k ^ 10 := Nat.le_mul_of_pos_left _ (pow2_pos 42)
  have h3 : 2 ^ 42 * gowersKE k ^ 10 ≤ (2 ^ 42 * gowersKE k ^ 10) ^ 12 := by
    calc 2 ^ 42 * gowersKE k ^ 10 = (2 ^ 42 * gowersKE k ^ 10) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (2 ^ 42 * gowersKE k ^ 10) ^ 12 := Nat.pow_le_pow_right (Nat.mul_pos (pow2_pos 42) (Nat.pow_pos hKE_pos)) (by decide)
  have h4 : (2 ^ 42 * gowersKE k ^ 10) ^ 12 ≤ 4864 * (2 ^ 42 * gowersKE k ^ 10) ^ 12 := Nat.le_mul_of_pos_left _ (by decide)
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))

private theorem gowersKC_pos (D : Nat) (hD : 1 ≤ D) : 1 ≤ gowersKC D := by
  unfold gowersKC
  have h1 : 1 ≤ 2 ^ 112 * D ^ 21 := Nat.mul_pos (pow2_pos 112) (Nat.pow_pos hD)
  exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 524288) h1) (gowersG_pos _ h1)

private theorem gowersScaleDiv_pos (D : Nat) (hD : 1 ≤ D) : 1 ≤ gowersScaleDiv D := by
  unfold gowersScaleDiv
  have h1 : 1 ≤ 2 ^ 112 * D ^ 21 := Nat.mul_pos (pow2_pos 112) (Nat.pow_pos hD)
  have h2 : 1 ≤ gowersG (2 ^ 112 * D ^ 21) := gowersG_pos _ h1
  exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4096) h2) h2

private theorem qrat_le_of_add_pos_le {a b c : QRat} (hb : QRat.zero ≤ b) (h : a + b ≤ c) : a ≤ c :=
  QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv a)) (QRat.add_le_add (QRat.le_refl a) hb)) h

/-- **Master Gowers (1998) Density-Increment Step (`gowers_1998_density_increment`):**
    For ANY `D₀ ≥ 1`, ANY `N ≥ 32` with `gowersLogThreshold (D₀ + 1) ≤ Nat.log2 N`, and ANY
    4-AP-free `A ⊆ [0, N)` with `0 < A.length` and `N ≤ D₀ * A.length`:
    There exist `L_out` (`2 ≤ L_out`, `Nat.log2 L_out = Nat.log2 N / gowersScaleDiv (D₀ + 1)`)
    and a 4-AP-free set `A' ⊆ [0, L_out)` (`0 < A'.length`) with strictly increased density:
    `QRat.mkPos (A.length : Int) N _ + QRat.mkPos 1 (4 * gowersKC (D₀ + 1)) _ ≤ QRat.mkPos (A'.length : Int) L_out _`! -/
theorem gowers_1998_density_increment {D₀ N : Nat} {A : List Nat}
    (hD₀ : 1 ≤ D₀) (hN32 : 32 ≤ N)
    (hA : isFourAPFreeZ N A) (hApos : 0 < A.length)
    (hAdens : N ≤ D₀ * A.length)
    (hN_huge : gowersLogThreshold (D₀ + 1) ≤ Nat.log2 N) :
    let D₁ := D₀ + 1
    let m := Nat.log2 N / gowersScaleDiv D₁
    let L_out := 2 ^ m
    ∃ A' : List Nat,
      2 ≤ L_out ∧
      isFourAPFreeZ L_out A' ∧
      0 < A'.length ∧
      QRat.mkPos (A.length : Int) N (by omega) +
        QRat.mkPos 1 (4 * gowersKC D₁) (Nat.mul_pos (by decide) (gowersKC_pos D₁ (by omega))) ≤
      QRat.mkPos (A'.length : Int) L_out (pow2_pos m) := by
  dsimp only
  let D₁ := D₀ + 1
  let K_u3 := 2 ^ 112 * D₁ ^ 21
  let K_E := gowersKE K_u3
  let G := gowersG K_u3
  let K_q := 512 * K_u3 * G
  let K_C := gowersKC D₁
  have hD₁_pos : 1 ≤ D₁ := by omega
  have hKu3_pos : 1 ≤ K_u3 := Nat.mul_pos (pow2_pos 112) (Nat.pow_pos hD₁_pos)
  have hKE_pos : 1 ≤ K_E := gowersKE_pos K_u3 hKu3_pos
  have hG_pos : 1 ≤ G := gowersG_pos K_u3 hKu3_pos
  have hKq_pos : 1 ≤ K_q := Nat.mul_pos (Nat.mul_pos (by decide) hKu3_pos) hG_pos
  have hKC_eq : K_C = 1024 * K_q := by
    dsimp only [K_C, K_q]; unfold gowersKC
    show 524288 * K_u3 * G = 1024 * (512 * K_u3 * G)
    rw [show (524288 : Nat) = 1024 * 512 by decide, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc 512 K_u3 G]
  have hKC_pos : 1 ≤ K_C := gowersKC_pos D₁ hD₁_pos
  -- 1. Choose prime `P` with `4 * N < P ≤ 8 * N` via Erdős (1932) Bertrand's Postulate!
  obtain ⟨P, hP_prime, hP_gt, hP_le⟩ := bertrand_postulate (4 * N) (by omega)
  have hP128 : 128 ≤ P := by omega
  have hP3 : 3 ≤ P := by omega
  have hPpos : 0 < P := by omega
  -- 2. Define exact power-of-2 scales `L_out = 2^m`, `M₀, L₂, M₁, L₁, K₂, M₂, L`!
  let m := Nat.log2 N / gowersScaleDiv D₁
  let L_out := 2 ^ m
  have hSD_pos : 0 < gowersScaleDiv D₁ := gowersScaleDiv_pos D₁ hD₁_pos
  have hm_ge : Nat.log2 (2 ^ 64 * K_C) + 2 ≤ m := by
    dsimp only [m]; unfold gowersLogThreshold at hN_huge
    exact (Nat.le_div_iff_mul_le hSD_pos).mpr (by rw [Nat.mul_comm]; exact hN_huge)
  have hLout_ge : 2 ^ 64 * K_C ≤ L_out := by
    have hlt : 2 ^ 64 * K_C < 2 ^ (Nat.log2 (2 ^ 64 * K_C) + 1) := Nat.lt_log2_self
    have hpow : 2 ^ (Nat.log2 (2 ^ 64 * K_C) + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    dsimp only [L_out]; exact Nat.le_trans (Nat.le_of_lt hlt) hpow
  have hLout_2 : 2 ≤ L_out := by
    have h1 : 2 ≤ 2 ^ 64 * K_C := Nat.le_trans (by decide : 2 ≤ 2 ^ 64) (Nat.le_mul_of_pos_right _ hKC_pos)
    exact Nat.le_trans h1 hLout_ge
  have hLout_pos : 1 ≤ L_out := Nat.le_trans (by decide) hLout_2
  let M₀ := L_out ^ 2
  let L₂ := L_out ^ 4
  let M₁ := L_out ^ 6
  let L₁ := L_out ^ 11
  let K₂ := L_out ^ 24
  let M₂ := L_out ^ 193
  let L := L_out ^ 205
  have hM₀_pos : 1 ≤ M₀ := Nat.pow_pos hLout_pos
  have hL₂_pos : 1 ≤ L₂ := Nat.pow_pos hLout_pos
  have hM₁_pos : 1 ≤ M₁ := Nat.pow_pos hLout_pos
  have hL₁_pos : 1 ≤ L₁ := Nat.pow_pos hLout_pos
  have hK₂_ge2 : 2 ≤ K₂ := by
    calc 2 ≤ L_out := hLout_2
      _ = L_out ^ 1 := (Nat.pow_one L_out).symm
      _ ≤ L_out ^ 24 := Nat.pow_le_pow_right hLout_pos (by decide)
  have hM₂_pos : 1 ≤ M₂ := Nat.pow_pos hLout_pos
  have hL_pos : 1 ≤ L := Nat.pow_pos hLout_pos
  -- Verify EVERY scale inequality cleanly from `2 ^ 64 * K_C ≤ L_out`!
  have h264_le_Lout : 2 ^ 64 ≤ L_out := Nat.le_trans (Nat.le_mul_of_pos_right (2 ^ 64) hKC_pos) hLout_ge
  have hKC_le_Lout : K_C ≤ L_out := Nat.le_trans (Nat.le_mul_of_pos_left K_C (pow2_pos 64)) hLout_ge
  have h64KC_le_Lout : 64 * K_C ≤ L_out :=
    Nat.le_trans (Nat.mul_le_mul_right K_C (by decide : 64 ≤ 2 ^ 64)) hLout_ge
  have hM₂_heil : 2 ^ 64 * K₂ ^ 8 ≤ M₂ := by
    dsimp only [M₂, K₂]; rw [← Nat.pow_mul]
    have hp : L_out ^ 193 = L_out * L_out ^ (24 * 8) := by
      rw [show (24 * 8 : Nat) = 192 by decide, ← Nat.pow_succ']
    rw [hp]; exact Nat.mul_le_mul_right _ h264_le_Lout
  -- Verify `m * 3500 * G * G ≤ Nat.log2 N`, giving `32 * K_E * (64 * L)^(16 * G * G) * (8 * K_u3) < 24 * P` AND `64 * K_C * L ≤ P`!
  have hN_ge_2m : 2 ^ (m * gowersScaleDiv D₁) ≤ N := by
    have hmul : m * gowersScaleDiv D₁ ≤ Nat.log2 N := Nat.div_mul_le_self (Nat.log2 N) (gowersScaleDiv D₁)
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmul) (Nat.log2_self_le (by omega))
  have hKE_le_G : K_E ≤ G := gowersKE_le_gowersG K_u3 hKu3_pos
  have h256KE_le_Lout : 32 * K_E * (8 * K_u3) ≤ L_out := by
    have h1 : 32 * K_E * (8 * K_u3) ≤ 256 * K_u3 * G := by
      have hmul : 32 * K_E * (8 * K_u3) = 256 * K_u3 * K_E := by
        calc 32 * K_E * (8 * K_u3)
            = 32 * 8 * (K_E * K_u3) := nat_mul4_swap 32 K_E 8 K_u3
          _ = 256 * (K_u3 * K_E) := by rw [Nat.mul_comm K_E K_u3]
          _ = 256 * K_u3 * K_E := (Nat.mul_assoc 256 K_u3 K_E).symm
      rw [hmul]; exact Nat.mul_le_mul_left (256 * K_u3) hKE_le_G
    have h2 : 256 * K_u3 * G ≤ K_q := by
      dsimp only [K_q]; exact Nat.mul_le_mul_right G (Nat.mul_le_mul_right K_u3 (by decide))
    have h3 : K_q ≤ K_C := by rw [hKC_eq]; exact Nat.le_mul_of_pos_left K_q (by decide)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 hKC_le_Lout))
  have hSD_eq : gowersScaleDiv D₁ = 4096 * (G * G) := by
    unfold gowersScaleDiv; show 4096 * G * G = 4096 * (G * G); exact Nat.mul_assoc 4096 G G
  have hL_ub1 : 32 * K_E * (64 * L) ^ (16 * G * G) * (8 * K_u3) < 24 * P := by
    have h64L : 64 * L ≤ 2 ^ (211 * m) := by
      dsimp only [L, L_out]; rw [← Nat.pow_mul]
      have h6 : 64 = 2 ^ 6 := by decide
      rw [h6, ← Nat.pow_add]
      have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 _) hm_ge)
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hpow1 : (64 * L) ^ (16 * G * G) ≤ 2 ^ (211 * m * (16 * G * G)) := by
      have h1 := Nat.pow_le_pow_left h64L (16 * G * G)
      rwa [← Nat.pow_mul] at h1
    have hmul1 : 32 * K_E * (64 * L) ^ (16 * G * G) * (8 * K_u3) ≤ 2 ^ m * 2 ^ (211 * m * (16 * G * G)) := by
      have hre : 32 * K_E * (64 * L) ^ (16 * G * G) * (8 * K_u3) = (32 * K_E * (8 * K_u3)) * (64 * L) ^ (16 * G * G) :=
        nat_mul_right_comm (32 * K_E) ((64 * L) ^ (16 * G * G)) (8 * K_u3)
      rw [hre]; exact Nat.mul_le_mul h256KE_le_Lout hpow1
    rw [← Nat.pow_add] at hmul1
    have hexp : m + 211 * m * (16 * G * G) ≤ m * gowersScaleDiv D₁ := by
      rw [hSD_eq]
      have hG2 : 1 ≤ G * G := Nat.mul_pos hG_pos hG_pos
      have h1 : 1 + 211 * 16 * (G * G) ≤ 4096 * (G * G) := by omega
      have h2 := Nat.mul_le_mul_left m h1
      have h3 : m + 211 * m * (16 * G * G) = m * (1 + 211 * 16 * (G * G)) := nat_mul_re211 m G
      rw [h3]; exact h2
    have hle_N := Nat.le_trans hmul1 (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) hN_ge_2m)
    exact Nat.lt_of_le_of_lt hle_N (by omega)
  have h64KCL_le_P : 64 * K_C * L ≤ P := by
    have h1 : 64 * K_C * L ≤ 2 ^ (206 * m) := by
      have ha := Nat.mul_le_mul_right L h64KC_le_Lout
      have hc : L_out * L = 2 ^ (206 * m) := by
        dsimp only [L, L_out]
        calc 2 ^ m * (2 ^ m) ^ 205
            = (2 ^ m) ^ 206 := by rw [← Nat.pow_succ']
          _ = 2 ^ (m * 206) := by rw [← Nat.pow_mul]
          _ = 2 ^ (206 * m) := by rw [Nat.mul_comm]
      rw [hc] at ha; exact ha
    have hexp : 206 * m ≤ m * gowersScaleDiv D₁ := by
      rw [hSD_eq]
      have hG2 : 1 ≤ G * G := Nat.mul_pos hG_pos hG_pos
      have h1 : 206 ≤ 4096 * (G * G) := by omega
      have h2 := Nat.mul_le_mul_left m h1
      rw [Nat.mul_comm 206 m]; exact h2
    have hle_N := Nat.le_trans h1 (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) hN_ge_2m)
    exact Nat.le_trans hle_N (by omega)
  -- 3. Apply `four_ap_free_weighted_u3`!
  have hD_le_D₁ : N / A.length + 1 ≤ D₁ := by
    have hdiv : N / A.length ≤ D₀ := (Nat.div_le_iff_le_mul_add_pred hApos).mpr (by rw [Nat.mul_comm]; omega)
    dsimp only [D₁]; omega
  have hN_large_u3 : 64 * (N / A.length + 1) ^ 4 ≤ N := by
    have h1 : (N / A.length + 1) ^ 4 ≤ D₁ ^ 4 := Nat.pow_le_pow_left hD_le_D₁ 4
    have h2 : D₁ ^ 4 ≤ D₁ ^ 21 := Nat.pow_le_pow_right hD₁_pos (by decide)
    have h3 : 64 * D₁ ^ 21 ≤ K_u3 := by
      dsimp only [K_u3]; exact Nat.mul_le_mul_right _ (by decide : 64 ≤ 2 ^ 112)
    have h4 : K_u3 ≤ K_C := by
      dsimp only [K_C]; unfold gowersKC
      have := Nat.le_mul_of_pos_left K_u3 (by decide : 0 < 524288)
      exact Nat.le_trans this (Nat.le_mul_of_pos_right _ hG_pos)
    have h5 : K_C ≤ L_out := hKC_le_Lout
    have h6 : L_out ≤ 2 ^ (m * gowersScaleDiv D₁) := by
      dsimp only [L_out]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_mul_of_pos_right m hSD_pos)
    have h7 : L_out ≤ N := Nat.le_trans h6 hN_ge_2m
    have h8 : 64 * (N / A.length + 1) ^ 4 ≤ 64 * D₁ ^ 21 := Nat.mul_le_mul_left 64 (Nat.le_trans h1 h2)
    exact Nat.le_trans h8 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 h7)))
  have ⟨hf_bd, hf_ext, hf_mean, hU3_raw⟩ := four_ap_free_weighted_u3 hN32 hA hApos hP_prime hP_gt (by omega : P ≤ 8 * N) hN_large_u3
  let α := QRat.mkPos (A.length : Int) N (by omega)
  let f : Nat → QRat := fun x => (if x ∈ A then QRat.one else QRat.zero) - α * (if x < N then QRat.one else QRat.zero)
  -- Upgrade `K_u3(D)` to `K_u3(D₁)`!
  have hU3 : QRat.ofNat (P * P * P * P) ≤ QRat.ofNat K_u3 * U3Raw P f := by
    have hK_mono : 2 ^ 112 * (N / A.length + 1) ^ 21 ≤ K_u3 :=
      Nat.mul_le_mul_left (2 ^ 112) (Nat.pow_le_pow_left hD_le_D₁ 21)
    have hU3_nn : QRat.zero ≤ U3Raw P f := by
      let U := U3Raw P f; let K0 := 2 ^ 112 * (N / A.length + 1) ^ 21
      have hK0_pos : 0 < K0 := Nat.mul_pos (pow2_pos 112) (Nat.pow_pos (Nat.succ_pos _))
      change ((P * P * P * P : Nat) : Int) * ((1 * U.den : Nat) : Int) ≤ ((K0 : Int) * U.num) * 1 at hU3_raw
      change (0 : Int) * (U.den : Int) ≤ U.num * 1
      have hUd := QRat.den_int_pos U
      have hP4 : (0 : Int) < ((P * P * P * P : Nat) : Int) := by
        have : 0 < P * P * P * P := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hPpos hPpos) hPpos) hPpos; omega
      have : (0 : Int) < (K0 : Int) * U.num := by
        have hl := Int.mul_pos hP4 (by simp only [Int.natCast_mul, Int.natCast_one]; omega : (0 : Int) < ((1 * U.den : Nat) : Int))
        omega
      by_cases hneg : U.num < 0
      · have := Int.mul_neg_of_pos_of_neg (by omega : (0 : Int) < (K0 : Int)) hneg; omega
      · omega
    exact QRat.le_trans hU3_raw (QRat.mul_le_mul_of_nonneg_right
      (by unfold QRat.ofNat; change ((2 ^ 112 * (N / A.length + 1) ^ 21 : Nat) : Int) * 1 ≤ (K_u3 : Int) * 1
          rw [Int.mul_one, Int.mul_one]; exact Int.ofNat_le.mpr hK_mono) hU3_nn)
  -- 4. Instantiate `RatRootOfUnity P E` for huge `E` and call `u3_to_local_quad_corr`!
  let E := 2 ^ 20 * P ^ 9 * 5 ^ P * K_u3 ^ 4 * G + 2 ^ 20 * K_C
  have hE1 : 1 ≤ E := Nat.le_trans (Nat.mul_pos (by decide) hKC_pos) (Nat.le_add_left _ _)
  obtain ⟨R⟩ := exists_ratRootOfUnity P hP3 E hE1
  have hL_lb : 2 * G ≤ L + 1 := by
    have hG_le_KC : G ≤ K_C := by
      dsimp only [K_C]; unfold gowersKC; exact Nat.le_mul_of_pos_left G (Nat.mul_pos (by decide) hKu3_pos)
    have hLout_le_L : L_out ≤ L := by
      dsimp only [L]; calc L_out = L_out ^ 1 := (Nat.pow_one L_out).symm
        _ ≤ L_out ^ 205 := Nat.pow_le_pow_right hLout_pos (by decide)
    have h2G : 2 * G ≤ 64 * K_C := Nat.mul_le_mul (by decide) hG_le_KC
    exact Nat.le_trans h2G (Nat.le_trans h64KC_le_Lout (Nat.le_trans hLout_le_L (Nat.le_succ L)))
  have hL_ub2 : 64 * K_u3 * G * L ≤ P := by
    have h1 : 64 * K_u3 * G ≤ 64 * K_C := by
      have hKG : K_u3 * G ≤ K_C := by
        dsimp only [K_C]; unfold gowersKC
        show K_u3 * G ≤ 524288 * K_u3 * G
        rw [Nat.mul_assoc 524288 K_u3 G]; exact Nat.le_mul_of_pos_left (K_u3 * G) (by decide)
      rw [Nat.mul_assoc 64 K_u3 G]; exact Nat.mul_le_mul_left 64 hKG
    exact Nat.le_trans (Nat.mul_le_mul_right L h1) h64KCL_le_P
  obtain ⟨w₁, c_neg, β, hw₁_1, hw₁_lt, _, _, hQ_corr⟩ :=
    u3_to_local_quad_corr hP_prime hP128 hKu3_pos f hf_bd hU3 hL_pos hL_lb hL_ub1 hL_ub2 (Nat.le_add_right _ _) R
  -- 5. Stage A (`quad_corr_to_linear_blocks`)!
  let g : Nat → QRat := fun t => f ((t * w₁) % P)
  have hg_bd : ∀ t, qAbs (g t) ≤ QRat.one := fun t => hf_bd _ (Nat.mod_lt _ hPpos)
  have hrem_A : 4 * K_q * M₂ * L₁ ≤ L := by
    have h1 : 4 * K_q ≤ L_out := Nat.le_trans (by rw [hKC_eq]; exact Nat.mul_le_mul_right K_q (by decide)) hKC_le_Lout
    have h2 : M₂ * L₁ = L_out ^ 204 := by dsimp only [M₂, L₁]; rw [← Nat.pow_add]
    have h3 : L = L_out * L_out ^ 204 := by dsimp only [L]; rw [← Nat.pow_succ']
    have h4 : 4 * K_q * M₂ * L₁ = (4 * K_q) * (M₂ * L₁) := Nat.mul_assoc (4 * K_q) M₂ L₁
    rw [h4, h2, h3]; exact Nat.mul_le_mul_right _ h1
  have hphase_A : 512 * K_q * (L₁ * L₁) ≤ K₂ := by
    have h1 : 512 * K_q ≤ L_out ^ 2 := by
      have ha : 512 * K_q ≤ L_out := Nat.le_trans (by rw [hKC_eq]; exact Nat.mul_le_mul_right K_q (by decide)) hKC_le_Lout
      calc 512 * K_q ≤ L_out := ha
        _ = L_out ^ 1 := (Nat.pow_one L_out).symm
        _ ≤ L_out ^ 2 := Nat.pow_le_pow_right hLout_pos (by decide)
    have h2 : L₁ * L₁ = L_out ^ 22 := by dsimp only [L₁]; rw [← Nat.pow_add]
    have h3 : K₂ = L_out ^ 2 * L_out ^ 22 := by dsimp only [K₂]; rw [← Nat.pow_add]
    rw [h2, h3]; exact Nat.mul_le_mul_right _ h1
  have hEA : 64 * K_q ≤ E := by
    have h1 : 64 * K_q ≤ 2 ^ 20 * K_C := by
      rw [hKC_eq, ← Nat.mul_assoc (2 ^ 20) 1024 K_q]
      exact Nat.mul_le_mul_right K_q (by decide : 64 ≤ 2 ^ 20 * 1024)
    exact Nat.le_trans h1 (Nat.le_add_left _ _)
  obtain ⟨d₁, F₁, hd₁_1, hd₁_M₂, hF₁_nd, hF₁_lt, hF₁_step, hF₁_le, hF₁_gap, hA_lb⟩ :=
    quad_corr_to_linear_blocks hP128 hE1 hL_pos hL₁_pos hKq_pos hK₂_ge2 hM₂_heil hrem_A hphase_A
      hEA R g hg_bd β hQ_corr
  -- 6. Stage B (`linear_blocks_to_real_blocks`)!
  have hrem_B : 4 * (16 * K_q) * M₁ * L₂ ≤ L₁ := by
    have h1 : 4 * (16 * K_q) ≤ L_out := by
      have : 4 * (16 * K_q) ≤ K_C := by
        rw [hKC_eq, ← Nat.mul_assoc 4 16 K_q]; exact Nat.mul_le_mul_right K_q (by decide)
      exact Nat.le_trans this hKC_le_Lout
    have h2 : M₁ * L₂ = L_out ^ 10 := by dsimp only [M₁, L₂]; rw [← Nat.pow_add]
    have h3 : L₁ = L_out * L_out ^ 10 := by dsimp only [L₁]; rw [← Nat.pow_succ']
    have h4 : 4 * (16 * K_q) * M₁ * L₂ = (4 * (16 * K_q)) * (M₁ * L₂) := Nat.mul_assoc (4 * (16 * K_q)) M₁ L₂
    rw [h4, h2, h3]; exact Nat.mul_le_mul_right _ h1
  have hphase_B : 512 * (16 * K_q) * L₂ ≤ M₁ := by
    have h1 : 512 * (16 * K_q) ≤ L_out ^ 2 := by
      have ha : 512 * (16 * K_q) ≤ 64 * K_C := by
        rw [hKC_eq, ← Nat.mul_assoc 512 16 K_q, ← Nat.mul_assoc 64 1024 K_q]
        exact Nat.mul_le_mul_right K_q (by decide)
      calc 512 * (16 * K_q) ≤ L_out := Nat.le_trans ha h64KC_le_Lout
        _ = L_out ^ 1 := (Nat.pow_one L_out).symm
        _ ≤ L_out ^ 2 := Nat.pow_le_pow_right hLout_pos (by decide)
    have h2 : M₁ = L_out ^ 2 * L₂ := by dsimp only [M₁, L₂]; rw [← Nat.pow_add]
    rw [h2]; exact Nat.mul_le_mul_right _ h1
  have hEB : 64 * (16 * K_q) ≤ E := by
    have h1 : 64 * (16 * K_q) ≤ 2 ^ 20 * K_C := by
      rw [hKC_eq, ← Nat.mul_assoc 64 16 K_q, ← Nat.mul_assoc (2 ^ 20) 1024 K_q]
      exact Nat.mul_le_mul_right K_q (by decide : 64 * 16 ≤ 2 ^ 20 * 1024)
    exact Nat.le_trans h1 (Nat.le_add_left _ _)
  obtain ⟨F₂, hF₂_nd, hF₂_lt, hF₂_step, hF₂_le_F₁, hF₂_gap, hB_lb⟩ :=
    linear_blocks_to_real_blocks hP128 hE1 hL₁_pos hL₂_pos hM₁_pos (Nat.mul_pos (by decide) hKq_pos)
      hrem_B hphase_B hEB R g hg_bd d₁ hd₁_1 hd₁_M₂ F₁ hF₁_nd hF₁_lt hF₁_step hF₁_le hA_lb
  -- 7. Stage C (`real_blocks_to_integer_ap_increment`)!
  let K_B := 256 * K_q
  have hKB_eq : 16 * (16 * K_q) = K_B := by dsimp only [K_B]; rw [← Nat.mul_assoc]
  rw [hKB_eq] at hB_lb
  have hKC_4KB : 4 * K_B = K_C := by dsimp only [K_B]; rw [hKC_eq, ← Nat.mul_assoc]
  have hM₂_ltP : M₂ < P := by
    have h1 : M₂ ≤ L := Nat.pow_le_pow_right hLout_pos (by decide)
    have h2 : L < 64 * K_C * L := by
      have hgt1 : 1 < 64 * K_C := by have := Nat.mul_le_mul_left 64 hKC_pos; omega
      have := Nat.mul_lt_mul_of_pos_right hgt1 hL_pos; rwa [Nat.one_mul] at this
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h64KCL_le_P)
  have hM₁_ltP : M₁ < P := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hLout_pos (by decide : 6 ≤ 193)) hM₂_ltP
  have hM₀_ltP : M₀ < P := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hLout_pos (by decide : 2 ≤ 193)) hM₂_ltP
  have hrem_C : 4 * K_B * M₀ * L_out ≤ L₂ := by
    have h1 : 4 * K_B ≤ L_out := by rw [hKC_4KB]; exact hKC_le_Lout
    have h2 : M₀ * L_out = L_out ^ 3 := by dsimp only [M₀]; rfl
    have h3 : L₂ = L_out * L_out ^ 3 := by dsimp only [L₂]; rw [← Nat.pow_succ']
    have h4 : 4 * K_B * M₀ * L_out = (4 * K_B) * (M₀ * L_out) := Nat.mul_assoc (4 * K_B) M₀ L_out
    rw [h4, h2, h3]; exact Nat.mul_le_mul_right _ h1
  have hcollar_ok : 64 * (4 * K_B) * L_out ≤ M₀ := by
    rw [hKC_4KB]
    have h1 : M₀ = L_out * L_out := by dsimp only [M₀]; simp [Nat.pow_succ]
    rw [h1]; exact Nat.mul_le_mul_right L_out h64KC_le_Lout
  -- Verify total uncovered mass `hU_ok`: `(P - F₂.length * L₂) + F₂.length * (M₀ * L_out) ≤ P / (16 * K_B)`!
  have hU_ok : (P - F₂.length * L₂) + F₂.length * (M₀ * L_out) ≤ P / (16 * K_B) := by
    have h16KB : 16 * K_B = 4 * K_C := by
      rw [← hKC_4KB, ← Nat.mul_assoc 4 4 K_B]
    rw [h16KB]
    have h16KC_le_Lout : 16 * K_C ≤ L_out := Nat.le_trans (Nat.mul_le_mul_right K_C (by decide)) h64KC_le_Lout
    have hp1 : L ≤ P / (16 * K_C) := by
      have h1 : L * (16 * K_C) ≤ 64 * K_C * L := by
        rw [Nat.mul_comm L (16 * K_C)]; exact Nat.mul_le_mul_right L (Nat.mul_le_mul_right K_C (by decide))
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hKC_pos)).mpr (Nat.le_trans h1 h64KCL_le_P)
    have hp2 : (P / L) * (d₁ * L₁) ≤ P / (16 * K_C) := by
      have hratio : 16 * K_C * (M₂ * L₁) ≤ L := by
        have h2 : M₂ * L₁ = L_out ^ 204 := by dsimp only [M₂, L₁]; rw [← Nat.pow_add]
        have h3 : L = L_out * L_out ^ 204 := by dsimp only [L]; rw [← Nat.pow_succ']
        rw [h2, h3]; exact Nat.mul_le_mul_right _ h16KC_le_Lout
      have h1 : (P / L) * (d₁ * L₁) * (16 * K_C) ≤ (P / L) * L := by
        have ha : d₁ * L₁ ≤ M₂ * L₁ := Nat.mul_le_mul_right L₁ hd₁_M₂
        have hb := Nat.mul_le_mul_left (16 * K_C) ha
        have hc := Nat.mul_le_mul_left (P / L) (Nat.le_trans hb hratio)
        have hre : (P / L) * (d₁ * L₁) * (16 * K_C) = (P / L) * (16 * K_C * (d₁ * L₁)) := by
          rw [Nat.mul_assoc, Nat.mul_comm (d₁ * L₁) (16 * K_C)]
        rw [hre]; exact hc
      have h2 := Nat.le_trans h1 (Nat.div_mul_le_self P L)
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hKC_pos)).mpr h2
    have hp3 : F₁.length * (M₁ * L₂) ≤ P / (16 * K_C) := by
      have hratio : 16 * K_C * (M₁ * L₂) ≤ L₁ := by
        have h2 : M₁ * L₂ = L_out ^ 10 := by dsimp only [M₁, L₂]; rw [← Nat.pow_add]
        have h3 : L₁ = L_out * L_out ^ 10 := by dsimp only [L₁]; rw [← Nat.pow_succ']
        rw [h2, h3]; exact Nat.mul_le_mul_right _ h16KC_le_Lout
      have h1 : F₁.length * (M₁ * L₂) * (16 * K_C) ≤ F₁.length * L₁ := by
        have hre : F₁.length * (M₁ * L₂) * (16 * K_C) = F₁.length * (16 * K_C * (M₁ * L₂)) := by
          rw [Nat.mul_assoc, Nat.mul_comm (M₁ * L₂) (16 * K_C)]
        rw [hre]; exact Nat.mul_le_mul_left F₁.length hratio
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hKC_pos)).mpr (Nat.le_trans h1 hF₁_le)
    have hp4 : F₂.length * (M₀ * L_out) ≤ P / (16 * K_C) := by
      have hratio : 16 * K_C * (M₀ * L_out) ≤ L₂ := by
        have h2 : M₀ * L_out = L_out ^ 3 := by dsimp only [M₀]; rfl
        have h3 : L₂ = L_out * L_out ^ 3 := by dsimp only [L₂]; rw [← Nat.pow_succ']
        rw [h2, h3]; exact Nat.mul_le_mul_right _ h16KC_le_Lout
      have h1 : F₂.length * (M₀ * L_out) * (16 * K_C) ≤ F₂.length * L₂ := by
        have hre : F₂.length * (M₀ * L_out) * (16 * K_C) = F₂.length * (16 * K_C * (M₀ * L_out)) := by
          rw [Nat.mul_assoc, Nat.mul_comm (M₀ * L_out) (16 * K_C)]
        rw [hre]; exact Nat.mul_le_mul_left F₂.length hratio
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hKC_pos)).mpr (Nat.le_trans h1 (Nat.le_trans hF₂_le_F₁ hF₁_le))
    have h4div : 4 * (P / (16 * K_C)) ≤ P / (4 * K_C) := by
      have h1 : (4 * (P / (16 * K_C))) * (4 * K_C) ≤ P := by
        have hrew : (4 * (P / (16 * K_C))) * (4 * K_C) = (16 * K_C) * (P / (16 * K_C)) := by
          calc (4 * (P / (16 * K_C))) * (4 * K_C)
              = 4 * 4 * ((P / (16 * K_C)) * K_C) := nat_mul4_swap 4 (P / (16 * K_C)) 4 K_C
            _ = 16 * (K_C * (P / (16 * K_C))) := by rw [Nat.mul_comm (P / (16 * K_C)) K_C]
            _ = (16 * K_C) * (P / (16 * K_C)) := (Nat.mul_assoc 16 K_C _).symm
        rw [hrew]; exact Nat.mul_div_le P (16 * K_C)
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hKC_pos)).mpr h1
    omega
  obtain ⟨a_star, step_star, hst1, ha_ltN, hinc⟩ :=
    real_blocks_to_integer_ap_increment hP_prime hP_gt hN32 hL₂_pos hLout_pos hM₀_pos (Nat.mul_pos (by decide) hKq_pos)
      hw₁_1 hw₁_lt hd₁_1 hd₁_M₂ hM₀_ltP hM₁_ltP hM₂_ltP hrem_C hcollar_ok f hf_bd hf_ext hf_mean
      F₂ hF₂_nd hF₂_lt hF₂_step (Nat.le_trans hF₂_le_F₁ hF₁_le) hU_ok hB_lb
  rw [hKC_4KB] at hinc
  -- 8. Pull back `A` onto `Q* = {a_star + u * step_star : u < L_out}`!
  let A' : List Nat := (List.range L_out).filter (fun u => decide (a_star + u * step_star ∈ A))
  have hA'_4ap : isFourAPFreeZ L_out A' := by
    refine ⟨List.Pairwise.filter _ List.nodup_range,
      fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1,
      fun x d hd hx h1 h2 h3 => ?_⟩
    have hxA : a_star + x * step_star ∈ A := of_decide_eq_true (List.mem_filter.mp hx).2
    have h1A : a_star + (x + d) * step_star ∈ A := of_decide_eq_true (List.mem_filter.mp h1).2
    have h2A : a_star + (x + 2 * d) * step_star ∈ A := of_decide_eq_true (List.mem_filter.mp h2).2
    have h3A : a_star + (x + 3 * d) * step_star ∈ A := of_decide_eq_true (List.mem_filter.mp h3).2
    have e1 : a_star + (x + d) * step_star = (a_star + x * step_star) + d * step_star := by rw [Nat.add_mul, Nat.add_assoc]
    have e2 : a_star + (x + 2 * d) * step_star = (a_star + x * step_star) + 2 * (d * step_star) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have e3 : a_star + (x + 3 * d) * step_star = (a_star + x * step_star) + 3 * (d * step_star) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [e1] at h1A; rw [e2] at h2A; rw [e3] at h3A
    exact hA.2.2 (a_star + x * step_star) (d * step_star) (Nat.mul_pos hd hst1) hxA h1A h2A h3A
  -- Compute exact sum `rSum (List.range L_out) (fun u => f (a_star + u * step_star)) ≈q QRat.ofNat A'.length - QRat.ofNat L_out * α`!
  have hsum_f_Q : rSum (List.range L_out) (fun u => f (a_star + u * step_star)) ≈q
      QRat.ofNat A'.length - QRat.ofNat L_out * α := by
    have hpt : ∀ u ∈ List.range L_out,
        f (a_star + u * step_star) ≈q (if a_star + u * step_star ∈ A then QRat.one else QRat.zero) - α := by
      intro u hu; rw [List.mem_range] at hu
      have hltN : a_star + u * step_star < N := by
        have : u * step_star ≤ (L_out - 1) * step_star := Nat.mul_le_mul_right step_star (by omega)
        omega
      dsimp only [f]; simp only [hltN, ite_true]
      exact QRat.eqv_sub_congr (QRat.eqv_refl _) (QRat.mul_one_eqv α)
    have hcnt : ∀ l : List Nat,
        rSum l (fun u => if a_star + u * step_star ∈ A then QRat.one else QRat.zero) ≈q
        QRat.ofNat (l.filter (fun u => decide (a_star + u * step_star ∈ A))).length := by
      intro l; induction l with
      | nil => simp [rSum, QRat.ofNat]; decide
      | cons u us ih =>
        simp only [rSum, List.filter_cons]
        by_cases hm : a_star + u * step_star ∈ A
        · have hd : decide (a_star + u * step_star ∈ A) = true := decide_eq_true hm
          rw [hd]; simp only [hm, ite_true, List.length_cons]
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) (by
            unfold QRat.eqv QRat.one QRat.ofNat
            let k := (us.filter (fun u => decide (a_star + u * step_star ∈ A))).length
            change (1 * 1 + (k : Int) * 1) * 1 = ((k + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
            simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; omega)
        · have hd : decide (a_star + u * step_star ∈ A) = false := decide_eq_false hm
          rw [hd]; simp only [hm, ite_false]
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) (QRat.zero_add_eqv _)
    have s1 := rSum_eqv_congr (List.range L_out) hpt
    have s2 := rSum_sub (List.range L_out) (fun u => if a_star + u * step_star ∈ A then QRat.one else QRat.zero) (fun _ => α)
    have s3 := rSum_const (List.range L_out) α
    rw [List.length_range] at s3
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_sub_congr (hcnt (List.range L_out)) s3))
  have hinc_eq := QRat.le_of_eqv_right hinc (QRat.eqv_mul_congr (QRat.eqv_refl _) hsum_f_Q)
  -- Extract exact density increment AND `0 < A'.length`!
  have hdens_inc : α + QRat.mkPos 1 (4 * K_C) (Nat.mul_pos (by decide) hKC_pos) ≤ QRat.mkPos (A'.length : Int) L_out (pow2_pos m) := by
    change (L_out : Int) * ((1 * (1 * (1 * N)) : Nat) : Int) ≤
      (((4 * K_C : Nat) : Int) * ((A'.length : Int) * ((1 * N : Nat) : Int) - ((L_out : Int) * (A.length : Int)) * 1)) * 1 at hinc_eq
    change ((A.length : Int) * ((4 * K_C : Nat) : Int) + 1 * (N : Int)) * (L_out : Int) ≤
      (A'.length : Int) * ((N * (4 * K_C) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one] at hinc_eq ⊢
    rw [Int.mul_sub] at hinc_eq
    have h1 : (L_out : Int) * (N : Int) = (N : Int) * (L_out : Int) := Int.mul_comm _ _
    have h2 : ((4 : Nat) : Int) * (K_C : Int) * ((L_out : Int) * (A.length : Int)) =
        (A.length : Int) * (((4 : Nat) : Int) * (K_C : Int)) * (L_out : Int) := by
      rw [Int.mul_comm (L_out : Int) (A.length : Int), ← Int.mul_assoc, Int.mul_comm (((4 : Nat) : Int) * (K_C : Int)) (A.length : Int)]
    have h3 : ((4 : Nat) : Int) * (K_C : Int) * ((A'.length : Int) * (N : Int)) =
        (A'.length : Int) * ((N : Int) * (((4 : Nat) : Int) * (K_C : Int))) := by
      rw [Int.mul_comm (((4 : Nat) : Int) * (K_C : Int)), Int.mul_assoc]
    rw [h1, h2, h3] at hinc_eq
    rw [Int.add_mul]
    omega
  have hA'_pos : 0 < A'.length := by
    by_cases h0 : A'.length = 0
    · rw [h0] at hdens_inc
      change ((A.length : Int) * ((4 * K_C : Nat) : Int) + 1 * (N : Int)) * (L_out : Int) ≤
        (0 : Int) * ((N * (4 * K_C) : Nat) : Int) at hdens_inc
      have h1 : (0 : Int) < ((A.length : Int) * ((4 * K_C : Nat) : Int) + 1 * (N : Int)) * (L_out : Int) :=
        Int.mul_pos (by have := Int.mul_nonneg (Int.natCast_nonneg A.length) (Int.natCast_nonneg (4 * K_C)); omega) (by omega)
      omega
    · omega
  exact ⟨A', hLout_2, hA'_4ap, hA'_pos, hdens_inc⟩

/-! ### Section 5: Unconditional All-`N` Gowers (1998) Theorem & Double-Exponential Density Zero -/

/-- Elementary `Nat.log2` product bound: `Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1`. -/
private theorem nat_log2_mul_le (a b : Nat) :
    Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
      have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        have h := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        rw [← Nat.pow_add] at h
        have hexp : Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 := by omega
        rwa [hexp] at h
      by_cases hgt : Nat.log2 a + Nat.log2 b + 2 ≤ Nat.log2 (a * b)
      · have hle := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt)
          (Nat.log2_self_le (Nat.mul_ne_zero ha hb))
        omega
      · omega

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem nat_log2_pow_le (a k : Nat) : Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (nat_log2_mul_le (a ^ m) a) (by omega)

private theorem nat_log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have h1 : k ≤ Nat.log2 (2 ^ k) := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr (Nat.le_refl _)
  have h2 : ¬ (k + 1 ≤ Nat.log2 (2 ^ k)) := by
    intro h
    have hle := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h) (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide))))
    have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  omega

private theorem nat_log2_pow2_mul_pow_le {x a b d : Nat} (h : x ≤ pow2 a * powN d b) :
    Nat.log2 x ≤ a + b * (Nat.log2 d + 1) + 1 := by
  have h1 := nat_log2_mono h
  have h2 := nat_log2_mul_le (pow2 a) (powN d b)
  have hlogp : Nat.log2 (pow2 a) = a := nat_log2_two_pow a
  rw [hlogp] at h2
  have h3 : Nat.log2 (powN d b) ≤ b * (Nat.log2 d + 1) := nat_log2_pow_le d b
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_left h3 a) 1))

private theorem nat_log2_le_self (n : Nat) : Nat.log2 n ≤ n := by
  by_cases h0 : n = 0
  · rw [h0]; decide
  · have hpow : ∀ k : Nat, k ≤ 2 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ m ihm =>
        have hpos : 1 ≤ 2 ^ m := pow2_pos m
        rw [Nat.pow_succ, Nat.mul_two]; omega
    exact Nat.le_trans (hpow (Nat.log2 n)) (Nat.log2_self_le h0)

/-- Clean symbolic polynomial upper bounds on `gowersG`, `gowersKC`, `gowersScaleDiv`, and `gowersLogThreshold`! -/
private theorem gowers_constants_poly_bound (D₁ : Nat) (_hD₁ : 1 ≤ D₁) :
    gowersG (2 ^ 112 * D₁ ^ 21) ≤ pow2 56560 * powN D₁ 10080 ∧
    gowersKC D₁ ≤ pow2 56700 * powN D₁ 10101 ∧
    gowersScaleDiv D₁ ≤ pow2 113140 * powN D₁ 20160 := by
  let K_u3 := 2 ^ 112 * D₁ ^ 21
  have hKE : gowersKE K_u3 ≤ pow2 467 * powN D₁ 84 := by
    have heq : gowersKE K_u3 = pow2 467 * powN D₁ 84 := by
      unfold gowersKE; dsimp only [K_u3]
      change 524288 * (pow2 112 * powN D₁ 21) ^ 4 = pow2 467 * powN D₁ 84
      have h524 : (524288 : Nat) = pow2 19 := by unfold pow2; decide
      rw [h524, pow2_mul_pow_pow 19 112 21 D₁ 4,
        show 19 + 112 * 4 = 467 by decide, show 21 * 4 = 84 by decide]
    exact Nat.le_of_eq heq
  have hG : gowersG K_u3 ≤ pow2 56560 * powN D₁ 10080 := by
    have h1 : pow2 42 * (gowersKE K_u3) ^ 10 ≤ pow2 4712 * powN D₁ 840 := by
      have ha := Nat.mul_le_mul_left (pow2 42) (Nat.pow_le_pow_left hKE 10)
      rw [pow2_mul_pow_pow 42 467 84 D₁ 10,
        show 42 + 467 * 10 = 4712 by decide, show 84 * 10 = 840 by decide] at ha
      exact ha
    have h4864 : 4864 ≤ pow2 16 := by unfold pow2; decide
    have h2 := Nat.mul_le_mul h4864 (Nat.pow_le_pow_left h1 12)
    rw [pow2_mul_pow_pow 16 4712 840 D₁ 12,
      show 16 + 4712 * 12 = 56560 by decide, show 840 * 12 = 10080 by decide] at h2
    exact h2
  have hKC : gowersKC D₁ ≤ pow2 56700 * powN D₁ 10101 := by
    unfold gowersKC
    have h1 : 524288 * K_u3 = pow2 131 * powN D₁ 21 := by
      dsimp only [K_u3]
      change 524288 * (pow2 112 * powN D₁ 21) = pow2 131 * powN D₁ 21
      have h524 : (524288 : Nat) = pow2 19 := by unfold pow2; decide
      rw [h524, pow2_mul_shift 19 112 (powN D₁ 21), show 19 + 112 = 131 by decide]
    have h2 : 524288 * K_u3 * gowersG K_u3 ≤ pow2 56691 * powN D₁ 10101 := by
      have ha := Nat.mul_le_mul_left (524288 * K_u3) hG
      rw [h1, pow2_mul_pair 131 21 56560 10080 D₁,
        show 131 + 56560 = 56691 by decide, show 21 + 10080 = 10101 by decide] at ha
      rw [h1]; exact ha
    exact Nat.le_trans h2 (pow2_le_pow2_mul (powN D₁ 10101) (by decide : 56691 ≤ 56700))
  have hSD : gowersScaleDiv D₁ ≤ pow2 113140 * powN D₁ 20160 := by
    unfold gowersScaleDiv
    have h1 := Nat.mul_le_mul hG hG
    rw [pow2_mul_pair 56560 10080 56560 10080 D₁,
      show 56560 + 56560 = 113120 by decide, show 10080 + 10080 = 20160 by decide] at h1
    have h4 : 4096 * gowersG K_u3 * gowersG K_u3 = pow2 12 * (gowersG K_u3 * gowersG K_u3) := by
      have h4096 : (4096 : Nat) = pow2 12 := by unfold pow2; decide
      rw [h4096, Nat.mul_assoc]
    rw [h4]
    have h5 := Nat.mul_le_mul_left (pow2 12) h1
    rw [pow2_mul_shift 12 113120 (powN D₁ 20160), show 12 + 113120 = 113132 by decide] at h5
    exact Nat.le_trans h5 (pow2_le_pow2_mul (powN D₁ 20160) (by decide : 113132 ≤ 113140))
  exact ⟨hG, hKC, hSD⟩

private theorem lin_const_add_mul_le {a b c d : Nat} (hd : 1 ≤ d) (h : a + b ≤ c) :
    a + b * d ≤ c * d := by
  have hm := Nat.mul_le_mul_right d h
  rw [Nat.add_mul] at hm
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right a hd) (b * d)) hm

/-- **SOURCE-ADAPTED UNCONDITIONAL ZERO-MATHLIB GOWERS (1998) QUANTITATIVE `r₄([N])` OVER `ℤ` (`OP-10`):**
    There exist explicit absolute constants `C, K ≥ 1` (`C = 2 ^ 66822`, `K = 10102`) such that for
    EVERY `N ≥ 2` and EVERY 4-AP-free set `A ⊆ [0, N)` with `0 < A.length`:
    `Nat.log2 (Nat.log2 N) ≤ C * (N / A.length + 1) ^ K`,
    i.e. `|A| ≤ C' * N / (log log N)^c` (`c = 1 / 10102`)!
    Zero Mathlib, zero `Real`, zero `Complex`, zero `sorry`, zero custom axioms! -/
private def gowersExpK : Nat := 10102

theorem r4_weighted_explicit :
    ∀ (N : Nat) (A : List Nat), 2 ≤ N → isFourAPFreeZ N A → 0 < A.length →
      Nat.log2 (Nat.log2 N) ≤ 2 ^ 66822 * (N / A.length + 1) ^ 10102 := by
  intro N₀ A₀ hN₀ hA₀ hA₀pos
  let D₀ := N₀ / A₀.length + 1
  have hD₀_pos : 1 ≤ D₀ := Nat.succ_le_succ (Nat.zero_le _)
  let D₁ := D₀ + 1
  have hD₁_pos : 1 ≤ D₁ := by omega
  let inc := 4 * gowersKC D₁
  have hKC_pos : 1 ≤ gowersKC D₁ := gowersKC_pos D₁ hD₁_pos
  have hinc_pos : 1 ≤ inc := Nat.mul_pos (by decide) hKC_pos
  let baseCost := Nat.log2 (gowersLogThreshold D₁) + 5
  let stepCost := Nat.log2 (2 * gowersScaleDiv D₁) + 2
  -- Core induction on `fuel : Nat` (where `fuel = inc - k` tracks how many `1 / inc` density increments remain)!
  have hind : ∀ (fuel k N : Nat) (A : List Nat),
      k + fuel = inc →
      (hN2 : 2 ≤ N) → isFourAPFreeZ N A → 0 < A.length →
      N ≤ D₀ * A.length →
      QRat.mkPos (k : Int) inc hinc_pos ≤ QRat.mkPos (A.length : Int) N (by omega) →
      Nat.log2 (Nat.log2 N) ≤ baseCost + fuel * stepCost := by
    intro fuel; induction fuel with
    | zero =>
      intro k N A hkf hN2 hA hApos _ hdens
      -- `k = inc`, so `1 ≤ |A| / N`, hence `A.length = N`. If `N ≥ 4`, `{0, 1, 2, 3} ⊆ A` is a 4-AP!
      have hAleN : A.length ≤ N := by
        have h := length_le_of_inj_into (l₁ := A) (l₂ := List.range N) id hA.1
          (fun a ha => List.mem_range.mpr (hA.2.1 a ha)) (fun _ _ _ _ h => h)
        rwa [List.length_range] at h
      have hNleA : N ≤ A.length := by
        have hk : k = inc := by omega
        rw [hk] at hdens
        change (inc : Int) * (N : Int) ≤ (A.length : Int) * (inc : Int) at hdens
        have h1 := Int.le_of_mul_le_mul_right (by grind : (N : Int) * (inc : Int) ≤ (A.length : Int) * (inc : Int)) (by omega : (0 : Int) < (inc : Int))
        omega
      by_cases hN4 : N < 4
      · have : Nat.log2 (Nat.log2 N) ≤ 1 := by
          have : Nat.log2 N ≤ 1 := by
            by_cases h2 : N = 2; · rw [h2]; decide
            · have : N = 3 := by omega
              rw [this]; decide
          exact Nat.le_trans (nat_log2_mono this) (by decide)
        dsimp only [baseCost]; omega
      · exfalso
        -- `A.Perm (List.range N)` so `0, 1, 2, 3 ∈ A` — contradicts `isFourAPFreeZ N A`!
        have hall : ∀ x < N, x ∈ A := by
          intro x hx; apply Classical.byContradiction; intro hnot
          have hsub : ∀ a ∈ A, a ∈ (List.range N).filter (fun z => decide (z ≠ x)) := fun a ha =>
            List.mem_filter.mpr ⟨List.mem_range.mpr (hA.2.1 a ha), decide_eq_true (fun h => hnot (h ▸ ha))⟩
          have hle := length_le_of_inj_into id hA.1 hsub (fun _ _ _ _ h => h)
          have hflt : ((List.range N).filter (fun z => decide (z ≠ x))).length < N := by
            have hgen : ∀ l : List Nat, l.Nodup → x ∈ l → (l.filter (fun z => decide (z ≠ x))).length < l.length := by
              intro l; induction l with
              | nil => intro _ hm; simp at hm
              | cons u us ih =>
                intro hnd hm; have ⟨hnu, hnd'⟩ := List.nodup_cons.mp hnd
                simp only [List.filter_cons, List.length_cons]
                by_cases hux : u = x
                · subst hux; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
                  have := List.length_filter_le (fun z => decide (¬z = u)) us; omega
                · have hm' : x ∈ us := by simp only [List.mem_cons] at hm; rcases hm with rfl | h; exact absurd rfl hux; exact h
                  have hd : decide (u ≠ x) = true := decide_eq_true hux
                  rw [hd]; simp only [ite_true, List.length_cons]; have := ih hnd' hm'; omega
            have h := hgen (List.range N) List.nodup_range (List.mem_range.mpr hx)
            rwa [List.length_range] at h
          omega
        exact hA.2.2 0 1 (by decide) (hall 0 (by omega)) (hall 1 (by omega)) (hall 2 (by omega)) (hall 3 (by omega))
    | succ f' ih =>
      intro k N A hkf hN2 hA hApos hAdens hdens
      by_cases hsmall : N < 32 ∨ Nat.log2 N < gowersLogThreshold D₁
      · rcases hsmall with hN32 | hlog
        · have : Nat.log2 (Nat.log2 N) ≤ 3 := by
            have h1 : Nat.log2 N ≤ 5 := by
              exact Nat.le_trans (nat_log2_mono (by omega : N ≤ 32)) (by decide)
            exact Nat.le_trans (nat_log2_mono h1) (by decide)
          dsimp only [baseCost]; omega
        · have : Nat.log2 (Nat.log2 N) ≤ Nat.log2 (gowersLogThreshold D₁) := nat_log2_mono (Nat.le_of_lt hlog)
          dsimp only [baseCost]; omega
      · have hN32 : 32 ≤ N := by omega
        have hN_huge : gowersLogThreshold D₁ ≤ Nat.log2 N := by omega
        obtain ⟨A', hL2, hA'_4ap, hA'_pos, hdens'⟩ :=
          gowers_1998_density_increment hD₀_pos hN32 hA hApos hAdens hN_huge
        let m := Nat.log2 N / gowersScaleDiv D₁
        let L_out := 2 ^ m
        have hSD_pos : 0 < gowersScaleDiv D₁ := gowersScaleDiv_pos D₁ hD₁_pos
        have hm_pos : 1 ≤ m := by
          have : gowersScaleDiv D₁ ≤ gowersLogThreshold D₁ := by
            unfold gowersLogThreshold; exact Nat.le_mul_of_pos_right _ (by omega)
          exact (Nat.le_div_iff_mul_le hSD_pos).mpr (by omega)
        -- Density only increased, so `L_out ≤ D₀ * A'.length` AND `(k + 1) / inc ≤ |A'| / L_out`!
        have hA'_D₀ : L_out ≤ D₀ * A'.length := by
          have h1 : QRat.mkPos 1 D₀ hD₀_pos ≤ QRat.mkPos (A.length : Int) N (by omega) := by
            unfold QRat.mkPos; change 1 * (N : Int) ≤ (A.length : Int) * (D₀ : Int)
            rw [Int.one_mul, Int.mul_comm]
            have hle := Int.ofNat_le.mpr hAdens; rwa [Int.natCast_mul] at hle
          have hstep_nn : QRat.zero ≤ QRat.mkPos 1 (4 * gowersKC D₁) (Nat.mul_pos (by decide) (gowersKC_pos D₁ (by omega))) := by
            unfold QRat.zero QRat.mkPos; change (0 : Int) * ((4 * gowersKC D₁ : Nat) : Int) ≤ 1 * 1; omega
          have h2 : QRat.mkPos (A.length : Int) N (by omega) ≤ QRat.mkPos (A'.length : Int) L_out (pow2_pos m) :=
            qrat_le_of_add_pos_le hstep_nn hdens'
          have h3 := QRat.le_trans h1 h2
          change 1 * (L_out : Int) ≤ (A'.length : Int) * (D₀ : Int) at h3
          rw [Int.one_mul, Int.mul_comm] at h3
          have h4 : (L_out : Int) ≤ ((D₀ * A'.length : Nat) : Int) := by rwa [Int.natCast_mul]
          exact Int.ofNat_le.mp h4
        have hdens_k1 : QRat.mkPos ((k + 1 : Nat) : Int) inc hinc_pos ≤ QRat.mkPos (A'.length : Int) L_out (pow2_pos m) := by
          have hadd := QRat.add_le_add hdens (QRat.le_refl (QRat.mkPos 1 inc hinc_pos))
          have hsum : QRat.mkPos ((k + 1 : Nat) : Int) inc hinc_pos ≈q
              QRat.mkPos (k : Int) inc hinc_pos + QRat.mkPos 1 inc hinc_pos := by
            unfold QRat.eqv QRat.mkPos
            change ((k + 1 : Nat) : Int) * ((inc * inc : Nat) : Int) =
              ((k : Int) * (inc : Int) + 1 * (inc : Int)) * (inc : Int)
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.add_mul, Int.mul_assoc]
          exact QRat.le_trans (QRat.le_of_eqv_left hsum hadd) hdens'
        have hrec := ih (k + 1) L_out A' (by omega) hL2 hA'_4ap hA'_pos hA'_D₀ hdens_k1
        -- `Nat.log2 N ≤ 2 * gowersScaleDiv D₁ * m = 2 * gowersScaleDiv D₁ * Nat.log2 L_out`!
        have hlog_step : Nat.log2 N ≤ (2 * gowersScaleDiv D₁) * Nat.log2 L_out := by
          have h1 : Nat.log2 N < (m + 1) * gowersScaleDiv D₁ := by
            have hd := Nat.div_add_mod (Nat.log2 N) (gowersScaleDiv D₁)
            have hmod := Nat.mod_lt (Nat.log2 N) hSD_pos
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (gowersScaleDiv D₁) m] at *; omega
          have h2 : (m + 1) * gowersScaleDiv D₁ ≤ (2 * gowersScaleDiv D₁) * m := by
            have ha : m + 1 ≤ 2 * m := by omega
            have hb := Nat.mul_le_mul_right (gowersScaleDiv D₁) ha
            have hre : 2 * m * gowersScaleDiv D₁ = (2 * gowersScaleDiv D₁) * m := nat_mul_right_comm 2 m (gowersScaleDiv D₁)
            rwa [hre] at hb
          have hlogL : Nat.log2 L_out = m := nat_log2_two_pow m
          rw [hlogL]; omega
        have hll_step : Nat.log2 (Nat.log2 N) ≤ Nat.log2 (Nat.log2 L_out) + stepCost := by
          have h1 := nat_log2_mono hlog_step
          have h2 := nat_log2_mul_le (2 * gowersScaleDiv D₁) (Nat.log2 L_out)
          dsimp only [stepCost]; omega
        have hmul_s : (f' + 1) * stepCost = f' * stepCost + stepCost := by rw [Nat.add_mul, Nat.one_mul]
        omega
  -- Instantiate `hind` at `fuel = inc, k = 0`!
  have hN₀_D₀ : N₀ ≤ D₀ * A₀.length := by
    dsimp only [D₀]; have hd := Nat.div_add_mod N₀ A₀.length; have hm := Nat.mod_lt N₀ hA₀pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N₀ / A₀.length) A₀.length]; omega
  have hbound_raw := hind inc 0 N₀ A₀ (by omega) hN₀ hA₀ hA₀pos hN₀_D₀
    (by unfold QRat.mkPos; change (0 : Int) * (N₀ : Int) ≤ (A₀.length : Int) * (inc : Int)
        rw [Int.zero_mul]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  -- Finally bound `baseCost + inc * stepCost ≤ pow2 66822 * D₀ ^ 10102` cleanly (zero `omega` on `pow2`, `powN`, or `gowersKC`!)!
  have hD₁_le_2D₀ : D₁ ≤ 2 * D₀ := by dsimp only [D₁]; omega
  have hlogD₁ : Nat.log2 D₁ + 1 ≤ 2 * D₀ := by
    by_cases hD01 : D₀ = 1
    · dsimp only [D₁]; rw [hD01]; decide
    · have := nat_log2_le_self D₁; dsimp only [D₁] at *; omega
  have hlog_KC : Nat.log2 (2 ^ 64 * gowersKC D₁) + 2 ≤ pow2 18 * D₀ := by
    have h1 : Nat.log2 (2 ^ 64 * gowersKC D₁) ≤ 56764 + 10101 * (Nat.log2 D₁ + 1) + 1 := by
      have ⟨_, hKC_ub, _⟩ := gowers_constants_poly_bound D₁ hD₁_pos
      have ha : pow2 64 * gowersKC D₁ ≤ pow2 64 * (pow2 56700 * powN D₁ 10101) := Nat.mul_le_mul_left (pow2 64) hKC_ub
      rw [pow2_mul_shift 64 56700 (powN D₁ 10101), show 64 + 56700 = 56764 by decide] at ha
      exact nat_log2_pow2_mul_pow_le ha
    have h5 : 10101 * (Nat.log2 D₁ + 1) ≤ 20202 * D₀ := by
      have ha := Nat.mul_le_mul_left 10101 hlogD₁
      rw [← Nat.mul_assoc, show 10101 * 2 = 20202 by decide] at ha; exact ha
    have h6 : 56764 + 20202 * D₀ + 1 + 2 ≤ pow2 18 * D₀ := by
      have hre : 56764 + 20202 * D₀ + 1 + 2 = 56767 + 20202 * D₀ := by
        rw [Nat.add_assoc (56764 + 20202 * D₀), Nat.add_comm (56764 + 20202 * D₀), ← Nat.add_assoc]
      rw [hre]
      exact lin_const_add_mul_le hD₀_pos (by unfold pow2; decide : 56767 + 20202 ≤ pow2 18)
    exact Nat.le_trans (Nat.add_le_add_right h1 2)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left h5 56764) 1) 2) h6)
  have hSD_log_only : Nat.log2 (gowersScaleDiv D₁) ≤ 113141 + 40320 * D₀ := by
    have h1 : Nat.log2 (gowersScaleDiv D₁) ≤ 113140 + 20160 * (Nat.log2 D₁ + 1) + 1 := by
      have ⟨_, _, hSD_ub⟩ := gowers_constants_poly_bound D₁ hD₁_pos
      exact nat_log2_pow2_mul_pow_le hSD_ub
    have hd : 20160 * (Nat.log2 D₁ + 1) ≤ 40320 * D₀ := by
      have hmul := Nat.mul_le_mul_left 20160 hlogD₁
      rw [← Nat.mul_assoc, show 20160 * 2 = 40320 by decide] at hmul; exact hmul
    have hre : 113140 + 40320 * D₀ + 1 = 113141 + 40320 * D₀ := by
      rw [Nat.add_comm (113140 + 40320 * D₀) 1, ← Nat.add_assoc]
    exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hd 113140) 1) (Nat.le_of_eq hre))
  have hlog_SD : stepCost ≤ pow2 18 * D₀ := by
    dsimp only [stepCost]
    have h1 := nat_log2_mul_le 2 (gowersScaleDiv D₁)
    have h2 : Nat.log2 2 = 1 := by decide
    rw [h2] at h1
    have hstep : Nat.log2 (2 * gowersScaleDiv D₁) + 2 ≤ 1 + (113141 + 40320 * D₀) + 1 + 2 :=
      Nat.add_le_add_right (Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_left hSD_log_only 1) 1)) 2
    have h6 : 1 + (113141 + 40320 * D₀) + 1 + 2 ≤ pow2 18 * D₀ := by
      have hre : 1 + (113141 + 40320 * D₀) + 1 + 2 = 113145 + 40320 * D₀ := by
        rw [← Nat.add_assoc 1 113141, Nat.add_assoc (1 + 113141 + 40320 * D₀) 1 2,
          Nat.add_comm (1 + 113141 + 40320 * D₀) (1 + 2), ← Nat.add_assoc]
      rw [hre]
      exact lin_const_add_mul_le hD₀_pos (by unfold pow2; decide : 113145 + 40320 ≤ pow2 18)
    exact Nat.le_trans hstep h6
  have hbase_ub : baseCost ≤ pow2 18 * D₀ := by
    dsimp only [baseCost]; unfold gowersLogThreshold
    have h1 := nat_log2_mul_le (gowersScaleDiv D₁) (Nat.log2 (2 ^ 64 * gowersKC D₁) + 2)
    have h3 : Nat.log2 (Nat.log2 (2 ^ 64 * gowersKC D₁) + 2) ≤ Nat.log2 (pow2 18 * D₀) := nat_log2_mono hlog_KC
    have h4 : Nat.log2 (pow2 18 * D₀) ≤ 18 + D₀ + 1 := by
      have ha := nat_log2_mul_le (pow2 18) D₀
      have hlp : Nat.log2 (pow2 18) = 18 := nat_log2_two_pow 18
      rw [hlp] at ha
      have hb := nat_log2_le_self D₀
      exact Nat.le_trans ha (Nat.add_le_add_right (Nat.add_le_add_left hb 18) 1)
    have hcomb := Nat.add_le_add_right (Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add hSD_log_only (Nat.le_trans h3 h4)) 1)) 5
    have htot : (113141 + 40320 * D₀) + (18 + D₀ + 1) + 1 + 5 ≤ pow2 18 * D₀ := by
      have hre : (113141 + 40320 * D₀) + (18 + D₀ + 1) + 1 + 5 = 113166 + 40321 * D₀ := by
        have h61441 : 40320 * D₀ + D₀ = 40321 * D₀ := by
          conv => lhs; rhs; rw [← Nat.one_mul D₀]
          rw [← Nat.add_mul]
        have heq : (113141 + 40320 * D₀) + (18 + D₀ + 1) + 1 + 5 = 113166 + (40320 * D₀ + D₀) := by
          generalize 40320 * D₀ = X; generalize D₀ = Y; omega
        rw [heq, h61441]
      rw [hre]
      exact lin_const_add_mul_le hD₀_pos (by unfold pow2; decide : 113166 + 40321 ≤ pow2 18)
    exact Nat.le_trans hcomb htot
  -- Combine `baseCost + inc * stepCost ≤ pow2 66822 * powN D₀ 10102 ≤ pow2 66822 * powN D₀ 10102`!
  have hD₁_pow : powN D₁ 10101 ≤ pow2 10101 * powN D₀ 10101 := by
    have h1 : powN D₁ 10101 ≤ powN (2 * D₀) 10101 := powN_mono_base hD₁_le_2D₀
    rw [powN_mul_two] at h1; exact h1
  have hinc_ub : inc ≤ pow2 66803 * powN D₀ 10101 := by
    have ⟨_, hKC_ub, _⟩ := gowers_constants_poly_bound D₁ hD₁_pos
    dsimp only [inc]
    have h1 := Nat.mul_le_mul_left 4 hKC_ub
    have h4eq : (4 : Nat) = pow2 2 := by unfold pow2; decide
    rw [h4eq, pow2_mul_shift 2 56700 (powN D₁ 10101), show 2 + 56700 = 56702 by decide] at h1
    have h3 := Nat.le_trans h1 (Nat.mul_le_mul_left (pow2 56702) hD₁_pow)
    rw [pow2_mul_shift 56702 10101 (powN D₀ 10101), show 56702 + 10101 = 66803 by decide] at h3
    exact h3
  have hprod_ub : inc * stepCost ≤ pow2 66821 * powN D₀ 10102 := by
    have h1 := Nat.mul_le_mul hinc_ub hlog_SD
    have h2 : (pow2 66803 * powN D₀ 10101) * (pow2 18 * D₀) = pow2 66821 * powN D₀ 10102 := by
      rw [nat_mul4_swap, pow2_def_add, show 66803 + 18 = 66821 by decide, powN_succ D₀ 10101]
    rwa [h2] at h1
  have hbase_le : baseCost ≤ pow2 66821 * powN D₀ 10102 := by
    have h1 : pow2 18 ≤ pow2 66821 := pow2_def_mono (by decide)
    have h2 : D₀ ≤ powN D₀ 10102 := by
      have haux : ∀ {b n : Nat}, 1 ≤ b → 1 ≤ n → b ≤ powN b n := by
        intro b n hb hn
        cases n with
        | zero => omega
        | succ m =>
          unfold powN; rw [Nat.pow_succ]
          exact Nat.le_mul_of_pos_left b (Nat.pow_pos hb)
      exact haux hD₀_pos (by decide : 1 ≤ 10102)
    exact Nat.le_trans hbase_ub (Nat.mul_le_mul h1 h2)
  have hsum_le : baseCost + inc * stepCost ≤ pow2 66822 * powN D₀ 10102 := by
    have h2 : pow2 66822 = pow2 66821 + pow2 66821 := pow2_def_succ_add 66821
    rw [h2, Nat.add_mul]; exact Nat.add_le_add hbase_le hprod_ub
  have hfin : pow2 66822 * powN D₀ 10102 ≤ pow2 66822 * powN D₀ gowersExpK :=
    Nat.mul_le_mul (pow2_def_mono (by decide : 66822 ≤ 66822))
      (powN_mono_exp hD₀_pos (by unfold gowersExpK; decide))
  rw [powN_eq D₀ gowersExpK] at hfin
  exact Nat.le_trans hbound_raw (Nat.le_trans hsum_le hfin)

/-- **Double-Exponential Integer 4-AP Density-Zero Corollary (`gowers_1998_r4_density_zero`):**
    For EVERY `M ≥ 1`, there exists `N₀` (explicitly `2 ^ (2 ^ (C * (M + 1) ^ K + 1))`) such that
    for EVERY `N ≥ N₀` and EVERY 4-AP-free set `A ⊆ [0, N)`, `M * A.length < N` (i.e. `r₄(N) / N → 0`). -/
theorem gowers_1998_r4_integers_unconditional :
    ∃ C K : Nat, 1 ≤ C ∧ 1 ≤ K ∧
      ∀ (N : Nat) (A : List Nat), 2 ≤ N → isFourAPFreeZ N A → 0 < A.length →
        Nat.log2 (Nat.log2 N) ≤ C * (N / A.length + 1) ^ K :=
  ⟨2^66822, 10102, pow2_def_pos 66822, by decide, r4_weighted_explicit⟩

theorem gowers_1998_r4_density_zero :
    ∀ M : Nat, 1 ≤ M → ∃ N₀ : Nat, ∀ (N : Nat) (A : List Nat),
      N₀ ≤ N → isFourAPFreeZ N A → M * A.length < N := by
  obtain ⟨C, K, hC, _, hbound⟩ := gowers_1998_r4_integers_unconditional
  intro M hM
  let T := C * (M + 1) ^ K + 1
  refine ⟨2 ^ (2 ^ T), ?_⟩
  intro N A hN hA
  have h2le : 2 ≤ N := by
    have hT1 : 1 ≤ T := by omega
    have h2T : 1 ≤ 2 ^ T := Nat.pow_pos (by decide)
    have h22T : 2 ≤ 2 ^ (2 ^ T) := by
      calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
        _ ≤ 2 ^ (2 ^ T) := Nat.pow_le_pow_right (by decide) h2T
    omega
  by_cases hA0 : A.length = 0
  · rw [hA0, Nat.mul_zero]; omega
  · have hApos : 0 < A.length := Nat.pos_of_ne_zero hA0
    apply Classical.byContradiction
    intro hnot
    have hNle : N ≤ M * A.length := by omega
    have hdiv : N / A.length ≤ M := (Nat.div_le_iff_le_mul_add_pred hApos).mpr (by rw [Nat.mul_comm]; omega)
    have hll_lb : T ≤ Nat.log2 (Nat.log2 N) := by
      have h1 : 2 ^ T ≤ Nat.log2 N := by
        have ha := nat_log2_mono hN
        rwa [nat_log2_two_pow] at ha
      have h2 := nat_log2_mono h1
      rwa [nat_log2_two_pow] at h2
    have hll_ub := hbound N A h2le hA hApos
    have hpow_le : (N / A.length + 1) ^ K ≤ (M + 1) ^ K := Nat.pow_le_pow_left (by omega) K
    have hmul_le := Nat.mul_le_mul_left C hpow_le
    dsimp only [T] at hll_lb
    omega

#print axioms r4_weighted_explicit
#print axioms gowers_1998_density_increment
#print axioms gowers_1998_r4_integers_unconditional
#print axioms gowers_1998_r4_density_zero
end M03.WeightedR4
