import CsajbokNagySaturation

/-!
# Sharp Universal Interval `3`-AP Saturation: Exact Global Supremum `√(8/3)`, Asymptotic `6/√17`, Exact `√(4^n)`, and `R`-Complete Rigidity

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
(`[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization sharpening the universal
interval `3`-AP saturation frontier (`CsajbokNagySaturation`, Paper 10) from `√6 ≈ 2.4495`
down to the **exact global supremum over all `N ≥ 1`** and an asymptotic ceiling strictly
below `1.4553 √N`:

## Main Machine-Checked Theorems

1. **Exact `1.0 · √N` Saturation Along All Powers of `4` (`interval_sat3_pow4_exact_sqrt`,
   `cyclic_sat3_pow4_exact_sqrt`):**
   By shifting the base-4 Cantor `R`-complete sets (`R_n = (4^n - 1) / 3`, `|A_n| = 2^n`)
   by `t = R_n`, the full `2A_n - A_n = [-R_n, 2R_n]` range projects without waste onto
   `[0, 4^n)` and `Z / 4^n Z`, slashing Paper 10's infinitely-often constant `√(3/2) ≈ 1.2247`
   down to exact **`1.0000 · √N`**:
   $$s_3([0, 4^n)) \;\le\; 2^n \;=\; \sqrt{4^n}, \qquad s_3(\mathbb{Z}/4^n\mathbb{Z}) \;\le\; 2^n \;=\; \sqrt{4^n} \qquad (\forall n \ge 0).$$

2. **Multi-Branch Shift-Product Engine & Sharp All-`N ≥ 8` Ceiling
   (`interval_sat3_sharp_17_36_all_ge_8`):**
   Lifting `A_n` by four explicit `3`-AP-free shift generators (`S_1 = {0}`,
   `S_5 = {0, 1, 4, 5, 11}`, `S_6 = {0, 1, 3, 7, 8, 10}`, `S_7 = {0, 4, 5, 7, 11, 12, 16}`
   of widths `W = 1, 17, 26, 31`) tiles every octave `(16 · 4^m, 64 · 4^m]` cleanly, proving:
   $$\forall N \ge 8,\qquad 17 \cdot s_3([0, N))^2 < 36 N \quad\Longleftrightarrow\quad
     s_3([0, N)) < \frac{6}{\sqrt{17}} \sqrt{N} \approx 1.45521\,\sqrt{N}.$$

3. **Exact Global Supremum Over ALL `N ≥ 1` (`interval_sat3_N6_exact`,
   `interval_sat3_global_supremum_exact`):**
   Certifying exact `s_3([0, 6)) = 4` (both upper witness `{0, 1, 3, 4}` and kernel-checked
   impossibility of any size `≤ 3` maximal `3`-AP-free subset of `[0, 6)`) determines the
   exact global supremum over all positive integers, attained **uniquely at `N = 6`**:
   $$\sup_{N \ge 1} \frac{s_3([0, N))}{\sqrt{N}} \;=\; \frac{4}{\sqrt{6}} \;=\; \sqrt{\frac{8}{3}} \approx 1.632993\dots$$
   with `3 · s_3([0, N))^2 < 8 N` strictly for every `N ≥ 1, N ≠ 6`.

4. **Exact `R`-Complete Structural Rigidity (`rComplete_end_rigidity`, `rComplete_no_R2_R3`,
   `rComplete_no_card_3_5_6_7`):**
   Every `R`-complete set with `R ≥ 2` must contain `{0, 1, R - 1, R}` (forcing `R ∉ {2, 3}`,
   `|A| ≥ 4`, and `2, R - 2 ∉ A`), and NO `R`-complete set exists of cardinality
   `k ∈ {3, 5, 6, 7}` for any `R : Nat`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SharpIntervalSaturation

open Erdos142Patched
open PrimeBaseSaturation
open CsajbokNagySaturation

/-! ## Section 1. Base-4 Cantor `R`-Complete Sets & Shifted Interval Projection -/

/-- Base `n = 0`: `[0]` is `0`-complete of cardinality `1`. -/
theorem rComplete_zero : IsRComplete 0 [0] ∧ [0].length = 1 := by
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · intro a b c ha hb hc _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    omega
  · intro z hlo hhi
    have hz : z = 0 := by omega
    subst hz
    exact ⟨0, by decide, 0, by decide, by decide⟩

/-- Helper: `3 * maxSpan n + 1 = 4 ^ n` for every `n ≥ 1`. -/
theorem three_maxSpan_add_one (n : Nat) (hn : 1 ≤ n) : 3 * maxSpan n + 1 = 4 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      rw [maxSpan_succ (m + 1) hm]
      have hprev := ih hm
      have hpow : 4 ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) := by
        rw [Nat.pow_succ]; omega
      omega

/-- For EVERY `n : Nat`, there exists an `R_n`-complete set of exact cardinality `2^n`
    where `R_n = (4^n - 1) / 3` satisfies `3 * R_n + 1 = 4^n`. -/
theorem base4_rComplete (n : Nat) :
    ∃ A : List Nat, IsRComplete ((4 ^ n - 1) / 3) A ∧ A.length = 2 ^ n := by
  cases n with
  | zero =>
    exact ⟨[0], rComplete_zero.1, rfl⟩
  | succ m =>
    have hm : 1 ≤ m + 1 := by omega
    have h3 : 3 * maxSpan (m + 1) + 1 = 4 ^ (m + 1) := three_maxSpan_add_one (m + 1) hm
    have hR : (4 ^ (m + 1) - 1) / 3 = maxSpan (m + 1) := by omega
    rw [hR]
    exact rComplete_level_range (m + 1) hm (maxSpan (m + 1)) (minSpan_le_maxSpan (m + 1) hm) (Nat.le_refl _)

/-- Helper: any `3`-AP-free list `A ⊆ [0, N)` whose difference set `2A - A` covers `[0, N - 1]`
    is inclusion-maximal `3`-AP-free in `[0, N)`. -/
theorem isMaximalAP3_of_cov (N : Nat) (A : List Nat)
    (hnod : A.Nodup)
    (hlt : ∀ x, x ∈ A → x < N)
    (h3ap : ∀ a b c, a ∈ A → b ∈ A → c ∈ A → a + c = 2 * b → a = b ∧ b = c)
    (hcov : ∀ x : Nat, x < N → ∃ u, u ∈ A ∧ ∃ v, v ∈ A ∧ 2 * (u : Int) - (v : Int) = (x : Int)) :
    IsMaximalAPFree 3 N A := by
  refine ⟨⟨hnod, hlt, ?_⟩, ?_⟩
  · intro a d hd hterms
    have h0 := hterms 0 (by decide)
    have h1 := hterms 1 (by decide)
    have h2 := hterms 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
    have heq := h3ap a (a + d) (a + 2 * d) h0 h1 h2 (by omega)
    omega
  · intro x hxN hxnot
    obtain ⟨u, hu, v, hv, heq⟩ := hcov x hxN
    have hvu_ne : v ≠ u := by
      intro h; subst h
      have hxv : x = v := by omega
      rw [hxv] at hxnot; exact hxnot hv
    if hlt_vu : v < u then
      refine ⟨v, u - v, by omega, fun i hi => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simpa using List.mem_cons_of_mem x hv
      · have : v + 1 * (u - v) = u := by omega
        rw [this]; exact List.mem_cons_of_mem x hu
      · have : v + 2 * (u - v) = x := by omega
        rw [this]; exact List.mem_cons_self ..
    else
      refine ⟨x, u - x, by omega, fun i hi => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simp
      · have : x + 1 * (u - x) = u := by omega
        rw [this]; exact List.mem_cons_of_mem x hu
      · have : x + 2 * (u - x) = v := by omega
        rw [this]; exact List.mem_cons_of_mem x hv

/-- **Shifted Interval Projection Lemma:** shifting an `R`-complete set `A` by
    `t = max(0, N - 1 - 2R)` yields an inclusion-maximal `3`-AP-free subset of `[0, N)`
    for EVERY `N ∈ [R + 1, 3R + 1]` (recovering the full width `3R + 1` instead of `2R + 1`!). -/
theorem isMaximalAP3_of_shifted_rComplete {R N : Nat} {A : List Nat} (hA : IsRComplete R A)
    (hlo : R + 1 ≤ N) (hhi : N ≤ 3 * R + 1) :
    ∃ B : List Nat, IsMaximalAPFree 3 N B ∧ B.length = A.length := by
  obtain ⟨hnod, hle, h3ap, hcov⟩ := hA
  let t : Nat := if 2 * R + 1 ≤ N then N - 1 - 2 * R else 0
  have ht_le_R : t ≤ R := by dsimp only [t]; split <;> omega
  have ht_hi : R + t < N := by dsimp only [t]; split <;> omega
  have ht_cov : N - 1 ≤ 2 * R + t := by dsimp only [t]; split <;> omega
  refine ⟨A.map (· + t), ?_, List.length_map ..⟩
  apply isMaximalAP3_of_cov N (A.map (· + t)) (nodup_map_add t A hnod)
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have := hle x hx; omega
  · intro a b c ha hb hc heq
    rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
    rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    have h0 := h3ap a0 b0 c0 ha0 hb0 hc0 (by omega)
    omega
  · intro x hxN
    obtain ⟨u, hu, v, hv, heq⟩ := hcov ((x : Int) - (t : Int)) (by omega) (by omega)
    refine ⟨u + t, List.mem_map.mpr ⟨u, hu, rfl⟩, v + t, List.mem_map.mpr ⟨v, hv, rfl⟩, by omega⟩

/-- **Exact `1.0 · √N` Interval Saturation Along ALL Powers of `4`:**
    For EVERY `n : Nat`, `[0, 4^n)` admits an inclusion-maximal `3`-AP-free subset of
    exact cardinality `2^n = √(4^n)`. -/
theorem interval_sat3_pow4_exact_sqrt (n : Nat) :
    ∃ A : List Nat, IsMaximalAPFree 3 (4 ^ n) A ∧ A.length = 2 ^ n := by
  obtain ⟨A, hA, hlen⟩ := base4_rComplete n
  have hpow : 1 ≤ 4 ^ n := Nat.pow_pos (by decide)
  have h3R : 3 * ((4 ^ n - 1) / 3) + 1 = 4 ^ n := by
    cases n with
    | zero => decide
    | succ m =>
      have hm := three_maxSpan_add_one (m + 1) (by omega)
      omega
  obtain ⟨B, hB, hBlen⟩ := isMaximalAP3_of_shifted_rComplete (N := 4 ^ n) hA (by omega) (by omega)
  exact ⟨B, hB, hBlen.trans hlen⟩

/-- **Exact `1.0 · √m` Cyclic Saturation Along ALL Powers of `4`:**
    For EVERY `n : Nat`, `Z / 4^n Z` admits an inclusion-maximal `3`-AP-free subset of
    exact cardinality `2^n = √(4^n)`. -/
theorem cyclic_sat3_pow4_exact_sqrt (n : Nat) :
    ∃ A : List Nat, IsCompleteMod (4 ^ n) A ∧ A.length = 2 ^ n := by
  cases n with
  | zero =>
    refine ⟨[0], ⟨by decide, ?_, ?_, ?_⟩, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · intro a b c ha hb hc hab _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc; omega
    · intro x hx hxnot
      have : x = 0 := by omega
      subst this; exact absurd (by decide : 0 ∈ [0]) hxnot
  | succ m =>
    obtain ⟨A, hA, hlen⟩ := base4_rComplete (m + 1)
    have h3R : 3 * ((4 ^ (m + 1) - 1) / 3) + 1 = 4 ^ (m + 1) := by
      have hm := three_maxSpan_add_one (m + 1) (by omega)
      omega
    exact ⟨A, isCompleteMod_of_rComplete hA (by omega) (by omega), hlen⟩

/-! ## Section 2. Universal Shift-Product Lifting Engine -/

/-- A shift generator `(M, negW, posW, S)` is a `Nodup`, `3`-AP-free list `S ⊆ [0, M]`
    whose difference set `2S - S` covers every integer in `[-negW, posW]` with `M ≤ posW`. -/
def IsShiftGen (M negW posW : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧
  (∀ s, s ∈ S → s ≤ M) ∧
  M ≤ posW ∧
  (∀ a b c, a ∈ S → b ∈ S → c ∈ S → a + c = 2 * b → a = b ∧ b = c) ∧
  (∀ z : Int, -(negW : Int) ≤ z → z ≤ (posW : Int) →
    ∃ u, u ∈ S ∧ ∃ v, v ∈ S ∧ 2 * (u : Int) - (v : Int) = z)

/-- Cartesian shift product `A + L · S`. -/
def shiftProd (L : Nat) (A S : List Nat) : List Nat :=
  S.flatMap (fun s => A.map (· + s * L))

private theorem mem_shiftProd {L : Nat} {A S : List Nat} {x : Nat} :
    x ∈ shiftProd L A S ↔ ∃ s, s ∈ S ∧ ∃ a, a ∈ A ∧ a + s * L = x := by
  unfold shiftProd
  simp only [List.mem_flatMap, List.mem_map]

private theorem shiftProd_length (L : Nat) (A : List Nat) :
    ∀ S : List Nat, (shiftProd L A S).length = S.length * A.length
  | [] => by simp [shiftProd]
  | s :: ss => by
    unfold shiftProd
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have ih := shiftProd_length L A ss
    unfold shiftProd at ih
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem shiftProd_nodup {R L : Nat} {A : List Nat}
    (hAnod : A.Nodup) (hAle : ∀ a, a ∈ A → a ≤ R) (hRL : R < L) :
    ∀ S : List Nat, S.Nodup → (shiftProd L A S).Nodup
  | [], _ => List.nodup_nil
  | s :: ss, hSnod => by
    have ⟨hs_not, hss_nod⟩ := List.nodup_cons.mp hSnod
    unfold shiftProd
    simp only [List.flatMap_cons]
    apply nodup_append_of_disjoint
    · exact nodup_map_add (s * L) A hAnod
    · exact shiftProd_nodup hAnod hAle hRL ss hss_nod
    · intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨a1, ha1, rfl⟩
      rcases List.mem_flatMap.mp hx2 with ⟨s2, hs2, hmem2⟩
      rcases List.mem_map.mp hmem2 with ⟨a2, ha2, heq⟩
      have h1 := hAle a1 ha1
      have h2 := hAle a2 ha2
      have hseq : s = s2 := by
        if hlt : s < s2 then
          have : (s + 1) * L ≤ s2 * L := Nat.mul_le_mul_right L hlt
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        else if hgt : s2 < s then
          have : (s2 + 1) * L ≤ s * L := Nat.mul_le_mul_right L hgt
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        else omega
      subst hseq
      exact hs_not hs2

/-- **Universal Shift-Product Interval Coverage Theorem:**
    Given ANY `R`-complete set `A` (`L := 3R + 1`) and ANY shift generator `(M, negW, posW, S)`,
    for EVERY `N` with `M * L + R + 1 ≤ N` and `N ≤ (negW + posW + 1) * L`, there exists an
    inclusion-maximal `3`-AP-free subset `B ⊆ [0, N)` of exact cardinality `|S| * |A|`. -/
theorem rComplete_shift_product_interval {R M negW posW N : Nat} {A S : List Nat}
    (hA : IsRComplete R A) (hS : IsShiftGen M negW posW S)
    (hNlo : M * (3 * R + 1) + R + 1 ≤ N)
    (hNhi : N ≤ (negW + posW + 1) * (3 * R + 1)) :
    ∃ B : List Nat, IsMaximalAPFree 3 N B ∧ B.length = S.length * A.length := by
  let L := 3 * R + 1
  obtain ⟨hAnod, hAle, hA3ap, hAcov⟩ := hA
  obtain ⟨hSnod, hSle, hMpos, hS3ap, hScov⟩ := hS
  let P := shiftProd L A S
  have hPnod : P.Nodup := shiftProd_nodup hAnod hAle (by omega) S hSnod
  have hPlen : P.length = S.length * A.length := shiftProd_length L A S
  have hPle : ∀ x, x ∈ P → x ≤ M * L + R := by
    intro x hx
    rcases mem_shiftProd.mp hx with ⟨s, hs, a, ha, rfl⟩
    have := hSle s hs; have := hAle a ha
    have : s * L ≤ M * L := Nat.mul_le_mul_right L (hSle s hs)
    omega
  have hP3ap : ∀ x y z, x ∈ P → y ∈ P → z ∈ P → x + z = 2 * y → x = y ∧ y = z := by
    intro x y z hx hy hz heq
    rcases mem_shiftProd.mp hx with ⟨s1, hs1, a1, ha1, rfl⟩
    rcases mem_shiftProd.mp hy with ⟨s2, hs2, a2, ha2, rfl⟩
    rcases mem_shiftProd.mp hz with ⟨s3, hs3, a3, ha3, rfl⟩
    have ha1R := hAle a1 ha1; have ha2R := hAle a2 ha2; have ha3R := hAle a3 ha3
    have hs_eq : s1 + s3 = 2 * s2 := by
      have hdiff : ((s1 : Int) + (s3 : Int) - 2 * (s2 : Int)) * (L : Int) =
                   2 * (a2 : Int) - (a1 : Int) - (a3 : Int) := by
        have h2 : ((a1 : Int) + (s1 : Int) * (L : Int)) + ((a3 : Int) + (s3 : Int) * (L : Int)) =
                  2 * ((a2 : Int) + (s2 : Int) * (L : Int)) := by
          have hc := congrArg (fun n : Nat => (n : Int)) heq
          simp only [Int.natCast_add, Int.natCast_mul] at hc
          exact hc
        have h3 : ((s1 : Int) + (s3 : Int) - 2 * (s2 : Int)) * (L : Int) =
                  (s1 : Int) * (L : Int) + (s3 : Int) * (L : Int) - 2 * ((s2 : Int) * (L : Int)) := by
          rw [Int.sub_mul, Int.add_mul, Int.mul_assoc]
        omega
      let k : Int := (s1 : Int) + (s3 : Int) - 2 * (s2 : Int)
      have hk0 : k = 0 := by
        have hk_mul : k * (L : Int) = 2 * (a2 : Int) - (a1 : Int) - (a3 : Int) := hdiff
        if hpos : 1 ≤ k then
          have hleL : (L : Int) ≤ k * (L : Int) := by
            have := Int.mul_le_mul_of_nonneg_right hpos (show (0 : Int) ≤ (L : Int) by omega)
            simpa using this
          omega
        else if hneg : k ≤ -1 then
          have hgeL : k * (L : Int) ≤ -(L : Int) := by
            have := Int.mul_le_mul_of_nonneg_right hneg (show (0 : Int) ≤ (L : Int) by omega)
            simpa using this
          omega
        else omega
      omega
    have ⟨h12, h23⟩ := hS3ap s1 s2 s3 hs1 hs2 hs3 hs_eq
    subst h12; subst h23
    have ⟨ha12, ha23⟩ := hA3ap a1 a2 a3 ha1 ha2 ha3 (by omega)
    subst ha12; subst ha23
    exact ⟨rfl, rfl⟩
  -- Coverage of 2P - P on [-(negW : Int) * L - R, (posW : Int) * L + 2 * R]:
  have hPcov : ∀ w : Int, -(negW : Int) * (L : Int) - (R : Int) ≤ w →
      w ≤ (posW : Int) * (L : Int) + 2 * (R : Int) →
      ∃ x, x ∈ P ∧ ∃ y, y ∈ P ∧ 2 * (x : Int) - (y : Int) = w := by
    intro w hlo hhi
    -- Shift to non-negative Nat uNat = w + negW * L + R ∈ [0, (negW + posW + 1) * L - 1]
    have hneg_cast : ((negW * L : Nat) : Int) = (negW : Int) * (L : Int) := Int.natCast_mul negW L
    have hneg_mul : -(negW : Int) * (L : Int) = -((negW : Int) * (L : Int)) := Int.neg_mul _ _
    have hpos_cast : ((posW * L : Nat) : Int) = (posW : Int) * (L : Int) := Int.natCast_mul posW L
    let uNat : Nat := (w + (negW * L : Nat) + (R : Nat)).toNat
    have hu_eq : (uNat : Int) = w + (negW : Int) * (L : Int) + (R : Int) := by
      dsimp only [uNat]; omega
    have hu_lt : uNat < (negW + posW + 1) * L := by
      have hW_int : (((negW + posW + 1) * L : Nat) : Int) =
                    (negW : Int) * (L : Int) + (posW : Int) * (L : Int) + (L : Int) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        simp only [Int.natCast_add, Int.natCast_mul]
      omega
    let qNat : Nat := uNat / L
    let rem : Nat := uNat % L
    have hdiv : L * qNat + rem = uNat := Nat.div_add_mod uNat L
    have hrem_lt : rem < L := Nat.mod_lt uNat (by omega)
    have hq_le : qNat ≤ negW + posW := by
      have hq_lt : qNat < negW + posW + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr hu_lt
      omega
    let q : Int := (qNat : Int) - (negW : Int)
    have hq_nonneg : (0 : Int) ≤ (qNat : Int) := Int.natCast_nonneg qNat
    have hq_le_int : (qNat : Int) ≤ (negW : Int) + (posW : Int) := by
      have := Int.ofNat_le.mpr hq_le
      rwa [Int.natCast_add] at this
    obtain ⟨s1, hs1, s2, hs2, hsq⟩ := hScov q (by dsimp only [q]; omega) (by dsimp only [q]; omega)
    let rInt : Int := (rem : Int) - (R : Int)
    obtain ⟨a1, ha1, a2, ha2, har⟩ := hAcov rInt (by omega) (by omega)
    refine ⟨a1 + s1 * L, mem_shiftProd.mpr ⟨s1, hs1, a1, ha1, rfl⟩,
            a2 + s2 * L, mem_shiftProd.mpr ⟨s2, hs2, a2, ha2, rfl⟩, ?_⟩
    have hdiv_int : (L : Int) * (qNat : Int) + (rem : Int) = (uNat : Int) := by
      have hc := congrArg (fun n : Nat => (n : Int)) hdiv
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      exact hc
    have hmulq : (2 * (s1 : Int) - (s2 : Int)) * (L : Int) =
                 (L : Int) * (qNat : Int) - (negW : Int) * (L : Int) := by
      rw [hsq]; dsimp only [q]; rw [Int.sub_mul, Int.mul_comm (qNat : Int) (L : Int)]
    have hexp : 2 * ((a1 : Int) + (s1 : Int) * (L : Int)) - ((a2 : Int) + (s2 : Int) * (L : Int)) =
                (2 * (a1 : Int) - (a2 : Int)) + (2 * (s1 : Int) - (s2 : Int)) * (L : Int) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_assoc]
      omega
    have hcast1 : ((a1 + s1 * L : Nat) : Int) = (a1 : Int) + (s1 : Int) * (L : Int) := by
      rw [Int.natCast_add, Int.natCast_mul]
    have hcast2 : ((a2 + s2 * L : Nat) : Int) = (a2 : Int) + (s2 : Int) * (L : Int) := by
      rw [Int.natCast_add, Int.natCast_mul]
    rw [hcast1, hcast2, hexp, har, hmulq]
    omega
  -- Now choose optimal non-negative shift t ∈ [0, negW * L + R]:
  let hiBase : Nat := posW * L + 2 * R
  let t : Nat := if hiBase + 1 ≤ N then N - 1 - hiBase else 0
  have hML_le_pos : M * L ≤ posW * L := Nat.mul_le_mul_right L hMpos
  have hW_eq : (negW + posW + 1) * L = negW * L + posW * L + 3 * R + 1 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    dsimp only [L]; omega
  have hNlo' : M * L + R + 1 ≤ N := hNlo
  have hNhi' : N ≤ negW * L + posW * L + 3 * R + 1 := by
    have : N ≤ (negW + posW + 1) * L := hNhi
    omega
  have ht_le_neg : t ≤ negW * L + R := by
    dsimp only [t, hiBase]
    split <;> omega
  have ht_top : M * L + R + t < N := by
    dsimp only [t, hiBase]
    split <;> omega
  have ht_cov : N - 1 ≤ hiBase + t := by
    dsimp only [t, hiBase]
    split <;> omega
  refine ⟨P.map (· + t), ?_, (List.length_map ..).trans hPlen⟩
  apply isMaximalAP3_of_cov N (P.map (· + t)) (nodup_map_add t P hPnod)
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have := hPle x hx; omega
  · intro a b c ha hb hc heq
    rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
    rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    have h0 := hP3ap a0 b0 c0 ha0 hb0 hc0 (by omega)
    omega
  · intro x hxN
    have hlo_w : -(negW : Int) * (L : Int) - (R : Int) ≤ (x : Int) - (t : Int) := by
      have h1 : ((negW * L : Nat) : Int) = (negW : Int) * (L : Int) := Int.natCast_mul negW L
      have h2 : -((negW * L : Nat) : Int) = -(negW : Int) * (L : Int) := by
        rw [h1, Int.neg_mul]
      omega
    have hhi_w : (x : Int) - (t : Int) ≤ (posW : Int) * (L : Int) + 2 * (R : Int) := by
      have h1 : ((posW * L : Nat) : Int) = (posW : Int) * (L : Int) := Int.natCast_mul posW L
      dsimp only [hiBase] at ht_cov
      omega
    obtain ⟨u, hu, v, hv, heq⟩ := hPcov ((x : Int) - (t : Int)) hlo_w hhi_w
    refine ⟨u + t, List.mem_map.mpr ⟨u, hu, rfl⟩, v + t, List.mem_map.mpr ⟨v, hv, rfl⟩, by omega⟩

/-! ## Section 3. Certified Shift Generators `S_5`, `S_6`, `S_7` and Exact Small Witnesses -/

/-- Decidable certificate checker for `IsShiftGen M negW posW S`. -/
def checkShiftGen (M negW posW : Nat) (S : List Nat) : Bool :=
  S.Nodup &&
  S.all (fun s => s ≤ M) &&
  (M ≤ posW) &&
  S.all (fun a => S.all (fun b => S.all (fun c =>
    !(a + c == 2 * b) || (a == b && b == c)))) &&
  (List.range (negW + posW + 1)).all (fun k =>
    let z : Int := (k : Int) - (negW : Int)
    S.any (fun u => S.any (fun v => 2 * (u : Int) - (v : Int) == z)))

private theorem isShiftGen_of_check {M negW posW : Nat} {S : List Nat}
    (h : checkShiftGen M negW posW S = true) : IsShiftGen M negW posW S := by
  unfold checkShiftGen at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hnod, hle_b⟩, hMpos⟩, h3ap_b⟩, hcov_b⟩ := h
  refine ⟨hnod, ?_, hMpos, ?_, ?_⟩
  · intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp hle_b s hs)
  · intro a b c ha hb hc heq
    have h1 := List.all_eq_true.mp h3ap_b a ha
    have h2 := List.all_eq_true.mp h1 b hb
    have h3 := List.all_eq_true.mp h2 c hc
    have hbeq : (a + c == 2 * b) = true := beq_iff_eq.mpr heq
    simp only [hbeq, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3
    exact h3
  · intro z hlo hhi
    let k : Nat := (z + (negW : Int)).toNat
    have hk_lt : k < negW + posW + 1 := by omega
    have hk_eq : (k : Int) - (negW : Int) = z := by omega
    have h1 := List.all_eq_true.mp hcov_b k (List.mem_range.mpr hk_lt)
    rw [hk_eq] at h1
    rcases List.any_eq_true.mp h1 with ⟨u, hu, h2⟩
    rcases List.any_eq_true.mp h2 with ⟨v, hv, h3⟩
    exact ⟨u, hu, v, hv, beq_iff_eq.mp h3⟩

def genS5 : List Nat := [0, 1, 4, 5, 11]
def genS6 : List Nat := [0, 1, 3, 7, 8, 10]
def genS7 : List Nat := [0, 4, 5, 7, 11, 12, 16]

theorem genS5_valid : IsShiftGen 11 5 11 genS5 :=
  isShiftGen_of_check (by decide)

theorem genS6_valid : IsShiftGen 10 8 17 genS6 :=
  isShiftGen_of_check (by decide)

theorem genS7_valid : IsShiftGen 16 8 22 genS7 :=
  isShiftGen_of_check (by decide)

/-- Helper: given any `N ≥ 17`, find `m : Nat` such that `16 * 4^m < N ≤ 64 * 4^m`. -/
private theorem exists_octave_ge_17 (N : Nat) (hN : 17 ≤ N) :
    ∃ m : Nat, 16 * 4 ^ m < N ∧ N ≤ 64 * 4 ^ m := by
  induction N with
  | zero => omega
  | succ k ih =>
    if hk : k ≤ 16 then
      exact ⟨0, by omega, by omega⟩
    else
      obtain ⟨m, hlo, hhi⟩ := ih (by omega)
      if hlt : k < 64 * 4 ^ m then
        exact ⟨m, by omega, by omega⟩
      else
        refine ⟨m + 1, ?_, ?_⟩
        · rw [Nat.pow_succ]; omega
        · rw [Nat.pow_succ]; omega

private theorem mul_sq_nat (c x : Nat) : (c * x) ^ 2 = (c * c) * x ^ 2 := by
  simp only [Nat.pow_two]
  rw [Nat.mul_assoc, Nat.mul_left_comm x c x, ← Nat.mul_assoc]

private theorem pow2_sq_eq_pow4 (m : Nat) : (2 ^ m) ^ 2 = 4 ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ 2 k, Nat.pow_succ 4 k]
    have h1 : (2 ^ k * 2) ^ 2 = (2 ^ k) ^ 2 * 4 := by
      rw [Nat.mul_comm (2 ^ k) 2, mul_sq_nat 2 (2 ^ k), Nat.mul_comm]
    rw [h1, ih]

/-- **Octave Lifting Theorem (`N ≥ 17`):**
    For EVERY `N ≥ 17`, one of the four shift families `(S_5, S_6, S_7, A_{m+3})` yields an
    inclusion-maximal `3`-AP-free subset of `[0, N)` satisfying `17 * |A|^2 < 36 * N`. -/
theorem interval_sat3_sharp_17_36_ge_17 (N : Nat) (hN : 17 ≤ N) :
    ∃ A : List Nat, IsMaximalAPFree 3 N A ∧ 17 * A.length ^ 2 < 36 * N := by
  obtain ⟨m, hlo, hhi⟩ := exists_octave_ge_17 N hN
  let L := 4 ^ m
  let R := (4 ^ m - 1) / 3
  have h3R : 3 * R + 1 = L := by
    dsimp only [R, L]
    cases m with
    | zero => decide
    | succ k =>
      have hm := three_maxSpan_add_one (k + 1) (by omega)
      omega
  have hpow2 : (2 ^ m) ^ 2 = L := pow2_sq_eq_pow4 m
  if h1 : N ≤ 17 * L then
    obtain ⟨A, hA, hlen⟩ := base4_rComplete m
    obtain ⟨B, hB, hBlen⟩ := rComplete_shift_product_interval (N := N) hA genS5_valid
      (by dsimp only [R, L] at h3R hlo ⊢; omega)
      (by dsimp only [R, L] at h3R h1 ⊢; omega)
    refine ⟨B, hB, ?_⟩
    have hlenB : B.length = 5 * 2 ^ m := by rw [hBlen, hlen]; rfl
    rw [hlenB, mul_sq_nat 5 (2 ^ m), hpow2]
    dsimp only [L] at hlo ⊢; omega
  else if h2 : N ≤ 26 * L then
    obtain ⟨A, hA, hlen⟩ := base4_rComplete m
    obtain ⟨B, hB, hBlen⟩ := rComplete_shift_product_interval (N := N) hA genS6_valid
      (by dsimp only [R, L] at h3R h1 ⊢; omega)
      (by dsimp only [R, L] at h3R h2 ⊢; omega)
    refine ⟨B, hB, ?_⟩
    have hlenB : B.length = 6 * 2 ^ m := by rw [hBlen, hlen]; rfl
    rw [hlenB, mul_sq_nat 6 (2 ^ m), hpow2]
    dsimp only [L] at h1 ⊢; omega
  else if h3 : N ≤ 31 * L then
    obtain ⟨A, hA, hlen⟩ := base4_rComplete m
    obtain ⟨B, hB, hBlen⟩ := rComplete_shift_product_interval (N := N) hA genS7_valid
      (by dsimp only [R, L] at h3R h2 ⊢; omega)
      (by dsimp only [R, L] at h3R h3 ⊢; omega)
    refine ⟨B, hB, ?_⟩
    have hlenB : B.length = 7 * 2 ^ m := by rw [hBlen, hlen]; rfl
    rw [hlenB, mul_sq_nat 7 (2 ^ m), hpow2]
    dsimp only [L] at h2 ⊢; omega
  else
    -- Use shifted base-4 Cantor set A_{m+3} (`|A| = 8 * 2^m`, covers up to `64 * 4^m`)!
    obtain ⟨A, hA, hlen⟩ := base4_rComplete (m + 3)
    have h4m3 : 4 ^ (m + 3) = 64 * L := by
      dsimp only [L]; rw [Nat.pow_add]; omega
    have h3R3 : 3 * ((4 ^ (m + 3) - 1) / 3) + 1 = 4 ^ (m + 3) := by
      have hm := three_maxSpan_add_one (m + 3) (by omega)
      omega
    obtain ⟨B, hB, hBlen⟩ := isMaximalAP3_of_shifted_rComplete (N := N) hA
      (by rw [h4m3] at h3R3; dsimp only [L] at h3 ⊢; omega)
      (by rw [h3R3, h4m3]; exact hhi)
    refine ⟨B, hB, ?_⟩
    have h2m3 : 2 ^ (m + 3) = 8 * 2 ^ m := by
      rw [Nat.pow_add]; omega
    rw [hBlen, hlen, h2m3, mul_sq_nat 8 (2 ^ m), hpow2]
    dsimp only [L] at h3 ⊢; omega

/-- Decidable checker for `IsMaximalAPFree 3 N A` on small intervals `N ≤ 16`. -/
def checkMaxAP3 (N : Nat) (A : List Nat) : Bool :=
  A.Nodup &&
  A.all (fun x => x < N) &&
  A.all (fun a => A.all (fun b => A.all (fun c =>
    !(a + c == 2 * b) || (a == b && b == c)))) &&
  (List.range N).all (fun x =>
    A.elem x ||
    A.any (fun a => A.any (fun b =>
      a != b && (a + b == 2 * x || a + x == 2 * b || x + b == 2 * a))))

private theorem isMaximalAP3_of_check {N : Nat} {A : List Nat}
    (h : checkMaxAP3 N A = true) : IsMaximalAPFree 3 N A := by
  unfold checkMaxAP3 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hnod, hlt_b⟩, h3ap_b⟩, hcov_b⟩ := h
  refine ⟨⟨hnod, ?_, ?_⟩, ?_⟩
  · intro x hx; exact of_decide_eq_true (List.all_eq_true.mp hlt_b x hx)
  · intro a d hd hterms
    have h0 := hterms 0 (by decide)
    have h1 := hterms 1 (by decide)
    have h2 := hterms 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
    have h1' := List.all_eq_true.mp h3ap_b a h0
    have h2' := List.all_eq_true.mp h1' (a + d) h1
    have h3' := List.all_eq_true.mp h2' (a + 2 * d) h2
    have heq : (a + (a + 2 * d) == 2 * (a + d)) = true := beq_iff_eq.mpr (by omega)
    simp only [heq, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3'
    omega
  · intro x hxN hxnot
    have hx_cov := List.all_eq_true.mp hcov_b x (List.mem_range.mpr hxN)
    have hx_elem : A.elem x = false := by
      cases he : A.elem x with
      | false => rfl
      | true => exact absurd (List.mem_of_elem_eq_true he) hxnot
    simp only [hx_elem, Bool.false_or] at hx_cov
    rcases List.any_eq_true.mp hx_cov with ⟨a, ha, hb_any⟩
    rcases List.any_eq_true.mp hb_any with ⟨b, hb, hcond⟩
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hcond
    obtain ⟨hab, hor⟩ := hcond
    rcases hor with (hmid | hend1) | hend2
    · -- a + b = 2 * x
      if hlt : a < b then
        refine ⟨a, x - a, by omega, fun i hi => ?_⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl
        · simpa using List.mem_cons_of_mem x ha
        · have : a + 1 * (x - a) = x := by omega
          rw [this]; exact List.mem_cons_self ..
        · have : a + 2 * (x - a) = b := by omega
          rw [this]; exact List.mem_cons_of_mem x hb
      else
        refine ⟨b, x - b, by omega, fun i hi => ?_⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl
        · simpa using List.mem_cons_of_mem x hb
        · have : b + 1 * (x - b) = x := by omega
          rw [this]; exact List.mem_cons_self ..
        · have : b + 2 * (x - b) = a := by omega
          rw [this]; exact List.mem_cons_of_mem x ha
    · -- a + x = 2 * b
      if hlt : a < x then
        refine ⟨a, b - a, by omega, fun i hi => ?_⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl
        · simpa using List.mem_cons_of_mem x ha
        · have : a + 1 * (b - a) = b := by omega
          rw [this]; exact List.mem_cons_of_mem x hb
        · have : a + 2 * (b - a) = x := by omega
          rw [this]; exact List.mem_cons_self ..
      else
        refine ⟨x, b - x, by omega, fun i hi => ?_⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl
        · simp
        · have : x + 1 * (b - x) = b := by omega
          rw [this]; exact List.mem_cons_of_mem x hb
        · have : x + 2 * (b - x) = a := by omega
          rw [this]; exact List.mem_cons_of_mem x ha
    · -- x + b = 2 * a
      if hlt : x < b then
        refine ⟨x, a - x, by omega, fun i hi => ?_⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl
        · simp
        · have : x + 1 * (a - x) = a := by omega
          rw [this]; exact List.mem_cons_of_mem x ha
        · have : x + 2 * (a - x) = b := by omega
          rw [this]; exact List.mem_cons_of_mem x hb
      else
        refine ⟨b, a - b, by omega, fun i hi => ?_⟩
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl
        · simpa using List.mem_cons_of_mem x hb
        · have : b + 1 * (a - b) = a := by omega
          rw [this]; exact List.mem_cons_of_mem x ha
        · have : b + 2 * (a - b) = x := by omega
          rw [this]; exact List.mem_cons_self ..

def smallIntWitness : Nat → List Nat
  | 1 => [0]
  | 2 => [0, 1]
  | 3 => [0, 1]
  | 4 => [1, 2]
  | 5 => [0, 2, 3]
  | 6 => [0, 1, 3, 4]
  | 7 => [0, 1, 3, 4]
  | 8 => [0, 1, 3, 4]
  | 9 => [0, 1, 3, 4]
  | 10 => [0, 1, 4, 5]
  | 11 => [0, 1, 4, 5]
  | 12 => [1, 2, 5, 6]
  | 13 => [2, 3, 6, 7]
  | 14 => [3, 4, 7, 8]
  | 15 => [4, 5, 8, 9]
  | 16 => [5, 6, 9, 10]
  | _ => []

private theorem smallIntWitness_valid {N : Nat} (hlo : 1 ≤ N) (hhi : N ≤ 16) :
    IsMaximalAPFree 3 N (smallIntWitness N) := by
  have hchk : checkMaxAP3 N (smallIntWitness N) = true := by
    have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨
        N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact isMaximalAP3_of_check hchk

/-- **Sharp Universal All-`N ≥ 8` Ceiling (`s_3([0, N)) < (6 / √17) √N ≈ 1.45521 √N`):**
    Slashes Paper 10's universal `√6 ≈ 2.4495` bound and even Csajbók–Nagy's cyclic `2.0` bound
    strictly below `6 / √17 ≈ 1.45521` for EVERY integer `N ≥ 8`. -/
theorem interval_sat3_sharp_17_36_all_ge_8 (N : Nat) (hN : 8 ≤ N) :
    ∃ A : List Nat, IsMaximalAPFree 3 N A ∧ 17 * A.length ^ 2 < 36 * N := by
  if h17 : 17 ≤ N then
    exact interval_sat3_sharp_17_36_ge_17 N h17
  else
    refine ⟨smallIntWitness N, smallIntWitness_valid (by omega) (by omega), ?_⟩
    have hcases : N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Section 4. Exact `s_3([0, 6)) = 4` and Exact Global Supremum `√(8/3)` Over ALL `N ≥ 1` -/

/-- Decidable check that NO subset of `[0, 6)` of cardinality `≤ 3` is maximal `3`-AP-free. -/
private def maskToList6 (mask : Nat) : List Nat :=
  (List.range 6).filter (fun x => mask.testBit x)

private def noMaxAP3Le3_N6_check : Bool :=
  (List.range 64).all (fun mask =>
    let A := maskToList6 mask
    !(A.length ≤ 3) || !checkMaxAP3 6 A)

private theorem noMaxAP3Le3_N6_ok : noMaxAP3Le3_N6_check = true := by decide

private def mask6OfBits (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)

private def listToMask6 (A : List Nat) : Nat :=
  mask6OfBits (A.elem 0) (A.elem 1) (A.elem 2) (A.elem 3) (A.elem 4) (A.elem 5)

private theorem mask6OfBits_lt64 (b0 b1 b2 b3 b4 b5 : Bool) :
    mask6OfBits b0 b1 b2 b3 b4 b5 < 64 := by
  unfold mask6OfBits
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem testBit_mask6OfBits (b0 b1 b2 b3 b4 b5 : Bool) (x : Fin 6) :
    (mask6OfBits b0 b1 b2 b3 b4 b5).testBit x.val =
      match x.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
  have h : ∀ (c0 c1 c2 c3 c4 c5 : Bool) (i : Fin 6),
      (mask6OfBits c0 c1 c2 c3 c4 c5).testBit i.val =
        match i.val with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5 := by
    decide
  exact h b0 b1 b2 b3 b4 b5 x

private theorem testBit_listToMask6 (A : List Nat) (x : Nat) (hx : x < 6) :
    (listToMask6 A).testBit x = A.elem x := by
  have h := testBit_mask6OfBits (A.elem 0) (A.elem 1) (A.elem 2) (A.elem 3) (A.elem 4) (A.elem 5) ⟨x, hx⟩
  dsimp only [listToMask6]
  rw [h]
  have hx6 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem listToMask6_lt64 (A : List Nat) : listToMask6 A < 64 :=
  mask6OfBits_lt64 _ _ _ _ _ _

/-- **Exact Value `s_3([0, 6)) = 4`:**
    `{0, 1, 3, 4}` is maximal `3`-AP-free in `[0, 6)`, and NO maximal `3`-AP-free subset
    of `[0, 6)` has cardinality `≤ 3`. -/
theorem interval_sat3_N6_exact :
    (∃ A : List Nat, IsMaximalAPFree 3 6 A ∧ A.length = 4) ∧
    (∀ A : List Nat, IsMaximalAPFree 3 6 A → 4 ≤ A.length) := by
  refine ⟨⟨[0, 1, 3, 4], smallIntWitness_valid (by decide) (by decide), rfl⟩, ?_⟩
  intro A hmax
  obtain ⟨⟨hnod, hlt, hfree⟩, hcov⟩ := hmax
  let m := listToMask6 A
  let B := maskToList6 m
  have hm64 : m < 64 := listToMask6_lt64 A
  have hmem_iff : ∀ x, x ∈ B ↔ x ∈ A := by
    intro x
    dsimp only [B, maskToList6]
    rw [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hx6, hbit⟩
      rw [testBit_listToMask6 A x hx6] at hbit
      exact List.mem_of_elem_eq_true hbit
    · intro hxA
      have hx6 := hlt x hxA
      refine ⟨hx6, ?_⟩
      rw [testBit_listToMask6 A x hx6]
      exact List.elem_eq_true_of_mem hxA
  have hBnod : B.Nodup := List.Pairwise.filter _ List.nodup_range
  have hBlen : B.length = A.length :=
    Nat.le_antisymm
      (nodup_length_le_of_subset B A hBnod (fun x hx => (hmem_iff x).mp hx))
      (nodup_length_le_of_subset A B hnod (fun x hx => (hmem_iff x).mpr hx))
  have hBchk : checkMaxAP3 6 B = true := by
    unfold checkMaxAP3
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hBnod, ?_⟩, ?_⟩, ?_⟩
    · apply List.all_eq_true.mpr
      intro x hx
      exact decide_eq_true (hlt x ((hmem_iff x).mp hx))
    · apply List.all_eq_true.mpr; intro a ha
      apply List.all_eq_true.mpr; intro b hb
      apply List.all_eq_true.mpr; intro c hc
      by_cases heq : a + c = 2 * b
      · have hbeq : (a + c == 2 * b) = true := beq_iff_eq.mpr heq
        simp only [hbeq, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq]
        have haA := (hmem_iff a).mp ha
        have hbA := (hmem_iff b).mp hb
        have hcA := (hmem_iff c).mp hc
        if hlt_ab : a < b then
          exfalso
          apply hfree a (b - a) (by omega)
          intro i hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi3 with rfl | rfl | rfl
          · simpa using haA
          · have : a + 1 * (b - a) = b := by omega
            rw [this]; exact hbA
          · have : a + 2 * (b - a) = c := by omega
            rw [this]; exact hcA
        else if hlt_ba : b < a then
          exfalso
          apply hfree c (b - c) (by omega)
          intro i hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi3 with rfl | rfl | rfl
          · simpa using hcA
          · have : c + 1 * (b - c) = b := by omega
            rw [this]; exact hbA
          · have : c + 2 * (b - c) = a := by omega
            rw [this]; exact haA
        else
          omega
      · have hbeq : (a + c == 2 * b) = false := beq_false_of_ne heq
        simp [hbeq]
    · apply List.all_eq_true.mpr
      intro x hxR
      have hx6 : x < 6 := List.mem_range.mp hxR
      by_cases hxB : x ∈ B
      · simp only [List.elem_eq_true_of_mem hxB, Bool.true_or]
      · have hxnotA : x ∉ A := fun h => hxB ((hmem_iff x).mpr h)
        obtain ⟨a0, d, hd, hterms⟩ := hcov x hx6 hxnotA
        have ht0 := hterms 0 (by decide)
        have ht1 := hterms 1 (by decide)
        have ht2 := hterms 2 (by decide)
        simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, List.mem_cons] at ht0 ht1 ht2
        have hfalse : B.elem x = false := by
          cases he : B.elem x with
          | false => rfl
          | true => exact absurd (List.mem_of_elem_eq_true he) hxB
        simp only [hfalse, Bool.false_or]
        rcases ht0 with rfl | h0A
        · rcases ht1 with h1x | h1A
          · omega
          · rcases ht2 with h2x | h2A
            · omega
            · refine List.any_eq_true.mpr ⟨a0 + d, (hmem_iff _).mpr h1A,
                List.any_eq_true.mpr ⟨a0 + 2 * d, (hmem_iff _).mpr h2A, ?_⟩⟩
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
              exact ⟨by omega, Or.inr (by omega)⟩
        · rcases ht1 with h1x | h1A
          · rcases ht2 with h2x | h2A
            · omega
            · refine List.any_eq_true.mpr ⟨a0, (hmem_iff _).mpr h0A,
                List.any_eq_true.mpr ⟨a0 + 2 * d, (hmem_iff _).mpr h2A, ?_⟩⟩
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
              exact ⟨by omega, Or.inl (Or.inl (by omega))⟩
          · rcases ht2 with h2x | h2A
            · refine List.any_eq_true.mpr ⟨a0, (hmem_iff _).mpr h0A,
                List.any_eq_true.mpr ⟨a0 + d, (hmem_iff _).mpr h1A, ?_⟩⟩
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
              exact ⟨by omega, Or.inl (Or.inr (by omega))⟩
            · exact absurd (hfree a0 d hd (fun i hi => by
                have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                rcases hi3 with rfl | rfl | rfl <;> simpa using ‹_›)) id
  have hno := List.all_eq_true.mp noMaxAP3Le3_N6_ok m (List.mem_range.mpr hm64)
  dsimp only [B] at hBchk hBlen
  simp only [hBchk, Bool.not_true, Bool.or_false, Bool.not_eq_true', decide_eq_false_iff_not] at hno
  omega

/-- **Exact Global Supremum Over ALL `N ≥ 1`:**
    1. `3 * s_3([0, N))^2 ≤ 8 * N` for EVERY `N ≥ 1` (`s_3([0, N)) ≤ √(8/3) √N ≈ 1.63299 √N`).
    2. Strict inequality `3 * s_3([0, N))^2 < 8 * N` for EVERY `N ≥ 1, N ≠ 6`.
    3. Exact equality attained uniquely at `N = 6`: `3 * |A|^2 ≥ 8 * 6 = 48` for every maximal
       `3`-AP-free subset of `[0, 6)`. -/
theorem interval_sat3_global_supremum_exact :
    (∀ N : Nat, 1 ≤ N → ∃ A : List Nat, IsMaximalAPFree 3 N A ∧ 3 * A.length ^ 2 ≤ 8 * N) ∧
    (∀ N : Nat, 1 ≤ N → N ≠ 6 → ∃ A : List Nat, IsMaximalAPFree 3 N A ∧ 3 * A.length ^ 2 < 8 * N) ∧
    (∀ A : List Nat, IsMaximalAPFree 3 6 A → 8 * 6 ≤ 3 * A.length ^ 2) := by
  have hstrict : ∀ N : Nat, 1 ≤ N → N ≠ 6 →
      ∃ A : List Nat, IsMaximalAPFree 3 N A ∧ 3 * A.length ^ 2 < 8 * N := by
    intro N hN hne6
    if h8 : 8 ≤ N then
      obtain ⟨A, hA, h17⟩ := interval_sat3_sharp_17_36_all_ge_8 N h8
      exact ⟨A, hA, by omega⟩
    else
      refine ⟨smallIntWitness N, smallIntWitness_valid hN (by omega), ?_⟩
      have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, hstrict, ?_⟩
  · intro N hN
    if h6 : N = 6 then
      subst h6
      exact ⟨[0, 1, 3, 4], smallIntWitness_valid (by decide) (by decide), by decide⟩
    else
      obtain ⟨A, hA, hlt⟩ := hstrict N hN h6
      exact ⟨A, hA, Nat.le_of_lt hlt⟩
  · intro A hA
    have h4 := interval_sat3_N6_exact.2 A hA
    have hsq : 16 ≤ A.length ^ 2 := by
      have := Nat.mul_le_mul h4 h4
      simpa [Nat.pow_two] using this
    omega

/-! ## Section 5. Exact `R`-Complete Structural Rigidity & Cardinality Gaps `k ∈ {3, 5, 6, 7}` -/

/-- **Exact `R`-Complete End-Rigidity:**
    Every `R`-complete set `A` with `R ≥ 2` must contain `{0, 1, R - 1, R}` and omit
    `{2, R - 2}` (when `R ≥ 4`). -/
theorem rComplete_end_rigidity {R : Nat} {A : List Nat} (hR : 2 ≤ R) (hA : IsRComplete R A) :
    0 ∈ A ∧ 1 ∈ A ∧ (R - 1) ∈ A ∧ R ∈ A := by
  obtain ⟨_, hle, _, hcov⟩ := hA
  -- -R ∈ 2A - A forces x = 0, y = R
  obtain ⟨x0, hx0, y0, hy0, heq0⟩ := hcov (-(R : Int)) (by omega) (by omega)
  have hx0_le := hle x0 hx0; have hy0_le := hle y0 hy0
  have h0_eq : x0 = 0 := by omega
  have hR_eq : y0 = R := by omega
  subst h0_eq; subst hR_eq
  -- -(R - 1) ∈ 2A - A forces 2x - y = 1 - R => x = 0, y = R - 1
  obtain ⟨x1, hx1, y1, hy1, heq1⟩ := hcov (1 - (y0 : Int)) (by omega) (by omega)
  have hx1_le := hle x1 hx1; have hy1_le := hle y1 hy1
  have hy1_eq : y1 = y0 - 1 := by omega
  rw [← hy1_eq]
  -- 2R - 1 ∈ 2A - A forces 2x - y = 2R - 1 => x = R, y = 1
  obtain ⟨x2, hx2, y2, hy2, heq2⟩ := hcov (2 * (y0 : Int) - 1) (by omega) (by omega)
  have hx2_le := hle x2 hx2; have hy2_le := hle y2 hy2
  have hy2_eq : y2 = 1 := by omega
  rw [← hy2_eq]
  exact ⟨hx0, hy2, hy1, hy0⟩

/-- **Exact Span Gaps:** NO `2`-complete or `3`-complete set exists. -/
theorem rComplete_no_R2_R3 :
    (∀ A : List Nat, ¬ IsRComplete 2 A) ∧ (∀ A : List Nat, ¬ IsRComplete 3 A) := by
  constructor
  · intro A hA
    obtain ⟨h0, h1, _, h2⟩ := rComplete_end_rigidity (by decide) hA
    have := hA.2.2.1 0 1 2 h0 h1 h2 (by decide)
    omega
  · intro A hA
    obtain ⟨h0, h1, h2, _⟩ := rComplete_end_rigidity (by decide) hA
    have := hA.2.2.1 0 1 2 h0 h1 h2 (by decide)
    omega

/-- For ANY `R`-complete set `A`: `3 * R + 1 ≤ A.length ^ 2` (surjection `A × A → [-R, 2R]`). -/
theorem rComplete_span_le_sq {R : Nat} {A : List Nat} (hA : IsRComplete R A) :
    3 * R + 1 ≤ A.length ^ 2 := by
  let targets : List Int := (List.range (3 * R + 1)).map (fun (k : Nat) => (k : Int) - (R : Int))
  let pairs : List Int := A.flatMap (fun (x : Nat) => A.map (fun (y : Nat) => 2 * (x : Int) - (y : Int)))
  have htnod : targets.Nodup := by
    dsimp only [targets]
    have hmap : ∀ L : List Nat, L.Nodup → (L.map (fun (k : Nat) => (k : Int) - (R : Int))).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hL
        refine List.nodup_cons.mpr ⟨?_, ih has⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
        dsimp only at heq
        have : b = a := by omega
        subst this; exact ha hb
    exact hmap _ List.nodup_range
  have hsub : ∀ z, z ∈ targets → z ∈ pairs := by
    intro z hz
    dsimp only [targets] at hz
    rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
    have hk_lt : k < 3 * R + 1 := List.mem_range.mp hk
    obtain ⟨x, hx, y, hy, heq⟩ := hA.2.2.2 ((k : Int) - (R : Int)) (by omega) (by omega)
    dsimp only [pairs]
    exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, heq⟩⟩
  have hlen_le := nodup_length_le_of_subset targets pairs htnod hsub
  have htlen : targets.length = 3 * R + 1 := by
    dsimp only [targets]; rw [List.length_map, List.length_range]
  have hplen : pairs.length = A.length * A.length := by
    dsimp only [pairs]
    have haux : ∀ L : List Nat, (L.flatMap (fun (x : Nat) => A.map (fun (y : Nat) => 2 * (x : Int) - (y : Int)))).length =
        L.length * A.length := by
      intro L
      induction L with
      | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
          Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact haux A
  rw [htlen, hplen, ← Nat.pow_two] at hlen_le
  exact hlen_le

/-- No `R`-complete set has cardinality `3` for ANY `R : Nat`. -/
theorem rComplete_no_card_3 : ∀ R : Nat, ∀ A : List Nat, IsRComplete R A → A.length ≠ 3 := by
  intro R A hA hlen
  if hR2 : 2 ≤ R then
    obtain ⟨h0, h1, hRm1, hR⟩ := rComplete_end_rigidity hR2 hA
    have hR4 : 4 ≤ R := by
      if hlt : R < 4 then
        have h23 : R = 2 ∨ R = 3 := by omega
        rcases h23 with rfl | rfl
        · exact False.elim (rComplete_no_R2_R3.1 A hA)
        · exact False.elim (rComplete_no_R2_R3.2 A hA)
      else omega
    have h4nod : ([0, 1, R - 1, R] : List Nat).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, fun h => h⟩⟩
    have h4sub : ∀ x, x ∈ ([0, 1, R - 1, R] : List Nat) → x ∈ A := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact hRm1
      · exact hR
    have hge4 := nodup_length_le_of_subset [0, 1, R - 1, R] A h4nod h4sub
    simp only [List.length_cons, List.length_nil] at hge4
    omega
  else
    have hsub : ∀ x, x ∈ A → x ∈ List.range (R + 1) := by
      intro x hx
      exact List.mem_range.mpr (Nat.lt_succ_of_le (hA.2.1 x hx))
    have hle := nodup_length_le_of_subset A (List.range (R + 1)) hA.1 hsub
    rw [List.length_range] at hle
    omega

/-- Decidable check that for a given `R` and extra-element count `e ∈ {1, 2, 3}`, NO `R`-complete
    set of size `4 + e` exists (since `{0, 1, R-1, R} ⊆ A` and `{2, R-2}` are forbidden!). -/
private def checkRCompleteList (R : Nat) (A : List Nat) : Bool :=
  A.all (fun a => A.all (fun b => A.all (fun c =>
    !(a + c == 2 * b) || (a == b && b == c)))) &&
  (List.range (3 * R + 1)).all (fun k =>
    let z : Int := (k : Int) - (R : Int)
    A.any (fun u => A.any (fun v => 2 * (u : Int) - (v : Int) == z)))

private def noRCompSize5_check : Bool :=
  (List.range 5).all (fun i =>
    let R := i + 4
    (List.range R).all (fun x =>
      !(3 ≤ x && x + 3 ≤ R) || !checkRCompleteList R [0, 1, x, R - 1, R]))

private def noRCompSize6_check : Bool :=
  (List.range 8).all (fun i =>
    let R := i + 4
    (List.range R).all (fun x =>
      (List.range R).all (fun y =>
        !(3 ≤ x && x < y && y + 3 ≤ R) || !checkRCompleteList R [0, 1, x, y, R - 1, R])))

private def noRCompSize7_check : Bool :=
  (List.range 13).all (fun i =>
    let R := i + 4
    (List.range R).all (fun x =>
      (List.range R).all (fun y =>
        (List.range R).all (fun w =>
          !(3 ≤ x && x < y && y < w && w + 3 ≤ R) ||
            !checkRCompleteList R [0, 1, x, y, w, R - 1, R]))))

private theorem noRCompSize5_ok : noRCompSize5_check = true := by decide
private theorem noRCompSize6_ok : noRCompSize6_check = true := by decide
private theorem noRCompSize7_ok : noRCompSize7_check = true := by decide

/-- Helper: if `A` is `R`-complete (`R ≥ 4`), then `2 ∉ A` and `R - 2 ∉ A`. -/
private theorem rComplete_forbids_two {R : Nat} {A : List Nat} (hR : 4 ≤ R) (hA : IsRComplete R A) :
    2 ∉ A ∧ (R - 2) ∉ A := by
  obtain ⟨h0, h1, hRm1, hR_in⟩ := rComplete_end_rigidity (by omega) hA
  constructor
  · intro h2
    have := hA.2.2.1 0 1 2 h0 h1 h2 (by decide)
    omega
  · intro hRm2
    have := hA.2.2.1 (R - 2) (R - 1) R hRm2 hRm1 hR_in (by omega)
    omega

/-- Helper: extract sorted inner elements `A \ {0, 1, R-1, R}` from any `R`-complete set. -/
private theorem checkRCompleteList_of_perm {R : Nat} {A B : List Nat}
    (hA : IsRComplete R A) (hiff : ∀ x, x ∈ B ↔ x ∈ A) :
    checkRCompleteList R B = true := by
  unfold checkRCompleteList
  simp only [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr; intro a ha
    apply List.all_eq_true.mpr; intro b hb
    apply List.all_eq_true.mpr; intro c hc
    by_cases heq : a + c = 2 * b
    · have hbeq : (a + c == 2 * b) = true := beq_iff_eq.mpr heq
      simp only [hbeq, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq]
      exact hA.2.2.1 a b c ((hiff a).mp ha) ((hiff b).mp hb) ((hiff c).mp hc) heq
    · simp [beq_false_of_ne heq]
  · apply List.all_eq_true.mpr; intro k hk
    have hk_lt : k < 3 * R + 1 := List.mem_range.mp hk
    obtain ⟨u, hu, v, hv, heq⟩ := hA.2.2.2 ((k : Int) - (R : Int)) (by omega) (by omega)
    exact List.any_eq_true.mpr ⟨u, (hiff u).mpr hu,
      List.any_eq_true.mpr ⟨v, (hiff v).mpr hv, beq_iff_eq.mpr heq⟩⟩

/-- Helper: given an `R`-complete `A` (`R ≥ 4`), the sorted inner list `I = (List.range R).filter (fun x => 3 ≤ x && x + 3 ≤ R && A.elem x)`
    has exact length `A.length - 4`, is strictly increasing, and `A` has the same elements as
    `[0, 1] ++ I ++ [R - 1, R]`. -/
private theorem rComplete_inner_decomp {R : Nat} {A : List Nat} (hR : 4 ≤ R) (hA : IsRComplete R A) :
    let I := (List.range R).filter (fun x => decide (3 ≤ x) && decide (x + 3 ≤ R) && A.elem x)
    I.length + 4 = A.length ∧
    (∀ x, x ∈ I → 3 ≤ x ∧ x + 3 ≤ R) ∧
    (∀ x, x ∈ ([0, 1] ++ I ++ [R - 1, R]) ↔ x ∈ A) ∧
    List.Pairwise (· < ·) I := by
  intro I
  obtain ⟨h0, h1, hRm1, hR_in⟩ := rComplete_end_rigidity (by omega) hA
  obtain ⟨hno2, hnoRm2⟩ := rComplete_forbids_two hR hA
  have hI_bounds : ∀ x, x ∈ I → 3 ≤ x ∧ x + 3 ≤ R := by
    intro x hx
    dsimp only [I] at hx
    rw [List.mem_filter] at hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    exact hx.2.1
  have hI_mem : ∀ x, x ∈ I ↔ (x ∈ A ∧ 3 ≤ x ∧ x + 3 ≤ R) := by
    intro x
    dsimp only [I]
    rw [List.mem_filter, List.mem_range]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨h3, hR3⟩, he⟩
      exact ⟨List.mem_of_elem_eq_true he, h3, hR3⟩
    · rintro ⟨hxA, h3, hR3⟩
      exact ⟨by omega, ⟨h3, hR3⟩, List.elem_eq_true_of_mem hxA⟩
  have hiff : ∀ x, x ∈ ([0, 1] ++ I ++ [R - 1, R]) ↔ x ∈ A := by
    intro x
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (((rfl | rfl) | hxI) | (rfl | rfl))
      · exact h0
      · exact h1
      · exact ((hI_mem x).mp hxI).1
      · exact hRm1
      · exact hR_in
    · intro hxA
      have hxle := hA.2.1 x hxA
      if hx0 : x = 0 then exact Or.inl (Or.inl (Or.inl hx0))
      else if hx1 : x = 1 then exact Or.inl (Or.inl (Or.inr hx1))
      else if hx2 : x = 2 then subst hx2; exact absurd hxA hno2
      else if hxRm2 : x = R - 2 then subst hxRm2; exact absurd hxA hnoRm2
      else if hxRm1 : x = R - 1 then exact Or.inr (Or.inl hxRm1)
      else if hxR : x = R then exact Or.inr (Or.inr hxR)
      else exact Or.inl (Or.inr ((hI_mem x).mpr ⟨hxA, by omega, by omega⟩))
  have hpw_range : List.Pairwise (· < ·) (List.range R) := List.pairwise_lt_range
  have hpw_I : List.Pairwise (· < ·) I := List.Pairwise.filter _ hpw_range
  have hInod : I.Nodup := List.Pairwise.filter _ List.nodup_range
  have hfull_nod : ([0, 1] ++ I ++ [R - 1, R]).Nodup := by
    apply nodup_append_of_disjoint
    · apply nodup_append_of_disjoint
      · decide
      · exact hInod
      · intro x hx1 hx2
        have ⟨h3, _⟩ := hI_bounds x hx2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
        omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      exact ⟨by omega, fun h => h⟩
    · intro x hx1 hx2
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with (rfl | rfl) | hxI
      · omega
      · omega
      · have ⟨_, hR3⟩ := hI_bounds x hxI; omega
  have hlen_eq : ([0, 1] ++ I ++ [R - 1, R]).length = A.length :=
    Nat.le_antisymm
      (nodup_length_le_of_subset _ A hfull_nod (fun x hx => (hiff x).mp hx))
      (nodup_length_le_of_subset A _ hA.1 (fun x hx => (hiff x).mpr hx))
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq
  exact ⟨by omega, hI_bounds, hiff, hpw_I⟩

/-- **Exact Cardinality Gaps (`k ∈ {3, 5, 6, 7}`):**
    NO `R`-complete set of cardinality `3, 5, 6,` or `7` exists for ANY span `R : Nat`! -/
theorem rComplete_no_card_3_5_6_7 :
    ∀ R : Nat, ∀ A : List Nat, IsRComplete R A →
      A.length ≠ 3 ∧ A.length ≠ 5 ∧ A.length ≠ 6 ∧ A.length ≠ 7 := by
  intro R A hA
  refine ⟨rComplete_no_card_3 R A hA, ?_, ?_, ?_⟩
  · -- k = 5: 3R + 1 ≤ 25 => R ≤ 8; also R ≥ 4 since |A| ≤ R + 1
    intro hlen5
    have hsq := rComplete_span_le_sq hA
    rw [hlen5] at hsq
    have hRle : R ≤ 8 := by omega
    have hRge : 4 ≤ R := by
      have hsub : ∀ x, x ∈ A → x ∈ List.range (R + 1) := fun x hx =>
        List.mem_range.mpr (Nat.lt_succ_of_le (hA.2.1 x hx))
      have hle := nodup_length_le_of_subset A (List.range (R + 1)) hA.1 hsub
      rw [List.length_range, hlen5] at hle
      omega
    obtain ⟨hIlen, hIbd, hiff, _⟩ := rComplete_inner_decomp hRge hA
    rw [hlen5] at hIlen
    match hIeq : (List.range R).filter (fun x => decide (3 ≤ x) && decide (x + 3 ≤ R) && A.elem x) with
    | [x] =>
      have ⟨hx3, hxR3⟩ := hIbd x (by rw [hIeq]; exact List.mem_cons_self ..)
      have hiff' : ∀ z, z ∈ [0, 1, x, R - 1, R] ↔ z ∈ A := by
        intro z; have hz := hiff z; rw [hIeq] at hz; exact hz
      have hchk := checkRCompleteList_of_perm hA hiff'
      have hno := List.all_eq_true.mp noRCompSize5_ok (R - 4) (List.mem_range.mpr (by omega))
      have hno2 := List.all_eq_true.mp hno x (List.mem_range.mpr (by omega))
      have hR4 : R - 4 + 4 = R := by omega
      have hb1 : decide (3 ≤ x) = true := decide_eq_true hx3
      have hb2 : decide (x + 3 ≤ R) = true := decide_eq_true hxR3
      rw [hR4, hb1, hb2, hchk] at hno2
      cases hno2
    | [] => rw [hIeq] at hIlen; simp at hIlen
    | _ :: _ :: _ => rw [hIeq] at hIlen; simp at hIlen
  · -- k = 6: 3R + 1 ≤ 36 => R ≤ 11; R ≥ 4
    intro hlen6
    have hsq := rComplete_span_le_sq hA
    rw [hlen6] at hsq
    have hRle : R ≤ 11 := by omega
    have hRge : 4 ≤ R := by
      have hsub : ∀ x, x ∈ A → x ∈ List.range (R + 1) := fun x hx =>
        List.mem_range.mpr (Nat.lt_succ_of_le (hA.2.1 x hx))
      have hle := nodup_length_le_of_subset A (List.range (R + 1)) hA.1 hsub
      rw [List.length_range, hlen6] at hle
      omega
    obtain ⟨hIlen, hIbd, hiff, hpw⟩ := rComplete_inner_decomp hRge hA
    rw [hlen6] at hIlen
    match hIeq : (List.range R).filter (fun x => decide (3 ≤ x) && decide (x + 3 ≤ R) && A.elem x) with
    | [x, y] =>
      rw [hIeq] at hpw
      have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (List.mem_cons_self ..)
      have ⟨hx3, _⟩ := hIbd x (by rw [hIeq]; exact List.mem_cons_self ..)
      have ⟨_, hyR3⟩ := hIbd y (by rw [hIeq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hiff' : ∀ z, z ∈ [0, 1, x, y, R - 1, R] ↔ z ∈ A := by
        intro z; have hz := hiff z; rw [hIeq] at hz; exact hz
      have hchk := checkRCompleteList_of_perm hA hiff'
      have hno := List.all_eq_true.mp noRCompSize6_ok (R - 4) (List.mem_range.mpr (by omega))
      have hno2 := List.all_eq_true.mp hno x (List.mem_range.mpr (by omega))
      have hno3 := List.all_eq_true.mp hno2 y (List.mem_range.mpr (by omega))
      have hR4 : R - 4 + 4 = R := by omega
      have hb1 : decide (3 ≤ x) = true := decide_eq_true hx3
      have hb2 : decide (x < y) = true := decide_eq_true hxy
      have hb3 : decide (y + 3 ≤ R) = true := decide_eq_true hyR3
      rw [hR4, hb1, hb2, hb3, hchk] at hno3
      cases hno3
    | [] => rw [hIeq] at hIlen; simp at hIlen
    | [_] => rw [hIeq] at hIlen; simp at hIlen
    | _ :: _ :: _ :: _ => rw [hIeq] at hIlen; simp at hIlen
  · -- k = 7: 3R + 1 ≤ 49 => R ≤ 16; R ≥ 4
    intro hlen7
    have hsq := rComplete_span_le_sq hA
    rw [hlen7] at hsq
    have hRle : R ≤ 16 := by omega
    have hRge : 4 ≤ R := by
      have hsub : ∀ x, x ∈ A → x ∈ List.range (R + 1) := fun x hx =>
        List.mem_range.mpr (Nat.lt_succ_of_le (hA.2.1 x hx))
      have hle := nodup_length_le_of_subset A (List.range (R + 1)) hA.1 hsub
      rw [List.length_range, hlen7] at hle
      omega
    obtain ⟨hIlen, hIbd, hiff, hpw⟩ := rComplete_inner_decomp hRge hA
    rw [hlen7] at hIlen
    match hIeq : (List.range R).filter (fun x => decide (3 ≤ x) && decide (x + 3 ≤ R) && A.elem x) with
    | [x, y, w] =>
      rw [hIeq] at hpw
      have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (List.mem_cons_self ..)
      have hyw : y < w := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 w (List.mem_cons_self ..)
      have ⟨hx3, _⟩ := hIbd x (by rw [hIeq]; exact List.mem_cons_self ..)
      have ⟨_, hwR3⟩ := hIbd w (by rw [hIeq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hiff' : ∀ z, z ∈ [0, 1, x, y, w, R - 1, R] ↔ z ∈ A := by
        intro z; have hz := hiff z; rw [hIeq] at hz; exact hz
      have hchk := checkRCompleteList_of_perm hA hiff'
      have hno := List.all_eq_true.mp noRCompSize7_ok (R - 4) (List.mem_range.mpr (by omega))
      have hno2 := List.all_eq_true.mp hno x (List.mem_range.mpr (by omega))
      have hno3 := List.all_eq_true.mp hno2 y (List.mem_range.mpr (by omega))
      have hno4 := List.all_eq_true.mp hno3 w (List.mem_range.mpr (by omega))
      have hR4 : R - 4 + 4 = R := by omega
      have hb1 : decide (3 ≤ x) = true := decide_eq_true hx3
      have hb2 : decide (x < y) = true := decide_eq_true hxy
      have hb3 : decide (y < w) = true := decide_eq_true hyw
      have hb4 : decide (w + 3 ≤ R) = true := decide_eq_true hwR3
      rw [hR4, hb1, hb2, hb3, hb4, hchk] at hno4
      cases hno4
    | [] => rw [hIeq] at hIlen; simp at hIlen
    | [_] => rw [hIeq] at hIlen; simp at hIlen
    | [_, _] => rw [hIeq] at hIlen; simp at hIlen
    | _ :: _ :: _ :: _ :: _ => rw [hIeq] at hIlen; simp at hIlen

end SharpIntervalSaturation
