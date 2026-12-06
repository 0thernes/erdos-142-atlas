-- SPDX-License-Identifier: Apache-2.0
import Z4RankObstruction

/-!
# Universal Hadamard-Product `𝔽_2`-Rank Sub-Half Collapse for `(ℤ/4ℤ)^n` (`∀ n ≥ 8`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms proof establishing the **second phase transition** of 4-AP-free caps in `(ℤ/4ℤ)^n`
(beyond `Z4RankObstruction.z4Pow_sharp_dichotomy`):

1. **Half-Fiber Hyperplane Cover (`half_slice_avoids_in_hyperplane`, all `n ≥ 1`):**
   Every subset `A ⊆ 𝔽_2^n` of exact half size `|A| = 2^(n-1)` has its avoided-direction set
   `D(A) = {d ∈ 𝔽_2^n : A ∩ (A ⊕ d) = ∅}` contained inside a single linear hyperplane coset
   `{d : ⟨λ, d⟩ = 1}` for some explicit dual functional `λ ∈ 𝔽_2^n`.
2. **Biorthogonal `𝔽_2`-Dimension Bound (`biorthogonal_f2_bound`, all `D : Nat`):**
   Any `m` vectors `v_0, ..., v_{m-1} ∈ 𝔽_2^D` admitting duals `w_0, ..., w_{m-1} ∈ 𝔽_2^D` with
   `⟨v_i, w_j⟩ = δ_{ij}` satisfy `m ≤ D` (elementary 20-line pigeonhole proof via `2^m > 2^D`).
3. **Hadamard-Product Half-Cube Cap (`half_cube_fibers_le_sq`, all `n ≥ 1`):**
   In ANY 4-AP-free subset `S ⊆ (ℤ/4ℤ)^n`, at most `(n + 1)^2` coset fibers `F_u` can have exact
   size `2^(n-1)` (via the biorthogonal rank-1 tensor embedding `f_i ⊗ g_i ∈ 𝔽_2^((n+1)^2)`
   satisfying `(B ∘ B^T)_{ij} = δ_{ij}`).
4. **Universal Sub-Half Collapse (`z4Pow_sub_half_collapse_all_ge_8`, all `n ≥ 8`):**
   For EVERY `n ≥ 8` and EVERY 4-AP-free subset `S ⊆ (ℤ/4ℤ)^n`:
     `subsetCard S ≤ 2 ^ (2 * n - 1) - (2 ^ (n - 1) - (n + 1) ^ 2 - 1) < 2 ^ (2 * n - 1) = |G| / 2`,
   proving an exponentially growing strict deficit below half the group order for all `n ≥ 8`
   (sharpening `Z4RankObstruction`'s `2^(2n-1) + 2^(n-1) - 1`, which still exceeded `|G|/2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000

namespace Z4HadamardRankCollapse

open Order64Abelian Exponent4GroupBound Z4RankObstruction

/-! ## Section 1. Bitwise & `𝔽_2` Dot-Product Helpers -/

private theorem pow2_pos_h (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

private theorem testBit_ge_false {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) :
    x.testBit i = false := by
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

private theorem testBit_add_pow2_eq {x k i : Nat} (hx : x < 2 ^ k) :
    (x + 2 ^ k).testBit i = if i = k then true else x.testBit i := by
  have hxor : x + 2 ^ k = x ^^^ 2 ^ k := by
    have hdisj : ∀ j, (x.testBit j && (2 ^ k).testBit j) = false := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        rw [testBit_ge_false hx (Nat.le_refl _)]
        rfl
      · have : (2 ^ k).testBit j = false := by
          rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hjk)
        simp [this]
    have h1 : x ^^^ 2 ^ k = x ||| 2 ^ k := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_xor, Nat.testBit_or]
      have hd := hdisj j
      cases hx1 : x.testBit j <;> cases h2 : (2 ^ k).testBit j <;> simp_all
    rw [h1]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hj : j < k
    · have hne : ¬ (k = j) := by omega
      simp only [hne, decide_false, Bool.or_false]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add]; congr 1; omega
      have heven : 2 ∣ 2 ^ (k - j) := by
        cases hkj : k - j with
        | zero => omega
        | succ d => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hadd_div : (x + 2 ^ k) / 2 ^ j = x / 2 ^ j + 2 ^ (k - j) := by
        rw [hdiv, Nat.add_mul_div_left _ _ (pow2_pos_h j)]
      rw [hadd_div]
      obtain ⟨q, hq⟩ := heven
      rw [hq]
      simp [Nat.add_mul_mod_self_left]
    · by_cases hjk : j = k
      · subst hjk
        simp only [decide_true, Bool.or_true]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (x + 2 ^ j) / 2 ^ j = 1 := by
          have : (x + 1 * 2 ^ j) / 2 ^ j = x / 2 ^ j + 1 := Nat.add_mul_div_right x 1 (pow2_pos_h j)
          rw [Nat.one_mul, Nat.div_eq_of_lt hx] at this
          simpa using this
        rw [hdiv]; rfl
      · have hgt : k < j := by omega
        have hlt : x + 2 ^ k < 2 ^ j := by
          have h1' : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at h1'
          omega
        have hne : ¬ (k = j) := by omega
        have hxlt : x < 2 ^ j := by omega
        simp only [hne, decide_false, Bool.or_false, Nat.testBit_lt_two_pow hlt,
          Nat.testBit_lt_two_pow hxlt]
  rw [hxor, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hjk : i = k
  · subst hjk; simp [testBit_ge_false hx (Nat.le_refl i)]
  · have hne : ¬ (k = i) := fun h => hjk h.symm
    simp [hjk, hne]

private theorem parityDot_mod_pow {k a b : Nat} :
    parityDot k a (b % 2 ^ k) = parityDot k a b := by
  suffices ∀ m, m ≤ k → parityDot m a (b % 2 ^ k) = parityDot m a b from this k (Nat.le_refl k)
  intro m; induction m with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [parityDot, ih (by omega), Nat.testBit_mod_two_pow, show j < k by omega, decide_true, Bool.true_and]

private theorem xor_add_pow2_lt {x k : Nat} (hx : x < 2 ^ k) : x + 2 ^ k = x ^^^ 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_add_pow2_eq hx, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hik : i = k
  · subst hik; simp [testBit_ge_false hx (Nat.le_refl i)]
  · have hne : ¬ (k = i) := fun h => hik h.symm
    simp [hik, hne]

private theorem parityDot_add_pow2_left {k a b : Nat} (ha : a < 2 ^ k) :
    parityDot (k + 1) (a + 2 ^ k) b = xor (parityDot k a b) (b.testBit k) := by
  simp only [parityDot]
  have hlow : ∀ m, m ≤ k → parityDot m (a + 2 ^ k) b = parityDot m a b := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [parityDot, ih (by omega), testBit_add_pow2_eq ha, show j ≠ k by omega, ↓reduceIte]
  rw [hlow k (Nat.le_refl k), testBit_add_pow2_eq ha]
  simp

private theorem parityDot_succ_lt_left {k a b : Nat} (ha : a < 2 ^ k) :
    parityDot (k + 1) a b = parityDot k a b := by
  simp only [parityDot, testBit_ge_false ha (Nat.le_refl k), Bool.false_and, Bool.xor_false]

/-! ## Section 2. Elementary Inductive Hahn–Banach Lemma on `𝔽_2^n` (Zero `Classical.choice`) -/

/-- For EVERY `𝔽_2`-subspace `V ⊆ 𝔽_2^n` and EVERY vector `d0 ∉ V`, there exists an explicit
    dual functional `lam < 2^n` vanishing identically on `V` and evaluating to `true` at `d0`. -/
theorem exists_separating_functional :
    ∀ (n : Nat) (V : Fin (2 ^ n) → Bool)
      (_h0 : V ⟨0, pow2_pos_h n⟩ = true)
      (_hadd : ∀ x y : Fin (2 ^ n), V x = true → V y = true →
        V ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ = true)
      (d0 : Fin (2 ^ n)) (_hd0 : V d0 = false),
      ∃ lam : Nat, lam < 2 ^ n ∧
        (∀ x : Fin (2 ^ n), V x = true → parityDot n lam x.val = false) ∧
        parityDot n lam d0.val = true := by
  intro n
  induction n with
  | zero =>
    intro V h0 _ d0 hd0
    exfalso
    have hdeq : d0 = ⟨0, pow2_pos_h 0⟩ := Fin.ext (by have := d0.isLt; simp at this; omega)
    rw [hdeq, h0] at hd0; cases hd0
  | succ k ih =>
    intro V h0 hadd d0 hd0
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    let loEmb (x : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) := ⟨x.val, by omega⟩
    let hiEmb (x : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) := ⟨x.val + 2 ^ k, by omega⟩
    let V0 : Fin (2 ^ k) → Bool := fun x => V (loEmb x)
    let Vproj : Fin (2 ^ k) → Bool := fun x => V (loEmb x) || V (hiEmb x)
    have hV0_0 : V0 ⟨0, pow2_pos_h k⟩ = true := h0
    have hV0_add : ∀ x y : Fin (2 ^ k), V0 x = true → V0 y = true →
        V0 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ = true := by
      intro x y hx hy; exact hadd (loEmb x) (loEmb y) hx hy
    have hVproj_0 : Vproj ⟨0, pow2_pos_h k⟩ = true := by simp [Vproj, loEmb, h0]
    have hVproj_add : ∀ x y : Fin (2 ^ k), Vproj x = true → Vproj y = true →
        Vproj ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ = true := by
      intro x y hx hy
      have hx' : V (loEmb x) = true ∨ V (hiEmb x) = true := by
        simpa [Vproj] using hx
      have hy' : V (loEmb y) = true ∨ V (hiEmb y) = true := by
        simpa [Vproj] using hy
      have hhi_xor : ∀ a b : Fin (2 ^ k),
          (a.val + 2 ^ k) ^^^ b.val = (a.val ^^^ b.val) + 2 ^ k := by
        intro a b
        rw [xor_add_pow2_lt a.isLt, xor_add_pow2_lt (Nat.xor_lt_two_pow a.isLt b.isLt)]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]; cases a.val.testBit i <;> cases b.val.testBit i <;> cases (2 ^ k).testBit i <;> rfl
      have hhi_hi_xor : ∀ a b : Fin (2 ^ k),
          (a.val + 2 ^ k) ^^^ (b.val + 2 ^ k) = a.val ^^^ b.val := by
        intro a b
        rw [xor_add_pow2_lt a.isLt, xor_add_pow2_lt b.isLt]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]; cases a.val.testBit i <;> cases b.val.testBit i <;> cases (2 ^ k).testBit i <;> rfl
      rcases hx' with hx0 | hx1 <;> rcases hy' with hy0 | hy1
      · have h := hadd (loEmb x) (loEmb y) hx0 hy0
        simp [Vproj, loEmb, h]
      · have h := hadd (hiEmb y) (loEmb x) hy1 hx0
        have heq : (⟨(y.val + 2 ^ k) ^^^ x.val, Nat.xor_lt_two_pow (hiEmb y).isLt (loEmb x).isLt⟩ : Fin (2 ^ (k + 1))) =
            hiEmb ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ := by
          apply Fin.ext; dsimp [hiEmb]; rw [hhi_xor y x, Nat.xor_comm]
        rw [heq] at h; simp [Vproj, h]
      · have h := hadd (hiEmb x) (loEmb y) hx1 hy0
        have heq : (⟨(x.val + 2 ^ k) ^^^ y.val, Nat.xor_lt_two_pow (hiEmb x).isLt (loEmb y).isLt⟩ : Fin (2 ^ (k + 1))) =
            hiEmb ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ := by
          apply Fin.ext; dsimp [hiEmb]; rw [hhi_xor x y]
        rw [heq] at h; simp [Vproj, h]
      · have h := hadd (hiEmb x) (hiEmb y) hx1 hy1
        have heq : (⟨(x.val + 2 ^ k) ^^^ (y.val + 2 ^ k), Nat.xor_lt_two_pow (hiEmb x).isLt (hiEmb y).isLt⟩ : Fin (2 ^ (k + 1))) =
            loEmb ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ := by
          apply Fin.ext; dsimp [loEmb]; rw [hhi_hi_xor x y]
        rw [heq] at h; simp [Vproj, h]
    let d0_lo : Fin (2 ^ k) := ⟨d0.val % 2 ^ k, Nat.mod_lt _ (pow2_pos_h k)⟩
    cases hdp : Vproj d0_lo with
    | false =>
      obtain ⟨lam', hlam'_lt, hlam'_V, hlam'_d0⟩ := ih Vproj hVproj_0 hVproj_add d0_lo hdp
      refine ⟨lam', by omega, ?_, ?_⟩
      · intro x hxV
        rw [parityDot_succ_lt_left hlam'_lt, ← parityDot_mod_pow]
        apply hlam'_V ⟨x.val % 2 ^ k, Nat.mod_lt _ (pow2_pos_h k)⟩
        by_cases hxk : x.val < 2 ^ k
        · have heq : loEmb ⟨x.val % 2 ^ k, Nat.mod_lt _ (pow2_pos_h k)⟩ = x :=
            Fin.ext (by dsimp [loEmb]; exact Nat.mod_eq_of_lt hxk)
          simp [Vproj, heq, hxV]
        · have hmod : x.val % 2 ^ k + 2 ^ k = x.val := by
            have hlt2 : x.val < 2 ^ k + 2 ^ k := by omega
            have hq : x.val / 2 ^ k = 1 := by
              have h1 : 1 ≤ x.val / 2 ^ k := (Nat.le_div_iff_mul_le (pow2_pos_h k)).mpr (by omega)
              have h2 : x.val / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
              omega
            have hdm := Nat.div_add_mod x.val (2 ^ k)
            rw [hq, Nat.mul_one] at hdm; omega
          have heq : hiEmb ⟨x.val % 2 ^ k, Nat.mod_lt _ (pow2_pos_h k)⟩ = x := Fin.ext hmod
          simp [Vproj, heq, hxV]
      · rw [parityDot_succ_lt_left hlam'_lt, ← parityDot_mod_pow]
        exact hlam'_d0
    | true =>
      -- d0_lo is in Vproj, so d0 ⊕ 2^k ∈ V and 2^k ∉ V!
      have htop_not_V : V (hiEmb ⟨0, pow2_pos_h k⟩) = false := by
        cases ht : V (hiEmb ⟨0, pow2_pos_h k⟩)
        · rfl
        · exfalso
          have hdp' : V (loEmb d0_lo) = true ∨ V (hiEmb d0_lo) = true := by simpa [Vproj] using hdp
          by_cases hd0k : d0.val < 2 ^ k
          · have hlo_eq : loEmb d0_lo = d0 := Fin.ext (by dsimp [loEmb, d0_lo]; exact Nat.mod_eq_of_lt hd0k)
            rcases hdp' with h1 | h2
            · rw [hlo_eq, hd0] at h1; cases h1
            · have hsum := hadd (hiEmb d0_lo) (hiEmb ⟨0, pow2_pos_h k⟩) h2 ht
              have heq : (⟨(hiEmb d0_lo).val ^^^ (hiEmb ⟨0, pow2_pos_h k⟩).val,
                  Nat.xor_lt_two_pow (hiEmb d0_lo).isLt (hiEmb ⟨0, pow2_pos_h k⟩).isLt⟩ : Fin (2 ^ (k + 1))) = d0 := by
                apply Fin.ext; dsimp only [hiEmb]
                rw [Nat.zero_add, xor_add_pow2_lt d0_lo.isLt, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                exact Nat.mod_eq_of_lt hd0k
              rw [heq, hd0] at hsum; cases hsum
          · have hmod : d0_lo.val + 2 ^ k = d0.val := by
              have hlt2 : d0.val < 2 ^ k + 2 ^ k := by omega
              have hq : d0.val / 2 ^ k = 1 := by
                have h1 : 1 ≤ d0.val / 2 ^ k := (Nat.le_div_iff_mul_le (pow2_pos_h k)).mpr (by omega)
                have h2 : d0.val / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
                omega
              have hdm := Nat.div_add_mod d0.val (2 ^ k)
              rw [hq, Nat.mul_one] at hdm; dsimp only [d0_lo]; omega
            have hhi_eq : hiEmb d0_lo = d0 := Fin.ext hmod
            rcases hdp' with h1 | h2
            · have hsum := hadd (loEmb d0_lo) (hiEmb ⟨0, pow2_pos_h k⟩) h1 ht
              have heq : (⟨(loEmb d0_lo).val ^^^ (hiEmb ⟨0, pow2_pos_h k⟩).val,
                  Nat.xor_lt_two_pow (loEmb d0_lo).isLt (hiEmb ⟨0, pow2_pos_h k⟩).isLt⟩ : Fin (2 ^ (k + 1))) = d0 := by
                apply Fin.ext; dsimp only [loEmb, hiEmb]
                rw [Nat.zero_add, ← xor_add_pow2_lt d0_lo.isLt]; exact hmod
              rw [heq, hd0] at hsum; cases hsum
            · rw [hhi_eq, hd0] at h2; cases h2
      -- Find if any w : Fin (2^k) has V (hiEmb w) = true!
      cases hhiList : (List.finRange (2 ^ k)).filter (fun w => V (hiEmb w)) with
      | nil =>
        have hnoHi : ∀ w : Fin (2 ^ k), V (hiEmb w) = false := by
          intro w
          cases hVw : V (hiEmb w)
          · rfl
          · exfalso
            have hmem : w ∈ (List.finRange (2 ^ k)).filter (fun w => V (hiEmb w)) :=
              List.mem_filter.mpr ⟨List.mem_finRange w, hVw⟩
            rw [hhiList] at hmem; cases hmem
        have hposk : 0 < 2 ^ k := pow2_pos_h k
        refine ⟨2 ^ k, by omega, ?_, ?_⟩
        · intro x hxV
          have hxk : x.val < 2 ^ k := by
            by_cases hlt : x.val < 2 ^ k
            · exact hlt
            · exfalso
              have hhi : hiEmb ⟨x.val - 2 ^ k, by omega⟩ = x := Fin.ext (by dsimp [hiEmb]; omega)
              have := hnoHi ⟨x.val - 2 ^ k, by omega⟩
              rw [hhi, hxV] at this; cases this
          have hz : parityDot (k + 1) (0 + 2 ^ k) x.val = xor (parityDot k 0 x.val) (x.val.testBit k) :=
            parityDot_add_pow2_left (pow2_pos_h k)
          rw [Nat.zero_add, parityDot_zero_left, testBit_ge_false hxk (Nat.le_refl k)] at hz
          exact hz
        · have hd0_ge : 2 ^ k ≤ d0.val := by
            by_cases hlt : d0.val < 2 ^ k
            · exfalso
              have hlo : loEmb d0_lo = d0 := Fin.ext (by dsimp [loEmb, d0_lo]; exact Nat.mod_eq_of_lt hlt)
              have h1 := hnoHi d0_lo
              simp [Vproj, hlo, hd0, h1] at hdp
            · omega
          have hd0_bit : d0.val.testBit k = true := by
            have heq : d0.val = (d0.val - 2 ^ k) + 2 ^ k := by omega
            rw [heq, testBit_add_pow2_eq (by omega)]
            simp
          have hz : parityDot (k + 1) (0 + 2 ^ k) d0.val = xor (parityDot k 0 d0.val) (d0.val.testBit k) :=
            parityDot_add_pow2_left (pow2_pos_h k)
          rw [Nat.zero_add, parityDot_zero_left, hd0_bit] at hz
          exact hz
      | cons w _ =>
        have hwHi : V (hiEmb w) = true := by
          have hmem : w ∈ (List.finRange (2 ^ k)).filter (fun w => V (hiEmb w)) := by
            rw [hhiList]; exact List.mem_cons_self
          exact (List.mem_filter.mp hmem).2
        have hw_not_V0 : V0 w = false := by
          cases hw0 : V0 w
          · rfl
          · exfalso
            have hsum := hadd (hiEmb w) (loEmb w) hwHi hw0
            have heq : (⟨(hiEmb w).val ^^^ (loEmb w).val,
                Nat.xor_lt_two_pow (hiEmb w).isLt (loEmb w).isLt⟩ : Fin (2 ^ (k + 1))) = hiEmb ⟨0, pow2_pos_h k⟩ := by
              apply Fin.ext
              dsimp only [hiEmb, loEmb]; rw [Nat.zero_add, xor_add_pow2_lt w.isLt, Nat.xor_comm w.val,
                Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            rw [heq, htop_not_V] at hsum; cases hsum
        obtain ⟨lam', hlam'_lt, hlam'_V0, hlam'_w⟩ := ih V0 hV0_0 hV0_add w hw_not_V0
        have hlam_V : ∀ x : Fin (2 ^ (k + 1)), V x = true → parityDot (k + 1) (lam' + 2 ^ k) x.val = false := by
          intro x hxV
          rw [parityDot_add_pow2_left hlam'_lt]
          by_cases hxk : x.val < 2 ^ k
          · rw [testBit_ge_false hxk (Nat.le_refl k), Bool.xor_false]
            exact hlam'_V0 ⟨x.val, hxk⟩ hxV
          · let xlo : Fin (2 ^ k) := ⟨x.val - 2 ^ k, by omega⟩
            have hxeq : x = hiEmb xlo := Fin.ext (by dsimp [hiEmb, xlo]; omega)
            have hxbit : x.val.testBit k = true := by
              rw [hxeq]; dsimp [hiEmb]; rw [testBit_add_pow2_eq xlo.isLt]; simp
            have hsumV : V0 ⟨xlo.val ^^^ w.val, Nat.xor_lt_two_pow xlo.isLt w.isLt⟩ = true := by
              have h := hadd (hiEmb xlo) (hiEmb w) (hxeq ▸ hxV) hwHi
              have heq : (⟨(hiEmb xlo).val ^^^ (hiEmb w).val,
                  Nat.xor_lt_two_pow (hiEmb xlo).isLt (hiEmb w).isLt⟩ : Fin (2 ^ (k + 1))) =
                  loEmb ⟨xlo.val ^^^ w.val, Nat.xor_lt_two_pow xlo.isLt w.isLt⟩ := by
                apply Fin.ext; dsimp only [loEmb, hiEmb]
                rw [xor_add_pow2_lt xlo.isLt, xor_add_pow2_lt w.isLt]
                apply Nat.eq_of_testBit_eq; intro i
                simp only [Nat.testBit_xor]
                cases xlo.val.testBit i <;> cases w.val.testBit i <;> cases (2 ^ k).testBit i <;> rfl
              rw [heq] at h; exact h
            have hdot_xor := hlam'_V0 ⟨xlo.val ^^^ w.val, Nat.xor_lt_two_pow xlo.isLt w.isLt⟩ hsumV
            rw [parityDot_xor_right, hlam'_w] at hdot_xor
            have hdot_xlo : parityDot k lam' xlo.val = true := by
              cases hb : parityDot k lam' xlo.val <;> simp [hb] at hdot_xor ⊢
            have hdot_x : parityDot k lam' x.val = parityDot k lam' xlo.val := by
              rw [← parityDot_mod_pow]
              have hxm : x.val % 2 ^ k = xlo.val := by
                rw [hxeq]; dsimp [hiEmb, xlo]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt xlo.isLt]
              rw [hxm]
            rw [hdot_x, hdot_xlo, hxbit]; rfl
        refine ⟨lam' + 2 ^ k, by omega, hlam_V, ?_⟩
        have h2k_lt : 2 ^ k < 2 ^ (k + 1) := by have := pow2_pos_h k; omega
        have hd0_flip : V ⟨d0.val ^^^ 2 ^ k, Nat.xor_lt_two_pow d0.isLt h2k_lt⟩ = true := by
          have hdp' : V (loEmb d0_lo) = true ∨ V (hiEmb d0_lo) = true := by simpa [Vproj] using hdp
          by_cases hd0k : d0.val < 2 ^ k
          · have hlo : loEmb d0_lo = d0 := Fin.ext (by dsimp [loEmb, d0_lo]; exact Nat.mod_eq_of_lt hd0k)
            rcases hdp' with h1 | h2
            · rw [hlo, hd0] at h1; cases h1
            · have heq : hiEmb d0_lo = ⟨d0.val ^^^ 2 ^ k, Nat.xor_lt_two_pow d0.isLt h2k_lt⟩ := by
                apply Fin.ext; dsimp [hiEmb, d0_lo]
                rw [Nat.mod_eq_of_lt hd0k, xor_add_pow2_lt hd0k]
              rwa [← heq]
          · have hmod : d0_lo.val + 2 ^ k = d0.val := by
              have hq : d0.val / 2 ^ k = 1 := by
                have h1 : 1 ≤ d0.val / 2 ^ k := (Nat.le_div_iff_mul_le (pow2_pos_h k)).mpr (by omega)
                have h2 : d0.val / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
                omega
              have hdm := Nat.div_add_mod d0.val (2 ^ k)
              rw [hq, Nat.mul_one] at hdm; dsimp only [d0_lo]; omega
            have hhi : hiEmb d0_lo = d0 := Fin.ext hmod
            rcases hdp' with h1 | h2
            · have heq : loEmb d0_lo = ⟨d0.val ^^^ 2 ^ k, Nat.xor_lt_two_pow d0.isLt h2k_lt⟩ := by
                apply Fin.ext; dsimp [loEmb]
                rw [← hmod, xor_add_pow2_lt d0_lo.isLt, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
              rwa [← heq]
            · rw [hhi, hd0] at h2; cases h2
        have hdot_flip := hlam_V ⟨d0.val ^^^ 2 ^ k, Nat.xor_lt_two_pow d0.isLt h2k_lt⟩ hd0_flip
        rw [parityDot_xor_right] at hdot_flip
        have hdot_pow : parityDot (k + 1) (lam' + 2 ^ k) (2 ^ k) = true := by
          rw [parityDot_add_pow2_left hlam'_lt, ← parityDot_mod_pow, Nat.mod_self, parityDot_zero_right]
          simp
        rw [hdot_pow] at hdot_flip
        cases hb : parityDot (k + 1) (lam' + 2 ^ k) d0.val <;> simp [hb] at hdot_flip ⊢

/-! ## Section 3. Half-Fiber Hyperplane Cover (`∀ n ≥ 1`) -/

/-- **THEOREM 1 (`half_slice_avoids_in_hyperplane`)**:
    For EVERY `n ≥ 1` and EVERY half-size subset `A ⊆ 𝔽_2^n` (`2 * |A| = 2^n`), there exists
    an explicit dual functional `lam < 2^n` such that EVERY avoided direction of `A` lies in
    the affine hyperplane coset `{d : ⟨lam, d⟩ = 1}`. -/
theorem half_slice_avoids_in_hyperplane {n : Nat} (_hn : 1 ≤ n)
    (A : Fin (2 ^ n) → Bool) (hcard : 2 * subsetCard A = 2 ^ n) :
    ∃ lam : Nat, lam < 2 ^ n ∧
      ∀ d : Fin (2 ^ n), avoidsDir n A d = true → parityDot n lam d.val = true := by
  cases havList : (List.finRange (2 ^ n)).filter (avoidsDir n A) with
  | nil =>
    refine ⟨0, pow2_pos_h n, fun d hd => ?_⟩
    exfalso
    have hmem : d ∈ (List.finRange (2 ^ n)).filter (avoidsDir n A) :=
      List.mem_filter.mpr ⟨List.mem_finRange d, hd⟩
    rw [havList] at hmem; cases hmem
  | cons d0 _ =>
    have hd0 : avoidsDir n A d0 = true :=
      (List.mem_filter.mp (by rw [havList]; exact List.mem_cons_self)).2
    have hcomp : ∀ d, avoidsDir n A d = true →
        ∀ v : Fin (2 ^ n), A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩ = !(A v) :=
      fun d hd => avoidsDir_complement A hcard d hd
    -- Stabilizer subgroup V := stabsDir n A
    have hV0 : stabsDir n A ⟨0, pow2_pos_h n⟩ = true := by
      unfold stabsDir; rw [List.all_eq_true]; intro v _
      have heq : (⟨v.val ^^^ 0, Nat.xor_lt_two_pow v.isLt (pow2_pos_h n)⟩ : Fin (2 ^ n)) = v :=
        Fin.ext (Nat.xor_zero v.val)
      rw [heq]; simp
    have hVadd : ∀ x y : Fin (2 ^ n), stabsDir n A x = true → stabsDir n A y = true →
        stabsDir n A ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ = true := by
      intro x y hx hy
      unfold stabsDir; rw [List.all_eq_true]; intro v _
      have hx' := beq_iff_eq.mp (List.all_eq_true.mp hx v (List.mem_finRange v))
      have hy' := beq_iff_eq.mp (List.all_eq_true.mp hy ⟨v.val ^^^ x.val, Nat.xor_lt_two_pow v.isLt x.isLt⟩ (List.mem_finRange _))
      have heq : (⟨v.val ^^^ (x.val ^^^ y.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow x.isLt y.isLt)⟩ : Fin (2 ^ n)) =
                 ⟨(v.val ^^^ x.val) ^^^ y.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow v.isLt x.isLt) y.isLt⟩ :=
        Fin.ext (Nat.xor_assoc v.val x.val y.val).symm
      rw [heq, hy', hx']; simp
    have hd0_notV : stabsDir n A d0 = false := by
      cases hs : stabsDir n A d0
      · rfl
      · exfalso
        have h1 := hcomp d0 hd0 ⟨0, pow2_pos_h n⟩
        have h2 := beq_iff_eq.mp (List.all_eq_true.mp hs ⟨0, pow2_pos_h n⟩ (List.mem_finRange _))
        rw [h2] at h1
        cases hb : A ⟨0, pow2_pos_h n⟩ <;> simp [hb] at h1
    obtain ⟨lam, hlam_lt, hlam_V, hlam_d0⟩ :=
      exists_separating_functional n (stabsDir n A) hV0 hVadd d0 hd0_notV
    refine ⟨lam, hlam_lt, fun d hd => ?_⟩
    have hstab : stabsDir n A ⟨d.val ^^^ d0.val, Nat.xor_lt_two_pow d.isLt d0.isLt⟩ = true := by
      unfold stabsDir; rw [List.all_eq_true]; intro v _
      have h1 := hcomp d hd v
      have h2 := hcomp d0 hd0 ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩
      have heq : (⟨v.val ^^^ (d.val ^^^ d0.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow d.isLt d0.isLt)⟩ : Fin (2 ^ n)) =
                 ⟨(v.val ^^^ d.val) ^^^ d0.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow v.isLt d.isLt) d0.isLt⟩ :=
        Fin.ext (Nat.xor_assoc v.val d.val d0.val).symm
      rw [heq, h2, h1]; cases A v <;> rfl
    have hdot_xor := hlam_V ⟨d.val ^^^ d0.val, Nat.xor_lt_two_pow d.isLt d0.isLt⟩ hstab
    rw [parityDot_xor_right, hlam_d0] at hdot_xor
    cases hb : parityDot n lam d.val <;> simp [hb] at hdot_xor ⊢

/-! ## Section 4. Biorthogonal `𝔽_2`-Dimension Bound & Hadamard-Product Half-Cube Cap -/

private def xorFold1D (A : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xor (xorFold1D A k) (A k)

private theorem xorFold1D_congr {A B : Nat → Bool} {len : Nat}
    (h : ∀ k, k < len → A k = B k) : xorFold1D A len = xorFold1D B len := by
  induction len with
  | zero => rfl
  | succ l ih =>
    simp only [xorFold1D, ih (fun k hk => h k (by omega)), h l (Nat.lt_succ_self l)]

private def xorSumFrom0 (v : Nat → Nat) (M : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => xorSumFrom0 v M len ^^^ (if M.testBit len then v len else 0)

private theorem xorSumFrom0_lt (D m : Nat) (v : Nat → Nat) (hv : ∀ i, i < m → v i < 2 ^ D)
    (M : Nat) : ∀ len, len ≤ m → xorSumFrom0 v M len < 2 ^ D := by
  intro len; induction len with
  | zero => intro _; exact pow2_pos_h D
  | succ l ih =>
    intro hl; simp only [xorSumFrom0]
    have h1 := ih (by omega)
    cases M.testBit l
    · simpa using h1
    · simp only [↓reduceIte]; exact Nat.xor_lt_two_pow h1 (hv l (by omega))

private theorem xorSumFrom0_xor (v : Nat → Nat) (M1 M2 : Nat) :
    ∀ len, xorSumFrom0 v (M1 ^^^ M2) len = xorSumFrom0 v M1 len ^^^ xorSumFrom0 v M2 len := by
  intro len; induction len with
  | zero => simp [xorSumFrom0]
  | succ l ih =>
    simp only [xorSumFrom0, ih, Nat.testBit_xor]
    have reassoc : ∀ a b c d : Nat, (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
      intro a b c d; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
    rw [reassoc]; congr 1
    cases M1.testBit l <;> cases M2.testBit l <;> simp

private theorem parityDot_xorSumFrom0 (D : Nat) (v : Nat → Nat) (w M : Nat) :
    ∀ len, parityDot D (xorSumFrom0 v M len) w =
      xorFold1D (fun l => M.testBit l && parityDot D (v l) w) len := by
  intro len; induction len with
  | zero => simp [xorSumFrom0, xorFold1D, parityDot_zero_left]
  | succ l ih =>
    simp only [xorSumFrom0, xorFold1D]
    rw [parityDot_comm, parityDot_xor_right, parityDot_comm D w, parityDot_comm D w, ih]
    cases M.testBit l <;> simp [parityDot_zero_left]

private theorem xorFold_delta {k : Nat} (M : Nat) :
    ∀ len, xorFold1D (fun l => M.testBit l && decide (l = k)) len =
      if k < len then M.testBit k else false := by
  intro len; induction len with
  | zero => simp [xorFold1D]
  | succ l ih =>
    simp only [xorFold1D, ih]
    by_cases hkl : k < l
    · have hne : ¬ (l = k) := by omega
      have hlt : k < l + 1 := by omega
      simp [hkl, hne, hlt]
    · by_cases hkeq : k = l
      · subst hkeq
        simp
      · have hne : ¬ (l = k) := by omega
        have hnot : ¬ (k < l + 1) := by omega
        simp [hkl, hne, hnot]

/-- **THEOREM 2 (`biorthogonal_f2_bound`)**:
    Any `m` vectors in `𝔽_2^D` admitting biorthogonal duals `⟨v_i, w_j⟩ = δ_{ij}` satisfy `m ≤ D`. -/
theorem biorthogonal_f2_bound {m D : Nat} (v w : Nat → Nat)
    (hv : ∀ i, i < m → v i < 2 ^ D)
    (hbio : ∀ i j, i < m → j < m → parityDot D (v i) (w j) = decide (i = j)) :
    m ≤ D := by
  by_cases hle : m ≤ D
  · exact hle
  · exfalso
    have hlt : D < m := by omega
    have hpow : 2 ^ D < 2 ^ m := Nat.pow_lt_pow_right (by decide) hlt
    let T : Fin (2 ^ m) → Fin (2 ^ D) := fun M =>
      ⟨xorSumFrom0 v M.val m, xorSumFrom0_lt D m v hv M.val m (Nat.le_refl m)⟩
    obtain ⟨M1, M2, hne, heq⟩ := finite_pigeonhole hpow T
    let M := M1.val ^^^ M2.val
    have hM_lt : M < 2 ^ m := Nat.xor_lt_two_pow M1.isLt M2.isLt
    have hM_ne : M ≠ 0 := by
      intro h0
      apply hne; apply Fin.ext
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun z => z.testBit i) h0
      simp only [M, Nat.testBit_xor, Nat.zero_testBit] at hi
      cases h1 : M1.val.testBit i <;> cases h2 : M2.val.testBit i <;> simp_all
    have hsum0 : xorSumFrom0 v M m = 0 := by
      have h1 := congrArg Fin.val heq
      dsimp only [T] at h1
      rw [show xorSumFrom0 v M m = xorSumFrom0 v M1.val m ^^^ xorSumFrom0 v M2.val m from
        xorSumFrom0_xor v M1.val M2.val m, h1, Nat.xor_self]
    obtain ⟨k, hk, hbitk⟩ := exists_bit_of_ne_zero hM_lt hM_ne
    have hdot0 : parityDot D (xorSumFrom0 v M m) (w k) = false := by
      rw [hsum0, parityDot_zero_left]
    rw [parityDot_xorSumFrom0 D v (w k) M m] at hdot0
    have hcongr : xorFold1D (fun l => M.testBit l && parityDot D (v l) (w k)) m =
        xorFold1D (fun l => M.testBit l && decide (l = k)) m :=
      xorFold1D_congr (fun l hl => by rw [hbio l k hl hk])
    rw [hcongr, xorFold_delta M m] at hdot0
    simp [hk, hbitk] at hdot0

/-- Pack a boolean predicate `P : Nat → Bool` on `0..D-1` into a `Nat < 2^D`. -/
private def packBits (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => packBits P k + if P k then 2 ^ k else 0

private theorem packBits_lt (P : Nat → Bool) : ∀ D, packBits P D < 2 ^ D := by
  intro D; induction D with
  | zero => simp [packBits]
  | succ k ih =>
    simp only [packBits]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    cases P k <;> simp <;> omega

private theorem packBits_testBit (P : Nat → Bool) :
    ∀ D i, (packBits P D).testBit i = if i < D then P i else false := by
  intro D; induction D with
  | zero => intro i; simp [packBits]
  | succ k ih =>
    intro i; simp only [packBits]
    cases hPk : P k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih i]
      by_cases hik : i < k
      · simp [hik, show i < k + 1 by omega]
      · by_cases heq : i = k
        · subst heq; simp [hPk]
        · simp [hik, show ¬ (i < k + 1) by omega]
    · simp only [↓reduceIte, testBit_add_pow2_eq (packBits_lt P k), ih i]
      by_cases heq : i = k
      · subst heq; simp [hPk]
      · by_cases hik : i < k
        · simp [heq, hik, show i < k + 1 by omega]
        · simp [heq, hik, show ¬ (i < k + 1) by omega]

private theorem parityDot_packBits (P Q : Nat → Bool) :
    ∀ D, parityDot D (packBits P D) (packBits Q D) = xorFold1D (fun k => P k && Q k) D := by
  intro D
  suffices ∀ m, m ≤ D → parityDot m (packBits P D) (packBits Q D) =
      xorFold1D (fun k => P k && Q k) m from this D (Nat.le_refl D)
  intro m; induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [parityDot, xorFold1D, ih (by omega), packBits_testBit P D k, packBits_testBit Q D k,
      show k < D by omega, ↓reduceIte]

private def xorFold2D (A B : Nat → Bool) (r : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (xorFold2D A B r k) (A (k / r) && B (k % r))

private theorem xorFold2D_block (A B : Nat → Bool) (r : Nat) (hr : 0 < r) (q : Nat) :
    ∀ j, j ≤ r →
      xorFold2D A B r (q * r + j) =
        xor (xorFold2D A B r (q * r)) (A q && xorFold1D B j) := by
  intro j; induction j with
  | zero => intro _; simp [xorFold1D]
  | succ l ih =>
    intro hl
    have heq : q * r + (l + 1) = (q * r + l) + 1 := by omega
    rw [heq]
    simp only [xorFold2D, ih (by omega), xorFold1D]
    have hdiv : (q * r + l) / r = q := by
      rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (q * r + l) % r = l := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    cases xorFold2D A B r (q * r) <;> cases A q <;> cases xorFold1D B l <;> cases B l <;> rfl

private theorem xorFold2D_eq_prod (A B : Nat → Bool) (r : Nat) (hr : 0 < r) :
    ∀ s, xorFold2D A B r (s * r) = (xorFold1D A s && xorFold1D B r) := by
  intro s; induction s with
  | zero => simp [xorFold2D, xorFold1D]
  | succ q ih =>
    have heq : (q + 1) * r = q * r + r := by rw [Nat.succ_mul]
    rw [heq, xorFold2D_block A B r hr q r (Nat.le_refl r), ih]
    simp only [xorFold1D]
    cases xorFold1D A q <;> cases A q <;> cases xorFold1D B r <;> rfl

/-- **THEOREM 3 (`hadamard_rank_cover_bound`)**:
    Any `m` vectors `u_0, ..., u_{m-1} ∈ 𝔽_2^n` and duals `lam_0, ..., lam_{m-1} ∈ 𝔽_2^n`
    satisfying `∀ i ≠ j, ⟨lam_i, u_i ⊕ u_j⟩ = 1 ∨ ⟨lam_j, u_i ⊕ u_j⟩ = 1` satisfy `m ≤ (n + 1)^2`. -/
theorem hadamard_rank_cover_bound {n m : Nat} (u lam : Nat → Nat)
    (hcover : ∀ i j, i < m → j < m → i ≠ j →
      parityDot n (lam i) (u i ^^^ u j) = true ∨ parityDot n (lam j) (u i ^^^ u j) = true) :
    m ≤ (n + 1) * (n + 1) := by
  let r := n + 1
  let D := r * r
  let f : Nat → Nat → Bool := fun i p =>
    if p < n then (lam i).testBit p else !(parityDot n (lam i) (u i))
  let g : Nat → Nat → Bool := fun i q =>
    if q < n then (u i).testBit q else true
  have hfg : ∀ i j, xorFold1D (fun p => f i p && g j p) r = !(parityDot n (lam i) (u i ^^^ u j)) := by
    intro i j
    dsimp only [r]
    simp only [xorFold1D]
    have hlow : ∀ k, k ≤ n → xorFold1D (fun p => f i p && g j p) k = parityDot k (lam i) (u j) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        simp only [xorFold1D, parityDot, iht (by omega), f, g, show t < n by omega, ↓reduceIte]
    rw [hlow n (Nat.le_refl n)]
    have htop : (f i n && g j n) = !(parityDot n (lam i) (u i)) := by simp [f, g]
    rw [htop, parityDot_xor_right]
    cases parityDot n (lam i) (u i) <;> cases parityDot n (lam i) (u j) <;> rfl
  let v : Nat → Nat := fun i => packBits (fun k => f i (k / r) && g i (k % r)) D
  let w : Nat → Nat := fun j => packBits (fun k => g j (k / r) && f j (k % r)) D
  apply biorthogonal_f2_bound (D := D) v w
  · intro i _; exact packBits_lt _ D
  · intro i j hi hj
    dsimp only [v, w]
    rw [parityDot_packBits]
    have hrearr : ∀ len,
        xorFold1D (fun k => (f i (k / r) && g i (k % r)) && (g j (k / r) && f j (k % r))) len =
        xorFold2D (fun p => f i p && g j p) (fun q => g i q && f j q) r len := by
      intro len; induction len with
      | zero => rfl
      | succ k ih =>
        simp only [xorFold1D, xorFold2D, ih]
        congr 1
        cases f i (k / r) <;> cases g i (k % r) <;> cases g j (k / r) <;> cases f j (k % r) <;> rfl
    rw [hrearr D, xorFold2D_eq_prod _ _ r (by omega) r]
    have hcomm : xorFold1D (fun q => g i q && f j q) r = xorFold1D (fun q => f j q && g i q) r :=
      xorFold1D_congr (fun q _ => Bool.and_comm _ _)
    rw [hcomm, hfg i j, hfg j i]
    by_cases hij : i = j
    · subst hij
      simp [Nat.xor_self, parityDot_zero_right]
    · simp only [hij, decide_false]
      rcases hcover i j hi hj hij with h1 | h2
      · rw [h1]; simp
      · have hsym : u j ^^^ u i = u i ^^^ u j := Nat.xor_comm _ _
        rw [hsym, h2]; simp

/-! ## Section 5. Universal Sub-Half Collapse for `(ℤ/4ℤ)^n` (`∀ n ≥ 8`) -/

def sumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumNat f xs

private theorem sumNat_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumNat f l ≤ sumNat g l := by
  intro l; induction l with
  | nil => intro _; simp [sumNat]
  | cons a as ih =>
    intro h; simp only [sumNat]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumNat_split_filter {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ l : List α, sumNat f l = sumNat f (l.filter p) + sumNat f (l.filter (fun x => !p x)) := by
  intro l; induction l with
  | nil => simp [sumNat]
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hpa : p a <;> simp [sumNat, ih] <;> omega

private theorem sumNat_const {α : Type} (c : Nat) :
    ∀ l : List α, sumNat (fun _ => c) l = l.length * c := by
  intro l; induction l with
  | nil => simp [sumNat]
  | cons _ xs ih => simp [sumNat, ih, Nat.succ_mul]; omega

private theorem filter_len_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  intro l; induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem half_fibers_count_le {n : Nat} (hn : 1 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    ((List.finRange (2 ^ n)).filter (fun c => decide (subsetCard (sliceAt n S c) = 2 ^ (n - 1)))).length ≤
      (n + 1) * (n + 1) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  let halfList := (List.finRange (2 ^ n)).filter (fun c => decide (subsetCard (sliceAt n S c) = 2 ^ (n - 1)))
  have hnd : halfList.Nodup := by
    have hfilt : ∀ (p : Fin (2 ^ n) → Bool) (l : List (Fin (2 ^ n))), l.Nodup → (l.filter p).Nodup := by
      intro p l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro h; rw [List.nodup_cons] at h; simp only [List.filter_cons]
        split
        · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
        · exact ih h.2
    exact hfilt _ _ (List.nodup_finRange _)
  let m := halfList.length
  let uFin : Nat → Fin (2 ^ n) := fun i => halfList.getD i ⟨0, pow2_pos_h n⟩
  have hgetD_eq : ∀ (l : List (Fin (2 ^ n))) (i : Nat) (hi : i < l.length),
      l.getD i ⟨0, pow2_pos_h n⟩ = l[i] := by
    intro l; induction l with
    | nil => intro i hi; simp at hi
    | cons a as ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact ih j (by simpa using hi)
  have hnodup_inj : ∀ (l : List (Fin (2 ^ n))), l.Nodup →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
    intro l; induction l with
    | nil => intro _ i _ hi; simp at hi
    | cons a as ih =>
      intro hnd' i j hi hj heq
      rw [List.nodup_cons] at hnd'
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          exfalso
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          have hmem : a ∈ as := by rw [heq]; exact List.getElem_mem (by simpa using hj)
          exact hnd'.1 hmem
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          have hmem : a ∈ as := by rw [← heq]; exact List.getElem_mem (by simpa using hi)
          exact hnd'.1 hmem
        | succ j' =>
          congr 1
          exact ih hnd'.2 i' j' (by simpa using hi) (by simpa using hj) heq
  have hu_mem : ∀ i, i < m → uFin i ∈ halfList := by
    intro i hi
    have : uFin i = halfList[i] := hgetD_eq halfList i hi
    rw [this]; exact List.getElem_mem hi
  have hu_inj : ∀ i j, i < m → j < m → i ≠ j → uFin i ≠ uFin j := by
    intro i j hi hj hne heq
    have h1 : uFin i = halfList[i] := hgetD_eq halfList i hi
    have h2 : uFin j = halfList[j] := hgetD_eq halfList j hj
    rw [h1, h2] at heq
    exact hne (hnodup_inj halfList hnd i j hi hj heq)
  -- For each c ∈ halfList, extract an explicit separating functional lam(c) (computable, 0 Classical.choice!)
  let findLam (c : Fin (2 ^ n)) : Nat :=
    match (List.range (2 ^ n)).find? (fun l =>
      (List.finRange (2 ^ n)).all (fun d => !avoidsDir n (sliceAt n S c) d || parityDot n l d.val)) with
    | some l => l
    | none => 0
  have hfindLam_spec : ∀ c, c ∈ halfList →
      ∀ d : Fin (2 ^ n), avoidsDir n (sliceAt n S c) d = true → parityDot n (findLam c) d.val = true := by
    intro c hc
    have hcard : 2 * subsetCard (sliceAt n S c) = 2 ^ n := by
      have h1 := of_decide_eq_true (List.mem_filter.mp hc).2
      omega
    obtain ⟨lam0, hlam0_lt, hlam0_av⟩ := half_slice_avoids_in_hyperplane hn (sliceAt n S c) hcard
    have hpred0 : ((List.finRange (2 ^ n)).all (fun d =>
        !avoidsDir n (sliceAt n S c) d || parityDot n lam0 d.val)) = true := by
      rw [List.all_eq_true]; intro d _
      cases hav : avoidsDir n (sliceAt n S c) d
      · simp
      · simp [hlam0_av d hav]
    cases hfind : (List.range (2 ^ n)).find? (fun l =>
        (List.finRange (2 ^ n)).all (fun d => !avoidsDir n (sliceAt n S c) d || parityDot n l d.val)) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind lam0 (List.mem_range.mpr hlam0_lt)
      rw [hpred0] at hnone; exact hnone rfl
    | some l =>
      have hok := List.find?_some hfind
      intro d hd
      have hall := List.all_eq_true.mp hok d (List.mem_finRange d)
      simpa [findLam, hfind, hd] using hall
  apply hadamard_rank_cover_bound (n := n) (m := m) (fun i => (uFin i).val) (fun i => findLam (uFin i))
  intro i j hi hj hne
  have hneFin : uFin i ≠ uFin j := hu_inj i j hi hj hne
  have hcross := ap4Free_avoids_cross hfree hneFin
  let d : Fin (2 ^ n) := ⟨(uFin i).val ^^^ (uFin j).val, Nat.xor_lt_two_pow (uFin i).isLt (uFin j).isLt⟩
  rcases hcross with h1 | h2
  · exact Or.inl (hfindLam_spec (uFin i) (hu_mem i hi) d h1)
  · exact Or.inr (hfindLam_spec (uFin j) (hu_mem j hj) d h2)

/-- Arithmetic inequality: for EVERY `n ≥ 8`, `(n + 1)^2 + 1 < 2^(n - 1)`. -/
theorem sq_succ_lt_pow_pred {n : Nat} (hn : 8 ≤ n) : (n + 1) * (n + 1) + 1 < 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 7
    · subst hm; decide
    · have hrec := ih (by omega)
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        cases m with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      have hge8 : 8 ≤ m := by omega
      have hquad : (m + 2) * (m + 2) + 1 ≤ 2 * ((m + 1) * (m + 1) + 1) := by
        have h1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h3 : 2 * m ≤ m * m := by
          have := Nat.mul_le_mul_right m (show 2 ≤ m by omega)
          exact this
        omega
      change (m + 2) * (m + 2) + 1 < 2 ^ m
      rw [hpow]
      omega

theorem subsetCard_eq_sumNat_slices (n : Nat) (S : Fin (2 ^ n * 2 ^ n) → Bool) :
    subsetCard S = sumNat (fun c => subsetCard (sliceAt n S c)) (List.finRange (2 ^ n)) := by
  let pack (c v : Fin (2 ^ n)) : Fin (2 ^ n * 2 ^ n) :=
    ⟨c.val * 2 ^ n + v.val, by
      have h1 : c.val + 1 ≤ 2 ^ n := c.isLt
      have h2 := Nat.mul_le_mul_right (2 ^ n) h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have h3 := v.isLt; omega⟩
  have hperm : ((List.finRange (2 ^ n)).flatMap fun c => (List.finRange (2 ^ n)).map (pack c)).Perm
      (List.finRange (2 ^ n * 2 ^ n)) := by
    have hinj : ∀ c1 v1 c2 v2, pack c1 v1 = pack c2 v2 → c1 = c2 ∧ v1 = v2 := by
      intro c1 v1 c2 v2 h
      have hval := congrArg Fin.val h
      dsimp only [pack] at hval
      have hdiv : c1.val = c2.val := by
        have h1 : (c1.val * 2 ^ n + v1.val) / 2 ^ n = c1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (pow2_pos_h n), Nat.div_eq_of_lt v1.isLt, Nat.add_zero]
        have h2 : (c2.val * 2 ^ n + v2.val) / 2 ^ n = c2.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (pow2_pos_h n), Nat.div_eq_of_lt v2.isLt, Nat.add_zero]
        rw [← h1, ← h2, hval]
      have hmod : v1.val = v2.val := by
        have h1 : (c1.val * 2 ^ n + v1.val) % 2 ^ n = v1.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v1.isLt]
        have h2 : (c2.val * 2 ^ n + v2.val) % 2 ^ n = v2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v2.isLt]
        rw [← h1, ← h2, hval]
      exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
    have hnd : ((List.finRange (2 ^ n)).flatMap fun c => (List.finRange (2 ^ n)).map (pack c)).Nodup := by
      have haux : ∀ l : List (Fin (2 ^ n)), l.Nodup →
          (l.flatMap fun c => (List.finRange (2 ^ n)).map (pack c)).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
          intro h; rw [List.nodup_cons] at h
          simp only [List.flatMap_cons]
          rw [List.nodup_append]
          refine ⟨?_, ih h.2, ?_⟩
          · have hmap : ∀ m : List (Fin (2 ^ n)), m.Nodup → (m.map (pack a)).Nodup := by
              intro m; induction m with
              | nil => intro _; exact List.nodup_nil
              | cons u us ihu =>
                intro hm; rw [List.nodup_cons] at hm
                exact List.nodup_cons.mpr ⟨fun hmem => by
                  obtain ⟨w, hw, hwEq⟩ := List.mem_map.mp hmem
                  exact hm.1 ((hinj a w a u hwEq).2 ▸ hw), ihu hm.2⟩
            exact hmap _ (List.nodup_finRange _)
          · intro x hx y hy hxy
            subst hxy
            obtain ⟨v1, _, rfl⟩ := List.mem_map.mp hx
            obtain ⟨c2, hc2, hy2⟩ := List.mem_flatMap.mp hy
            obtain ⟨v2, _, heq⟩ := List.mem_map.mp hy2
            have hca := (hinj c2 v2 a v1 heq).1
            exact h.1 (hca ▸ hc2)
      exact haux _ (List.nodup_finRange _)
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun x => ⟨fun _ => List.mem_finRange x, fun _ => ?_⟩
    apply List.mem_flatMap.mpr
    have hdivLt : x.val / 2 ^ n < 2 ^ n := Nat.div_lt_of_lt_mul x.isLt
    let c : Fin (2 ^ n) := ⟨x.val / 2 ^ n, hdivLt⟩
    let v : Fin (2 ^ n) := ⟨x.val % 2 ^ n, Nat.mod_lt _ (pow2_pos_h n)⟩
    refine ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨v, List.mem_finRange v, ?_⟩⟩
    apply Fin.ext; dsimp only [pack, c, v]
    rw [Nat.mul_comm]; exact Nat.div_add_mod x.val (2 ^ n)
  have hlen := (hperm.filter S).length_eq
  unfold subsetCard
  rw [← hlen]
  have hflat : ∀ l : List (Fin (2 ^ n)),
      ((l.flatMap fun c => (List.finRange (2 ^ n)).map (pack c)).filter S).length =
      sumNat (fun c => subsetCard (sliceAt n S c)) l := by
    intro l; induction l with
    | nil => simp [sumNat]
    | cons a as ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, sumNat, ih]
      rw [List.filter_map, List.length_map]; rfl
  exact hflat (List.finRange (2 ^ n))

/-- **HEADLINE THEOREM 4 (`z4Pow_sub_half_collapse_all_ge_8`)**:
    For EVERY `n ≥ 8`, every 4-AP-free subset `S ⊆ (ℤ/4ℤ)^n` satisfies an explicit,
    exponentially growing strict deficit below `|G| / 2 = 2 ^ (2 * n - 1)`:
      `subsetCard S ≤ 2 ^ (2 * n - 1) - (2 ^ (n - 1) - (n + 1) ^ 2 - 1) < 2 ^ (2 * n - 1)`! -/
theorem z4Pow_sub_half_collapse_all_ge_8 {n : Nat} (hn : 8 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    subsetCard S + (2 ^ (n - 1) - (n + 1) * (n + 1) - 1) ≤ 2 ^ (2 * n - 1) ∧
    subsetCard S < 2 ^ (2 * n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by
    have : 2 * n - 1 = n + (n - 1) := by omega
    rw [this, Nat.pow_add]
  have hhalf_le := half_fibers_count_le hn1 S hfree
  let isHeavy (c : Fin (2 ^ n)) : Bool := decide (2 ^ (n - 1) < subsetCard (sliceAt n S c))
  let isHalf (c : Fin (2 ^ n)) : Bool := decide (subsetCard (sliceAt n S c) = 2 ^ (n - 1))
  let isSmall (c : Fin (2 ^ n)) : Bool := decide (subsetCard (sliceAt n S c) < 2 ^ (n - 1))
  -- At most ONE fiber can be heavy (size > 2^(n-1)), because any two heavy fibers violate ap4Free_avoids_cross!
  have hheavy_unique : ∀ c1 c2 : Fin (2 ^ n), isHeavy c1 = true → isHeavy c2 = true → c1 = c2 := by
    intro c1 c2 h1 h2
    by_cases heq : c1 = c2
    · exact heq
    · exfalso
      have hg1 := of_decide_eq_true h1
      have hg2 := of_decide_eq_true h2
      rcases ap4Free_avoids_cross hfree heq with ha | hb
      · have := card_le_half_of_avoids (sliceAt n S c1) _ ha; omega
      · have := card_le_half_of_avoids (sliceAt n S c2) _ hb; omega
  have hheavy_le_1 : ((List.finRange (2 ^ n)).filter isHeavy).length ≤ 1 := by
    cases hfl : (List.finRange (2 ^ n)).filter isHeavy with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b _ =>
        exfalso
        have hnd : ((List.finRange (2 ^ n)).filter isHeavy).Nodup := by
          have hfilt : ∀ (p : Fin (2 ^ n) → Bool) (l : List (Fin (2 ^ n))), l.Nodup → (l.filter p).Nodup := by
            intro p l; induction l with
            | nil => intro _; exact List.nodup_nil
            | cons x xs ih =>
              intro h; rw [List.nodup_cons] at h; simp only [List.filter_cons]
              split
              · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
              · exact ih h.2
          exact hfilt _ _ (List.nodup_finRange _)
        rw [hfl, List.nodup_cons] at hnd
        have ha := (List.mem_filter.mp (by rw [hfl]; exact List.mem_cons_self)).2
        have hb := (List.mem_filter.mp (by rw [hfl]; exact List.mem_cons_of_mem a List.mem_cons_self)).2
        exact hnd.1 (hheavy_unique a b ha hb ▸ List.mem_cons_self)
  -- Partition sum over heavy, half, and small fibers
  have hpart : subsetCard S =
      sumNat (fun c => subsetCard (sliceAt n S c)) ((List.finRange (2 ^ n)).filter isHeavy) +
      sumNat (fun c => subsetCard (sliceAt n S c)) ((List.finRange (2 ^ n)).filter isHalf) +
      sumNat (fun c => subsetCard (sliceAt n S c)) ((List.finRange (2 ^ n)).filter isSmall) := by
    rw [subsetCard_eq_sumNat_slices, sumNat_split_filter _ isHeavy,
      sumNat_split_filter _ isHalf ((List.finRange (2 ^ n)).filter (fun x => !isHeavy x))]
    have h1 : ((List.finRange (2 ^ n)).filter (fun x => !isHeavy x)).filter isHalf =
        (List.finRange (2 ^ n)).filter isHalf := by
      rw [List.filter_filter]
      apply List.filter_congr; intro c _
      dsimp only [isHeavy, isHalf]; by_cases hc : subsetCard (sliceAt n S c) = 2 ^ (n - 1)
      · simp [hc]
      · simp [hc]
    have h2 : ((List.finRange (2 ^ n)).filter (fun x => !isHeavy x)).filter (fun x => !isHalf x) =
        (List.finRange (2 ^ n)).filter isSmall := by
      rw [List.filter_filter]
      apply List.filter_congr; intro c _
      dsimp only [isHeavy, isHalf, isSmall]
      by_cases hlt : subsetCard (sliceAt n S c) < 2 ^ (n - 1)
      · have h1' : ¬ (2 ^ (n - 1) < subsetCard (sliceAt n S c)) := by omega
        have h2' : ¬ (subsetCard (sliceAt n S c) = 2 ^ (n - 1)) := by omega
        simp [hlt, h1', h2']
      · simp [hlt]
        by_cases heq : subsetCard (sliceAt n S c) = 2 ^ (n - 1)
        · simp [heq]
        · have hgt : 2 ^ (n - 1) < subsetCard (sliceAt n S c) := by omega
          simp [hgt]
    rw [h1, h2]; omega
  let nH := ((List.finRange (2 ^ n)).filter isHeavy).length
  let nE := ((List.finRange (2 ^ n)).filter isHalf).length
  let nS := ((List.finRange (2 ^ n)).filter isSmall).length
  have hlen_tot : nH + nE + nS = 2 ^ n := by
    have h1 := filter_len_add_not isHeavy (List.finRange (2 ^ n))
    have h2 := filter_len_add_not isHalf ((List.finRange (2 ^ n)).filter (fun x => !isHeavy x))
    rw [List.length_finRange] at h1
    have hf1 : ((List.finRange (2 ^ n)).filter (fun x => !isHeavy x)).filter isHalf =
        (List.finRange (2 ^ n)).filter isHalf := by
      rw [List.filter_filter]; apply List.filter_congr; intro c _
      dsimp only [isHeavy, isHalf]; by_cases hc : subsetCard (sliceAt n S c) = 2 ^ (n - 1) <;> simp [hc]
    have hf2 : ((List.finRange (2 ^ n)).filter (fun x => !isHeavy x)).filter (fun x => !isHalf x) =
        (List.finRange (2 ^ n)).filter isSmall := by
      rw [List.filter_filter]; apply List.filter_congr; intro c _
      dsimp only [isHeavy, isHalf, isSmall]
      by_cases hlt : subsetCard (sliceAt n S c) < 2 ^ (n - 1)
      · simp [hlt, show ¬ (2 ^ (n - 1) < subsetCard (sliceAt n S c)) by omega,
          show ¬ (subsetCard (sliceAt n S c) = 2 ^ (n - 1)) by omega]
      · by_cases heq : subsetCard (sliceAt n S c) = 2 ^ (n - 1)
        · simp [heq]
        · simp [hlt, show 2 ^ (n - 1) < subsetCard (sliceAt n S c) by omega]
    rw [hf1, hf2] at h2
    dsimp only [nH, nE, nS]; omega
  have hsumH : sumNat (fun c => subsetCard (sliceAt n S c)) ((List.finRange (2 ^ n)).filter isHeavy) ≤ nH * 2 ^ n := by
    calc _ ≤ sumNat (fun _ => 2 ^ n) _ := sumNat_le _ _ _ (fun c _ => by
            exact Nat.le_trans (List.length_filter_le _ _) (by simp))
         _ = nH * 2 ^ n := sumNat_const _ _
  have hsumE : sumNat (fun c => subsetCard (sliceAt n S c)) ((List.finRange (2 ^ n)).filter isHalf) ≤ nE * 2 ^ (n - 1) := by
    calc _ ≤ sumNat (fun _ => 2 ^ (n - 1)) _ := sumNat_le _ _ _ (fun c hc => by
            have := of_decide_eq_true (List.mem_filter.mp hc).2; omega)
         _ = nE * 2 ^ (n - 1) := sumNat_const _ _
  have hsumS : sumNat (fun c => subsetCard (sliceAt n S c)) ((List.finRange (2 ^ n)).filter isSmall) ≤ nS * (2 ^ (n - 1) - 1) := by
    calc _ ≤ sumNat (fun _ => 2 ^ (n - 1) - 1) _ := sumNat_le _ _ _ (fun c hc => by
            have := of_decide_eq_true (List.mem_filter.mp hc).2; omega)
         _ = nS * (2 ^ (n - 1) - 1) := sumNat_const _ _
  have hposHalf : 1 ≤ 2 ^ (n - 1) := pow2_pos_h (n - 1)
  have hgap := sq_succ_lt_pow_pred hn
  have hbound : subsetCard S + nS ≤ (nH + nE + nS) * 2 ^ (n - 1) + nH * 2 ^ (n - 1) := by
    have hmulH : nH * 2 ^ n = nH * 2 ^ (n - 1) + nH * 2 ^ (n - 1) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm nH 2, Nat.mul_assoc, Nat.two_mul]
    have hmulS : nS * (2 ^ (n - 1) - 1) + nS = nS * 2 ^ (n - 1) := by
      have : nS * (2 ^ (n - 1) - 1) + nS * 1 = nS * (2 ^ (n - 1) - 1 + 1) := (Nat.mul_add _ _ _).symm
      rw [Nat.mul_one, show 2 ^ (n - 1) - 1 + 1 = 2 ^ (n - 1) by omega] at this
      exact this
    have hdist : (nH + nE + nS) * 2 ^ (n - 1) = nH * 2 ^ (n - 1) + nE * 2 ^ (n - 1) + nS * 2 ^ (n - 1) := by
      rw [Nat.add_mul, Nat.add_mul]
    omega
  rw [hlen_tot, ← hpow2] at hbound
  have hnH_mul : nH * 2 ^ (n - 1) ≤ 2 ^ (n - 1) := by
    have := Nat.mul_le_mul_right (2 ^ (n - 1)) hheavy_le_1
    rwa [Nat.one_mul] at this
  have hnS_ge : 2 ^ n - 1 - (n + 1) * (n + 1) ≤ nS := by
    change nE ≤ (n + 1) * (n + 1) at hhalf_le
    change nH ≤ 1 at hheavy_le_1
    omega
  constructor
  · omega
  · omega

end Z4HadamardRankCollapse
