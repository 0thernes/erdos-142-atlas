-- SPDX-License-Identifier: Apache-2.0
import Z4PowZeroGapPhaseTransition

/-!
# Walsh–Hoffman Folded-Cube Spectral Collapse, Macroscopic `Ω(4^n / n)` Deficit in `(Z/4Z)^n`,
# Projective Hyperplane Double-Counting, and Narrowed `α_4((Z/4Z)^5) ∈ [428, 488]`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Main Theorems

1. **Universal All-`n` Folded-Cube Odd-Cycle Walsh–Hoffman Spectral Bound
   (`walsh_hoffman_folded_cube`):**
   If `A ⊆ F_2^n` avoids an odd cycle `L = [d_1, …, d_{2r+1}]` of directions with
   `d_1 ⊕ … ⊕ d_{2r+1} = 0` (`r ≥ 1`), then
     `4 * r * |A| ≤ (2 * r - 1) * 2^n`.
   *Proof:* Summing `walsh_avoids_zero` over `d ∈ L` yields `∑_χ S(χ) Â(χ)^2 = 0` with
   `S(0) = 2r + 1`. Because `⊕ L = 0`, the number of `-1` terms in `S(χ)` is even and hence
   `≤ 2r`, giving `S(χ) ≥ -(2r - 1)` for every `χ`. Substituting `walsh_parseval` yields
   `4r |A|^2 ≤ (2r - 1) 2^n |A|`.

2. **Universal Non-Hyperplane Spectral Ceiling (`nonHyperplane_odd_cycle_spectral_bound`, all `n ≥ 2`):**
   Every subset `A ⊆ F_2^n` whose avoided directions are NOT dominated by any affine hyperplane
   `⟨φ, d⟩ = 1` contains an odd-length avoided cycle of length `2r + 1 ≤ n + 1` (via
   `buildSpan_invariants` + `walsh_character_hyperplane` + `finite_pigeonhole`), forcing
     `4 * (n / 2) * |A| ≤ (2 * (n / 2) - 1) * 2^n`.

3. **Macroscopic `Ω(4^n / n)` Collapse of `α_4((Z/4Z)^n)` (`z4Pow_walsh_hoffman_all_n`,
   `z4Pow_macroscopic_collapse_all_ge_6`):**
   An exponential improvement over Paper 11's `O(2^n)` sub-half-density deficit:
   - For EVERY `n ≥ 2` and EVERY 4-AP-free `S ⊆ (Z/4Z)^n`:
       `4 * (n / 2) * |S| ≤ (2 * (n / 2) - 1) * 4^n + (n + 1)^2 * 2^n`.
   - For EVERY `n ≥ 6`:
       `4 * (n / 2) * (4^n / 2 - |S|) ≥ 2^n * (2^n - (n + 1)^2)`  (`Ω(4^n / n)` deficit!)
     and the integer-floor sharpening
       `|S| ≤ (n + 1)^2 * 2^(n - 1) + (2^n - (n + 1)^2) * ((2 * (n / 2) - 1) * 2^n / (4 * (n / 2)))`.
   - Immediate quantitative records:
     * `upper_Z4Pow6_1958`: `α_4((Z/4Z)^6) ≤ 1958` (beats Paper 11's `2026` by `68`)
     * `upper_Z4Pow7_7488`: `α_4((Z/4Z)^7) ≤ 7488` (beats Paper 11's `8100` by `612`)
     * `upper_Z4Pow10_477332`: `α_4((Z/4Z)^10) ≤ 477332` (beats Paper 11's `522954` by `45622`).

4. **Projective Hyperplane Double-Counting & Tightened `(Z/4Z)^5` Window (`[428, 488]`):**
   - `z4Pow5_heavy_card_le_474`: Double-counting over all 31 hyperplanes `ker(ψ) ⊂ F_2^5`
     via `kerBasis5` + `heavy_hyperplane_f2_4_le_11` gives `15 |H| ≤ 31 · 11 = 341 ⇒ |H| ≤ 22`,
     crushing the heavy-fiber ceiling from `492` down to `474`!
   - `upper_Z4Pow5_488`: `(Z4Pow 5).UpperBound 488` (tightening Paper 11's `492`).
   - `lower_Z4Pow5_428`: `(Z4Pow 5).LowerBound 428` via an explicit 32-fiber affine-subspace
     construction (`23 × 16 + 6 × 8 + 3 × 4 = 428`, beating Paper 11's `386` by `+42`).
   - `foldedCube7_bounds`: `22 ≤ α(□_7) ≤ 26` via the exact weight-`{0, 2, 5}` witness in `F_2^6`
     and `walsh_hoffman_folded_cube` at `(n = 6, r = 3)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

namespace Z4WalshHoffmanCollapse

open Order64Abelian Exponent4GroupBound Z4RankObstruction LeanLRAT
  Z4Pow4LRATData Z4Pow4ExactAndHadamard Z4PowZeroGapPhaseTransition

/-! ## Section 1. General `sumI` & Odd-Cycle Walsh–Hoffman Spectral Bound -/

private theorem sumI_filter_split' {α : Type} (f : α → Int) (p : α → Bool) :
    ∀ l : List α, sumI f l = sumI f (l.filter p) + sumI f (l.filter (fun x => !(p x)))
  | [] => rfl
  | x :: xs => by
    have ih := sumI_filter_split' f p xs
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, Bool.not_false, ↓reduceIte, sumI]; omega
    · simp only [List.filter_cons, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sumI]; omega

private theorem sumI_le' {α : Type} (f g : α → Int) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumI f l ≤ sumI g l
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    simp only [sumI]
    have hx := h x List.mem_cons_self
    have hxs := sumI_le' f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem sumI_mul_right' {α : Type} (f : α → Int) (c : Int) :
    ∀ l : List α, sumI (fun x => f x * c) l = sumI f l * c
  | [] => by simp [sumI]
  | x :: xs => by simp only [sumI, sumI_mul_right' f c xs, Int.add_mul]

private theorem sumI_indicator_eq_filter_len' {α : Type} (p : α → Bool) :
    ∀ l : List α, sumI (fun x => if p x then (1 : Int) else 0) l = ((l.filter p).length : Int)
  | [] => rfl
  | x :: xs => by
    have ih := sumI_indicator_eq_filter_len' p xs
    cases hpx : p x
    · simp only [sumI, List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih
    · simp only [sumI, List.filter_cons, hpx, ↓reduceIte, List.length_cons, ih]; omega

private theorem walshHat_zero' (n : Nat) (A : Fin (2 ^ n) → Bool) :
    walshHat n A ⟨0, pow2_pos' n⟩ = (subsetCard A : Int) := by
  unfold walshHat subsetCard
  have hc := sumI_congr (f := fun x => if A x then walshSign (parityDot n 0 x.val) else 0)
    (g := fun x => if A x then (1 : Int) else 0) (List.finRange (2 ^ n)) (fun x _ => by
      rw [parityDot_zero_left]; rfl)
  rw [hc, sumI_indicator_eq_filter_len']

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have hprod : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hprod
    exact hprod

/-- Parity of the foldl of `parityDot n χ d` tracks `parityDot n χ` of the XOR foldl. -/
private theorem foldl_parityDot_xor (n : Nat) (χ : Fin (2 ^ n)) :
    ∀ (L : List (Fin (2 ^ n))) (a : Nat),
      L.foldl (fun acc d => xor acc (parityDot n χ.val d.val)) (parityDot n χ.val a) =
      parityDot n χ.val (L.foldl (fun acc d => acc ^^^ d.val) a)
  | [], _ => rfl
  | d :: ds, a => by
    simp only [List.foldl_cons, ← parityDot_xor_right n χ.val a d.val]
    exact foldl_parityDot_xor n χ ds (a ^^^ d.val)

/-- Parity of a boolean XOR fold equals the parity of the count of `true` entries. -/
private theorem foldl_xor_eq_filter_mod2 {α : Type} (p : α → Bool) :
    ∀ (L : List α) (b : Bool),
      L.foldl (fun acc x => xor acc (p x)) b = xor b (decide ((L.filter p).length % 2 = 1))
  | [], b => by simp
  | x :: xs, b => by
    simp only [List.foldl_cons, List.filter_cons, foldl_xor_eq_filter_mod2 p xs]
    cases hpx : p x
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, List.length_cons]
      have hmod : decide (((xs.filter p).length + 1) % 2 = 1) = !(decide ((xs.filter p).length % 2 = 1)) := by
        by_cases h : (xs.filter p).length % 2 = 0
        · have h1 : ((xs.filter p).length + 1) % 2 = 1 := by omega
          have h2 : (xs.filter p).length % 2 ≠ 1 := by omega
          simp [h1, h2]
        · have h1 : ((xs.filter p).length + 1) % 2 ≠ 1 := by omega
          have h2 : (xs.filter p).length % 2 = 1 := by omega
          simp [h1, h2]
      rw [hmod]
      cases b <;> cases decide ((xs.filter p).length % 2 = 1) <;> rfl

/-- Exact decomposition `∑_{x ∈ L} walshSign (p x) = |L| - 2 * |{x ∈ L : p x}|`. -/
private theorem sumI_walshSign_eq {α : Type} (p : α → Bool) :
    ∀ L : List α,
      sumI (fun x => walshSign (p x)) L = (L.length : Int) - 2 * ((L.filter p).length : Int)
  | [] => rfl
  | x :: xs => by
    have ih := sumI_walshSign_eq p xs
    simp only [sumI, List.length_cons, List.filter_cons]
    cases hpx : p x
    · change 1 + sumI (fun x => walshSign (p x)) xs = _
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · change -1 + sumI (fun x => walshSign (p x)) xs = _
      simp only [↓reduceIte, List.length_cons]; omega

/-- **Theorem 1 (`walsh_hoffman_folded_cube`, Universal All-`n` Odd-Cycle Spectral Bound)**:
    If `A ⊆ F_2^n` avoids every direction in a list `L` of odd length `2r + 1` (`r ≥ 1`)
    whose XOR sum is `0`, then
      `4 * r * |A| ≤ (2 * r - 1) * 2^n`. -/
theorem walsh_hoffman_folded_cube (n r : Nat) (hr : 1 ≤ r)
    (A : Fin (2 ^ n) → Bool) (L : List (Fin (2 ^ n)))
    (hLen : L.length = 2 * r + 1)
    (hAv : ∀ d ∈ L, avoidsDir n A d = true)
    (hXor : L.foldl (fun acc d => acc ^^^ d.val) 0 = 0) :
    4 * r * subsetCard A ≤ (2 * r - 1) * 2 ^ n := by
  let S : Fin (2 ^ n) → Int := fun χ => sumI (fun d => walshSign (parityDot n χ.val d.val)) L
  -- Step A: ∑_χ S(χ) Â(χ)^2 = 0 by swapping sums and applying walsh_avoids_zero
  have hsum_zero : sumI (fun χ : Fin (2 ^ n) => S χ * (walshHat n A χ * walshHat n A χ))
      (List.finRange (2 ^ n)) = 0 := by
    have hexp : sumI (fun χ : Fin (2 ^ n) => S χ * (walshHat n A χ * walshHat n A χ))
        (List.finRange (2 ^ n)) =
        sumI (fun χ : Fin (2 ^ n) =>
          sumI (fun d => walshSign (parityDot n χ.val d.val) * (walshHat n A χ * walshHat n A χ)) L)
          (List.finRange (2 ^ n)) := by
      apply sumI_congr; intro χ _
      exact (sumI_mul_right' (fun d => walshSign (parityDot n χ.val d.val)) _ L).symm
    rw [hexp, sumI_swap]
    have hc : sumI (fun d =>
        sumI (fun χ : Fin (2 ^ n) =>
          walshSign (parityDot n χ.val d.val) * (walshHat n A χ * walshHat n A χ)) (List.finRange (2 ^ n))) L =
        sumI (fun _ => (0 : Int)) L := by
      apply sumI_congr; intro d hd
      exact walsh_avoids_zero n A d (hAv d hd)
    rw [hc, sumI_const, Int.mul_zero]
  -- Step B: S(0) = 2r + 1
  have hS0 : S ⟨0, pow2_pos' n⟩ = (2 * r + 1 : Int) := by
    dsimp only [S]
    have hc := sumI_congr (f := fun d => walshSign (parityDot n 0 d.val))
      (g := fun _ => (1 : Int)) L (fun d _ => by rw [parityDot_zero_left]; rfl)
    rw [hc, sumI_const, Int.mul_one, hLen]; omega
  -- Step C: ∀ χ, -(2r - 1) ≤ S(χ) since XOR L = 0 forces the count of -1 signs to be even ≤ 2r
  have hS_ge : ∀ χ : Fin (2 ^ n), -((2 * r - 1 : Nat) : Int) ≤ S χ := by
    intro χ
    have hpar := foldl_parityDot_xor n χ L 0
    rw [parityDot_zero_right, hXor, parityDot_zero_right] at hpar
    rw [foldl_xor_eq_filter_mod2 (fun d : Fin (2 ^ n) => parityDot n χ.val d.val) L false,
        Bool.false_xor] at hpar
    have hmod0 : (L.filter (fun d => parityDot n χ.val d.val)).length % 2 = 0 := by
      have hne1 : (L.filter (fun d => parityDot n χ.val d.val)).length % 2 ≠ 1 := by
        intro h1; rw [h1] at hpar; cases hpar
      omega
    have hlen_le : (L.filter (fun d => parityDot n χ.val d.val)).length ≤ L.length :=
      List.length_filter_le _ _
    have hcnt_le : (L.filter (fun d => parityDot n χ.val d.val)).length ≤ 2 * r := by omega
    have hSeq := sumI_walshSign_eq (fun d : Fin (2 ^ n) => parityDot n χ.val d.val) L
    dsimp only [S]
    rw [hSeq, hLen]
    omega
  -- Step D: Split ∑_χ S(χ) Â(χ)^2 at χ = 0 and plug in walsh_parseval
  let nz := (List.finRange (2 ^ n)).filter (fun χ => decide (χ.val ≠ 0))
  have hzero_perm : ((List.finRange (2 ^ n)).filter (fun χ => !(decide (χ.val ≠ 0)))).Perm
      [⟨0, pow2_pos' n⟩] :=
    (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange _))
      (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun χ => by
      simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
      by_cases h0 : χ.val = 0
      · have hχ0 : χ = ⟨0, pow2_pos' n⟩ := Fin.ext h0; simp [hχ0]
      · have hne : χ ≠ ⟨0, pow2_pos' n⟩ := fun heq => h0 (congrArg Fin.val heq); simp [h0, hne]
  have hspS := sumI_filter_split' (fun χ => S χ * (walshHat n A χ * walshHat n A χ))
    (fun χ => decide (χ.val ≠ 0)) (List.finRange (2 ^ n))
  have hspP := sumI_filter_split' (fun χ => walshHat n A χ * walshHat n A χ)
    (fun χ => decide (χ.val ≠ 0)) (List.finRange (2 ^ n))
  have h0S : sumI (fun χ => S χ * (walshHat n A χ * walshHat n A χ))
      ((List.finRange (2 ^ n)).filter (fun χ => !(decide (χ.val ≠ 0)))) =
      (2 * r + 1 : Int) * ((subsetCard A : Int) * (subsetCard A : Int)) := by
    rw [sumI_perm _ hzero_perm]; simp only [sumI, Int.add_zero, hS0, walshHat_zero']
  have h0P : sumI (fun χ => walshHat n A χ * walshHat n A χ)
      ((List.finRange (2 ^ n)).filter (fun χ => !(decide (χ.val ≠ 0)))) =
      (subsetCard A : Int) * (subsetCard A : Int) := by
    rw [sumI_perm _ hzero_perm]; simp only [sumI, Int.add_zero, walshHat_zero']
  have hnz_ge : -((2 * r - 1 : Nat) : Int) * sumI (fun χ => walshHat n A χ * walshHat n A χ) nz ≤
      sumI (fun χ => S χ * (walshHat n A χ * walshHat n A χ)) nz := by
    rw [← sumI_mul_left]
    apply sumI_le'
    intro χ _
    exact Int.mul_le_mul_of_nonneg_right (hS_ge χ) (int_sq_nonneg (walshHat n A χ))
  have hP := walsh_parseval n A
  have hnzP : sumI (fun χ => walshHat n A χ * walshHat n A χ) nz =
      (2 ^ n : Int) * (subsetCard A : Int) - (subsetCard A : Int) * (subsetCard A : Int) := by
    change sumI (fun χ => walshHat n A χ * walshHat n A χ) (List.finRange (2 ^ n)) =
      sumI (fun χ => walshHat n A χ * walshHat n A χ) nz + _ at hspP
    rw [hP, h0P] at hspP; omega
  have hineq : (2 * r + 1 : Int) * ((subsetCard A : Int) * (subsetCard A : Int)) +
      (-((2 * r - 1 : Nat) : Int)) *
        ((2 ^ n : Int) * (subsetCard A : Int) - (subsetCard A : Int) * (subsetCard A : Int)) ≤ 0 := by
    change sumI (fun χ => S χ * (walshHat n A χ * walshHat n A χ)) (List.finRange (2 ^ n)) =
      sumI (fun χ => S χ * (walshHat n A χ * walshHat n A χ)) nz + _ at hspS
    rw [hsum_zero, h0S] at hspS
    rw [← hnzP]; omega
  -- Simplify: (4r) * |A|^2 ≤ (2r - 1) * 2^n * |A|
  by_cases hA0 : subsetCard A = 0
  · rw [hA0, Nat.mul_zero]; exact Nat.zero_le _
  · have hApos : (0 : Int) < (subsetCard A : Int) := by omega
    have h2rm1 : ((2 * r - 1 : Nat) : Int) = 2 * (r : Int) - 1 := by omega
    have hpowInt : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := Int.natCast_pow 2 n
    have hfact : ((4 * r * subsetCard A : Nat) : Int) * (subsetCard A : Int) ≤
        (((2 * r - 1) * 2 ^ n : Nat) : Int) * (subsetCard A : Int) := by
      have hL : ((4 * r * subsetCard A : Nat) : Int) * (subsetCard A : Int) =
          (2 * r + 1 : Int) * ((subsetCard A : Int) * (subsetCard A : Int)) +
          ((2 * r - 1 : Nat) : Int) * ((subsetCard A : Int) * (subsetCard A : Int)) := by
        rw [h2rm1]
        have hc1 : ((4 * r * subsetCard A : Nat) : Int) = 4 * (r : Int) * (subsetCard A : Int) := by
          push_cast; rfl
        rw [hc1, Int.mul_assoc, ← Int.add_mul]
        congr 1; omega
      have hR : (((2 * r - 1) * 2 ^ n : Nat) : Int) * (subsetCard A : Int) =
          ((2 * r - 1 : Nat) : Int) * ((2 ^ n : Int) * (subsetCard A : Int)) := by
        rw [Int.natCast_mul, hpowInt, Int.mul_assoc]
      have hexp2 : (-((2 * r - 1 : Nat) : Int)) *
          ((2 ^ n : Int) * (subsetCard A : Int) - (subsetCard A : Int) * (subsetCard A : Int)) =
          ((2 * r - 1 : Nat) : Int) * ((subsetCard A : Int) * (subsetCard A : Int)) -
          ((2 * r - 1 : Nat) : Int) * ((2 ^ n : Int) * (subsetCard A : Int)) := by
        rw [Int.neg_mul, Int.mul_sub]; omega
      rw [hL, hR]; rw [hexp2] at hineq; omega
    have hleInt : ((4 * r * subsetCard A : Nat) : Int) ≤ (((2 * r - 1) * 2 ^ n : Nat) : Int) :=
      Int.le_of_mul_le_mul_right hfact hApos
    exact Int.ofNat_le.mp hleInt

/-! ## Section 2. Universal Non-Hyperplane Odd-Cycle Existence & Length `≤ n + 1` -/

/-- Select sublist of `B` corresponding to the `1`-bits of `m`. -/
private def selectByMask (n : Nat) : List (Fin (2 ^ n)) → Nat → List (Fin (2 ^ n))
  | [], _ => []
  | b :: bs, m =>
    if m % 2 == 1 then b :: selectByMask n bs (m / 2)
    else selectByMask n bs (m / 2)

private theorem selectByMask_props (n : Nat) :
    ∀ (B : List (Fin (2 ^ n))) (m : Nat),
      (∀ d ∈ selectByMask n B m, d ∈ B) ∧
      (selectByMask n B m).length ≤ B.length ∧
      (selectByMask n B m).foldl (fun acc b => acc ^^^ (2 ^ n ||| b.val)) 0 = xorMaskLift n B m
  | [], _ => ⟨fun _ h => (by cases h), Nat.le_refl 0, rfl⟩
  | b :: bs, m => by
    obtain ⟨hsub, hlen, hfold⟩ := selectByMask_props n bs (m / 2)
    have hfold_shift : ∀ (l : List (Fin (2 ^ n))) (a : Nat),
        l.foldl (fun acc x => acc ^^^ (2 ^ n ||| x.val)) a =
        a ^^^ l.foldl (fun acc x => acc ^^^ (2 ^ n ||| x.val)) 0 := by
      intro l; induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a; simp only [List.foldl_cons, Nat.zero_xor]
        rw [ih, ih (2 ^ n ||| x.val), xor_assoc']
    by_cases hm : (m % 2 == 1) = true
    · simp only [selectByMask, xorMaskLift, hm, ↓reduceIte, List.length_cons, List.foldl_cons, Nat.zero_xor]
      refine ⟨fun d hd => ?_, Nat.succ_le_succ hlen, ?_⟩
      · cases List.mem_cons.mp hd with
        | inl heq => subst heq; exact List.mem_cons_self
        | inr hmem => exact List.mem_cons_of_mem b (hsub d hmem)
      · rw [hfold_shift, hfold]
    · have hmF : (m % 2 == 1) = false := Bool.eq_false_iff.mpr hm
      simp only [selectByMask, xorMaskLift, hmF, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
      exact ⟨fun d hd => List.mem_cons_of_mem b (hsub d hd), Nat.le_succ_of_le hlen, hfold⟩

private theorem foldl_lift_bitN (n : Nat) (L : List (Fin (2 ^ n))) :
    (L.foldl (fun (acc : Nat) (b : Fin (2 ^ n)) => acc ^^^ (2 ^ n ||| b.val)) 0).testBit n =
    decide (L.length % 2 = 1) := by
  have haux : ∀ (l : List (Fin (2 ^ n))) (a : Nat),
      (l.foldl (fun (acc : Nat) (b : Fin (2 ^ n)) => acc ^^^ (2 ^ n ||| b.val)) a).testBit n =
      xor (a.testBit n) (decide (l.length % 2 = 1)) := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons, ih, Nat.testBit_xor,
        testBit_lor_pow2_self n x.val x.isLt]
      have hmod : decide ((xs.length + 1) % 2 = 1) = !(decide (xs.length % 2 = 1)) := by
        by_cases h : xs.length % 2 = 0
        · have h1 : (xs.length + 1) % 2 = 1 := by omega
          have h2 : xs.length % 2 ≠ 1 := by omega
          simp [h1, h2]
        · have h1 : (xs.length + 1) % 2 ≠ 1 := by omega
          have h2 : xs.length % 2 = 1 := by omega
          simp [h1, h2]
      rw [hmod]
      cases a.testBit n <;> cases decide (xs.length % 2 = 1) <;> rfl
  simpa using haux L 0

private theorem foldl_lift_modPow2 (n : Nat) (L : List (Fin (2 ^ n))) :
    L.foldl (fun acc b => acc ^^^ (2 ^ n ||| b.val)) 0 % 2 ^ n =
    L.foldl (fun acc b => acc ^^^ b.val) 0 := by
  have haux : ∀ (l : List (Fin (2 ^ n))) (a : Nat),
      l.foldl (fun acc b => acc ^^^ (2 ^ n ||| b.val)) a % 2 ^ n =
      l.foldl (fun acc b => acc ^^^ b.val) (a % 2 ^ n) := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, ih]
      congr 1
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow]
      by_cases hi : i < n
      · simp only [hi, decide_true, Bool.true_and, testBit_lor_pow2_lt n x.val i hi]
      · have hxb : x.val.testBit i = false := testBit_eq_false_of_lt_pow x.isLt (by omega)
        simp only [hi, decide_false, Bool.false_and, hxb, Bool.false_xor]
  simpa using haux L 0

private theorem testBit_pow2_self (n : Nat) : (2 ^ n).testBit n = true := by
  have hpow : 2 ^ n = 1 <<< n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, testBit_shiftLeft_one]; simp

/-- **Theorem 2 (`nonHyperplane_odd_cycle_spectral_bound`, Universal All-`n ≥ 2` Spectral Ceiling)**:
    For EVERY `n ≥ 2` and EVERY subset `A ⊆ F_2^n` that is NOT hyperplane-dominated:
      `4 * (n / 2) * |A| ≤ (2 * (n / 2) - 1) * 2^n`. -/
theorem nonHyperplane_odd_cycle_spectral_bound {n : Nat} (_hn : 2 ≤ n) (A : Fin (2 ^ n) → Bool)
    (hno : ¬ ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n), avoidsDir n A d = true →
      parityDot n φ.val d.val = true) :
    4 * (n / 2) * subsetCard A ≤ (2 * (n / 2) - 1) * 2 ^ n := by
  let ds := (List.finRange (2 ^ n)).filter (avoidsDir n A)
  have hinv := buildSpan_invariants n ds
  let U := (buildSpan n ds).1
  let B := (buildSpan n ds).2
  rcases hinv with ⟨hU0, hUxor, hUmem, hBsub, hUspan, hBind⟩
  -- Linear independence of B in F_2^{n+1} forces B.length ≤ n + 1 via finite_pigeonhole
  have hBlen : B.length ≤ n + 1 := by
    apply Classical.byContradiction; intro hgt
    have hlt : 2 ^ (n + 1) < 2 ^ B.length := Nat.pow_lt_pow_right (by decide) (by omega)
    let f : Fin (2 ^ B.length) → Fin (2 ^ (n + 1)) :=
      fun m => ⟨xorMaskLift n B m.val, xorMaskLift_lt n B m.val⟩
    obtain ⟨m1, m2, hne, hfeq⟩ := finite_pigeonhole hlt f
    have h0 : xorMaskLift n B (m1.val ^^^ m2.val) = 0 := by
      have hfeqV : xorMaskLift n B m1.val = xorMaskLift n B m2.val := congrArg Fin.val hfeq
      rw [xorMaskLift_xor, hfeqV, xor_self']
    exact hne (Fin.ext (xor_eq_zero_iff'.mp (hBind _ (Nat.xor_lt_two_pow m1.isLt m2.isLt) h0)))
  -- Because A is not hyperplane-dominated, walsh_character_hyperplane forces 2^n ∈ U
  have htop : U ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩ = true := by
    cases ht : U ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩
    · exfalso
      obtain ⟨φ, hφ⟩ := walsh_character_hyperplane n U hU0 hUxor ht
      apply hno; refine ⟨φ, fun d hd => ?_⟩
      have hd_in : d ∈ ds := List.mem_filter.mpr ⟨List.mem_finRange d, hd⟩
      have hdot := hφ ⟨2 ^ n ||| d.val, lor_pow2_lt d.isLt⟩ (hUmem d hd_in)
      rw [parityDot_succ_lor_pow2 n φ.val (2 ^ n ||| d.val) φ.isLt,
          lor_pow2_mod n d.val d.isLt, testBit_lor_pow2_self n d.val d.isLt] at hdot
      cases hp : parityDot n φ.val d.val <;> rw [hp] at hdot <;> simp_all
    · rfl
  obtain ⟨m, _, hmeq⟩ := (hUspan _).mp htop
  let C := selectByMask n B m
  rcases selectByMask_props n B m with ⟨hCsub, hClen, hCfold⟩
  have hCav : ∀ d ∈ C, avoidsDir n A d = true := fun d hd =>
    (List.mem_filter.mp (hBsub d (hCsub d hd))).2
  have hCodd : C.length % 2 = 1 := by
    have hbit := foldl_lift_bitN n C
    rw [hCfold, hmeq, testBit_pow2_self n] at hbit
    exact of_decide_eq_true hbit.symm
  have hCxor0 : C.foldl (fun acc d => acc ^^^ d.val) 0 = 0 := by
    rw [← foldl_lift_modPow2 n C, hCfold, hmeq, Nat.mod_self]
  have hClen_le : C.length ≤ n + 1 := Nat.le_trans hClen hBlen
  by_cases hC1 : C.length = 1
  · -- Length 1 odd cycle means d = 0 is avoided, forcing A = ∅
    cases hCe : C with
    | nil => rw [hCe] at hC1; cases hC1
    | cons d rest =>
      cases rest with
      | cons _ _ => rw [hCe] at hC1; simp at hC1
      | nil =>
        rw [hCe] at hCxor0; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor] at hCxor0
        have hd0 : d = ⟨0, pow2_pos' n⟩ := Fin.ext hCxor0
        have hav0 : avoidsDir n A ⟨0, pow2_pos' n⟩ = true := hd0 ▸ hCav d (by rw [hCe]; exact List.mem_cons_self)
        have hAfalse : ∀ x : Fin (2 ^ n), A x = false := by
          intro x
          have hx := List.all_eq_true.mp hav0 x (List.mem_finRange x)
          have hz : (⟨x.val ^^^ 0, Nat.xor_lt_two_pow x.isLt (pow2_pos' n)⟩ : Fin (2 ^ n)) = x :=
            Fin.ext (Nat.xor_zero x.val)
          rw [hz] at hx; cases hAx : A x <;> simp_all
        have hcard0 : subsetCard A = 0 := by
          unfold subsetCard
          have hf : (List.finRange (2 ^ n)).filter A = [] := by
            rw [List.filter_eq_nil_iff]; intro x _; rw [hAfalse x]; decide
          rw [hf]; rfl
        rw [hcard0, Nat.mul_zero]; exact Nat.zero_le _
  · -- Odd length 2r + 1 with 1 ≤ r ≤ n / 2; apply Walsh–Hoffman + monotonicity in r
    let r : Nat := C.length / 2
    have hr1 : 1 ≤ r := by omega
    have hLen : C.length = 2 * r + 1 := by omega
    have hr_le : r ≤ n / 2 := by omega
    have hWH : 4 * r * subsetCard A ≤ (2 * r - 1) * 2 ^ n :=
      walsh_hoffman_folded_cube n r hr1 A C hLen hCav hCxor0
    -- Monotonicity: (2r - 1)/(4r) ≤ (2R - 1)/(4R) for 1 ≤ r ≤ R = n / 2
    let R : Nat := n / 2
    have hmul_step : r * (4 * R * subsetCard A) ≤ r * ((2 * R - 1) * 2 ^ n) := by
      have h1 : r * (4 * R * subsetCard A) = R * (4 * r * subsetCard A) := by
        calc r * (4 * R * subsetCard A)
            = (r * (4 * R)) * subsetCard A := (Nat.mul_assoc _ _ _).symm
          _ = (R * (4 * r)) * subsetCard A := by
              congr 1; rw [Nat.mul_left_comm, Nat.mul_comm r R, ← Nat.mul_left_comm]
          _ = R * (4 * r * subsetCard A) := Nat.mul_assoc _ _ _
      have h2 : R * (4 * r * subsetCard A) ≤ R * ((2 * r - 1) * 2 ^ n) :=
        Nat.mul_le_mul_left R hWH
      have h3 : R * (2 * r - 1) ≤ r * (2 * R - 1) := by
        have ha : R * (2 * r - 1) + R = R * (2 * r) := by
          calc R * (2 * r - 1) + R = R * (2 * r - 1) + R * 1 := by rw [Nat.mul_one]
            _ = R * ((2 * r - 1) + 1) := (Nat.mul_add _ _ _).symm
            _ = R * (2 * r) := by rw [show 2 * r - 1 + 1 = 2 * r by omega]
        have hb : r * (2 * R - 1) + r = r * (2 * R) := by
          calc r * (2 * R - 1) + r = r * (2 * R - 1) + r * 1 := by rw [Nat.mul_one]
            _ = r * ((2 * R - 1) + 1) := (Nat.mul_add _ _ _).symm
            _ = r * (2 * R) := by rw [show 2 * R - 1 + 1 = 2 * R by omega]
        have heq : R * (2 * r) = r * (2 * R) := by
          rw [Nat.mul_left_comm, Nat.mul_comm R r, ← Nat.mul_left_comm]
        omega
      have h4 : R * ((2 * r - 1) * 2 ^ n) ≤ r * ((2 * R - 1) * 2 ^ n) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (2 ^ n) h3
      exact Nat.le_trans (by rw [h1]; exact h2) h4
    exact Nat.le_of_mul_le_mul_left hmul_step (by omega)

/-! ## Section 3. Macroscopic `Ω(4^n / n)` Collapse of `α_4((Z/4Z)^n)` -/

/-- **Theorem 3A (`z4Pow_walsh_hoffman_all_n`, Universal All-`n ≥ 2` Spectral Inequality)**:
    For EVERY `n ≥ 2` and EVERY 4-AP-free subset `S ⊆ (Z/4Z)^n`:
      `4 * (n / 2) * |S| ≤ (2 * (n / 2) - 1) * 4^n + (n + 1)^2 * 2^n`. -/
theorem z4Pow_walsh_hoffman_all_n {n : Nat} (hn : 2 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    4 * (n / 2) * subsetCard S ≤
      (2 * (n / 2) - 1) * (2 ^ n * 2 ^ n) + (n + 1) * (n + 1) * 2 ^ n := by
  let R : Nat := n / 2
  have hR1 : 1 ≤ R := by omega
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have h4R_half : 4 * R * 2 ^ (n - 1) = (2 * R - 1) * 2 ^ n + 2 ^ n := by
    have h1 : 4 * R * 2 ^ (n - 1) = 2 * R * 2 ^ n := by
      calc 4 * R * 2 ^ (n - 1) = 2 * R * (2 * 2 ^ (n - 1)) := by
            rw [show 4 * R = 2 * R * 2 by omega, Nat.mul_assoc]
        _ = 2 * R * 2 ^ n := by rw [← hpow_n]
    have h2 : (2 * R - 1) * 2 ^ n + 2 ^ n = 2 * R * 2 ^ n := by
      calc (2 * R - 1) * 2 ^ n + 2 ^ n = (2 * R - 1 + 1) * 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * R * 2 ^ n := by rw [show 2 * R - 1 + 1 = 2 * R by omega]
    omega
  have hsumN_mul_left : ∀ (c : Nat) (f : Fin (2 ^ n) → Nat) (l : List (Fin (2 ^ n))),
      sumN (fun x => c * f x) l = c * sumN f l := by
    intro c f l; induction l with
    | nil => simp [sumN]
    | cons _ xs ih => simp only [sumN, ih, Nat.mul_add]
  by_cases hheavy : ∃ c0 : Fin (2 ^ n), 2 ^ (n - 1) < subsetCard (sliceAt n S c0)
  · -- Heavy-fiber case: translate c0 to 0; use hadamard_bound_heavy (|H| ≤ n^2)
    obtain ⟨c0, hc0⟩ := hheavy
    let e0 := z4Pack' n c0.val 0 c0.isLt (pow2_pos' n)
    let T : Fin (2 ^ n * 2 ^ n) → Bool := fun x => S ((Z4Pow n).mul e0 x)
    have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
    rw [← hTcard]
    have hT0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n T ⟨0, pow2_pos' n⟩) := by
      have hsame : sliceAt n T ⟨0, pow2_pos' n⟩ = sliceAt n S c0 := by
        funext v; simp only [sliceAt_eq', T, e0]
        rw [z4Pow_mul_pack']; congr 1
        apply z4Pack'_ext
        · exact Nat.xor_zero _
        · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
      rw [hsame]; exact hc0
    have hTc_av : ∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true := by
      intro c hc0'
      have hne0 : (⟨0, pow2_pos' n⟩ : Fin (2 ^ n)) ≠ c := fun h => hc0' (congrArg Fin.val h).symm
      have hcr := ap4Free_avoids_cross hTfree hne0
      have hd_eq : (⟨0 ^^^ c.val, Nat.xor_lt_two_pow (pow2_pos' n) c.isLt⟩ : Fin (2 ^ n)) = c :=
        Fin.ext (Nat.zero_xor c.val)
      rw [hd_eq] at hcr
      rcases hcr with h0 | hc
      · exfalso; have hb := card_le_half_of_avoids (sliceAt n T ⟨0, pow2_pos' n⟩) c h0; omega
      · exact hc
    have hTc_le : ∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) ≤ 2 ^ (n - 1) := by
      intro c hc0'; have hb := card_le_half_of_avoids (sliceAt n T c) c (hTc_av c hc0'); omega
    let isAbove : Fin (2 ^ n) → Bool := fun c =>
      decide (c.val ≠ 0 ∧ (2 * R - 1) * 2 ^ n < 4 * R * subsetCard (sliceAt n T c))
    let Hlist := (List.finRange (2 ^ n)).filter isAbove
    have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
    have hH_le_sq : Hlist.length ≤ n * n := by
      let cFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Hlist[i]
      have hc_prop : ∀ i : Fin Hlist.length,
          (cFn i).val ≠ 0 ∧ (2 * R - 1) * 2 ^ n < 4 * R * subsetCard (sliceAt n T (cFn i)) :=
        fun i => of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
      have hExPhi : ∀ i : Fin Hlist.length,
          ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n),
            avoidsDir n (sliceAt n T (cFn i)) d = true → parityDot n φ.val d.val = true := by
        intro i
        apply Classical.byContradiction; intro hno
        have hb := nonHyperplane_odd_cycle_spectral_bound hn (sliceAt n T (cFn i)) hno
        have hgt := (hc_prop i).2
        dsimp only [R] at hgt
        omega
      let φFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Classical.choose (hExPhi i)
      have hφSpec : ∀ i : Fin Hlist.length, ∀ d : Fin (2 ^ n),
          avoidsDir n (sliceAt n T (cFn i)) d = true → parityDot n (φFn i).val d.val = true :=
        fun i => Classical.choose_spec (hExPhi i)
      apply hadamard_bound_heavy cFn φFn
      · intro i; exact hφSpec i (cFn i) (hTc_av (cFn i) (hc_prop i).1)
      · intro i j hne
        have hc_ne : cFn i ≠ cFn j := fun heq => hne (Fin.ext (nodup_getElem_inj' hH_nd i.isLt j.isLt heq))
        rcases ap4Free_avoids_cross hTfree hc_ne with h1 | h2
        · exact Or.inl (hφSpec i _ h1)
        · exact Or.inr (hφSpec j _ h2)
    rw [subsetCard_eq_sumN_slices n T, ← hsumN_mul_left]
    let nz := (List.finRange (2 ^ n)).filter (fun c => decide (c.val ≠ 0))
    have hzero_list : ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).Perm [⟨0, pow2_pos' n⟩] :=
      (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange _))
        (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun x => by
        simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
        by_cases h : x.val = 0
        · have hx0 : x = ⟨0, pow2_pos' n⟩ := Fin.ext h; simp [hx0]
        · have hne : x ≠ ⟨0, pow2_pos' n⟩ := fun heq => h (congrArg Fin.val heq); simp [h, hne]
    have hnz_len : nz.length = 2 ^ n - 1 := by
      have hsp := sumN_filter_split (fun _ => 1) (fun c => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
      rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
      have hlen1 : ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).length = 1 := by
        simpa using hzero_list.length_eq
      change 2 ^ n = nz.length + _ at hsp; omega
    have hH_perm : (nz.filter isAbove).Perm Hlist := by
      rw [List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange _))) hH_nd]
      intro x; simp only [Hlist, isAbove, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hrem_len : (nz.filter (fun c => !(isAbove c))).length = 2 ^ n - 1 - Hlist.length := by
      have hsp := sumN_filter_split (fun _ => 1) isAbove nz
      rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one, hH_perm.length_eq] at hsp
      omega
    have hH_le_nz : Hlist.length ≤ 2 ^ n - 1 := by
      have hle := (List.length_filter_le isAbove nz)
      rw [hH_perm.length_eq, hnz_len] at hle; exact hle
    have hzero_sum : sumN (fun c => 4 * R * subsetCard (sliceAt n T c))
        ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))) ≤ 4 * R * 2 ^ n := by
      rw [sumN_perm _ hzero_list]; simp only [sumN, Nat.add_zero]
      exact Nat.mul_le_mul_left (4 * R) (Nat.le_trans (List.length_filter_le _ _) (by simp))
    have hH_sum : sumN (fun c => 4 * R * subsetCard (sliceAt n T c)) (nz.filter isAbove) ≤
        Hlist.length * ((2 * R - 1) * 2 ^ n + 2 ^ n) := by
      rw [sumN_perm _ hH_perm]
      have hle := sumN_le (fun c => 4 * R * subsetCard (sliceAt n T c))
        (fun _ => (2 * R - 1) * 2 ^ n + 2 ^ n) Hlist (fun c hc => by
          rw [← h4R_half]
          exact Nat.mul_le_mul_left (4 * R) (hTc_le c (of_decide_eq_true (List.mem_filter.mp hc).2).1))
      rw [sumN_const] at hle; exact hle
    have hrem_sum : sumN (fun c => 4 * R * subsetCard (sliceAt n T c)) (nz.filter (fun c => !(isAbove c))) ≤
        (2 ^ n - 1 - Hlist.length) * ((2 * R - 1) * 2 ^ n) := by
      have hle := sumN_le (fun c => 4 * R * subsetCard (sliceAt n T c))
        (fun _ => (2 * R - 1) * 2 ^ n) (nz.filter (fun c => !(isAbove c))) (fun c hc => by
          have h1 := List.mem_filter.mp hc
          have hc0' : c.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
          apply Classical.byContradiction; intro hgt
          have ht : isAbove c = true := decide_eq_true ⟨hc0', by omega⟩
          have hf := h1.2; rw [ht] at hf; cases hf)
      rw [sumN_const, hrem_len] at hle; exact hle
    have hsp0 := sumN_filter_split (fun c => 4 * R * subsetCard (sliceAt n T c))
      (fun c => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
    have hspH := sumN_filter_split (fun c => 4 * R * subsetCard (sliceAt n T c)) isAbove nz
    have htot : sumN (fun c => 4 * R * subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) ≤
        Hlist.length * ((2 * R - 1) * 2 ^ n + 2 ^ n) +
        (2 ^ n - 1 - Hlist.length) * ((2 * R - 1) * 2 ^ n) + 4 * R * 2 ^ n := by
      change sumN (fun c => 4 * R * subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) =
        sumN (fun c => 4 * R * subsetCard (sliceAt n T c)) nz + _ at hsp0
      omega
    have hcomb : Hlist.length * ((2 * R - 1) * 2 ^ n + 2 ^ n) +
        (2 ^ n - 1 - Hlist.length) * ((2 * R - 1) * 2 ^ n) + 4 * R * 2 ^ n =
        (2 * R - 1) * (2 ^ n * 2 ^ n) + (Hlist.length + 2 * R + 1) * 2 ^ n := by
      have h1 : Hlist.length * ((2 * R - 1) * 2 ^ n + 2 ^ n) +
          (2 ^ n - 1 - Hlist.length) * ((2 * R - 1) * 2 ^ n) =
          (2 ^ n - 1) * ((2 * R - 1) * 2 ^ n) + Hlist.length * 2 ^ n := by
        rw [Nat.mul_add]
        have ha : Hlist.length * ((2 * R - 1) * 2 ^ n) + (2 ^ n - 1 - Hlist.length) * ((2 * R - 1) * 2 ^ n) =
            (2 ^ n - 1) * ((2 * R - 1) * 2 ^ n) := by
          rw [← Nat.add_mul, show Hlist.length + (2 ^ n - 1 - Hlist.length) = 2 ^ n - 1 by omega]
        omega
      have h2 : (2 ^ n - 1) * ((2 * R - 1) * 2 ^ n) + (2 * R - 1) * 2 ^ n =
          (2 * R - 1) * (2 ^ n * 2 ^ n) := by
        have hpos : 1 ≤ 2 ^ n := pow2_pos' n
        calc (2 ^ n - 1) * ((2 * R - 1) * 2 ^ n) + (2 * R - 1) * 2 ^ n
            = (2 ^ n - 1 + 1) * ((2 * R - 1) * 2 ^ n) := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 ^ n * ((2 * R - 1) * 2 ^ n) := by rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega]
          _ = (2 * R - 1) * (2 ^ n * 2 ^ n) := by rw [Nat.mul_left_comm]
      have h3 : 4 * R * 2 ^ n = (2 * R - 1) * 2 ^ n + (2 * R + 1) * 2 ^ n := by
        rw [← Nat.add_mul]; congr 1; omega
      have h4 : Hlist.length * 2 ^ n + (2 * R + 1) * 2 ^ n = (Hlist.length + 2 * R + 1) * 2 ^ n := by
        rw [← Nat.add_mul, Nat.add_assoc]
      omega
    have hcoeff : Hlist.length + 2 * R + 1 ≤ (n + 1) * (n + 1) := by
      have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
      omega
    exact Nat.le_trans htot (by rw [hcomb]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcoeff) _)
  · -- Non-heavy case: ∀ c, |F_c| ≤ 2^(n-1); use hadamard_bound_general (|H| ≤ (n+1)^2)
    have hall_le : ∀ c : Fin (2 ^ n), subsetCard (sliceAt n S c) ≤ 2 ^ (n - 1) := by
      intro c; apply Classical.byContradiction; intro hgt; exact hheavy ⟨c, by omega⟩
    let isAbove : Fin (2 ^ n) → Bool := fun c =>
      decide ((2 * R - 1) * 2 ^ n < 4 * R * subsetCard (sliceAt n S c))
    let Hlist := (List.finRange (2 ^ n)).filter isAbove
    have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
    have hH_le_sq : Hlist.length ≤ (n + 1) * (n + 1) := by
      let cFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Hlist[i]
      have hc_gt : ∀ i : Fin Hlist.length,
          (2 * R - 1) * 2 ^ n < 4 * R * subsetCard (sliceAt n S (cFn i)) :=
        fun i => of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
      have hExPhi : ∀ i : Fin Hlist.length,
          ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n),
            avoidsDir n (sliceAt n S (cFn i)) d = true → parityDot n φ.val d.val = true := by
        intro i
        apply Classical.byContradiction; intro hno
        have hb := nonHyperplane_odd_cycle_spectral_bound hn (sliceAt n S (cFn i)) hno
        have hgt := hc_gt i
        dsimp only [R] at hgt
        omega
      let φFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Classical.choose (hExPhi i)
      have hφSpec : ∀ i : Fin Hlist.length, ∀ d : Fin (2 ^ n),
          avoidsDir n (sliceAt n S (cFn i)) d = true → parityDot n (φFn i).val d.val = true :=
        fun i => Classical.choose_spec (hExPhi i)
      apply hadamard_bound_general cFn φFn
      intro i j hne
      have hc_ne : cFn i ≠ cFn j := fun heq => hne (Fin.ext (nodup_getElem_inj' hH_nd i.isLt j.isLt heq))
      rcases ap4Free_avoids_cross hfree hc_ne with h1 | h2
      · exact Or.inl (hφSpec i _ h1)
      · exact Or.inr (hφSpec j _ h2)
    rw [subsetCard_eq_sumN_slices n S, ← hsumN_mul_left,
        sumN_filter_split _ isAbove (List.finRange (2 ^ n))]
    have hH_le_all : Hlist.length ≤ 2 ^ n := by
      simpa using List.length_filter_le isAbove (List.finRange (2 ^ n))
    have hrem_len : ((List.finRange (2 ^ n)).filter (fun c => !(isAbove c))).length = 2 ^ n - Hlist.length := by
      have hsp := sumN_filter_split (fun _ => 1) isAbove (List.finRange (2 ^ n))
      rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
      change 2 ^ n = Hlist.length + _ at hsp; omega
    have hH_sum : sumN (fun c => 4 * R * subsetCard (sliceAt n S c)) Hlist ≤
        Hlist.length * ((2 * R - 1) * 2 ^ n + 2 ^ n) := by
      have hle := sumN_le (fun c => 4 * R * subsetCard (sliceAt n S c))
        (fun _ => (2 * R - 1) * 2 ^ n + 2 ^ n) Hlist (fun c _ => by
          rw [← h4R_half]
          exact Nat.mul_le_mul_left (4 * R) (hall_le c))
      rw [sumN_const] at hle; exact hle
    have hrem_sum : sumN (fun c => 4 * R * subsetCard (sliceAt n S c))
        ((List.finRange (2 ^ n)).filter (fun c => !(isAbove c))) ≤
        (2 ^ n - Hlist.length) * ((2 * R - 1) * 2 ^ n) := by
      have hle := sumN_le (fun c => 4 * R * subsetCard (sliceAt n S c))
        (fun _ => (2 * R - 1) * 2 ^ n) ((List.finRange (2 ^ n)).filter (fun c => !(isAbove c))) (fun c hc => by
          have h1 := List.mem_filter.mp hc
          apply Classical.byContradiction; intro hgt
          have ht : isAbove c = true := decide_eq_true (by omega)
          have hf := h1.2; rw [ht] at hf; cases hf)
      rw [sumN_const, hrem_len] at hle; exact hle
    have hcomb : Hlist.length * ((2 * R - 1) * 2 ^ n + 2 ^ n) +
        (2 ^ n - Hlist.length) * ((2 * R - 1) * 2 ^ n) =
        (2 * R - 1) * (2 ^ n * 2 ^ n) + Hlist.length * 2 ^ n := by
      rw [Nat.mul_add]
      have ha : Hlist.length * ((2 * R - 1) * 2 ^ n) + (2 ^ n - Hlist.length) * ((2 * R - 1) * 2 ^ n) =
          (2 * R - 1) * (2 ^ n * 2 ^ n) := by
        calc Hlist.length * ((2 * R - 1) * 2 ^ n) + (2 ^ n - Hlist.length) * ((2 * R - 1) * 2 ^ n)
            = (Hlist.length + (2 ^ n - Hlist.length)) * ((2 * R - 1) * 2 ^ n) := (Nat.add_mul _ _ _).symm
          _ = 2 ^ n * ((2 * R - 1) * 2 ^ n) := by rw [show Hlist.length + (2 ^ n - Hlist.length) = 2 ^ n by omega]
          _ = (2 * R - 1) * (2 ^ n * 2 ^ n) := Nat.mul_left_comm _ _ _
      omega
    exact Nat.le_trans (Nat.add_le_add hH_sum hrem_sum)
      (by rw [hcomb]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hH_le_sq) _)

private theorem sq_succ_le_pow2_ge6 {n : Nat} (hn : 6 ≤ n) : (n + 1) * (n + 1) ≤ 2 ^ n := by
  have haux : ∀ k : Nat, (k + 7) * (k + 7) ≤ 2 ^ (k + 6) := by
    intro k; induction k with
    | zero => decide
    | succ r ih =>
      have hpow : 2 ^ (r + 1 + 6) = 2 * 2 ^ (r + 6) := by
        rw [show r + 1 + 6 = (r + 6) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hsq : (r + 1 + 7) * (r + 1 + 7) = (r + 7) * (r + 7) + 2 * (r + 7) + 1 := by
        have hs : r + 1 + 7 = (r + 7) + 1 := by omega
        rw [hs, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hlin : 2 * (r + 7) + 1 ≤ (r + 7) * (r + 7) := by
        have h7 : 7 * (r + 7) ≤ (r + 7) * (r + 7) := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hpow, hsq]; omega
  have h := haux (n - 6)
  rw [show n - 6 + 7 = n + 1 by omega, show n - 6 + 6 = n by omega] at h
  exact h

/-- **Theorem 3B (`z4Pow_macroscopic_collapse_all_ge_6`, Macroscopic `Ω(4^n / n)` Deficit & Integer-Floor Sharpening)**:
    For EVERY `n ≥ 6` and EVERY 4-AP-free `S ⊆ (Z/4Z)^n`, letting `R = n / 2` and
    `M = ((2 * R - 1) * 2^n) / (4 * R)`:
    1. **Integer-floor upper bound:** `|S| ≤ (n + 1)^2 * 2^(n - 1) + (2^n - (n + 1)^2) * M`.
    2. **Macroscopic `Ω(4^n / n)` deficit below half-density:**
       `4 * R * (2^(2n - 1) - |S|) ≥ 2^n * (2^n - (n + 1)^2)` and `|S| < 2^(2n - 1)`. -/
theorem z4Pow_macroscopic_collapse_all_ge_6 {n : Nat} (hn : 6 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    subsetCard S ≤ (n + 1) * (n + 1) * 2 ^ (n - 1) +
        (2 ^ n - (n + 1) * (n + 1)) * (((2 * (n / 2) - 1) * 2 ^ n) / (4 * (n / 2))) ∧
    2 ^ n * (2 ^ n - (n + 1) * (n + 1)) ≤ 4 * (n / 2) * (2 ^ (2 * n - 1) - subsetCard S) ∧
    subsetCard S < 2 ^ (2 * n - 1) := by
  let R : Nat := n / 2
  let M : Nat := ((2 * R - 1) * 2 ^ n) / (4 * R)
  have hR3 : 3 ≤ R := by omega
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow_2n : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hsq_le : (n + 1) * (n + 1) ≤ 2 ^ n := sq_succ_le_pow2_ge6 hn
  have hM_mul : 4 * R * M ≤ (2 * R - 1) * 2 ^ n := Nat.mul_div_le _ _
  have hM_half : 2 * R * M ≤ (2 * R - 1) * 2 ^ (n - 1) := by
    have h1 : 4 * R * M = 2 * (2 * R * M) := by
      rw [show 4 * R = 2 * (2 * R) by omega, Nat.mul_assoc]
    have h2 : (2 * R - 1) * 2 ^ n = 2 * ((2 * R - 1) * 2 ^ (n - 1)) := by
      rw [hpow_n, Nat.mul_left_comm]
    omega
  have hM_le_half : M ≤ 2 ^ (n - 1) := by
    have h1 : 2 * R * M ≤ 2 * R * 2 ^ (n - 1) :=
      Nat.le_trans hM_half (Nat.mul_le_mul_right _ (by omega))
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hM_gap : 2 ^ (n - 1) ≤ 2 * R * (2 ^ (n - 1) - M) := by
    rw [Nat.mul_sub]
    have h1 : (2 * R - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) = 2 * R * 2 ^ (n - 1) := by
      calc (2 * R - 1) * 2 ^ (n - 1) + 2 ^ (n - 1)
          = (2 * R - 1 + 1) * 2 ^ (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * R * 2 ^ (n - 1) := by rw [show 2 * R - 1 + 1 = 2 * R by omega]
    omega
  -- Part 1: Integer-floor upper bound
  have hfloor : subsetCard S ≤ (n + 1) * (n + 1) * 2 ^ (n - 1) + (2 ^ n - (n + 1) * (n + 1)) * M := by
    by_cases hheavy : ∃ c0 : Fin (2 ^ n), 2 ^ (n - 1) < subsetCard (sliceAt n S c0)
    · obtain ⟨c0, hc0⟩ := hheavy
      let e0 := z4Pack' n c0.val 0 c0.isLt (pow2_pos' n)
      let T : Fin (2 ^ n * 2 ^ n) → Bool := fun x => S ((Z4Pow n).mul e0 x)
      have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
      rw [← hTcard]
      have hT0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n T ⟨0, pow2_pos' n⟩) := by
        have hsame : sliceAt n T ⟨0, pow2_pos' n⟩ = sliceAt n S c0 := by
          funext v; simp only [sliceAt_eq', T, e0]
          rw [z4Pow_mul_pack']; congr 1
          apply z4Pack'_ext
          · exact Nat.xor_zero _
          · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
        rw [hsame]; exact hc0
      have hTc_av : ∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true := by
        intro c hc0'
        have hne0 : (⟨0, pow2_pos' n⟩ : Fin (2 ^ n)) ≠ c := fun h => hc0' (congrArg Fin.val h).symm
        have hcr := ap4Free_avoids_cross hTfree hne0
        have hd_eq : (⟨0 ^^^ c.val, Nat.xor_lt_two_pow (pow2_pos' n) c.isLt⟩ : Fin (2 ^ n)) = c :=
          Fin.ext (Nat.zero_xor c.val)
        rw [hd_eq] at hcr
        rcases hcr with h0 | hc
        · exfalso; have hb := card_le_half_of_avoids (sliceAt n T ⟨0, pow2_pos' n⟩) c h0; omega
        · exact hc
      have hTc_le : ∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) ≤ 2 ^ (n - 1) := by
        intro c hc0'; have hb := card_le_half_of_avoids (sliceAt n T c) c (hTc_av c hc0'); omega
      let isBig : Fin (2 ^ n) → Bool := fun c => decide (c.val ≠ 0 ∧ M < subsetCard (sliceAt n T c))
      let Hlist := (List.finRange (2 ^ n)).filter isBig
      have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
      have hH_le_sq : Hlist.length ≤ n * n := by
        let cFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Hlist[i]
        have hc_prop : ∀ i : Fin Hlist.length, (cFn i).val ≠ 0 ∧ M < subsetCard (sliceAt n T (cFn i)) :=
          fun i => of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        have hExPhi : ∀ i : Fin Hlist.length,
            ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n),
              avoidsDir n (sliceAt n T (cFn i)) d = true → parityDot n φ.val d.val = true := by
          intro i
          apply Classical.byContradiction; intro hno
          have hb := nonHyperplane_odd_cycle_spectral_bound (by omega) (sliceAt n T (cFn i)) hno
          have hleM : subsetCard (sliceAt n T (cFn i)) ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by
            rw [Nat.mul_comm]; exact hb)
          have hgt := (hc_prop i).2
          omega
        let φFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Classical.choose (hExPhi i)
        have hφSpec : ∀ i : Fin Hlist.length, ∀ d : Fin (2 ^ n),
            avoidsDir n (sliceAt n T (cFn i)) d = true → parityDot n (φFn i).val d.val = true :=
          fun i => Classical.choose_spec (hExPhi i)
        apply hadamard_bound_heavy cFn φFn
        · intro i; exact hφSpec i (cFn i) (hTc_av (cFn i) (hc_prop i).1)
        · intro i j hne
          have hc_ne : cFn i ≠ cFn j := fun heq => hne (Fin.ext (nodup_getElem_inj' hH_nd i.isLt j.isLt heq))
          rcases ap4Free_avoids_cross hTfree hc_ne with h1 | h2
          · exact Or.inl (hφSpec i _ h1)
          · exact Or.inr (hφSpec j _ h2)
      rw [subsetCard_eq_sumN_slices n T]
      let nz := (List.finRange (2 ^ n)).filter (fun c => decide (c.val ≠ 0))
      have hzero_list : ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).Perm [⟨0, pow2_pos' n⟩] :=
        (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange _))
          (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun x => by
          simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
          by_cases h : x.val = 0
          · have hx0 : x = ⟨0, pow2_pos' n⟩ := Fin.ext h; simp [hx0]
          · have hne : x ≠ ⟨0, pow2_pos' n⟩ := fun heq => h (congrArg Fin.val heq); simp [h, hne]
      have hnz_len : nz.length = 2 ^ n - 1 := by
        have hsp := sumN_filter_split (fun _ => 1) (fun c => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
        rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
        have hlen1 : ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).length = 1 := by
          simpa using hzero_list.length_eq
        change 2 ^ n = nz.length + _ at hsp; omega
      have hH_perm : (nz.filter isBig).Perm Hlist := by
        rw [List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange _))) hH_nd]
        intro x; simp only [Hlist, isBig, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      have hrem_len : (nz.filter (fun c => !(isBig c))).length = 2 ^ n - 1 - Hlist.length := by
        have hsp := sumN_filter_split (fun _ => 1) isBig nz
        rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one, hH_perm.length_eq] at hsp
        omega
      have hzero_sum : sumN (fun c => subsetCard (sliceAt n T c))
          ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))) ≤ 2 ^ n := by
        rw [sumN_perm _ hzero_list]; simp only [sumN, Nat.add_zero]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hH_sum : sumN (fun c => subsetCard (sliceAt n T c)) (nz.filter isBig) ≤ Hlist.length * 2 ^ (n - 1) := by
        rw [sumN_perm _ hH_perm]
        have hle := sumN_le (fun c => subsetCard (sliceAt n T c)) (fun _ => 2 ^ (n - 1)) Hlist
          (fun c hc => hTc_le c (of_decide_eq_true (List.mem_filter.mp hc).2).1)
        rw [sumN_const] at hle; exact hle
      have hrem_sum : sumN (fun c => subsetCard (sliceAt n T c)) (nz.filter (fun c => !(isBig c))) ≤
          (2 ^ n - 1 - Hlist.length) * M := by
        have hle := sumN_le (fun c => subsetCard (sliceAt n T c)) (fun _ => M)
          (nz.filter (fun c => !(isBig c))) (fun c hc => by
            have h1 := List.mem_filter.mp hc
            have hc0' : c.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
            apply Classical.byContradiction; intro hgt
            have ht : isBig c = true := decide_eq_true ⟨hc0', by omega⟩
            have hf := h1.2; rw [ht] at hf; cases hf)
        rw [sumN_const, hrem_len] at hle; exact hle
      have hsp0 := sumN_filter_split (fun c => subsetCard (sliceAt n T c))
        (fun c => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
      have hspH := sumN_filter_split (fun c => subsetCard (sliceAt n T c)) isBig nz
      have htot : sumN (fun c => subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) ≤
          2 ^ n + Hlist.length * 2 ^ (n - 1) + (2 ^ n - 1 - Hlist.length) * M := by
        change sumN (fun c => subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) =
          sumN (fun c => subsetCard (sliceAt n T c)) nz + _ at hsp0
        omega
      -- Heavy bound ≤ Non-heavy bound: (n^2 + 2)(2^(n-1) - M) + M ≤ (n+1)^2 (2^(n-1) - M)
      have hsq_exp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
      have hH_lt : Hlist.length ≤ 2 ^ n - 1 := by omega
      have hcmp : 2 ^ n + Hlist.length * 2 ^ (n - 1) + (2 ^ n - 1 - Hlist.length) * M ≤
          (n + 1) * (n + 1) * 2 ^ (n - 1) + (2 ^ n - (n + 1) * (n + 1)) * M := by
        have hLHS : 2 ^ n + Hlist.length * 2 ^ (n - 1) + (2 ^ n - 1 - Hlist.length) * M =
            (2 ^ n - 1) * M + (Hlist.length + 2) * (2 ^ (n - 1) - M) + 2 * M := by
          have h1 : Hlist.length * 2 ^ (n - 1) = Hlist.length * M + Hlist.length * (2 ^ (n - 1) - M) := by
            rw [← Nat.mul_add, show M + (2 ^ (n - 1) - M) = 2 ^ (n - 1) by omega]
          have h2 : Hlist.length * M + (2 ^ n - 1 - Hlist.length) * M = (2 ^ n - 1) * M := by
            rw [← Nat.add_mul, show Hlist.length + (2 ^ n - 1 - Hlist.length) = 2 ^ n - 1 by omega]
          have h3 : 2 * (2 ^ (n - 1) - M) + 2 * M = 2 ^ n := by
            rw [← Nat.mul_add, show (2 ^ (n - 1) - M) + M = 2 ^ (n - 1) by omega, ← hpow_n]
          rw [Nat.add_mul]
          omega
        have hRHS : (n + 1) * (n + 1) * 2 ^ (n - 1) + (2 ^ n - (n + 1) * (n + 1)) * M =
            2 ^ n * M + (n + 1) * (n + 1) * (2 ^ (n - 1) - M) := by
          have h1 : (n + 1) * (n + 1) * 2 ^ (n - 1) =
              (n + 1) * (n + 1) * M + (n + 1) * (n + 1) * (2 ^ (n - 1) - M) := by
            rw [← Nat.mul_add, show M + (2 ^ (n - 1) - M) = 2 ^ (n - 1) by omega]
          have h2 : (n + 1) * (n + 1) * M + (2 ^ n - (n + 1) * (n + 1)) * M = 2 ^ n * M := by
            rw [← Nat.add_mul, show (n + 1) * (n + 1) + (2 ^ n - (n + 1) * (n + 1)) = 2 ^ n by omega]
          omega
        have h2nM : (2 ^ n - 1) * M + M = 2 ^ n * M := by
          have hpos : 1 ≤ 2 ^ n := pow2_pos' n
          calc (2 ^ n - 1) * M + M = (2 ^ n - 1 + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
            _ = 2 ^ n * M := by rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega]
        have hM_le_gap : M ≤ (2 * n - 1) * (2 ^ (n - 1) - M) := by
          have h1 : M ≤ 2 ^ (n - 1) := hM_le_half
          have h2 : 2 * R ≤ 2 * n - 1 := by omega
          exact Nat.le_trans h1 (Nat.le_trans hM_gap (Nat.mul_le_mul_right _ h2))
        have hdiff : (Hlist.length + 2) * (2 ^ (n - 1) - M) + (2 * n - 1) * (2 ^ (n - 1) - M) ≤
            (n + 1) * (n + 1) * (2 ^ (n - 1) - M) := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        rw [hLHS, hRHS]; omega
      exact Nat.le_trans htot hcmp
    · have hall_le : ∀ c : Fin (2 ^ n), subsetCard (sliceAt n S c) ≤ 2 ^ (n - 1) := by
        intro c; apply Classical.byContradiction; intro hgt; exact hheavy ⟨c, by omega⟩
      let isBig : Fin (2 ^ n) → Bool := fun c => decide (M < subsetCard (sliceAt n S c))
      let Hlist := (List.finRange (2 ^ n)).filter isBig
      have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
      have hH_le_sq : Hlist.length ≤ (n + 1) * (n + 1) := by
        let cFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Hlist[i]
        have hc_gt : ∀ i : Fin Hlist.length, M < subsetCard (sliceAt n S (cFn i)) :=
          fun i => of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        have hExPhi : ∀ i : Fin Hlist.length,
            ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n),
              avoidsDir n (sliceAt n S (cFn i)) d = true → parityDot n φ.val d.val = true := by
          intro i
          apply Classical.byContradiction; intro hno
          have hb := nonHyperplane_odd_cycle_spectral_bound (by omega) (sliceAt n S (cFn i)) hno
          have hleM : subsetCard (sliceAt n S (cFn i)) ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by
            rw [Nat.mul_comm]; exact hb)
          have hgt := hc_gt i
          omega
        let φFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Classical.choose (hExPhi i)
        have hφSpec : ∀ i : Fin Hlist.length, ∀ d : Fin (2 ^ n),
            avoidsDir n (sliceAt n S (cFn i)) d = true → parityDot n (φFn i).val d.val = true :=
          fun i => Classical.choose_spec (hExPhi i)
        apply hadamard_bound_general cFn φFn
        intro i j hne
        have hc_ne : cFn i ≠ cFn j := fun heq => hne (Fin.ext (nodup_getElem_inj' hH_nd i.isLt j.isLt heq))
        rcases ap4Free_avoids_cross hfree hc_ne with h1 | h2
        · exact Or.inl (hφSpec i _ h1)
        · exact Or.inr (hφSpec j _ h2)
      rw [subsetCard_eq_sumN_slices n S, sumN_filter_split _ isBig (List.finRange (2 ^ n))]
      have hH_le_all : Hlist.length ≤ 2 ^ n := Nat.le_trans hH_le_sq hsq_le
      have hrem_len : ((List.finRange (2 ^ n)).filter (fun c => !(isBig c))).length = 2 ^ n - Hlist.length := by
        have hsp := sumN_filter_split (fun _ => 1) isBig (List.finRange (2 ^ n))
        rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
        change 2 ^ n = Hlist.length + _ at hsp; omega
      have hH_sum : sumN (fun c => subsetCard (sliceAt n S c)) Hlist ≤ Hlist.length * 2 ^ (n - 1) := by
        have hle := sumN_le (fun c => subsetCard (sliceAt n S c)) (fun _ => 2 ^ (n - 1)) Hlist
          (fun c _ => hall_le c)
        rw [sumN_const] at hle; exact hle
      have hrem_sum : sumN (fun c => subsetCard (sliceAt n S c))
          ((List.finRange (2 ^ n)).filter (fun c => !(isBig c))) ≤ (2 ^ n - Hlist.length) * M := by
        have hle := sumN_le (fun c => subsetCard (sliceAt n S c)) (fun _ => M)
          ((List.finRange (2 ^ n)).filter (fun c => !(isBig c))) (fun c hc => by
            have h1 := List.mem_filter.mp hc
            apply Classical.byContradiction; intro hgt
            have ht : isBig c = true := decide_eq_true (by omega)
            have hf := h1.2; rw [ht] at hf; cases hf)
        rw [sumN_const, hrem_len] at hle; exact hle
      have hmono : Hlist.length * 2 ^ (n - 1) + (2 ^ n - Hlist.length) * M ≤
          (n + 1) * (n + 1) * 2 ^ (n - 1) + (2 ^ n - (n + 1) * (n + 1)) * M := by
        have h1 : Hlist.length * 2 ^ (n - 1) + (2 ^ n - Hlist.length) * M =
            2 ^ n * M + Hlist.length * (2 ^ (n - 1) - M) := by
          have ha : Hlist.length * 2 ^ (n - 1) = Hlist.length * M + Hlist.length * (2 ^ (n - 1) - M) := by
            rw [← Nat.mul_add, show M + (2 ^ (n - 1) - M) = 2 ^ (n - 1) by omega]
          have hb : Hlist.length * M + (2 ^ n - Hlist.length) * M = 2 ^ n * M := by
            rw [← Nat.add_mul, show Hlist.length + (2 ^ n - Hlist.length) = 2 ^ n by omega]
          omega
        have h2 : (n + 1) * (n + 1) * 2 ^ (n - 1) + (2 ^ n - (n + 1) * (n + 1)) * M =
            2 ^ n * M + (n + 1) * (n + 1) * (2 ^ (n - 1) - M) := by
          have ha : (n + 1) * (n + 1) * 2 ^ (n - 1) =
              (n + 1) * (n + 1) * M + (n + 1) * (n + 1) * (2 ^ (n - 1) - M) := by
            rw [← Nat.mul_add, show M + (2 ^ (n - 1) - M) = 2 ^ (n - 1) by omega]
          have hb : (n + 1) * (n + 1) * M + (2 ^ n - (n + 1) * (n + 1)) * M = 2 ^ n * M := by
            rw [← Nat.add_mul, show (n + 1) * (n + 1) + (2 ^ n - (n + 1) * (n + 1)) = 2 ^ n by omega]
          omega
        rw [h1, h2]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hH_le_sq) _
      exact Nat.le_trans (Nat.add_le_add hH_sum hrem_sum) hmono
  -- Parts 2 & 3: Macroscopic Ω(4^n / n) deficit from z4Pow_walsh_hoffman_all_n
  have hWH : 4 * R * subsetCard S ≤
      (2 * R - 1) * (2 ^ n * 2 ^ n) + (n + 1) * (n + 1) * 2 ^ n :=
    z4Pow_walsh_hoffman_all_n (by omega : 2 ≤ n) S hfree
  have h4R_half2n : 4 * R * 2 ^ (2 * n - 1) = 2 * R * (2 ^ n * 2 ^ n) := by
    rw [hpow_2n, ← Nat.mul_assoc]
    calc 4 * R * 2 ^ n * 2 ^ (n - 1)
        = (2 * R * 2 ^ n) * (2 * 2 ^ (n - 1)) := by
            rw [show 4 * R = 2 * R * 2 by omega, Nat.mul_right_comm (2 * R) 2 (2 ^ n), Nat.mul_assoc]
      _ = (2 * R * 2 ^ n) * 2 ^ n := by rw [← hpow_n]
      _ = 2 * R * (2 ^ n * 2 ^ n) := Nat.mul_assoc _ _ _
  have hdef_id : 2 ^ n * (2 ^ n - (n + 1) * (n + 1)) +
      ((2 * R - 1) * (2 ^ n * 2 ^ n) + (n + 1) * (n + 1) * 2 ^ n) =
      2 * R * (2 ^ n * 2 ^ n) := by
    have h1 : 2 ^ n * (2 ^ n - (n + 1) * (n + 1)) + (n + 1) * (n + 1) * 2 ^ n = 2 ^ n * 2 ^ n := by
      rw [Nat.mul_comm ((n + 1) * (n + 1)) (2 ^ n), ← Nat.mul_add,
          show (2 ^ n - (n + 1) * (n + 1)) + (n + 1) * (n + 1) = 2 ^ n by omega]
    have h2 : 2 ^ n * 2 ^ n + (2 * R - 1) * (2 ^ n * 2 ^ n) = 2 * R * (2 ^ n * 2 ^ n) := by
      calc 2 ^ n * 2 ^ n + (2 * R - 1) * (2 ^ n * 2 ^ n)
          = (1 + (2 * R - 1)) * (2 ^ n * 2 ^ n) := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * R * (2 ^ n * 2 ^ n) := by rw [show 1 + (2 * R - 1) = 2 * R by omega]
    omega
  have hstrict_pos : 0 < 2 ^ n * (2 ^ n - (n + 1) * (n + 1)) := by
    have hlt6 : (n + 1) * (n + 1) < 2 ^ n := by
      have h6 := sq_succ_le_pow2_ge6 hn
      by_cases hn6 : n = 6
      · subst hn6; decide
      · have h7 := sq_succ_le_pow2_ge6 (show 6 ≤ n - 1 by omega)
        have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := hpow_n
        have hsq7 : (n + 1) * (n + 1) < 2 * (n * n) := by
          have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
          have h7n : 7 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          omega
        have hstep : (n - 1 + 1) * (n - 1 + 1) = n * n := by rw [show n - 1 + 1 = n by omega]
        rw [hstep] at h7; omega
    exact Nat.mul_pos (pow2_pos' n) (by omega)
  have hS_lt : subsetCard S < 2 ^ (2 * n - 1) := by
    apply Classical.byContradiction; intro hge
    have hmul : 4 * R * 2 ^ (2 * n - 1) ≤ 4 * R * subsetCard S :=
      Nat.mul_le_mul_left (4 * R) (by omega)
    omega
  have hdef : 2 ^ n * (2 ^ n - (n + 1) * (n + 1)) ≤ 4 * R * (2 ^ (2 * n - 1) - subsetCard S) := by
    rw [Nat.mul_sub (4 * R), h4R_half2n]; omega
  exact ⟨hfloor, hdef, hS_lt⟩

/-- **Corollary 3C (`upper_Z4Pow6_1958`)**: `α_4((Z/4Z)^6) ≤ 1958` (beats Paper 11's `2026` by `68`). -/
theorem upper_Z4Pow6_1958 : (Z4Pow 6).UpperBound 1958 := by
  intro S hfree
  exact (z4Pow_macroscopic_collapse_all_ge_6 (n := 6) (by decide) S hfree).1

/-- **Corollary 3D (`upper_Z4Pow7_7488`)**: `α_4((Z/4Z)^7) ≤ 7488` (beats Paper 11's `8100` by `612`). -/
theorem upper_Z4Pow7_7488 : (Z4Pow 7).UpperBound 7488 := by
  intro S hfree
  exact (z4Pow_macroscopic_collapse_all_ge_6 (n := 7) (by decide) S hfree).1

/-- **Corollary 3E (`upper_Z4Pow10_477332`)**: `α_4((Z/4Z)^10) ≤ 477332` (beats Paper 11's `522954` by `45622`). -/
theorem upper_Z4Pow10_477332 : (Z4Pow 10).UpperBound 477332 := by
  intro S hfree
  exact (z4Pow_macroscopic_collapse_all_ge_6 (n := 10) (by decide) S hfree).1

/-! ## Section 4. Projective Hyperplane Double-Counting & Tightened `(Z/4Z)^5` Upper Bounds (`474` / `488`) -/

private theorem xor_lt32' {a b : Nat} (ha : a < 32) (hb : b < 32) : a ^^^ b < 32 :=
  Nat.xor_lt_two_pow (n := 5) ha hb

/-- Linear map `F_2^4 → F_2^5` sending basis vectors `e_0..e_3` to `(d0, d1, d2, d3)`. -/
private def linMap4to5' (d0 d1 d2 d3 : Fin 32) (x : Fin 16) : Fin 32 :=
  ⟨(if x.val.testBit 0 then d0.val else 0) ^^^
   (if x.val.testBit 1 then d1.val else 0) ^^^
   (if x.val.testBit 2 then d2.val else 0) ^^^
   (if x.val.testBit 3 then d3.val else 0),
   xor_lt32' (xor_lt32' (xor_lt32'
     (by split; exact d0.isLt; decide) (by split; exact d1.isLt; decide))
     (by split; exact d2.isLt; decide))
     (by split; exact d3.isLt; decide)⟩

/-- Adjoint map `F_2^5 → F_2^4` of `linMap4to5'`. -/
private def linMap4to5T' (d0 d1 d2 d3 : Fin 32) (φ : Fin 32) : Fin 16 :=
  ⟨(if parityDot 5 φ.val d0.val then 1 else 0) +
   (if parityDot 5 φ.val d1.val then 2 else 0) +
   (if parityDot 5 φ.val d2.val then 4 else 0) +
   (if parityDot 5 φ.val d3.val then 8 else 0), by
     cases parityDot 5 φ.val d0.val <;> cases parityDot 5 φ.val d1.val <;>
       cases parityDot 5 φ.val d2.val <;> cases parityDot 5 φ.val d3.val <;> decide⟩

private theorem linMap4to5'_xor (d0 d1 d2 d3 : Fin 32) (x y : Fin 16) :
    (linMap4to5' d0 d1 d2 d3 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩).val =
    (linMap4to5' d0 d1 d2 d3 x).val ^^^ (linMap4to5' d0 d1 d2 d3 y).val := by
  dsimp only [linMap4to5']
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  have hite : ∀ (c : Bool) (v : Nat), (if c = true then v else 0).testBit i = (c && v.testBit i) :=
    fun c v => by cases c <;> simp
  rw [hite, hite, hite, hite, hite, hite, hite, hite, hite, hite, hite, hite]
  cases x.val.testBit 0 <;> cases y.val.testBit 0 <;>
  cases x.val.testBit 1 <;> cases y.val.testBit 1 <;>
  cases x.val.testBit 2 <;> cases y.val.testBit 2 <;>
  cases x.val.testBit 3 <;> cases y.val.testBit 3 <;>
  cases d0.val.testBit i <;> cases d1.val.testBit i <;>
  cases d2.val.testBit i <;> cases d3.val.testBit i <;> rfl

private theorem linMap4to5'_inj_of_ker {d0 d1 d2 d3 : Fin 32}
    (hker : ∀ x : Fin 16, (linMap4to5' d0 d1 d2 d3 x).val = 0 → x.val = 0) :
    ∀ x y : Fin 16, linMap4to5' d0 d1 d2 d3 x = linMap4to5' d0 d1 d2 d3 y → x = y := by
  intro x y heq
  have hz : (linMap4to5' d0 d1 d2 d3 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩).val = 0 := by
    rw [linMap4to5'_xor, congrArg Fin.val heq, xor_self']
  exact Fin.ext (xor_eq_zero_iff'.mp (hker _ hz))

private theorem linMap4to5'_adjoint (d0 d1 d2 d3 φ : Fin 32) (x : Fin 16) :
    parityDot 4 (linMap4to5T' d0 d1 d2 d3 φ).val x.val =
    parityDot 5 φ.val (linMap4to5' d0 d1 d2 d3 x).val := by
  dsimp only [linMap4to5', linMap4to5T']
  rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right]
  have ht : ∀ (c : Bool) (v : Nat),
      parityDot 5 φ.val (if c = true then v else 0) = (c && parityDot 5 φ.val v) :=
    fun c v => by cases c <;> simp [parityDot_zero_right]
  rw [ht, ht, ht, ht]
  have h4 : ∀ (b0 b1 b2 b3 : Bool),
      parityDot 4 ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
                   (if b2 then 4 else 0) + (if b3 then 8 else 0)) x.val =
      xor (xor (xor (x.val.testBit 0 && b0) (x.val.testBit 1 && b1))
               (x.val.testBit 2 && b2))
          (x.val.testBit 3 && b3) := by
    intro b0 b1 b2 b3
    have hb0 : ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit 0 = b0 := by
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hb1 : ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit 1 = b1 := by
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hb2 : ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit 2 = b2 := by
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hb3 : ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit 3 = b3 := by
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    simp only [parityDot, hb0, hb1, hb2, hb3, Bool.false_xor]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      cases x.val.testBit 0 <;> cases x.val.testBit 1 <;>
      cases x.val.testBit 2 <;> cases x.val.testBit 3 <;> rfl
  rw [h4]

private theorem kerBasis5_ok' :
    ((List.finRange 32).all fun ψ =>
      if ψ.val == 0 then true
      else
        let p : Nat :=
          if ψ.val.testBit 0 then 0
          else if ψ.val.testBit 1 then 1
          else if ψ.val.testBit 2 then 2
          else if ψ.val.testBit 3 then 3
          else 4
        let qs : List Nat := ([0, 1, 2, 3, 4]).filter (fun j => j != p)
        let b := kerBasis5 ψ
        let bs := [b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val]
        (bs.all fun v => !(parityDot 5 ψ.val v)) &&
        ((List.range 4).all fun i => (List.range 4).all fun j =>
          (bs.getD j 0).testBit (qs.getD i 0) == (i == j))) = true := by decide

private theorem kerBasis5_orth' (ψ : Fin 32) (hψ : ψ.val ≠ 0) (x : Fin 16) :
    let b := kerBasis5 ψ
    parityDot 5 ψ.val (linMap4to5' b.1 b.2.1 b.2.2.1 b.2.2.2 x).val = false := by
  intro b
  have h1 := List.all_eq_true.mp kerBasis5_ok' ψ (List.mem_finRange ψ)
  have hnzb : (ψ.val == 0) = false := beq_false_of_ne hψ
  rw [hnzb] at h1
  have hpart := (Bool.and_eq_true _ _).mp h1
  have hb_orth : ∀ v ∈ [b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val], parityDot 5 ψ.val v = false := by
    intro v hv
    have hneg := List.all_eq_true.mp hpart.1 v hv
    cases hp : parityDot 5 ψ.val v
    · rfl
    · rw [hp] at hneg; cases hneg
  dsimp only [linMap4to5']
  rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right]
  have ht : ∀ (c : Bool) (v : Nat), parityDot 5 ψ.val v = false →
      parityDot 5 ψ.val (if c = true then v else 0) = false := fun c v hv => by
    cases c <;> simp [parityDot_zero_right, hv]
  rw [ht _ _ (hb_orth _ (by simp)), ht _ _ (hb_orth _ (by simp)),
      ht _ _ (hb_orth _ (by simp)), ht _ _ (hb_orth _ (by simp))]; rfl

private theorem kerBasis5_ker' (ψ : Fin 32) (hψ : ψ.val ≠ 0) (x : Fin 16) :
    let b := kerBasis5 ψ
    (linMap4to5' b.1 b.2.1 b.2.2.1 b.2.2.2 x).val = 0 → x.val = 0 := by
  intro b hx0
  have h1 := List.all_eq_true.mp kerBasis5_ok' ψ (List.mem_finRange ψ)
  have hnzb : (ψ.val == 0) = false := beq_false_of_ne hψ
  rw [hnzb] at h1
  have hpart := (Bool.and_eq_true _ _).mp h1
  let p : Nat :=
    if ψ.val.testBit 0 then 0
    else if ψ.val.testBit 1 then 1
    else if ψ.val.testBit 2 then 2
    else if ψ.val.testBit 3 then 3
    else 4
  let qs : List Nat := ([0, 1, 2, 3, 4]).filter (fun j => j != p)
  let bs := [b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val]
  have hbij : ∀ i < 4, ∀ j < 4, (bs.getD j 0).testBit (qs.getD i 0) = (i == j) := fun i hi j hj =>
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hpart.2 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  have hbit : ∀ i < 4, x.val.testBit i = false := by
    intro i hi
    have hz := congrArg (fun n => n.testBit (qs.getD i 0)) hx0
    simp only [Nat.zero_testBit] at hz
    dsimp only [linMap4to5'] at hz
    simp only [Nat.testBit_xor] at hz
    have hite : ∀ (c : Bool) (v : Nat), (if c = true then v else 0).testBit (qs.getD i 0) =
        (c && v.testBit (qs.getD i 0)) := fun c v => by cases c <;> simp
    rw [hite, hite, hite, hite] at hz
    have e0 : b.1.val.testBit (qs.getD i 0) = (i == 0) := hbij i hi 0 (by decide)
    have e1 : b.2.1.val.testBit (qs.getD i 0) = (i == 1) := hbij i hi 1 (by decide)
    have e2 : b.2.2.1.val.testBit (qs.getD i 0) = (i == 2) := hbij i hi 2 (by decide)
    have e3 : b.2.2.2.val.testBit (qs.getD i 0) = (i == 3) := hbij i hi 3 (by decide)
    rw [e0, e1, e2, e3] at hz
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simpa using hz
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.zero_testBit]
  by_cases hi : i < 4
  · exact hbit i hi
  · exact testBit_eq_false_of_lt_pow (n := 4) (x := x.val) (i := i) x.isLt (by omega)

/-- Every nonzero vector `c ∈ F_2^5 \ {0}` lies in exactly `15` hyperplanes `ker(ψ)` (`ψ ≠ 0`),
    and every hyperplane `ker(ψ)` (`ψ ≠ 0`) has exact size `16`. -/
private theorem f2_5_hyperplane_incidences :
    ((List.finRange 32).all fun c =>
      if c.val == 0 then true
      else (((List.finRange 32).filter fun ψ => decide (ψ.val ≠ 0 ∧ parityDot 5 ψ.val c.val = false)).length == 15)) = true := by
  decide

private theorem f2_5_ker_card16 :
    ((List.finRange 32).all fun ψ =>
      if ψ.val == 0 then true
      else (((List.finRange 32).filter fun c => decide (parityDot 5 ψ.val c.val = false)).length == 16)) = true := by
  decide

/-- Double-counting swap for `sumN`. -/
private theorem sumN_swap' {α β : Type} (F : α → β → Nat) :
    ∀ (l1 : List α) (l2 : List β),
      sumN (fun x => sumN (fun y => F x y) l2) l1 =
      sumN (fun y => sumN (fun x => F x y) l1) l2
  | [], l2 => by
    have hz : sumN (fun _ : β => 0) l2 = 0 := by rw [sumN_const, Nat.mul_zero]
    simpa [sumN] using hz.symm
  | a :: as, l2 => by
    simp only [sumN, sumN_swap' F as l2]
    have hadd : ∀ (f g : β → Nat) (l : List β), sumN (fun y => f y + g y) l = sumN f l + sumN g l := by
      intro f g l; induction l with
      | nil => rfl
      | cons _ xs ih => simp only [sumN, ih]; omega
    exact (hadd (fun y => F a y) (fun y => sumN (fun x => F x y) as) l2).symm

private theorem sumN_ind_eq_len' {α : Type} (p : α → Bool) :
    ∀ l : List α, sumN (fun x => if p x then 1 else 0) l = (l.filter p).length
  | [] => rfl
  | x :: xs => by
    simp only [sumN, List.filter_cons]
    cases p x <;> simp [sumN_ind_eq_len' p xs] <;> omega

private theorem finRange32_zero_filter' :
    ((List.finRange 32).filter (fun c => !(decide (c.val ≠ 0)))) = [⟨0, by decide⟩] := by decide

private theorem finRange32_nz_len' :
    ((List.finRange 32).filter (fun c => decide (c.val ≠ 0))).length = 31 := by decide

private theorem finRange16_nz_len' :
    ((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).length = 15 := by decide

/-- **Projective Hyperplane Double-Counting Lemma on `F_2^5`**:
    In the heavy-fiber regime of `(Z/4Z)^5`, any set `H ⊆ F_2^5 \ {0}` of skew-hyperplane-dominated
    fibers satisfies `|H ∩ ker(ψ)| ≤ 11` for all 31 hyperplanes `ψ ≠ 0`, whence `15 |H| ≤ 341`,
    giving **`|H| ≤ 22`** (improving Hadamard's `|H| ≤ 25` by `3`)! -/
theorem heavy_hyperplane_f2_5_le_22 (H : Fin 32 → Bool) (hH0 : H ⟨0, by decide⟩ = false)
    (φ : Fin 32 → Fin 32)
    (hdiag : ∀ c : Fin 32, H c = true → parityDot 5 (φ c).val c.val = true)
    (hconf : ∀ c1 c2 : Fin 32, H c1 = true → H c2 = true → c1 ≠ c2 →
      ¬ (parityDot 5 (φ c1).val c2.val = true ∧ parityDot 5 (φ c2).val c1.val = true)) :
    subsetCard H ≤ 22 := by
  let nz32 := (List.finRange 32).filter (fun x => decide (x.val ≠ 0))
  -- For EVERY ψ ≠ 0, |H ∩ ker(ψ)| ≤ 11 by restricting along kerBasis5 ψ to heavy_hyperplane_f2_4_le_11
  have hker_le11 : ∀ ψ ∈ nz32,
      ((List.finRange 32).filter (fun c => H c && decide (parityDot 5 ψ.val c.val = false))).length ≤ 11 := by
    intro ψ hψ
    have hψnz : ψ.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp hψ).2
    let b := kerBasis5 ψ
    let L : Fin 16 → Fin 32 := linMap4to5' b.1 b.2.1 b.2.2.1 b.2.2.2
    let LT : Fin 32 → Fin 16 := linMap4to5T' b.1 b.2.1 b.2.2.1 b.2.2.2
    have hL_orth : ∀ x : Fin 16, parityDot 5 ψ.val (L x).val = false :=
      fun x => kerBasis5_orth' ψ hψnz x
    have hL_inj : ∀ x y : Fin 16, L x = L y → x = y :=
      linMap4to5'_inj_of_ker (fun x hx0 => kerBasis5_ker' ψ hψnz x hx0)
    have hL_zero : L ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext (by simp [L, linMap4to5'])
    -- Image of L is a permutation of ker(ψ)
    let kerL := (List.finRange 32).filter (fun c => decide (parityDot 5 ψ.val c.val = false))
    have hker_len : kerL.length = 16 := by
      have hchk := List.all_eq_true.mp f2_5_ker_card16 ψ (List.mem_finRange ψ)
      rw [beq_false_of_ne hψnz] at hchk
      exact beq_iff_eq.mp hchk
    have himg_sub : (List.finRange 16).map L ⊆ kerL := by
      intro c hc
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hL_orth x)⟩
    have himg_nd : ((List.finRange 16).map L).Nodup :=
      nodup_map_inj' hL_inj _ (List.nodup_finRange 16)
    have hker_nd : kerL.Nodup := nodup_filter' _ _ (List.nodup_finRange 32)
    have hker_perm : ((List.finRange 16).map L).Perm kerL := by
      rw [List.perm_ext_iff_of_nodup himg_nd hker_nd]
      intro c; constructor
      · exact fun hc => himg_sub hc
      · intro hc
        apply Classical.byContradiction; intro hnot
        have hsub2 : (List.finRange 16).map L ⊆ kerL.filter (fun z => decide (z ≠ c)) :=
          fun z hz => List.mem_filter.mpr ⟨himg_sub hz, decide_eq_true (fun h => hnot (h ▸ hz))⟩
        have hle := himg_nd.length_le_of_subset hsub2
        have hrem : (kerL.filter (fun z => decide (z ≠ c))).length + 1 = 16 := by
          have hsp := sumN_filter_split (fun _ => 1) (fun z => decide (z ≠ c)) kerL
          rw [sumN_const, sumN_const, sumN_const, hker_len, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
          have hp1 : (kerL.filter (fun z => !(decide (z ≠ c)))).Perm [c] :=
            (List.perm_ext_iff_of_nodup (nodup_filter' _ _ hker_nd)
              (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun z => by
              simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
              by_cases h : z = c
              · subst h; simp [hc]
              · simp [h]
          have h1 : (kerL.filter (fun z => !(decide (z ≠ c)))).length = 1 := by simpa using hp1.length_eq
          omega
        simp only [List.length_map, List.length_finRange] at hle; omega
    -- Restrict H to Fin 16 via L
    let H4 : Fin 16 → Bool := fun x => H (L x)
    have hH4_0 : H4 ⟨0, by decide⟩ = false := by dsimp only [H4]; rw [hL_zero]; exact hH0
    let φ4 : Fin 16 → Fin 16 := fun x => LT (φ (L x))
    have hH4_le11 : subsetCard H4 ≤ 11 := by
      apply heavy_hyperplane_f2_4_le_11 H4 hH4_0 φ4
      · intro x hx
        dsimp only [φ4, LT]; rw [linMap4to5'_adjoint]
        exact hdiag (L x) hx
      · intro x1 x2 hx1 hx2 hne ⟨h1, h2⟩
        dsimp only [φ4, LT] at h1 h2; rw [linMap4to5'_adjoint] at h1 h2
        exact hconf (L x1) (L x2) hx1 hx2 (fun heq => hne (hL_inj x1 x2 heq)) ⟨h1, h2⟩
    have hfilt_eq : ((List.finRange 32).filter (fun c => H c && decide (parityDot 5 ψ.val c.val = false))).Perm
        (kerL.filter H) :=
      (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange 32))
        (nodup_filter' _ _ hker_nd)).mpr fun c => by
        simp only [kerL, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    have hlen_eq : ((List.finRange 32).filter (fun c => H c && decide (parityDot 5 ψ.val c.val = false))).length =
        subsetCard H4 := by
      rw [hfilt_eq.length_eq, ← (hker_perm.filter H).length_eq, List.filter_map, List.length_map]
      rfl
    rw [hlen_eq]; exact hH4_le11
  -- Double count ∑_{ψ ∈ nz32} ∑_{c ∈ finRange 32} 1[H c ∧ ⟨ψ, c⟩ = 0]
  let ind : Fin 32 → Fin 32 → Nat := fun ψ c =>
    if H c && decide (parityDot 5 ψ.val c.val = false) then 1 else 0
  have hRHS_le : sumN (fun ψ => sumN (fun c => ind ψ c) (List.finRange 32)) nz32 ≤ 341 := by
    have hle := sumN_le (fun ψ => sumN (fun c => ind ψ c) (List.finRange 32)) (fun _ => 11) nz32
      (fun ψ hψ => by rw [sumN_ind_eq_len']; exact hker_le11 ψ hψ)
    rw [sumN_const, finRange32_nz_len'] at hle; exact hle
  have hLHS_eq : sumN (fun c => sumN (fun ψ => ind ψ c) nz32) (List.finRange 32) = 15 * subsetCard H := by
    have hpt : ∀ c ∈ List.finRange 32,
        sumN (fun ψ => ind ψ c) nz32 = if H c then 15 else 0 := by
      intro c _
      cases hHc : H c
      · have h0 : sumN (fun ψ => ind ψ c) nz32 = sumN (fun _ => 0) nz32 := by
          have hc : ∀ l : List (Fin 32), sumN (fun ψ => ind ψ c) l = sumN (fun _ => 0) l := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ih => simp [sumN, ind, hHc]
          exact hc nz32
        rw [h0, sumN_const, Nat.mul_zero]; rfl
      · have hcnz : c.val ≠ 0 := by
          intro h0; have hc0 : c = ⟨0, by decide⟩ := Fin.ext h0; rw [hc0, hH0] at hHc; cases hHc
        have hchk := List.all_eq_true.mp f2_5_hyperplane_incidences c (List.mem_finRange c)
        rw [beq_false_of_ne hcnz] at hchk
        have hlen15 : ((List.finRange 32).filter (fun ψ => decide (ψ.val ≠ 0 ∧ parityDot 5 ψ.val c.val = false))).length = 15 :=
          beq_iff_eq.mp hchk
        have hperm : (nz32.filter (fun ψ => H c && decide (parityDot 5 ψ.val c.val = false))).Perm
            ((List.finRange 32).filter (fun ψ => decide (ψ.val ≠ 0 ∧ parityDot 5 ψ.val c.val = false))) :=
          (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 32)))
            (nodup_filter' _ _ (List.nodup_finRange 32))).mpr fun ψ => by
            simp only [hHc, Bool.true_and, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        dsimp only [ind]
        rw [sumN_ind_eq_len', hperm.length_eq, hlen15]; rfl
    have hcongr : ∀ l : List (Fin 32), (∀ c ∈ l, sumN (fun ψ => ind ψ c) nz32 = if H c then 15 else 0) →
        sumN (fun c => sumN (fun ψ => ind ψ c) nz32) l = 15 * (l.filter H).length := by
      intro l; induction l with
      | nil => intro _; simp [sumN]
      | cons x xs ih =>
        intro h
        simp only [sumN, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), List.filter_cons]
        cases H x <;> simp <;> omega
    exact hcongr (List.finRange 32) hpt
  rw [sumN_swap'] at hRHS_le
  rw [hLHS_eq] at hRHS_le
  omega

/-- **Theorem 4A (`z4Pow5_heavy_card_le_474`)**:
    Every 4-AP-free `S ⊆ (Z/4Z)^5` with at least one heavy fiber (`|F_{c0}| ≥ 17`)
    satisfies `|S| ≤ 32 + 22 * 16 + 9 * 10 = 474` (improving Paper 11's `492` by `18`)! -/
theorem z4Pow5_heavy_card_le_474 {S : Fin (2 ^ 5 * 2 ^ 5) → Bool} (hfree : (Z4Pow 5).AP4Free S)
    {c0 : Fin 32} (hc0 : 17 ≤ subsetCard (sliceAt 5 S c0)) :
    subsetCard S ≤ 474 := by
  let e0 := z4Pack' 5 c0.val 0 c0.isLt (by decide)
  let T : Fin (2 ^ 5 * 2 ^ 5) → Bool := fun x => S ((Z4Pow 5).mul e0 x)
  have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
  rw [← hTcard]
  have hT0_heavy : 17 ≤ subsetCard (sliceAt 5 T ⟨0, by decide⟩) := by
    have hsame : sliceAt 5 T ⟨0, by decide⟩ = sliceAt 5 S c0 := by
      funext v; simp only [sliceAt_eq', T, e0]
      rw [z4Pow_mul_pack']; congr 1
      apply z4Pack'_ext
      · exact Nat.xor_zero _
      · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
    rw [hsame]; exact hc0
  have hTc_av : ∀ c : Fin 32, c.val ≠ 0 → avoidsDir 5 (sliceAt 5 T c) c = true := by
    intro c hc0'
    have hne0 : (⟨0, by decide⟩ : Fin 32) ≠ c := fun h => hc0' (congrArg Fin.val h).symm
    have hcr := ap4Free_avoids_cross hTfree hne0
    have hd_eq : (⟨0 ^^^ c.val, xor_lt32' (by decide) c.isLt⟩ : Fin 32) = c := Fin.ext (Nat.zero_xor c.val)
    rw [hd_eq] at hcr
    rcases hcr with h0 | hc
    · exfalso; have hb := card_le_half_of_avoids (sliceAt 5 T ⟨0, by decide⟩) c h0; omega
    · exact hc
  have hTc_le16 : ∀ c : Fin 32, c.val ≠ 0 → subsetCard (sliceAt 5 T c) ≤ 16 := by
    intro c hc0'; have hb := card_le_half_of_avoids (sliceAt 5 T c) c (hTc_av c hc0'); omega
  let H : Fin 32 → Bool := fun c => decide (c.val ≠ 0 ∧ 11 ≤ subsetCard (sliceAt 5 T c))
  have hH0 : H ⟨0, by decide⟩ = false := by simp [H]
  have hExPhi : ∀ c : Fin 32,
      ∃ φ : Fin 32, H c = true →
        ∀ d : Fin 32, avoidsDir 5 (sliceAt 5 T c) d = true → parityDot 5 φ.val d.val = true := by
    intro c
    by_cases hc : H c = true
    · obtain ⟨φ, _, hφ⟩ := clebsch_dichotomy_f2_5 (sliceAt 5 T c) (of_decide_eq_true hc).2
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨⟨0, by decide⟩, fun h => absurd h hc⟩
  let φFn : Fin 32 → Fin 32 := fun c => Classical.choose (hExPhi c)
  have hφSpec : ∀ c : Fin 32, H c = true →
      ∀ d : Fin 32, avoidsDir 5 (sliceAt 5 T c) d = true → parityDot 5 (φFn c).val d.val = true :=
    fun c => Classical.choose_spec (hExPhi c)
  have hH_le22 : subsetCard H ≤ 22 := by
    apply heavy_hyperplane_f2_5_le_22 H hH0 φFn
    · intro c hc; exact hφSpec c hc c (hTc_av c (of_decide_eq_true hc).1)
    · intro c1 c2 hc1 hc2 hne ⟨h1, h2⟩
      have hd1 := hφSpec c1 hc1 c1 (hTc_av c1 (of_decide_eq_true hc1).1)
      have hd2 := hφSpec c2 hc2 c2 (hTc_av c2 (of_decide_eq_true hc2).1)
      rcases ap4Free_avoids_cross hTfree hne with hav1 | hav2
      · have hdot := hφSpec c1 hc1 _ hav1
        rw [parityDot_xor_right, hd1, h1] at hdot; cases hdot
      · have hdot := hφSpec c2 hc2 _ hav2
        rw [parityDot_xor_right, h2, hd2] at hdot; cases hdot
  change subsetCard T ≤ 474
  rw [subsetCard_eq_sumN_slices 5 T]
  let nz := (List.finRange 32).filter (fun c => decide (c.val ≠ 0))
  have hsplit0 := sumN_filter_split (fun c => subsetCard (sliceAt 5 T c)) (fun c => decide (c.val ≠ 0)) (List.finRange 32)
  have hzero_sum : sumN (fun c => subsetCard (sliceAt 5 T c))
      ((List.finRange 32).filter (fun c => !(decide (c.val ≠ 0)))) ≤ 32 := by
    rw [finRange32_zero_filter']; simp only [sumN, Nat.add_zero]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hsplitH := sumN_filter_split (fun c => subsetCard (sliceAt 5 T c)) H nz
  have hH_perm : (nz.filter H).Perm ((List.finRange 32).filter H) :=
    (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 32)))
      (nodup_filter' _ _ (List.nodup_finRange 32))).mpr fun x => by
      simp only [H, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hH_sum : sumN (fun c => subsetCard (sliceAt 5 T c)) (nz.filter H) ≤ subsetCard H * 16 := by
    have hle := sumN_le (fun c => subsetCard (sliceAt 5 T c)) (fun _ => 16) (nz.filter H) (fun c hc =>
      hTc_le16 c (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hc).1).2))
    rw [sumN_const, hH_perm.length_eq] at hle; exact hle
  have hrem_len : (nz.filter (fun c => !(H c))).length = 31 - subsetCard H := by
    have hsp := sumN_filter_split (fun _ => 1) H nz
    rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one, hH_perm.length_eq] at hsp
    have hnz31 : nz.length = 31 := finRange32_nz_len'
    have h1 : nz.length = subsetCard H + (nz.filter (fun c => !(H c))).length := hsp
    omega
  have hrem_sum : sumN (fun c => subsetCard (sliceAt 5 T c)) (nz.filter (fun c => !(H c))) ≤ (31 - subsetCard H) * 10 := by
    have hle := sumN_le (fun c => subsetCard (sliceAt 5 T c)) (fun _ => 10) (nz.filter (fun c => !(H c))) (fun c hc => by
      have h1 := List.mem_filter.mp hc
      have hc0' : c.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
      apply Classical.byContradiction; intro hgt
      have ht : H c = true := decide_eq_true ⟨hc0', by omega⟩
      have hf := h1.2; rw [ht] at hf; cases hf)
    rw [sumN_const, hrem_len] at hle; exact hle
  change sumN (fun c => subsetCard (sliceAt 5 T c)) (List.finRange 32) ≤ 474
  rw [hsplit0, show (List.finRange 32).filter (fun c => decide (c.val ≠ 0)) = nz from rfl, hsplitH]
  have hcomb := Nat.add_le_add (Nat.add_le_add hH_sum hrem_sum) hzero_sum
  have h474 : subsetCard H * 16 + (31 - subsetCard H) * 10 + 32 ≤ 474 := by omega
  exact Nat.le_trans hcomb h474

private theorem z4Pow5_noHeavy_at0_le_488 (T : Fin (2 ^ 5 * 2 ^ 5) → Bool)
    (hTfree : (Z4Pow 5).AP4Free T)
    (hT_le16 : ∀ c : Fin 32, subsetCard (sliceAt 5 T c) ≤ 16)
    (hT0_ge11 : 11 ≤ subsetCard (sliceAt 5 T ⟨0, by decide⟩)) :
    subsetCard T ≤ 488 := by
  obtain ⟨φ0, hφ0_nz, hφ0_spec⟩ := clebsch_dichotomy_f2_5 (sliceAt 5 T ⟨0, by decide⟩) hT0_ge11
  let b := kerBasis5 φ0
  let L : Fin 16 → Fin 32 := linMap4to5' b.1 b.2.1 b.2.2.1 b.2.2.2
  let LT : Fin 32 → Fin 16 := linMap4to5T' b.1 b.2.1 b.2.2.1 b.2.2.2
  have hL_orth : ∀ x : Fin 16, parityDot 5 φ0.val (L x).val = false :=
    fun x => kerBasis5_orth' φ0 hφ0_nz x
  have hL_inj : ∀ x y : Fin 16, L x = L y → x = y :=
    linMap4to5'_inj_of_ker (fun x hx0 => kerBasis5_ker' φ0 hφ0_nz x hx0)
  have hL_zero : (L ⟨0, by decide⟩).val = 0 := by simp [L, linMap4to5']
  have hLx_av : ∀ x : Fin 16, x.val ≠ 0 → avoidsDir 5 (sliceAt 5 T (L x)) (L x) = true := by
    intro x hx0
    have hLnz : (L x).val ≠ 0 := by
      intro h0
      have heq : L x = L ⟨0, by decide⟩ := Fin.ext (by rw [h0, hL_zero])
      exact hx0 (congrArg Fin.val (hL_inj x ⟨0, by decide⟩ heq))
    have hne0 : (⟨0, by decide⟩ : Fin 32) ≠ L x := fun h => hLnz (congrArg Fin.val h).symm
    have hcr := ap4Free_avoids_cross hTfree hne0
    have hd_eq : (⟨0 ^^^ (L x).val, xor_lt32' (by decide) (L x).isLt⟩ : Fin 32) = L x := Fin.ext (Nat.zero_xor _)
    rw [hd_eq] at hcr
    rcases hcr with h0av | hLxav
    · exfalso; have h1 := hφ0_spec (L x) h0av; rw [hL_orth x] at h1; cases h1
    · exact hLxav
  let H4 : Fin 16 → Bool := fun x => decide (x.val ≠ 0 ∧ 11 ≤ subsetCard (sliceAt 5 T (L x)))
  have hH4_0 : H4 ⟨0, by decide⟩ = false := by simp [H4]
  have hExPhi4 : ∀ x : Fin 16,
      ∃ φ : Fin 32, H4 x = true →
        ∀ d : Fin 32, avoidsDir 5 (sliceAt 5 T (L x)) d = true → parityDot 5 φ.val d.val = true := by
    intro x
    by_cases hx : H4 x = true
    · obtain ⟨φ, _, hφ⟩ := clebsch_dichotomy_f2_5 (sliceAt 5 T (L x)) (of_decide_eq_true hx).2
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨⟨0, by decide⟩, fun h => absurd h hx⟩
  let φ5 : Fin 16 → Fin 32 := fun x => Classical.choose (hExPhi4 x)
  have hφ5Spec : ∀ x : Fin 16, H4 x = true →
      ∀ d : Fin 32, avoidsDir 5 (sliceAt 5 T (L x)) d = true → parityDot 5 (φ5 x).val d.val = true :=
    fun x => Classical.choose_spec (hExPhi4 x)
  let φ4 : Fin 16 → Fin 16 := fun x => LT (φ5 x)
  have hH4_le11 : subsetCard H4 ≤ 11 := by
    apply heavy_hyperplane_f2_4_le_11 H4 hH4_0 φ4
    · intro x hx
      dsimp only [φ4, LT]; rw [linMap4to5'_adjoint]
      exact hφ5Spec x hx (L x) (hLx_av x (of_decide_eq_true hx).1)
    · intro x1 x2 hx1 hx2 hne ⟨h1, h2⟩
      dsimp only [φ4, LT] at h1 h2; rw [linMap4to5'_adjoint] at h1 h2
      have hd1 := hφ5Spec x1 hx1 (L x1) (hLx_av x1 (of_decide_eq_true hx1).1)
      have hd2 := hφ5Spec x2 hx2 (L x2) (hLx_av x2 (of_decide_eq_true hx2).1)
      have hLne : L x1 ≠ L x2 := fun heq => hne (hL_inj x1 x2 heq)
      rcases ap4Free_avoids_cross hTfree hLne with hav1 | hav2
      · have hdot := hφ5Spec x1 hx1 _ hav1
        rw [parityDot_xor_right, hd1, h1] at hdot; cases hdot
      · have hdot := hφ5Spec x2 hx2 _ hav2
        rw [parityDot_xor_right, h2, hd2] at hdot; cases hdot
  let small4 := ((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).filter (fun x => !(H4 x))
  have hsmall4_len : 4 ≤ small4.length := by
    have hsp := sumN_filter_split (fun _ => 1) H4 ((List.finRange 16).filter (fun x => decide (x.val ≠ 0)))
    rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
    have hnz15 : ((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).length = 15 := finRange16_nz_len'
    have hH4p : (((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).filter H4).Perm ((List.finRange 16).filter H4) :=
      (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 16)))
        (nodup_filter' _ _ (List.nodup_finRange 16))).mpr fun x => by
        simp only [H4, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hlenH : (((List.finRange 16).filter (fun x => decide (x.val ≠ 0))).filter H4).length = subsetCard H4 :=
      hH4p.length_eq
    have h1 : 15 = subsetCard H4 + small4.length := by rw [← hnz15, ← hlenH]; exact hsp
    omega
  let small5 := small4.map L
  have hsmall5_nd : small5.Nodup :=
    nodup_map_inj' hL_inj small4 (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 16)))
  have hsmall5_le10 : ∀ c ∈ small5, subsetCard (sliceAt 5 T c) ≤ 10 := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have h1 := List.mem_filter.mp hx
    have hx0 : x.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
    apply Classical.byContradiction; intro hgt
    have ht : H4 x = true := decide_eq_true ⟨hx0, by omega⟩
    have hf := h1.2; rw [ht] at hf; cases hf
  rw [subsetCard_eq_sumN_slices 5 T]
  let inSmall : Fin 32 → Bool := fun c => small5.elem c
  change sumN (fun c => subsetCard (sliceAt 5 T c)) (List.finRange 32) ≤ 488
  rw [sumN_filter_split _ inSmall (List.finRange 32)]
  have hS_perm : ((List.finRange 32).filter inSmall).Perm small5 :=
    (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange 32)) hsmall5_nd).mpr fun c => by
      simp only [inSmall, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨List.mem_of_elem_eq_true, List.elem_eq_true_of_mem⟩
  have hS_sum : sumN (fun c => subsetCard (sliceAt 5 T c)) ((List.finRange 32).filter inSmall) ≤ small5.length * 10 := by
    rw [sumN_perm _ hS_perm]
    have hle := sumN_le (fun c => subsetCard (sliceAt 5 T c)) (fun _ => 10) small5 hsmall5_le10
    rw [sumN_const] at hle; exact hle
  have hR_len : ((List.finRange 32).filter (fun c => !(inSmall c))).length = 32 - small5.length := by
    have hsp := sumN_filter_split (fun _ => 1) inSmall (List.finRange 32)
    rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one, hS_perm.length_eq] at hsp
    omega
  have hR_sum : sumN (fun c => subsetCard (sliceAt 5 T c))
      ((List.finRange 32).filter (fun c => !(inSmall c))) ≤ (32 - small5.length) * 16 := by
    have hle := sumN_le (fun c => subsetCard (sliceAt 5 T c)) (fun _ => 16)
      ((List.finRange 32).filter (fun c => !(inSmall c))) (fun c _ => hT_le16 c)
    rw [sumN_const, hR_len] at hle; exact hle
  have hsmall5_len : small5.length = small4.length := List.length_map _
  have hsmall5_le32 : small5.length ≤ 32 := by
    have hle := hsmall5_nd.length_le_of_subset (l₂ := List.finRange 32) (fun _ _ => List.mem_finRange _)
    simpa using hle
  have htot := Nat.add_le_add hS_sum hR_sum
  have h488 : small5.length * 10 + (32 - small5.length) * 16 ≤ 488 := by omega
  exact Nat.le_trans htot h488

/-- **Theorem 4B (`upper_Z4Pow5_488`)**:
    `α_4((Z/4Z)^5) ≤ 488 < 512 = 4^5 / 2` (tightening Paper 11's `492`, with heavy-fiber
    branch `≤ 474` and non-heavy branch `≤ 488`)! -/
theorem upper_Z4Pow5_488 : (Z4Pow 5).UpperBound 488 := by
  intro S hfree
  by_cases hheavy : ∃ c0 : Fin 32, 17 ≤ subsetCard (sliceAt 5 S c0)
  · obtain ⟨c0, hc0⟩ := hheavy
    exact Nat.le_trans (z4Pow5_heavy_card_le_474 hfree hc0) (by decide)
  · have hall_le16 : ∀ c : Fin 32, subsetCard (sliceAt 5 S c) ≤ 16 := by
      intro c; apply Classical.byContradiction; intro hgt; exact hheavy ⟨c, by omega⟩
    by_cases hex11 : ∃ c0 : Fin 32, 11 ≤ subsetCard (sliceAt 5 S c0)
    · obtain ⟨c0, hc0⟩ := hex11
      let e0 := z4Pack' 5 c0.val 0 c0.isLt (by decide)
      let T : Fin (2 ^ 5 * 2 ^ 5) → Bool := fun x => S ((Z4Pow 5).mul e0 x)
      have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
      rw [← hTcard]
      have hT_le16 : ∀ c : Fin 32, subsetCard (sliceAt 5 T c) ≤ 16 := by
        intro c
        let shift : Nat := c0.val &&& c.val
        have hshift_lt : shift < 32 := Nat.lt_of_le_of_lt Nat.and_le_left c0.isLt
        let trS : Fin 32 → Fin 32 := fun v => ⟨v.val ^^^ shift, xor_lt32' v.isLt hshift_lt⟩
        have htr_inj : ∀ x y : Fin 32, trS x = trS y → x = y := fun x y h =>
          Fin.ext (by
            have hv : x.val ^^^ shift = y.val ^^^ shift := congrArg Fin.val h
            have := congrArg (fun t => t ^^^ shift) hv
            simp only [xor_invol_right'] at this; exact this)
        have htr_perm : ((List.finRange 32).map trS).Perm (List.finRange 32) := by
          have hnd := nodup_map_inj' htr_inj (List.finRange 32) (List.nodup_finRange 32)
          rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 32)]
          intro y; constructor
          · intro _; exact List.mem_finRange y
          · intro _
            refine List.mem_map.mpr ⟨⟨y.val ^^^ shift, xor_lt32' y.isLt hshift_lt⟩, List.mem_finRange _, ?_⟩
            exact Fin.ext (xor_invol_right' y.val shift)
        have hsame_card : subsetCard (sliceAt 5 T c) =
            subsetCard (sliceAt 5 S ⟨c0.val ^^^ c.val, xor_lt32' c0.isLt c.isLt⟩) := by
          have hp := (htr_perm.filter (sliceAt 5 S ⟨c0.val ^^^ c.val, xor_lt32' c0.isLt c.isLt⟩)).length_eq
          rw [List.filter_map, List.length_map] at hp
          have hcomp : ((sliceAt 5 S ⟨c0.val ^^^ c.val, xor_lt32' c0.isLt c.isLt⟩) ∘ trS) = sliceAt 5 T c := by
            funext v; simp only [Function.comp, trS, sliceAt_eq', T, e0]
            rw [z4Pow_mul_pack']; congr 1
            apply z4Pack'_ext
            · rfl
            · rw [Nat.zero_xor]
          rw [hcomp] at hp; exact hp
        rw [hsame_card]; exact hall_le16 _
      have hT0_ge11 : 11 ≤ subsetCard (sliceAt 5 T ⟨0, by decide⟩) := by
        have hsame : sliceAt 5 T ⟨0, by decide⟩ = sliceAt 5 S c0 := by
          funext v; simp only [sliceAt_eq', T, e0]
          rw [z4Pow_mul_pack']; congr 1
          apply z4Pack'_ext
          · exact Nat.xor_zero _
          · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
        rw [hsame]; exact hc0
      exact z4Pow5_noHeavy_at0_le_488 T hTfree hT_le16 hT0_ge11
    · rw [subsetCard_eq_sumN_slices 5 S]
      have hle := sumN_le (fun c => subsetCard (sliceAt 5 S c)) (fun _ => 10) (List.finRange (2 ^ 5))
        (fun c _ => by apply Classical.byContradiction; intro hgt; exact hex11 ⟨c, by omega⟩)
      rw [sumN_const, List.length_finRange] at hle; omega

/-! ## Section 5. World-Record 428-Element `(Z/4Z)^5` Witness & Folded 7-Cube `□_7` Bounds -/

/-- Exact affine-subspace fiber specification `(φ1, φ2, φ3, b1)` for our 428-element
    4-AP-free witness in `(Z/4Z)^5` (`23 × 16 + 6 × 8 + 3 × 4 = 428`). -/
def fiberSpec428 (c : Fin 32) : Nat × Nat × Nat × Bool :=
  match c.val with
  |  0 => (21,  0,  0, true)
  |  1 => ( 2, 24,  0, false)
  |  2 => ( 7, 25,  0, false)
  |  3 => (28,  0,  0, true)
  |  4 => (11,  0,  0, true)
  |  5 => (30,  0,  0, true)
  |  6 => (15,  0,  0, true)
  |  7 => (26,  0,  0, true)
  |  8 => (13,  0,  0, true)
  |  9 => ( 2,  4, 16, false)
  | 10 => ( 7,  8, 16, false)
  | 11 => (16,  0,  0, true)
  | 12 => ( 2,  0,  0, true)
  | 13 => ( 3,  0,  0, true)
  | 14 => ( 6,  0,  0, true)
  | 15 => ( 3,  4,  0, false)
  | 16 => ( 4,  0,  0, true)
  | 17 => ( 3,  4, 24, false)
  | 18 => ( 2,  0,  0, true)
  | 19 => ( 1,  0,  0, true)
  | 20 => (19,  0,  0, true)
  | 21 => (10,  0,  0, true)
  | 22 => (23,  0,  0, true)
  | 23 => (14,  0,  0, true)
  | 24 => (25,  0,  0, true)
  | 25 => ( 7, 18,  0, false)
  | 26 => ( 7,  8,  0, false)
  | 27 => ( 8,  0,  0, true)
  | 28 => ( 4, 27,  0, false)
  | 29 => (18,  0,  0, true)
  | 30 => (27,  0,  0, true)
  |  _ => (22,  0,  0, true)

/-- Explicit 428-element 4-AP-free subset of `(Z/4Z)^5`. -/
def z4Pow5Witness428 : Fin (2 ^ 5 * 2 ^ 5) → Bool := fun x =>
  let s := fiberSpec428 ⟨z4C' 5 x, z4C'_lt 5 x⟩
  let v := z4V' 5 x
  (parityDot 5 s.1 v == s.2.2.2) && !(parityDot 5 s.2.1 v) && !(parityDot 5 s.2.2.1 v)

private theorem fiberSpec428_cross_ok :
    ((List.finRange 32).all fun c1 => (List.finRange 32).all fun c2 =>
      decide (c1 ≠ c2 →
        let d := c1.val ^^^ c2.val
        let s1 := fiberSpec428 c1
        let s2 := fiberSpec428 c2
        parityDot 5 s1.1 d = true ∨ parityDot 5 s1.2.1 d = true ∨ parityDot 5 s1.2.2.1 d = true ∨
        parityDot 5 s2.1 d = true ∨ parityDot 5 s2.2.1 d = true ∨ parityDot 5 s2.2.2.1 d = true)) = true := by
  decide

private theorem fiberSpec428_card_428 :
    sumN (fun c => subsetCard (sliceAt 5 z4Pow5Witness428 c)) (List.finRange 32) = 428 := by
  decide

private theorem affine_fiber_no_pair (s : Nat × Nat × Nat × Bool) (v d : Nat)
    (hm1 : ((parityDot 5 s.1 v == s.2.2.2) && !(parityDot 5 s.2.1 v) && !(parityDot 5 s.2.2.1 v)) = true)
    (hm2 : ((parityDot 5 s.1 (v ^^^ d) == s.2.2.2) && !(parityDot 5 s.2.1 (v ^^^ d)) && !(parityDot 5 s.2.2.1 (v ^^^ d))) = true)
    (hdir : parityDot 5 s.1 d = true ∨ parityDot 5 s.2.1 d = true ∨ parityDot 5 s.2.2.1 d = true) :
    False := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, parityDot_xor_right] at hm1 hm2
  rcases hdir with h1 | h2 | h3
  · rw [h1, hm1.1.1] at hm2; cases s.2.2.2 <;> simp at hm2
  · rw [h2, hm1.1.2] at hm2; simp at hm2
  · rw [h3, hm1.2] at hm2; simp at hm2

/-- **Theorem 5A (`lower_Z4Pow5_428`)**:
    `(Z4Pow 5).LowerBound 428`, improving Paper 11's `386` by `+42` elements and narrowing
    `α_4((Z/4Z)^5)` to the certified window `[428, 488]`! -/
theorem lower_Z4Pow5_428 : (Z4Pow 5).LowerBound 428 := by
  refine ⟨z4Pow5Witness428, ?_, ?_⟩
  · intro ⟨a, g, m0, m1, m2, m3, _, d02, _, _, _, _⟩
    let c1 : Fin 32 := ⟨z4C' 5 a, z4C'_lt 5 a⟩
    let v1 : Fin 32 := ⟨z4V' 5 a, z4V'_lt 5 a⟩
    let cg : Fin 32 := ⟨z4C' 5 g, z4C'_lt 5 g⟩
    let vg : Fin 32 := ⟨z4V' 5 g, z4V'_lt 5 g⟩
    have ha_eta : a = z4Pack' 5 c1.val v1.val c1.isLt v1.isLt := (z4Pack'_eta 5 a).symm
    have hg_eta : g = z4Pack' 5 cg.val vg.val cg.isLt vg.isLt := (z4Pack'_eta 5 g).symm
    have hgg : (Z4Pow 5).mul g g = z4Pack' 5 0 cg.val (by decide) cg.isLt := by
      rw [hg_eta, z4Pow_mul_pack']
      apply z4Pack'_ext
      · exact xor_self' cg.val
      · rw [xor_self', Nat.zero_xor, Nat.and_self]
    by_cases hcg0 : cg.val = 0
    · apply d02
      rw [(Z4Pow 5).mul_assoc, hgg, ha_eta, z4Pow_mul_pack']
      apply z4Pack'_ext
      · rw [Nat.xor_zero]
      · rw [hcg0, Nat.xor_zero, Nat.and_zero, Nat.xor_zero]
    · let c2 : Fin 32 := ⟨c1.val ^^^ cg.val, xor_lt32' c1.isLt cg.isLt⟩
      have hc12 : c1 ≠ c2 := fun heq => hcg0 (by
        have hv : c1.val = c1.val ^^^ cg.val := congrArg Fin.val heq
        have h1 := congrArg (fun t => c1.val ^^^ t) hv
        simp only [← xor_assoc', xor_self', Nat.zero_xor] at h1
        exact h1.symm)
      have hxor12 : c1.val ^^^ c2.val = cg.val := by
        dsimp only [c2]; rw [← xor_assoc', xor_self', Nat.zero_xor]
      have hcross := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp fiberSpec428_cross_ok c1 (List.mem_finRange c1)) c2 (List.mem_finRange c2)) hc12
      rw [hxor12] at hcross
      have ht2 : (Z4Pow 5).mul ((Z4Pow 5).mul a g) g =
          z4Pack' 5 c1.val (v1.val ^^^ cg.val) c1.isLt (xor_lt32' v1.isLt cg.isLt) := by
        rw [(Z4Pow 5).mul_assoc, hgg, ha_eta, z4Pow_mul_pack']
        apply z4Pack'_ext
        · exact Nat.xor_zero _
        · rw [Nat.and_zero, Nat.xor_zero]
      let a1 := (Z4Pow 5).mul a g
      have ha1_c : z4C' 5 a1 = c2.val := by
        dsimp only [a1]; rw [ha_eta, hg_eta, z4Pow_mul_pack', z4C'_pack]
      have ht3 : (Z4Pow 5).mul ((Z4Pow 5).mul ((Z4Pow 5).mul a g) g) g =
          z4Pack' 5 c2.val (z4V' 5 a1 ^^^ cg.val) c2.isLt (xor_lt32' (z4V'_lt 5 a1) cg.isLt) := by
        change (Z4Pow 5).mul ((Z4Pow 5).mul a1 g) g = _
        rw [(Z4Pow 5).mul_assoc, hgg]
        have ha1_eta : a1 = z4Pack' 5 c2.val (z4V' 5 a1) c2.isLt (z4V'_lt 5 a1) :=
          (z4Pack'_eta 5 a1).symm.trans (z4Pack'_ext ha1_c rfl)
        calc (Z4Pow 5).mul a1 (z4Pack' 5 0 cg.val (by decide) cg.isLt)
            = (Z4Pow 5).mul (z4Pack' 5 c2.val (z4V' 5 a1) c2.isLt (z4V'_lt 5 a1))
                (z4Pack' 5 0 cg.val (by decide) cg.isLt) := by rw [← ha1_eta]
          _ = z4Pack' 5 (c2.val ^^^ 0) (z4V' 5 a1 ^^^ cg.val ^^^ (c2.val &&& 0)) _ _ := z4Pow_mul_pack' 5 _ _ _ _ _ _ _ _
          _ = z4Pack' 5 c2.val (z4V' 5 a1 ^^^ cg.val) c2.isLt (xor_lt32' (z4V'_lt 5 a1) cg.isLt) := by
                apply z4Pack'_ext
                · exact Nat.xor_zero _
                · rw [Nat.and_zero, Nat.xor_zero]
      have hcases : (parityDot 5 (fiberSpec428 c1).1 cg.val = true ∨
                     parityDot 5 (fiberSpec428 c1).2.1 cg.val = true ∨
                     parityDot 5 (fiberSpec428 c1).2.2.1 cg.val = true) ∨
                    (parityDot 5 (fiberSpec428 c2).1 cg.val = true ∨
                     parityDot 5 (fiberSpec428 c2).2.1 cg.val = true ∨
                     parityDot 5 (fiberSpec428 c2).2.2.1 cg.val = true) := by
        rcases hcross with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      rcases hcases with h1 | h2
      · rw [ht2] at m2
        dsimp only [z4Pow5Witness428] at m0 m2
        have hc1_eq : (⟨z4C' 5 (z4Pack' 5 c1.val (v1.val ^^^ cg.val) c1.isLt (xor_lt32' v1.isLt cg.isLt)),
            z4C'_lt 5 _⟩ : Fin 32) = c1 := Fin.ext (z4C'_pack 5 _ _ _ _)
        rw [hc1_eq, z4V'_pack] at m2
        exact affine_fiber_no_pair (fiberSpec428 c1) v1.val cg.val m0 m2 h1
      · rw [ht3] at m3
        dsimp only [z4Pow5Witness428] at m1 m3
        have h1eq : (⟨z4C' 5 a1, z4C'_lt 5 a1⟩ : Fin 32) = c2 := Fin.ext ha1_c
        rw [h1eq] at m1
        have hc2_eq : (⟨z4C' 5 (z4Pack' 5 c2.val (z4V' 5 a1 ^^^ cg.val) c2.isLt (xor_lt32' (z4V'_lt 5 a1) cg.isLt)),
            z4C'_lt 5 _⟩ : Fin 32) = c2 := Fin.ext (z4C'_pack 5 _ _ _ _)
        rw [hc2_eq, z4V'_pack] at m3
        exact affine_fiber_no_pair (fiberSpec428 c2) (z4V' 5 a1) cg.val m1 m3 h2
  · rw [subsetCard_eq_sumN_slices 5 z4Pow5Witness428]
    exact fiberSpec428_card_428

/-- Popcount on 6-bit integers (`F_2^6`). -/
def popcount6 (x : Nat) : Nat :=
  (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
  (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) +
  (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0)

/-- The 7 folded-cube generator directions of `□_7` in `F_2^6`. -/
def foldedCube7Gens : List (Fin 64) :=
  [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩,
   ⟨16, by decide⟩, ⟨32, by decide⟩, ⟨63, by decide⟩]

/-- Weight-`{0, 2, 5}` independent set of size `1 + 15 + 6 = 22` in the folded 7-cube `□_7`. -/
def foldedCube7Witness22 : Fin 64 → Bool := fun x =>
  let w := popcount6 x.val
  decide (w = 0 ∨ w = 2 ∨ w = 5)

private theorem foldedCube7_witness_ok :
    (foldedCube7Gens.all (fun d => avoidsDir 6 foldedCube7Witness22 d)) = true ∧
    subsetCard foldedCube7Witness22 = 22 := by
  constructor <;> decide

/-- **Theorem 5B (`foldedCube7_bounds`)**:
    The folded 7-cube `□_7` satisfies `22 ≤ α(□_7) ≤ 26`:
    - `foldedCube7Witness22` (`W_0 ∪ W_2 ∪ W_5`) has exact size `22` and avoids all 7 generators;
    - every subset `A ⊆ F_2^6` avoiding all 7 generators satisfies `|A| ≤ 26` by
      `walsh_hoffman_folded_cube` (`n = 6, r = 3`: `12 |A| ≤ 5 · 64 = 320 ⇒ |A| ≤ 26`). -/
theorem foldedCube7_bounds :
    ((∀ d ∈ foldedCube7Gens, avoidsDir 6 foldedCube7Witness22 d = true) ∧
     subsetCard foldedCube7Witness22 = 22) ∧
    (∀ A : Fin 64 → Bool,
      (∀ d ∈ foldedCube7Gens, avoidsDir 6 A d = true) → subsetCard A ≤ 26) := by
  refine ⟨⟨fun d hd => List.all_eq_true.mp foldedCube7_witness_ok.1 d hd,
           foldedCube7_witness_ok.2⟩, ?_⟩
  intro A hAv
  have hWH := walsh_hoffman_folded_cube 6 3 (by decide) A foldedCube7Gens (by decide) hAv (by decide)
  omega

end Z4WalshHoffmanCollapse
