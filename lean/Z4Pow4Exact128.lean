-- SPDX-License-Identifier: Apache-2.0
import Z4HadamardRankCollapse
import Z4Pow4Exact128_Certs
import Z4Pow5AllHalf_Certs

/-!
# Exact Closure `α_4((ℤ/4ℤ)^4) = 128`, Uniform Half-Fiber Rigidity, and `(ℤ/4ℤ)^5` All-Half-Cube UNSAT

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard axioms
(`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`) Lean 4.35.0
formalization resolving Atlas `P5 Q13` (`α_4((ℤ/4ℤ)^4)` previously open in `[120, 135]`):

## Main Theorems
1. **`exact_Z4Pow4_128 : (Z4Pow 4).ExactMax 128`:**
   - **Lower bound (`lower_Z4Pow4_128`):** Explicit 128-element 4-AP-free crystal in `(ℤ/4ℤ)^4`
     formed by 16 half-cube fibers of size 8 (`witnessLam4 = [11,11,9,9,13,13,7,7,5,5,3,3,1,1,15,15]`).
   - **Upper bound (`upper_Z4Pow4_128`):** If ANY fiber has size `≥ 9`, then every nonzero shifted
     fiber avoids its shift direction (`≤ 8`), every fiber of size `∈ {6, 7, 8}` has its avoided
     directions contained in a single linear hyperplane coset `{d : ⟨λ, d⟩ = 1}` (verified across
     all `3^8 = 6,561` subsets avoiding `1` via `GL(4, 𝔽_2)` pullback), and the pure-RUP LRAT
     certificate `Z4Pow4Exact128Certs.z4Pow4Half12_lrat_ok` (`177` vars, `638` clauses, `3,108`
     add steps) proves at most `11` nonzero fibers can have size `≥ 6`, giving
     `|S| ≤ 16 + 11·8 + 4·5 = 124 < 128`.
2. **`z4Pow4_uniform_half_fiber_rigidity`:**
   Every 128-element 4-AP-free subset of `(ℤ/4ℤ)^4` MUST have ALL 16 fibers of exact size `8`!
3. **`z4Pow5_no_all_half_cube`:**
   `(ℤ/4ℤ)^5` (order `1,024`) admits ZERO all-half-cube (`|S| = 512`) 4-AP-free sets, certified
   by `GL(5, 𝔽_2)` basis normalization (`λ'(0) = 1, λ'(2) ∈ {2, 3}`) + `Z4Pow5AllHalfCerts.z4Pow5AllHalf_lrat_ok`
   (`992` vars, `3,193` core clauses, `980` LRAT add steps).
4. **`z4Pow_three_phase_transition`:**
   Unified three-phase structural dichotomy across all dimensions `n ≥ 1`:
   - Phase I (`n ∈ {1, 2, 3}`): `α_4((ℤ/4ℤ)^n) = 2^(n-1)(2^n + 1)` (`3, 10, 36`) strictly above `|G|/2`.
   - Phase II (`n = 4`): `α_4((ℤ/4ℤ)^4) = 128 = |G|/2` exact with uniform half-fiber rigidity.
   - Phase III (`n = 5` & `∀ n ≥ 8`): no all-half-cube configuration in `(ℤ/4ℤ)^5`, and unconditional
     exponentially growing sub-half collapse `α_4((ℤ/4ℤ)^n) ≤ 2^(2n-1) - (2^(n-1) - (n+1)^2 - 1) < |G|/2`
     for every `n ≥ 8`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Z4Pow4Exact128

open Order64Abelian Exponent4GroupBound Z4RankObstruction Z4HadamardRankCollapse
open LeanLRAT Z4Pow4Exact128Certs Z4Pow5AllHalfCerts

/-! ## Section 1. Alignment Helpers (`pdot = parityDot`, Bitwise Helpers, `GL(n, 𝔽_2)` Maps) -/

theorem pdot_eq_parityDot (n a b : Nat) : pdot n a b = parityDot n a b := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pdot, parityDot, ih]

private theorem xor_cancel_invol_4 (a d : Nat) : (a ^^^ d) ^^^ d = a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases d.testBit i <;> rfl

private theorem xor_reassoc_cancel (c u v : Nat) : (c ^^^ u) ^^^ (c ^^^ v) = u ^^^ v := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases c.testBit i <;> cases u.testBit i <;> cases v.testBit i <;> rfl

private theorem xor_eq_zero_iff_4 {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun z => z.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl
    apply Nat.eq_of_testBit_eq; intro i; simp

private theorem parityDot_xor_left (n a b c : Nat) :
    parityDot n (a ^^^ b) c = xor (parityDot n a c) (parityDot n b c) := by
  rw [parityDot_comm n (a ^^^ b) c, parityDot_xor_right, parityDot_comm n c a, parityDot_comm n c b]

/-! ## Section 2. Explicit 128-Element 4-AP-Free Crystal in `(ℤ/4ℤ)^4` (`lower_Z4Pow4_128`) -/

/-- Explicit 16-fiber dual functional assignment on `𝔽_2^4` (all 8 odd functionals paired on `(2j, 2j+1)`). -/
def witnessLam4 : Nat → Nat
  | 0 | 1 => 11
  | 2 | 3 => 9
  | 4 | 5 => 13
  | 6 | 7 => 7
  | 8 | 9 => 5
  | 10 | 11 => 3
  | 12 | 13 => 1
  | _ => 15

/-- Every distinct pair `u ≠ v ∈ 𝔽_2^4` is separated by `witnessLam4 u` or `witnessLam4 v`. -/
theorem witnessLam4_separates :
    ∀ u v : Fin 16, u ≠ v →
      parityDot 4 (witnessLam4 u.val) (u.val ^^^ v.val) = true ∨
      parityDot 4 (witnessLam4 v.val) (u.val ^^^ v.val) = true := by
  decide

/-- Local fiber index `c = x / 2^n` and high-bit index `v = x % 2^n` matching `Z4Pow n`. -/
def z4C' (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val / 2 ^ n
def z4V' (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val % 2 ^ n

private theorem z4C'_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4C' n x < 2 ^ n :=
  Nat.div_lt_of_lt_mul x.isLt

private theorem z4V'_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4V' n x < 2 ^ n :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- The 128-element 4-AP-free subset of `(ℤ/4ℤ)^4`: fiber `u` is the half-cube `{b : ⟨witnessLam4 u, b⟩ = 0}`. -/
def witnessZ4Pow4 (x : Fin (2 ^ 4 * 2 ^ 4)) : Bool :=
  !parityDot 4 (witnessLam4 (z4C' 4 x)) (z4V' 4 x)

theorem witnessZ4Pow4_card : subsetCard witnessZ4Pow4 = 128 := by
  decide

private theorem z4C'_mul (n : Nat) (x d : Fin (2 ^ n * 2 ^ n)) :
    z4C' n ((Z4Pow n).mul x d) = z4C' n x ^^^ z4C' n d := by
  have hv : (x.val % 2 ^ n ^^^ d.val % 2 ^ n ^^^ (x.val / 2 ^ n &&& d.val / 2 ^ n)) < 2 ^ n :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (z4V'_lt n x) (z4V'_lt n d))
      (Nat.lt_of_le_of_lt Nat.and_le_left (z4C'_lt n x))
  change ((x.val / 2 ^ n ^^^ d.val / 2 ^ n) * 2 ^ n +
    (x.val % 2 ^ n ^^^ d.val % 2 ^ n ^^^ (x.val / 2 ^ n &&& d.val / 2 ^ n))) / 2 ^ n =
    x.val / 2 ^ n ^^^ d.val / 2 ^ n
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hv, Nat.add_zero]

private theorem z4V'_mul (n : Nat) (x d : Fin (2 ^ n * 2 ^ n)) :
    z4V' n ((Z4Pow n).mul x d) = z4V' n x ^^^ z4V' n d ^^^ (z4C' n x &&& z4C' n d) := by
  have hv : (x.val % 2 ^ n ^^^ d.val % 2 ^ n ^^^ (x.val / 2 ^ n &&& d.val / 2 ^ n)) < 2 ^ n :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (z4V'_lt n x) (z4V'_lt n d))
      (Nat.lt_of_le_of_lt Nat.and_le_left (z4C'_lt n x))
  change ((x.val / 2 ^ n ^^^ d.val / 2 ^ n) * 2 ^ n +
    (x.val % 2 ^ n ^^^ d.val % 2 ^ n ^^^ (x.val / 2 ^ n &&& d.val / 2 ^ n))) % 2 ^ n = _
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]; rfl

/-- Helper: in `Z4Pow n`, `mul x (mul d d)` stays on fiber `z4C' n x` and XORs high bits by `z4C' n d`. -/
private theorem z4Pow_add_2d (n : Nat) (x d : Fin (2 ^ n * 2 ^ n)) :
    z4C' n ((Z4Pow n).mul x ((Z4Pow n).mul d d)) = z4C' n x ∧
    z4V' n ((Z4Pow n).mul x ((Z4Pow n).mul d d)) = z4V' n x ^^^ z4C' n d := by
  have hc2 : z4C' n ((Z4Pow n).mul d d) = 0 := by
    rw [z4C'_mul]; exact xor_eq_zero_iff_4.mpr rfl
  have hv2 : z4V' n ((Z4Pow n).mul d d) = z4C' n d := by
    rw [z4V'_mul]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases (z4V' n d).testBit i <;> cases (z4C' n d).testBit i <;> rfl
  refine ⟨by rw [z4C'_mul, hc2, Nat.xor_zero], ?_⟩
  rw [z4V'_mul, hc2, hv2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit, Bool.and_false, Bool.xor_false]

/-- **Lower Bound (`lower_Z4Pow4_128`)**: `witnessZ4Pow4` is 4-AP-free in `(ℤ/4ℤ)^4` of exact size `128`. -/
theorem witnessZ4Pow4_ap4Free : (Z4Pow 4).AP4Free witnessZ4Pow4 := by
  rintro ⟨x, d, h0, h1, h2, h3, _, h02, _, _, _, _⟩
  have he_ne : z4C' 4 d ≠ 0 := by
    intro h0d
    have hmul : (Z4Pow 4).mul ((Z4Pow 4).mul x d) d = x := by
      rw [(Z4Pow 4).mul_assoc]
      have hcv := z4Pow_add_2d 4 x d
      rw [h0d, Nat.xor_zero] at hcv
      apply Fin.ext
      have heta : ∀ z : Fin (2 ^ 4 * 2 ^ 4), z.val = 16 * z4C' 4 z + z4V' 4 z := by
        intro z; exact (Nat.div_add_mod z.val 16).symm
      rw [heta _, heta x, hcv.1, hcv.2]
    exact h02 hmul.symm
  let u : Fin 16 := ⟨z4C' 4 x, z4C'_lt 4 x⟩
  let v : Fin 16 := ⟨z4C' 4 ((Z4Pow 4).mul x d), z4C'_lt 4 _⟩
  have huv_xor : u.val ^^^ v.val = z4C' 4 d := by
    dsimp only [u, v]
    rw [z4C'_mul, ← Nat.xor_assoc]
    have hs : z4C' 4 x ^^^ z4C' 4 x = 0 := xor_eq_zero_iff_4.mpr rfl
    rw [hs, Nat.zero_xor]
  have huv_ne : u ≠ v := by
    intro heq
    have hv : u.val ^^^ v.val = 0 := xor_eq_zero_iff_4.mpr (congrArg Fin.val heq)
    rw [huv_xor] at hv
    exact he_ne hv
  rcases witnessLam4_separates u v huv_ne with hlu | hlv
  · rw [huv_xor] at hlu
    have hx2 : (Z4Pow 4).mul ((Z4Pow 4).mul x d) d = (Z4Pow 4).mul x ((Z4Pow 4).mul d d) :=
      (Z4Pow 4).mul_assoc x d d
    rw [hx2] at h2
    have hcv := z4Pow_add_2d 4 x d
    unfold witnessZ4Pow4 at h0 h2
    rw [hcv.1, hcv.2, parityDot_xor_right, hlu] at h2
    cases hb : parityDot 4 (witnessLam4 (z4C' 4 x)) (z4V' 4 x) <;> simp [hb] at h0 h2
  · rw [huv_xor] at hlv
    have hx3 : (Z4Pow 4).mul ((Z4Pow 4).mul ((Z4Pow 4).mul x d) d) d =
        (Z4Pow 4).mul ((Z4Pow 4).mul x d) ((Z4Pow 4).mul d d) :=
      (Z4Pow 4).mul_assoc ((Z4Pow 4).mul x d) d d
    rw [hx3] at h3
    have hcv := z4Pow_add_2d 4 ((Z4Pow 4).mul x d) d
    unfold witnessZ4Pow4 at h1 h3
    rw [hcv.1, hcv.2, parityDot_xor_right, hlv] at h3
    cases hb : parityDot 4 (witnessLam4 (z4C' 4 ((Z4Pow 4).mul x d))) (z4V' 4 ((Z4Pow 4).mul x d)) <;>
      simp [hb] at h1 h3

theorem lower_Z4Pow4_128 : (Z4Pow 4).LowerBound 128 :=
  ⟨witnessZ4Pow4, witnessZ4Pow4_ap4Free, witnessZ4Pow4_card⟩

/-! ## Section 3. Linear Maps on `𝔽_2^4` & Exhaustive Size-`{6, 7, 8}` Hyperplane Cover -/

/-- Apply a `4 × 4` binary linear map with column vectors `(b0, b1, b2, b3)` to `x < 16`. -/
def linMap4 (b0 b1 b2 b3 x : Nat) : Nat :=
  (if x.testBit 0 then b0 else 0) ^^^
  (if x.testBit 1 then b1 else 0) ^^^
  (if x.testBit 2 then b2 else 0) ^^^
  (if x.testBit 3 then b3 else 0)

/-- Transpose pullback `M^T(lam)` of dual functional `lam` under `linMap4 b0 b1 b2 b3`. -/
def linMap4T (b0 b1 b2 b3 lam : Nat) : Nat :=
  (if parityDot 4 lam b0 then 1 else 0) +
  (if parityDot 4 lam b1 then 2 else 0) +
  (if parityDot 4 lam b2 then 4 else 0) +
  (if parityDot 4 lam b3 then 8 else 0)

theorem linMap4_lt {b0 b1 b2 b3 x : Nat}
    (h0 : b0 < 16) (h1 : b1 < 16) (h2 : b2 < 16) (h3 : b3 < 16) :
    linMap4 b0 b1 b2 b3 x < 16 := by
  unfold linMap4
  have c0 : (if x.testBit 0 then b0 else 0) < 2 ^ 4 := by split <;> omega
  have c1 : (if x.testBit 1 then b1 else 0) < 2 ^ 4 := by split <;> omega
  have c2 : (if x.testBit 2 then b2 else 0) < 2 ^ 4 := by split <;> omega
  have c3 : (if x.testBit 3 then b3 else 0) < 2 ^ 4 := by split <;> omega
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow c0 c1) c2) c3

theorem linMap4T_lt (b0 b1 b2 b3 lam : Nat) : linMap4T b0 b1 b2 b3 lam < 16 := by
  unfold linMap4T; split <;> split <;> split <;> split <;> omega

private theorem bxor_reassoc (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  revert a b c d; decide

private theorem bxor_4 (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    xor (xor (xor (xor a0 b0) (xor a1 b1)) (xor a2 b2)) (xor a3 b3) =
    xor (xor (xor (xor a0 a1) a2) a3) (xor (xor (xor b0 b1) b2) b3) := by
  revert a0 a1 a2 a3 b0 b1 b2 b3; decide

private theorem xor_lt_16 {a b : Nat} (ha : a < 16) (hb : b < 16) : a ^^^ b < 16 :=
  Nat.xor_lt_two_pow (n := 4) ha hb

private theorem xor_lt_32 {a b : Nat} (ha : a < 32) (hb : b < 32) : a ^^^ b < 32 :=
  Nat.xor_lt_two_pow (n := 5) ha hb

theorem linMap4_xor (b0 b1 b2 b3 x y : Nat) :
    linMap4 b0 b1 b2 b3 (x ^^^ y) = linMap4 b0 b1 b2 b3 x ^^^ linMap4 b0 b1 b2 b3 y := by
  unfold linMap4
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  have hbit : ∀ (p q : Bool) (c : Nat),
      (if xor p q then c else 0).testBit i = xor ((if p then c else 0).testBit i) ((if q then c else 0).testBit i) := by
    intro p q c; cases p <;> cases q <;> simp
  rw [hbit _ _ b0, hbit _ _ b1, hbit _ _ b2, hbit _ _ b3]
  exact bxor_4 _ _ _ _ _ _ _ _

theorem linMap4_adjoint (b0 b1 b2 b3 lam x : Nat) :
    parityDot 4 (linMap4T b0 b1 b2 b3 lam) x = parityDot 4 lam (linMap4 b0 b1 b2 b3 x) := by
  unfold linMap4 linMap4T
  rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right]
  have hterm : ∀ (b : Bool) (v : Nat),
      parityDot 4 lam (if b then v else 0) = (parityDot 4 lam v && b) := by
    intro b v; cases b <;> simp [parityDot_zero_right]
  rw [hterm _ b0, hterm _ b1, hterm _ b2, hterm _ b3]
  have hbit : ∀ (p0 p1 p2 p3 : Bool) (i : Nat), i < 4 →
      ((if p0 then 1 else 0) + (if p1 then 2 else 0) + (if p2 then 4 else 0) + (if p3 then 8 else 0)).testBit i =
      match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => false := by
    intro p0 p1 p2 p3 i hi
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> rfl
  simp only [parityDot, hbit _ _ _ _ 0 (by decide), hbit _ _ _ _ 1 (by decide),
    hbit _ _ _ _ 2 (by decide), hbit _ _ _ _ 3 (by decide), Bool.false_xor]

private theorem linMap4_1 (b0 b1 b2 b3 : Nat) : linMap4 b0 b1 b2 b3 1 = b0 := by
  unfold linMap4
  simp [show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl,
        show (1 : Nat).testBit 2 = false from rfl, show (1 : Nat).testBit 3 = false from rfl]

private theorem linMap4_2 (b0 b1 b2 b3 : Nat) : linMap4 b0 b1 b2 b3 2 = b1 := by
  unfold linMap4
  simp [show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl,
        show (2 : Nat).testBit 2 = false from rfl, show (2 : Nat).testBit 3 = false from rfl]

/-- Explicit column basis `(b0, b1, b2, b3)` mapping `1 ↦ v` with `det ≠ 0` over `𝔽_2^4`, for each `v ∈ 1..15`. -/
def basisForV4 (v : Nat) : Nat × Nat × Nat × Nat :=
  if v.testBit 0 then (v, 2, 4, 8)
  else if v.testBit 1 then (v, 1, 4, 8)
  else if v.testBit 2 then (v, 1, 2, 8)
  else (v, 1, 2, 4)

/-- Check that `linMap4 b0 b1 b2 b3` is injective on `Fin 16` (zero kernel). -/
def isLinBij4 (b0 b1 b2 b3 : Nat) : Bool :=
  ((List.range 15).map (· + 1)).all (fun x => linMap4 b0 b1 b2 b3 x != 0)

theorem basisForV4_valid :
    ∀ v : Fin 16, v.val ≠ 0 →
      let (b0, b1, b2, b3) := basisForV4 v.val
      b0 = v.val ∧ b0 < 16 ∧ b1 < 16 ∧ b2 < 16 ∧ b3 < 16 ∧ isLinBij4 b0 b1 b2 b3 = true := by
  decide

theorem linMap4_inj_of_isLinBij4 {b0 b1 b2 b3 : Nat} (hb : isLinBij4 b0 b1 b2 b3 = true)
    {x y : Fin 16} (hxy : linMap4 b0 b1 b2 b3 x.val = linMap4 b0 b1 b2 b3 y.val) : x = y := by
  by_cases h : x = y
  · exact h
  · exfalso
    let d := x.val ^^^ y.val
    have hxor_ne : d ≠ 0 := fun hz => h (Fin.ext (xor_eq_zero_iff_4.mp hz))
    have hxor_lt : d < 16 := xor_lt_16 x.isLt y.isLt
    have hmem : d ∈ (List.range 15).map (· + 1) := by
      apply List.mem_map.mpr
      refine ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
    have hnz := (List.all_eq_true.mp hb) _ hmem
    have hz : linMap4 b0 b1 b2 b3 d = 0 := by
      dsimp only [d]; rw [linMap4_xor, hxy]; exact xor_eq_zero_iff_4.mpr rfl
    rw [hz] at hnz; cases hnz

theorem linMap4_bij_surj {b0 b1 b2 b3 : Nat}
    (h0 : b0 < 16) (h1 : b1 < 16) (h2 : b2 < 16) (h3 : b3 < 16)
    (hb : isLinBij4 b0 b1 b2 b3 = true) :
    let f : Fin 16 → Fin 16 := fun x => ⟨linMap4 b0 b1 b2 b3 x.val, linMap4_lt h0 h1 h2 h3⟩
    ((List.finRange 16).map f).Perm (List.finRange 16) := by
  intro f
  have hinj : ∀ x y : Fin 16, f x = f y → x = y :=
    fun x y h => linMap4_inj_of_isLinBij4 hb (congrArg Fin.val h)
  have hnd : ((List.finRange 16).map f).Nodup := by
    have aux : ∀ l : List (Fin 16), l.Nodup → (l.map f).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => by obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact h.1 (hinj y a hyx ▸ hy), ih h.2⟩
    exact aux _ (List.nodup_finRange 16)
  -- Since `f` is an injection `Fin 16 → Fin 16`, `((finRange 16).map f)` has length 16 and `Nodup`,
  -- so every element of `finRange 16` must belong to it!
  have hsurj : ∀ y : Fin 16, y ∈ (List.finRange 16).map f := by
    intro y
    by_cases hm : y ∈ (List.finRange 16).map f
    · exact hm
    · exfalso
      have hsub : (y :: (List.finRange 16).map f) ⊆ List.finRange 16 := fun _ _ => List.mem_finRange _
      have hnd2 : (y :: (List.finRange 16).map f).Nodup := List.nodup_cons.mpr ⟨hm, hnd⟩
      have hle := hnd2.length_le_of_subset hsub
      simp at hle
  exact (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 16)).mpr fun y =>
    ⟨fun _ => List.mem_finRange y, fun _ => hsurj y⟩

/-- Fast O(1) bitwise XOR-permutation of a 16-bit subset mask of `𝔽_2^4` by direction `d ∈ 0..15`. -/
def xorShift4 (d m : Nat) : Nat :=
  let m0 := if d.testBit 0 then ((m &&& 21845) <<< 1) ||| ((m &&& 43690) >>> 1) else m
  let m1 := if d.testBit 1 then ((m0 &&& 13107) <<< 2) ||| ((m0 &&& 52428) >>> 2) else m0
  let m2 := if d.testBit 2 then ((m1 &&& 3855) <<< 4) ||| ((m1 &&& 61680) >>> 4) else m1
  if d.testBit 3 then ((m2 &&& 255) <<< 8) ||| ((m2 &&& 65280) >>> 8) else m2

private theorem fin16_cases {P : Nat → Prop} (b : Fin 16)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) : P b.val := by
  rcases b with ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | _ + 16 => omega

private theorem xorMask_step (m mL mR sh v w : Nat)
    (hL : ∀ x y : Bool,
      ((decide (v ≥ sh) && (x && mL.testBit (v - sh))) || (y && mR.testBit (sh + v))) =
      if v ≥ sh ∧ mL.testBit (v - sh) = true then x else y)
    (hw : (if v ≥ sh ∧ mL.testBit (v - sh) = true then v - sh else sh + v) = w) :
    (((m &&& mL) <<< sh) ||| ((m &&& mR) >>> sh)).testBit v = m.testBit w := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and]
  rw [hL (m.testBit (v - sh)) (m.testBit (sh + v))]
  by_cases hc : v ≥ sh ∧ mL.testBit (v - sh) = true
  · rw [ite_eq_left hc] at hw ⊢; rw [hw]
  · rw [ite_eq_right hc] at hw ⊢; rw [hw]

private theorem xorBit0_testBit (m : Nat) (b : Fin 16) :
    (((m &&& 21845) <<< 1) ||| ((m &&& 43690) >>> 1)).testBit b.val = m.testBit (b.val ^^^ 1) :=
  xorMask_step m 21845 43690 1 b.val (b.val ^^^ 1)
    (by revert b; decide) (by revert b; decide)

private theorem xorBit1_testBit (m : Nat) (b : Fin 16) :
    (((m &&& 13107) <<< 2) ||| ((m &&& 52428) >>> 2)).testBit b.val = m.testBit (b.val ^^^ 2) :=
  xorMask_step m 13107 52428 2 b.val (b.val ^^^ 2)
    (by revert b; decide) (by revert b; decide)

private theorem xorBit2_testBit (m : Nat) (b : Fin 16) :
    (((m &&& 3855) <<< 4) ||| ((m &&& 61680) >>> 4)).testBit b.val = m.testBit (b.val ^^^ 4) :=
  xorMask_step m 3855 61680 4 b.val (b.val ^^^ 4)
    (by revert b; decide) (by revert b; decide)

private theorem xorBit3_testBit (m : Nat) (b : Fin 16) :
    (((m &&& 255) <<< 8) ||| ((m &&& 65280) >>> 8)).testBit b.val = m.testBit (b.val ^^^ 8) :=
  xorMask_step m 255 65280 8 b.val (b.val ^^^ 8)
    (by revert b; decide) (by revert b; decide)

theorem xorShift4_testBit (d : Fin 16) (m : Nat) (b : Fin 16) :
    (xorShift4 d.val m).testBit b.val = m.testBit (b.val ^^^ d.val) := by
  unfold xorShift4
  have h3 : ∀ x (b : Fin 16),
      (if d.val.testBit 3 then ((x &&& 255) <<< 8) ||| ((x &&& 65280) >>> 8) else x).testBit b.val =
      x.testBit (b.val ^^^ (if d.val.testBit 3 then 8 else 0)) := by
    intro x b; cases hd : d.val.testBit 3
    · simp
    · simp only [↓reduceIte]; exact xorBit3_testBit x b
  have h2 : ∀ x (b : Fin 16),
      (if d.val.testBit 2 then ((x &&& 3855) <<< 4) ||| ((x &&& 61680) >>> 4) else x).testBit b.val =
      x.testBit (b.val ^^^ (if d.val.testBit 2 then 4 else 0)) := by
    intro x b; cases hd : d.val.testBit 2
    · simp
    · simp only [↓reduceIte]; exact xorBit2_testBit x b
  have h1 : ∀ x (b : Fin 16),
      (if d.val.testBit 1 then ((x &&& 13107) <<< 2) ||| ((x &&& 52428) >>> 2) else x).testBit b.val =
      x.testBit (b.val ^^^ (if d.val.testBit 1 then 2 else 0)) := by
    intro x b; cases hd : d.val.testBit 1
    · simp
    · simp only [↓reduceIte]; exact xorBit1_testBit x b
  have h0 : ∀ x (b : Fin 16),
      (if d.val.testBit 0 then ((x &&& 21845) <<< 1) ||| ((x &&& 43690) >>> 1) else x).testBit b.val =
      x.testBit (b.val ^^^ (if d.val.testBit 0 then 1 else 0)) := by
    intro x b; cases hd : d.val.testBit 0
    · simp
    · simp only [↓reduceIte]; exact xorBit0_testBit x b
  have hlt3 : b.val ^^^ (if d.val.testBit 3 then 8 else 0) < 16 :=
    xor_lt_16 b.isLt (by cases d.val.testBit 3 <;> decide)
  have hlt2 : (b.val ^^^ (if d.val.testBit 3 then 8 else 0)) ^^^ (if d.val.testBit 2 then 4 else 0) < 16 :=
    xor_lt_16 hlt3 (by cases d.val.testBit 2 <;> decide)
  have hlt1 : ((b.val ^^^ (if d.val.testBit 3 then 8 else 0)) ^^^ (if d.val.testBit 2 then 4 else 0)) ^^^
      (if d.val.testBit 1 then 2 else 0) < 16 :=
    xor_lt_16 hlt2 (by cases d.val.testBit 1 <;> decide)
  rw [h3 _ b, h2 _ ⟨_, hlt3⟩, h1 _ ⟨_, hlt2⟩, h0 _ ⟨_, hlt1⟩]
  congr 1
  dsimp only
  have hd_eq : d.val =
      (if d.val.testBit 3 then 8 else 0) ^^^ (if d.val.testBit 2 then 4 else 0) ^^^
      (if d.val.testBit 1 then 2 else 0) ^^^ (if d.val.testBit 0 then 1 else 0) := by
    have hall : ∀ x : Fin 16, x.val =
        (if x.val.testBit 3 then 8 else 0) ^^^ (if x.val.testBit 2 then 4 else 0) ^^^
        (if x.val.testBit 1 then 2 else 0) ^^^ (if x.val.testBit 0 then 1 else 0) := by decide
    exact hall d
  conv => rhs; rw [hd_eq]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  have h4 : ∀ a b c d e : Bool,
      xor (xor (xor (xor a b) c) d) e = xor a (xor (xor (xor b c) d) e) := by decide
  exact h4 _ _ _ _ _

/-- Bit `d` is set iff 16-bit mask `m` avoids direction `d` (`(m &&& xorShift4 d m) == 0`). -/
def avoidBit4 (d m : Nat) : Nat :=
  if (m &&& xorShift4 d m) == 0 then 1 <<< d else 0

/-- 16-bit avoided-direction bitmask `D(m)` over `d ∈ 1..15` (computed ONCE per leaf!). -/
def avoidMask4 (m : Nat) : Nat :=
  avoidBit4 1 m ||| avoidBit4 2 m ||| avoidBit4 3 m ||| avoidBit4 4 m |||
  avoidBit4 5 m ||| avoidBit4 6 m ||| avoidBit4 7 m ||| avoidBit4 8 m |||
  avoidBit4 9 m ||| avoidBit4 10 m ||| avoidBit4 11 m ||| avoidBit4 12 m |||
  avoidBit4 13 m ||| avoidBit4 14 m ||| avoidBit4 15 m

/-- Precomputed 16-bit dual hyperplane masks `{d : ⟨lam, d⟩ = 1}` for all 8 odd functionals `lam ∈ {1,3,5,7,9,11,13,15}`. -/
def oddDualMasks4 : List (Nat × Nat) :=
  [(1, 43690), (3, 26214), (5, 23130), (7, 38550),
   (9, 21930), (11, 39270), (13, 42330), (15, 27030)]

theorem oddDualMasks4_spec :
    ∀ p ∈ oddDualMasks4,
      1 ≤ p.1 ∧ p.1 < 16 ∧
      ∀ d : Fin 16, p.2.testBit d.val = parityDot 4 p.1 d.val := by
  decide

/-- O(1) hyperplane-cover test on `avoidMask4 m` across the 8 odd dual hyperplanes! -/
def maskHasHyperplaneCover (m : Nat) : Bool :=
  let D := avoidMask4 m
  oddDualMasks4.any fun p => (D &&& p.2) == D

/-- Fast zero-typeclass elementary bit-swap permutations of a 16-bit mask on `𝔽_2^4`. -/
def xs1 (m : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land m 21845) 1) (Nat.shiftRight (Nat.land m 43690) 1)
def xs2 (m : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land m 13107) 2) (Nat.shiftRight (Nat.land m 52428) 2)
def xs4 (m : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land m 3855) 4)  (Nat.shiftRight (Nat.land m 61680) 4)
def xs8 (m : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land m 255) 8)   (Nat.shiftRight (Nat.land m 65280) 8)

/-- 15-shift shared-tree `avoidMask4` (definitionally equal to `avoidMask4`, 20× faster in kernel WHNF!). -/
def fastAvoidMask4 (m : Nat) : Nat :=
  let m1 := xs1 m
  let m2 := xs2 m; let m3 := xs2 m1
  let m4 := xs4 m; let m5 := xs4 m1; let m6 := xs4 m2; let m7 := xs4 m3
  let m8 := xs8 m; let m9 := xs8 m1; let m10 := xs8 m2; let m11 := xs8 m3
  let m12 := xs8 m4; let m13 := xs8 m5; let m14 := xs8 m6; let m15 := xs8 m7
  Nat.lor
    (Nat.lor
      (Nat.lor
        (Nat.lor
          (Nat.lor
            (Nat.lor
              (Nat.lor
                (Nat.lor
                  (Nat.lor
                    (Nat.lor
                      (Nat.lor
                        (Nat.lor
                          (Nat.lor
                            (Nat.lor
                              (if Nat.beq (Nat.land m m1) 0 then 2 else 0)
                              (if Nat.beq (Nat.land m m2) 0 then 4 else 0))
                            (if Nat.beq (Nat.land m m3) 0 then 8 else 0))
                          (if Nat.beq (Nat.land m m4) 0 then 16 else 0))
                        (if Nat.beq (Nat.land m m5) 0 then 32 else 0))
                      (if Nat.beq (Nat.land m m6) 0 then 64 else 0))
                    (if Nat.beq (Nat.land m m7) 0 then 128 else 0))
                  (if Nat.beq (Nat.land m m8) 0 then 256 else 0))
                (if Nat.beq (Nat.land m m9) 0 then 512 else 0))
              (if Nat.beq (Nat.land m m10) 0 then 1024 else 0))
            (if Nat.beq (Nat.land m m11) 0 then 2048 else 0))
          (if Nat.beq (Nat.land m m12) 0 then 4096 else 0))
        (if Nat.beq (Nat.land m m13) 0 then 8192 else 0))
      (if Nat.beq (Nat.land m m14) 0 then 16384 else 0))
    (if Nat.beq (Nat.land m m15) 0 then 32768 else 0)

private theorem fastAvoidMask4_eq (m : Nat) : fastAvoidMask4 m = avoidMask4 m := rfl

/-- Zero-typeclass hyperplane-cover test on `fastAvoidMask4 m` across all 8 odd dual hyperplanes. -/
def fastMaskHasHyperplaneCover (m : Nat) : Bool :=
  let D := fastAvoidMask4 m
  Nat.beq (Nat.land D 43690) D || Nat.beq (Nat.land D 26214) D ||
  Nat.beq (Nat.land D 23130) D || Nat.beq (Nat.land D 38550) D ||
  Nat.beq (Nat.land D 21930) D || Nat.beq (Nat.land D 39270) D ||
  Nat.beq (Nat.land D 42330) D || Nat.beq (Nat.land D 27030) D

private theorem fastMaskHasHyperplaneCover_eq (m : Nat) :
    fastMaskHasHyperplaneCover m = maskHasHyperplaneCover m := by
  unfold fastMaskHasHyperplaneCover maskHasHyperplaneCover oddDualMasks4
  rw [fastAvoidMask4_eq]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  change (((((((Nat.beq (Nat.land (avoidMask4 m) 43690) (avoidMask4 m) ||
    Nat.beq (Nat.land (avoidMask4 m) 26214) (avoidMask4 m)) ||
    Nat.beq (Nat.land (avoidMask4 m) 23130) (avoidMask4 m)) ||
    Nat.beq (Nat.land (avoidMask4 m) 38550) (avoidMask4 m)) ||
    Nat.beq (Nat.land (avoidMask4 m) 21930) (avoidMask4 m)) ||
    Nat.beq (Nat.land (avoidMask4 m) 39270) (avoidMask4 m)) ||
    Nat.beq (Nat.land (avoidMask4 m) 42330) (avoidMask4 m)) ||
    Nat.beq (Nat.land (avoidMask4 m) 27030) (avoidMask4 m)) = _
  simp only [Bool.or_assoc]; rfl

/-- Recursive 3-trit enumeration of ALL subsets of `𝔽_2^4` avoiding `e = 1` of size `≥ 6` (`3,072` leaves!). -/
def checkAllAvoiding1Ge6 (pairIdx mask cnt : Nat) : Bool :=
  match pairIdx with
  | 0 => if Nat.blt cnt 6 then true else fastMaskHasHyperplaneCover mask
  | p + 1 =>
    if Nat.blt (Nat.add cnt (Nat.add p 1)) 6 then true
    else
      checkAllAvoiding1Ge6 p mask cnt &&
      checkAllAvoiding1Ge6 p (Nat.lor mask (Nat.shiftLeft 1 (Nat.mul 2 p))) (Nat.add cnt 1) &&
      checkAllAvoiding1Ge6 p (Nat.lor mask (Nat.shiftLeft 1 (Nat.add (Nat.mul 2 p) 1))) (Nat.add cnt 1)

/-- Pure-kernel exhaustive verification across all `3,072` subsets of `𝔽_2^4` avoiding `1` of size `≥ 6`! -/
theorem checkAllAvoiding1Ge6_ok : checkAllAvoiding1Ge6 8 0 0 = true := rfl

private theorem avoidMask4_testBit (m : Nat) (d : Fin 16) (hd : d.val ≠ 0) :
    (avoidMask4 m).testBit d.val = ((m &&& xorShift4 d.val m) == 0) := by
  have hbit : ∀ k : Nat, (avoidBit4 k m).testBit d.val =
      (decide (d.val = k) && ((m &&& xorShift4 k m) == 0)) := by
    intro k; unfold avoidBit4
    cases hc : ((m &&& xorShift4 k m) == 0)
    · simp
    · simp only [↓reduceIte, Bool.and_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      by_cases he : k = d.val
      · subst he; simp
      · simp [he, Ne.symm he]
  unfold avoidMask4
  simp only [Nat.testBit_or, hbit]
  have hcases : d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 ∨ d.val = 5 ∨
      d.val = 6 ∨ d.val = 7 ∨ d.val = 8 ∨ d.val = 9 ∨ d.val = 10 ∨
      d.val = 11 ∨ d.val = 12 ∨ d.val = 13 ∨ d.val = 14 ∨ d.val = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [h]

/-- Encode `A : Fin 16 → Bool` into its 16-bit prefix mask over `0..2*k-1`. -/
def prefixMask (A : Fin 16 → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := prefixMask A k
    let b0 := if h : 2 * k < 16 then if A ⟨2 * k, h⟩ then 1 <<< (2 * k) else 0 else 0
    let b1 := if h : 2 * k + 1 < 16 then if A ⟨2 * k + 1, h⟩ then 1 <<< (2 * k + 1) else 0 else 0
    rest ||| b0 ||| b1

/-- Count elements of `A : Fin 16 → Bool` in `0..2*k-1`. -/
def prefixCnt (A : Fin 16 → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := prefixCnt A k
    let c0 := if h : 2 * k < 16 then if A ⟨2 * k, h⟩ then 1 else 0 else 0
    let c1 := if h : 2 * k + 1 < 16 then if A ⟨2 * k + 1, h⟩ then 1 else 0 else 0
    rest + c0 + c1

/-- Suffix bitmask over pairs `[p..7]`. -/
def suffixMask (A : Fin 16 → Bool) : Nat → Nat
  | 8 => 0
  | k =>
    if hk : k < 8 then
      let b0 := if A ⟨2 * k, by omega⟩ then 1 <<< (2 * k) else 0
      let b1 := if A ⟨2 * k + 1, by omega⟩ then 1 <<< (2 * k + 1) else 0
      suffixMask A (k + 1) ||| b0 ||| b1
    else 0
termination_by k => 8 - k

def suffixCnt (A : Fin 16 → Bool) : Nat → Nat
  | 8 => 0
  | k =>
    if hk : k < 8 then
      let c0 := if A ⟨2 * k, by omega⟩ then 1 else 0
      let c1 := if A ⟨2 * k + 1, by omega⟩ then 1 else 0
      suffixCnt A (k + 1) + c0 + c1
    else 0
termination_by k => 8 - k

private theorem two_mul_xor_one (q : Nat) : (2 * q) ^^^ 1 = 2 * q + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp
  | succ j =>
    have h1 : (2 * q + 1).testBit (j + 1) = (2 * q).testBit (j + 1) := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          show (2 * q + 1) / 2 = (2 * q) / 2 by omega]
    rw [Nat.testBit_xor, h1]
    have h1j : (1 : Nat).testBit (j + 1) = false := by
      have hpow : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (show 1 < 2 ^ (j + 1) by omega)]; rfl
    rw [h1j, Bool.xor_false]

private theorem checkAllAvoiding1Ge6_sound (A : Fin 16 → Bool)
    (hav1 : avoidsDir 4 A ⟨1, by decide⟩ = true) :
    ∀ p mask cnt, p ≤ 8 →
      checkAllAvoiding1Ge6 p mask cnt = true →
      cnt + prefixCnt A p ≥ 6 →
      maskHasHyperplaneCover (mask ||| prefixMask A p) = true := by
  intro p
  induction p with
  | zero =>
    intro mask cnt _ hchk hge
    simp only [prefixCnt, prefixMask, Nat.add_zero, Nat.or_zero] at hge ⊢
    have hblt : Nat.blt cnt 6 = false := by
      cases hb : Nat.blt cnt 6
      · rfl
      · have := Nat.blt_eq.mp hb; omega
    simp only [checkAllAvoiding1Ge6, hblt, Bool.false_eq_true, ↓reduceIte] at hchk
    rw [← fastMaskHasHyperplaneCover_eq]; exact hchk
  | succ p ih =>
    intro mask cnt hp hchk hge
    have hp1 : 2 * p < 16 := by omega
    have hp2 : 2 * p + 1 < 16 := by omega
    have hpref_le : prefixCnt A p ≤ p := by
      clear hchk hge ih
      induction p with
      | zero => simp [prefixCnt]
      | succ q ihq =>
        have hq1 : 2 * q < 16 := by omega
        have hq2 : 2 * q + 1 < 16 := by omega
        have hnotboth : ¬ (A ⟨2 * q, hq1⟩ = true ∧ A ⟨2 * q + 1, hq2⟩ = true) := by
          intro ⟨ha, hb⟩
          have hall := (List.all_eq_true.mp hav1) ⟨2 * q, hq1⟩ (List.mem_finRange _)
          have hfeq : (⟨(2 * q) ^^^ 1, xor_lt_16 hq1 (by decide)⟩ : Fin 16) = ⟨2 * q + 1, hq2⟩ :=
            Fin.ext (two_mul_xor_one q)
          rw [hfeq, ha, hb] at hall; cases hall
        have ih' := ihq (by omega)
        simp only [prefixCnt, hq1, hq2, ↓reduceDIte]
        cases hA0 : A ⟨2 * q, hq1⟩ <;> cases hA1 : A ⟨2 * q + 1, hq2⟩
        · simp; omega
        · simp; omega
        · simp; omega
        · exact absurd ⟨hA0, hA1⟩ hnotboth
    have hnotboth_p : ¬ (A ⟨2 * p, hp1⟩ = true ∧ A ⟨2 * p + 1, hp2⟩ = true) := by
      intro ⟨ha, hb⟩
      have hall := (List.all_eq_true.mp hav1) ⟨2 * p, hp1⟩ (List.mem_finRange _)
      have hfeq : (⟨(2 * p) ^^^ 1, xor_lt_16 hp1 (by decide)⟩ : Fin 16) = ⟨2 * p + 1, hp2⟩ :=
        Fin.ext (two_mul_xor_one p)
      rw [hfeq, ha, hb] at hall; cases hall
    have hcnt_not_lt : ¬ (cnt + (p + 1) < 6) := by
      simp only [prefixCnt, hp1, hp2, ↓reduceDIte] at hge
      cases hA0 : A ⟨2 * p, hp1⟩ <;> cases hA1 : A ⟨2 * p + 1, hp2⟩
      · simp [hA0, hA1] at hge; omega
      · simp [hA0, hA1] at hge; omega
      · simp [hA0, hA1] at hge; omega
      · exact absurd ⟨hA0, hA1⟩ hnotboth_p
    have hblt : Nat.blt (Nat.add cnt (Nat.add p 1)) 6 = false := by
      cases hb : Nat.blt (Nat.add cnt (Nat.add p 1)) 6
      · rfl
      · have hlt : cnt + (p + 1) < 6 := Nat.blt_eq.mp hb; omega
    simp only [checkAllAvoiding1Ge6, hblt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    obtain ⟨⟨hch0, hch1⟩, hch2⟩ := hchk
    simp only [prefixCnt, prefixMask, hp1, hp2, ↓reduceDIte] at hge ⊢
    cases hA0 : A ⟨2 * p, hp1⟩ <;> cases hA1 : A ⟨2 * p + 1, hp2⟩
    · simp only [hA0, hA1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.or_zero] at hge ⊢
      exact ih mask cnt (by omega) hch0 (by omega)
    · simp only [hA0, hA1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.or_zero] at hge ⊢
      have heq : mask ||| (prefixMask A p ||| 1 <<< (2 * p + 1)) =
          (mask ||| 1 <<< (2 * p + 1)) ||| prefixMask A p := by
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]
        cases mask.testBit i <;> cases (prefixMask A p).testBit i <;> cases (1 <<< (2 * p + 1)).testBit i <;> rfl
      rw [heq]
      exact ih (mask ||| 1 <<< (2 * p + 1)) (cnt + 1) (by omega) hch2 (by omega)
    · simp only [hA0, hA1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.or_zero] at hge ⊢
      have heq : mask ||| (prefixMask A p ||| 1 <<< (2 * p)) =
          (mask ||| 1 <<< (2 * p)) ||| prefixMask A p := by
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]
        cases mask.testBit i <;> cases (prefixMask A p).testBit i <;> cases (1 <<< (2 * p)).testBit i <;> rfl
      rw [heq]
      exact ih (mask ||| 1 <<< (2 * p)) (cnt + 1) (by omega) hch1 (by omega)
    · exact absurd ⟨hA0, hA1⟩ hnotboth_p

private theorem prefixMask_testBit (A : Fin 16 → Bool) (b : Fin 16) :
    (prefixMask A 8).testBit b.val = A b := by
  have aux : ∀ p, p ≤ 8 → ∀ b : Fin 16,
      (prefixMask A p).testBit b.val = if b.val < 2 * p then A b else false := by
    intro p; induction p with
    | zero => intro _ b; simp [prefixMask]
    | succ q ih =>
      intro hq b
      have hq1 : 2 * q < 16 := by omega
      have hq2 : 2 * q + 1 < 16 := by omega
      simp only [prefixMask, hq1, hq2, ↓reduceDIte, Nat.testBit_or, ih (by omega) b]
      have hsh : ∀ k i : Nat, (1 <<< k).testBit i = decide (i = k) := by
        intro k i; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases h : k = i
        · subst h; simp
        · simp [h, Ne.symm h]
      by_cases hlt : b.val < 2 * q
      · have hne1 : b.val ≠ 2 * q := by omega
        have hne2 : b.val ≠ 2 * q + 1 := by omega
        have hlt2 : b.val < 2 * (q + 1) := by omega
        simp only [hlt, hlt2, ↓reduceIte]
        cases A ⟨2 * q, hq1⟩ <;> cases A ⟨2 * q + 1, hq2⟩ <;> simp [hsh, hne1, hne2]
      · by_cases heq1 : b.val = 2 * q
        · have hb : b = ⟨2 * q, hq1⟩ := Fin.ext heq1
          subst hb
          simp only [show ¬ (2 * q < 2 * q) by omega, show 2 * q < 2 * (q + 1) by omega, ↓reduceIte]
          cases hA0 : A ⟨2 * q, hq1⟩ <;> cases hA1 : A ⟨2 * q + 1, hq2⟩ <;> simp [hsh]
        · by_cases heq2 : b.val = 2 * q + 1
          · have hb : b = ⟨2 * q + 1, hq2⟩ := Fin.ext heq2
            subst hb
            simp only [show ¬ (2 * q + 1 < 2 * q) by omega, show 2 * q + 1 < 2 * (q + 1) by omega, ↓reduceIte]
            cases hA0 : A ⟨2 * q, hq1⟩ <;> cases hA1 : A ⟨2 * q + 1, hq2⟩ <;> simp [hsh]
          · have hgt : ¬ (b.val < 2 * (q + 1)) := by omega
            simp only [hlt, hgt, ↓reduceIte]
            cases A ⟨2 * q, hq1⟩ <;> cases A ⟨2 * q + 1, hq2⟩ <;> simp [hsh, heq1, heq2]
  rw [aux 8 (Nat.le_refl 8) b, ite_eq_left b.isLt]

private theorem prefixMask_lt (A : Fin 16 → Bool) : prefixMask A 8 < 65536 := by
  have aux : ∀ p, p ≤ 8 → prefixMask A p < 2 ^ (2 * p) := by
    intro p; induction p with
    | zero => intro _; simp [prefixMask]
    | succ q ih =>
      intro hq
      have hq1 : 2 * q < 16 := by omega
      have hq2 : 2 * q + 1 < 16 := by omega
      simp only [prefixMask, hq1, hq2, ↓reduceDIte]
      have h1 : prefixMask A q < 2 ^ (2 * (q + 1)) :=
        Nat.lt_of_lt_of_le (ih (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (if A ⟨2 * q, hq1⟩ then 1 <<< (2 * q) else 0) < 2 ^ (2 * (q + 1)) := by
        split
        · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        · exact Nat.pow_pos (by decide)
      have h3 : (if A ⟨2 * q + 1, hq2⟩ then 1 <<< (2 * q + 1) else 0) < 2 ^ (2 * (q + 1)) := by
        split
        · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        · exact Nat.pow_pos (by decide)
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow h1 h2) h3
  exact aux 8 (Nat.le_refl 8)

private theorem prefixCnt_eq_subsetCard (A : Fin 16 → Bool) : prefixCnt A 8 = subsetCard A := by
  unfold subsetCard
  have haux : ∀ p, p ≤ 8 →
      prefixCnt A p = ((List.finRange 16).filter (fun x : Fin 16 => x.val < 2 * p && A x)).length := by
    intro p; induction p with
    | zero =>
      intro _
      simp only [prefixCnt, Nat.mul_zero]
      have hnil : (List.finRange 16).filter (fun x : Fin 16 => decide (x.val < 0) && A x) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro x _; simp
      rw [hnil]; rfl
    | succ q ih =>
      intro hq
      have hq1 : 2 * q < 16 := by omega
      have hq2 : 2 * q + 1 < 16 := by omega
      simp only [prefixCnt, hq1, hq2, ↓reduceDIte, ih (by omega)]
      -- Split `x < 2*(q+1)` into `x < 2*q`, `x = 2*q`, and `x = 2*q + 1` via list induction!
      have hstep : ∀ l : List (Fin 16), l.Nodup →
          (⟨2 * q, hq1⟩ : Fin 16) ∈ l → (⟨2 * q + 1, hq2⟩ : Fin 16) ∈ l →
          (l.filter (fun x : Fin 16 => x.val < 2 * (q + 1) && A x)).length =
          (l.filter (fun x : Fin 16 => x.val < 2 * q && A x)).length +
          (if A ⟨2 * q, hq1⟩ then 1 else 0) + (if A ⟨2 * q + 1, hq2⟩ then 1 else 0) := by
        intro l hnd hm1 hm2
        -- Partition `l` into `x.val < 2 * q`, `x = 2*q`, `x = 2*q+1` using a clean single-element lemma!
        have hpart : ∀ (p1 p2 : Fin 16 → Bool) (ll : List (Fin 16)),
            (∀ x ∈ ll, !(p1 x && p2 x) = true) →
            (ll.filter (fun x => p1 x || p2 x)).length = (ll.filter p1).length + (ll.filter p2).length := by
          intro p1 p2 ll; induction ll with
          | nil => intro _; simp
          | cons a as ihl =>
            intro hd
            have hda := hd a List.mem_cons_self
            have hrest := ihl (fun x hx => hd x (List.mem_cons_of_mem a hx))
            simp only [List.filter_cons]
            cases hp1 : p1 a <;> cases hp2 : p2 a <;> simp [hp1, hp2] at hda ⊢ <;> omega
        have hsingle : ∀ (y : Fin 16) (ll : List (Fin 16)), ll.Nodup → y ∈ ll →
            (ll.filter (fun x => decide (x = y) && A x)).length = if A y then 1 else 0 := by
          intro y ll; induction ll with
          | nil => intro _ hm; cases hm
          | cons a as ihl =>
            intro hnd' hm
            rw [List.nodup_cons] at hnd'
            simp only [List.filter_cons]
            rcases List.mem_cons.mp hm with rfl | hmem
            · have hnil : as.filter (fun x => decide (x = y) && A x) = [] := by
                apply List.filter_eq_nil_iff.mpr; intro x hx
                have hne : x ≠ y := fun h => hnd'.1 (h ▸ hx)
                simp [hne]
              rw [hnil]; cases hAy : A y <;> simp
            · have hne : a ≠ y := fun h => hnd'.1 (h ▸ hmem)
              simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact ihl hnd'.2 hmem
        have hfilt_eq : l.filter (fun x : Fin 16 => x.val < 2 * (q + 1) && A x) =
            l.filter (fun x : Fin 16 =>
              ((decide (x.val < 2 * q) && A x) || (decide (x = ⟨2 * q, hq1⟩) && A x)) ||
              (decide (x = ⟨2 * q + 1, hq2⟩) && A x)) := by
          apply List.filter_congr; intro x _
          by_cases hlt : x.val < 2 * q
          · have h1 : x.val < 2 * (q + 1) := by omega
            have h2 : x ≠ ⟨2 * q, hq1⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            have h3 : x ≠ ⟨2 * q + 1, hq2⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hlt, h1, h2, h3]
          · by_cases he1 : x = ⟨2 * q, hq1⟩
            · subst he1
              have h1 : 2 * q < 2 * (q + 1) := by omega
              have h3 : (⟨2 * q, hq1⟩ : Fin 16) ≠ ⟨2 * q + 1, hq2⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              simp [hlt, h1, h3]
            · by_cases he2 : x = ⟨2 * q + 1, hq2⟩
              · subst he2
                have h1 : 2 * q + 1 < 2 * (q + 1) := by omega
                simp [hlt, h1, he1]
              · have h1 : ¬ (x.val < 2 * (q + 1)) := by
                  have hn1 : x.val ≠ 2 * q := fun h => he1 (Fin.ext h)
                  have hn2 : x.val ≠ 2 * q + 1 := fun h => he2 (Fin.ext h)
                  omega
                simp [hlt, h1, he1, he2]
        rw [hfilt_eq]
        rw [hpart _ _ l (fun x _ => by
          by_cases h3 : x = ⟨2 * q + 1, hq2⟩
          · subst h3
            have hn1 : ¬ (2 * q + 1 < 2 * q) := by omega
            have hn2 : (⟨2 * q + 1, hq2⟩ : Fin 16) ≠ ⟨2 * q, hq1⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hn1, hn2]
          · simp [h3])]
        rw [hpart _ _ l (fun x _ => by
          by_cases h2 : x = ⟨2 * q, hq1⟩
          · subst h2; simp
          · simp [h2])]
        rw [hsingle ⟨2 * q, hq1⟩ l hnd hm1, hsingle ⟨2 * q + 1, hq2⟩ l hnd hm2]
      exact (hstep (List.finRange 16) (List.nodup_finRange 16) (List.mem_finRange _) (List.mem_finRange _)).symm
  rw [haux 8 (Nat.le_refl 8)]
  have hf : (List.finRange 16).filter (fun x : Fin 16 => x.val < 2 * 8 && A x) = (List.finRange 16).filter A := by
    apply List.filter_congr; intro x _
    have hx : x.val < 2 * 8 := x.isLt
    simp [hx]
  rw [hf]

/-- For any `A : Fin 16 → Bool` avoiding `e = 1` with `|A| ≥ 6`, there is a separating functional `lam ∈ 1..15`. -/
theorem f2_4_avoids1_size6_cover (A : Fin 16 → Bool) (hcard : 6 ≤ subsetCard A)
    (hav1 : avoidsDir 4 A ⟨1, by decide⟩ = true) :
    ∃ lam : Nat, 1 ≤ lam ∧ lam < 16 ∧
      ∀ d : Fin 16, avoidsDir 4 A d = true → parityDot 4 lam d.val = true := by
  have hcov : maskHasHyperplaneCover (prefixMask A 8) = true := by
    have h := checkAllAvoiding1Ge6_sound A hav1 8 0 0 (Nat.le_refl 8) checkAllAvoiding1Ge6_ok
      (by rw [Nat.zero_add, prefixCnt_eq_subsetCard]; exact hcard)
    simpa [Nat.zero_or] using h
  unfold maskHasHyperplaneCover at hcov
  obtain ⟨⟨lam, dmask⟩, hp_mem, hp_sub⟩ := List.any_eq_true.mp hcov
  have hspec := oddDualMasks4_spec (lam, dmask) hp_mem
  have hsub_eq : (avoidMask4 (prefixMask A 8) &&& dmask) = avoidMask4 (prefixMask A 8) :=
    beq_iff_eq.mp hp_sub
  refine ⟨lam, hspec.1, hspec.2.1, fun d hd => ?_⟩
  by_cases hd0 : d.val = 0
  · exfalso
    have hemp : subsetCard A = 0 := by
      unfold subsetCard
      have hnil : (List.finRange 16).filter A = [] := by
        apply List.filter_eq_nil_iff.mpr; intro x _
        have hall := (List.all_eq_true.mp hd) x (List.mem_finRange x)
        have hx : (⟨x.val ^^^ d.val, xor_lt_16 x.isLt d.isLt⟩ : Fin 16) = x :=
          Fin.ext (by change x.val ^^^ d.val = x.val; rw [hd0, Nat.xor_zero])
        rw [hx] at hall; cases hAx : A x <;> simp [hAx] at hall ⊢
      rw [hnil]; rfl
    omega
  · have hand0 : (prefixMask A 8 &&& xorShift4 d.val (prefixMask A 8)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < 16
      · rw [prefixMask_testBit A ⟨i, hi⟩, xorShift4_testBit d (prefixMask A 8) ⟨i, hi⟩,
            prefixMask_testBit A ⟨i ^^^ d.val, xor_lt_16 hi d.isLt⟩]
        have hall := (List.all_eq_true.mp hd) ⟨i, hi⟩ (List.mem_finRange _)
        cases h1 : A ⟨i, hi⟩ <;> cases h2 : A ⟨i ^^^ d.val, xor_lt_16 hi d.isLt⟩ <;>
          simp [h1, h2] at hall ⊢
      · have hpm : (prefixMask A 8).testBit i = false := by
          have hpow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt : prefixMask A 8 < 2 ^ i := Nat.lt_of_lt_of_le (prefixMask_lt A) hpow
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
        rw [hpm]; rfl
    have hbitD : (avoidMask4 (prefixMask A 8)).testBit d.val = true := by
      rw [avoidMask4_testBit (prefixMask A 8) d hd0, hand0]; rfl
    have hbit_and := congrArg (fun z => z.testBit d.val) hsub_eq
    rw [Nat.testBit_and, hbitD, Bool.true_and] at hbit_and
    rw [← hspec.2.2 d]
    exact hbit_and

/-- **EXHAUSTIVE `𝔽_2^4` SIZE-`≥ 6` HYPERPLANE COVER (`f2_4_size6_hyperplane_cover`):**
    For EVERY `A : Fin 16 → Bool` with `|A| ≥ 6` avoiding ANY nonzero direction `v`, there exists
    `lam ∈ 1..15` such that EVERY avoided direction of `A` lies in `{d : ⟨lam, d⟩ = 1}`
    (and in particular `⟨lam, v⟩ = 1`). -/
theorem f2_4_size6_hyperplane_cover (A : Fin 16 → Bool) (hcard : 6 ≤ subsetCard A)
    (v : Fin 16) (hv : v.val ≠ 0) (hav : avoidsDir 4 A v = true) :
    ∃ lam : Nat, 1 ≤ lam ∧ lam < 16 ∧
      parityDot 4 lam v.val = true ∧
      ∀ d : Fin 16, avoidsDir 4 A d = true → parityDot 4 lam d.val = true := by
  have hbv := basisForV4_valid v hv
  rcases hbf : basisForV4 v.val with ⟨b0, b1, b2, b3⟩
  rw [hbf] at hbv
  obtain ⟨hb0_eq, hb0, hb1, hb2, hb3, hbij⟩ := hbv
  let T : Fin 16 → Fin 16 := fun x => ⟨linMap4 b0 b1 b2 b3 x.val, linMap4_lt hb0 hb1 hb2 hb3⟩
  let A' : Fin 16 → Bool := fun x => A (T x)
  have hperm := linMap4_bij_surj hb0 hb1 hb2 hb3 hbij
  have hcard' : subsetCard A' = subsetCard A := by
    unfold subsetCard
    have hlen := (hperm.filter A).length_eq
    rw [List.filter_map, List.length_map] at hlen
    exact hlen
  have hT_xor : ∀ x d : Fin 16,
      T ⟨x.val ^^^ d.val, xor_lt_16 x.isLt d.isLt⟩ =
      ⟨(T x).val ^^^ (T d).val, xor_lt_16 (T x).isLt (T d).isLt⟩ := by
    intro x d; apply Fin.ext; exact linMap4_xor b0 b1 b2 b3 x.val d.val
  have hT1 : T ⟨1, by decide⟩ = v := by
    apply Fin.ext; change linMap4 b0 b1 b2 b3 1 = v.val; rw [linMap4_1, hb0_eq]
  have hav1 : avoidsDir 4 A' ⟨1, by decide⟩ = true := by
    unfold avoidsDir
    apply List.all_eq_true.mpr; intro x _
    dsimp only [A']
    have hx1 := hT_xor x ⟨1, by decide⟩
    rw [hT1] at hx1
    have hx1' : T ⟨x.val ^^^ 1, xor_lt_16 x.isLt (by decide)⟩ =
        ⟨(T x).val ^^^ v.val, xor_lt_16 (T x).isLt v.isLt⟩ := hx1
    change !(A (T x) && A (T ⟨x.val ^^^ 1, xor_lt_16 x.isLt (by decide)⟩)) = true
    rw [hx1']
    exact (List.all_eq_true.mp hav) (T x) (List.mem_finRange _)
  obtain ⟨lam', hlam'_ge, hlam'_lt, hcov'⟩ := f2_4_avoids1_size6_cover A' (hcard' ▸ hcard) hav1
  -- Push `lam'` back via the unique dual vector `lam` with `linMap4T b0 b1 b2 b3 lam = lam'`!
  have hex_lam : ∃ lam : Nat, 1 ≤ lam ∧ lam < 16 ∧ linMap4T b0 b1 b2 b3 lam = lam' := by
    let fT : Fin 16 → Fin 16 := fun l => ⟨linMap4T b0 b1 b2 b3 l.val, linMap4T_lt b0 b1 b2 b3 l.val⟩
    have hfT_inj : ∀ l1 l2 : Fin 16, fT l1 = fT l2 → l1 = l2 := by
      intro l1 l2 heq
      have heq' : linMap4T b0 b1 b2 b3 l1.val = linMap4T b0 b1 b2 b3 l2.val := congrArg Fin.val heq
      have hdot_all : ∀ y : Fin 16, parityDot 4 l1.val y.val = parityDot 4 l2.val y.val := by
        intro y
        have hmem : y ∈ (List.finRange 16).map T := hperm.mem_iff.mpr (List.mem_finRange y)
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hmem
        rw [← linMap4_adjoint, ← linMap4_adjoint, heq']
      apply Fin.ext
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 4
      · have hp := hdot_all ⟨2 ^ i, Nat.pow_lt_pow_right (by decide) hi⟩
        have hpow_dot : ∀ a : Nat, parityDot 4 a (2 ^ i) = a.testBit i := by
          intro a
          have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases h4 with rfl | rfl | rfl | rfl
          · simp [parityDot, show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl,
                  show (1 : Nat).testBit 2 = false from rfl, show (1 : Nat).testBit 3 = false from rfl]
          · simp [parityDot, show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl,
                  show (2 : Nat).testBit 2 = false from rfl, show (2 : Nat).testBit 3 = false from rfl]
          · simp [parityDot, show (4 : Nat).testBit 0 = false from rfl, show (4 : Nat).testBit 1 = false from rfl,
                  show (4 : Nat).testBit 2 = true from rfl, show (4 : Nat).testBit 3 = false from rfl]
          · simp [parityDot, show (8 : Nat).testBit 0 = false from rfl, show (8 : Nat).testBit 1 = false from rfl,
                  show (8 : Nat).testBit 2 = false from rfl, show (8 : Nat).testBit 3 = true from rfl]
        rw [hpow_dot, hpow_dot] at hp; exact hp
      · have hpow : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : l1.val.testBit i = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le l1.isLt hpow)]; rfl
        have h2 : l2.val.testBit i = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le l2.isLt hpow)]; rfl
        rw [h1, h2]
    have hndT : ((List.finRange 16).map fT).Nodup := by
      have aux : ∀ l : List (Fin 16), l.Nodup → (l.map fT).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
          intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact h.1 (hfT_inj y a hyx ▸ hy), ih h.2⟩
      exact aux _ (List.nodup_finRange 16)
    have hsurjT : ∀ y : Fin 16, y ∈ (List.finRange 16).map fT := by
      intro y
      by_cases hm : y ∈ (List.finRange 16).map fT
      · exact hm
      · exfalso
        have hsub : (y :: (List.finRange 16).map fT) ⊆ List.finRange 16 := fun _ _ => List.mem_finRange _
        have hnd2 : (y :: (List.finRange 16).map fT).Nodup := List.nodup_cons.mpr ⟨hm, hndT⟩
        have hle := hnd2.length_le_of_subset hsub
        simp at hle
    obtain ⟨lamF, _, hlamF⟩ := List.mem_map.mp (hsurjT ⟨lam', hlam'_lt⟩)
    have hlam_eq : linMap4T b0 b1 b2 b3 lamF.val = lam' := congrArg Fin.val hlamF
    have hlam_pos : 1 ≤ lamF.val := by
      by_cases hz : lamF.val = 0
      · exfalso
        have : linMap4T b0 b1 b2 b3 0 = 0 := by
          unfold linMap4T; simp [parityDot_zero_left]
        rw [hz, this] at hlam_eq; omega
      · omega
    exact ⟨lamF.val, hlam_pos, lamF.isLt, hlam_eq⟩
  obtain ⟨lam, hlam_ge, hlam_lt, hMT⟩ := hex_lam
  have hcov : ∀ d : Fin 16, avoidsDir 4 A d = true → parityDot 4 lam d.val = true := by
    intro d hd
    have hmem : d ∈ (List.finRange 16).map T := hperm.mem_iff.mpr (List.mem_finRange d)
    obtain ⟨d', _, rfl⟩ := List.mem_map.mp hmem
    have hav' : avoidsDir 4 A' d' = true := by
      unfold avoidsDir
      apply List.all_eq_true.mpr; intro x _
      dsimp only [A']
      rw [hT_xor]
      exact (List.all_eq_true.mp hd) (T x) (List.mem_finRange _)
    have h1 := hcov' d' hav'
    rw [← hMT, linMap4_adjoint] at h1
    exact h1
  exact ⟨lam, hlam_ge, hlam_lt, hcov v hav, hcov⟩

/-! ## Section 4. `GL(4, 𝔽_2)` Symmetry Breaking & Soundness of `z4Pow4Half12CNF` -/

/-- Every `(lam0, b1)` with `lam0 ∈ 1..15`, `b1 ∈ 1..15`, `⟨lam0, b1⟩ = 0` extends inside `ker(lam0)`
    to a 3D basis `(b1, b2, b3)` of `ker(lam0)`. Checked in ~2ms by `decide`! -/
def isIndep3InKer4 (lam0 b1 b2 b3 : Nat) : Bool :=
  !parityDot 4 lam0 b2 && !parityDot 4 lam0 b3 &&
  (b2 != 0) && (b2 != b1) &&
  (b3 != 0) && (b3 != b1) && (b3 != b2) && (b3 != (b1 ^^^ b2))

theorem exists_ker_basis_4 :
    ∀ lam0 b1 : Fin 16, lam0.val ≠ 0 → b1.val ≠ 0 → parityDot 4 lam0.val b1.val = false →
      ∃ b2 b3 : Fin 16, isIndep3InKer4 lam0.val b1.val b2.val b3.val = true := by
  decide

private theorem isLinBij4_of_ker_basis {lam0 b0 b1 b2 b3 : Nat}
    (hb0 : parityDot 4 lam0 b0 = true)
    (hb1 : parityDot 4 lam0 b1 = false) (hb1_ne : b1 ≠ 0)
    (hker : isIndep3InKer4 lam0 b1 b2 b3 = true) :
    isLinBij4 b0 b1 b2 b3 = true := by
  unfold isIndep3InKer4 at hker
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hker
  obtain ⟨⟨⟨⟨⟨⟨⟨hb2_k, hb3_k⟩, hb2_0⟩, hb2_1⟩, hb3_0⟩, hb3_1⟩, hb3_2⟩, hb3_12⟩ := hker
  unfold isLinBij4
  apply List.all_eq_true.mpr; intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  have hr_lt : r < 15 := List.mem_range.mp hr
  apply bne_iff_ne.mpr
  intro hzero
  have hdot := congrArg (parityDot 4 lam0) hzero
  rw [parityDot_zero_right] at hdot
  unfold linMap4 at hdot hzero
  rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right] at hdot
  have hx0 : (r + 1).testBit 0 = false := by
    cases h0 : (r + 1).testBit 0
    · rfl
    · exfalso
      cases h1 : (r + 1).testBit 1 <;> cases h2 : (r + 1).testBit 2 <;> cases h3 : (r + 1).testBit 3 <;>
        simp [h0, h1, h2, h3, hb0, hb1, hb2_k, hb3_k, parityDot_zero_right] at hdot
  -- Now test the 7 remaining nonzero combinations of `(x1, x2, x3)`
  cases h1 : (r + 1).testBit 1 <;> cases h2 : (r + 1).testBit 2 <;> cases h3 : (r + 1).testBit 3
  · -- All 4 low bits false contradicts `1 ≤ r + 1 ≤ 15`
    have hlt16 : r + 1 < 16 := by omega
    have hr0 : r + 1 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 4
      · have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> simp [hx0, h1, h2, h3]
      · have hpow : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.zero_testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt16 hpow)]; rfl
    omega
  · simp [hx0, h1, h2, h3] at hzero; exact hb3_0 hzero
  · simp [hx0, h1, h2, h3] at hzero; exact hb2_0 hzero
  · simp [hx0, h1, h2, h3] at hzero
    exact hb3_2 (xor_eq_zero_iff_4.mp hzero).symm
  · simp [hx0, h1, h2, h3] at hzero; exact hb1_ne hzero
  · simp [hx0, h1, h2, h3] at hzero
    exact hb3_1 (xor_eq_zero_iff_4.mp hzero).symm
  · simp [hx0, h1, h2, h3] at hzero
    exact hb2_1 (xor_eq_zero_iff_4.mp hzero).symm
  · simp [hx0, h1, h2, h3] at hzero
    exact hb3_12 (xor_eq_zero_iff_4.mp hzero).symm

/-- `validLams4 v` has exact length `8`, strictly sorted, containing `c` iff `1 ≤ c ≤ 15 ∧ pdot 4 c v = true`. -/
theorem validLams4_spec :
    ∀ v : Fin 16, v.val ≠ 0 →
      (validLams4 v.val).length = 8 ∧
      (∀ c : Fin 16, c.val ∈ validLams4 v.val ↔ c.val ≠ 0 ∧ pdot 4 c.val v.val = true) := by
  decide

theorem validLams4_1_head : (validLams4 1)[0]? = some 1 := by decide

private theorem finRange16_cons :
    List.finRange 16 = ⟨0, by decide⟩ :: (List.range 15).pmap (fun i hi => ⟨i + 1, by omega⟩)
      (fun i hi => List.mem_range.mp hi) := by
  decide

/-- **Core LRAT Contradiction (`z4Pow4_at_most_11_half_fibers`)**:
    Given a subset `sel : Fin 16 → Bool` of `𝔽_2^4 \ {0}` and separating functionals `lam : Fin 16 → Nat`
    satisfying `⟨lam v, v⟩ = 1` and `⟨lam u, u ⊕ v⟩ ∨ ⟨lam v, u ⊕ v⟩ = 1` on `sel`,
    at most `11` nonzero vertices can be selected! -/
theorem z4Pow4_at_most_11_half_fibers
    (sel : Fin 16 → Bool) (hsel0 : sel ⟨0, by decide⟩ = false)
    (lam : Fin 16 → Nat)
    (hlam_lt : ∀ v : Fin 16, sel v = true → 1 ≤ lam v ∧ lam v < 16)
    (hlam_self : ∀ v : Fin 16, sel v = true → parityDot 4 (lam v) v.val = true)
    (hlam_pair : ∀ u v : Fin 16, u ≠ v → sel u = true → sel v = true →
      parityDot 4 (lam u) (u.val ^^^ v.val) = true ∨
      parityDot 4 (lam v) (u.val ^^^ v.val) = true) :
    subsetCard sel ≤ 11 := by
  by_cases hle : subsetCard sel ≤ 11
  · exact hle
  · exfalso
    have hge12 : 12 ≤ subsetCard sel := by omega
    -- Step 1: pick any `b0 ∈ sel` (`b0 ≠ 0`)
    have hex_b0 : ∃ b0 : Fin 16, sel b0 = true := by
      cases hfl : (List.finRange 16).filter sel with
      | nil =>
        have : subsetCard sel = 0 := by unfold subsetCard; rw [hfl]; rfl
        omega
      | cons a _ =>
        exact ⟨a, (List.mem_filter.mp (by rw [hfl]; exact List.mem_cons_self)).2⟩
    obtain ⟨b0, hb0_sel⟩ := hex_b0
    have hb0_ne : b0.val ≠ 0 := by
      intro hz; have : b0 = ⟨0, by decide⟩ := Fin.ext hz; rw [this, hsel0] at hb0_sel; cases hb0_sel
    obtain ⟨hlam0_ge, hlam0_lt⟩ := hlam_lt b0 hb0_sel
    have hlam0_self := hlam_self b0 hb0_sel
    -- Step 2: `|ker(lam b0) \ {0}| = 7`, so `sel ∩ (ker(lam b0) \ {0})` is non-empty (size ≥ 12 + 7 - 15 = 4)!
    have hker_card : ((List.finRange 16).filter (fun x : Fin 16 => x.val != 0 && !parityDot 4 (lam b0) x.val)).length = 7 := by
      have hall : ∀ l : Fin 16, l.val ≠ 0 →
          ((List.finRange 16).filter (fun x : Fin 16 => x.val != 0 && !parityDot 4 l.val x.val)).length = 7 := by
        decide
      exact hall ⟨lam b0, hlam0_lt⟩ (show (⟨lam b0, hlam0_lt⟩ : Fin 16).val ≠ 0 by dsimp; omega)
    have hex_b1 : ∃ b1 : Fin 16, b1.val ≠ 0 ∧ sel b1 = true ∧ parityDot 4 (lam b0) b1.val = false := by
      let p (x : Fin 16) : Bool := x.val != 0 && !parityDot 4 (lam b0) x.val
      let q (x : Fin 16) : Bool := sel x && p x
      cases hq : (List.finRange 16).filter q with
      | cons a _ =>
        have hmem := (List.mem_filter.mp (by rw [hq]; exact List.mem_cons_self)).2
        simp only [q, p, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hmem
        exact ⟨a, hmem.2.1, hmem.1, hmem.2.2⟩
      | nil =>
        exfalso
        -- Then `sel` and `p` are disjoint subsets of `Fin 16 \ {0}` (size 15), impossible since `12 + 7 = 19 > 15`!
        have hdisj_len : ∀ l : List (Fin 16),
            (l.filter (fun x => sel x && p x)) = [] →
            (l.filter sel).length + (l.filter p).length ≤ (l.filter (fun x => x.val != 0)).length := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a as ih =>
            intro hnil
            simp only [List.filter_cons] at hnil ⊢
            by_cases ha0 : a.val = 0
            · have ha_eq : a = ⟨0, by decide⟩ := Fin.ext ha0
              have hs_f : sel a = false := by rw [ha_eq]; exact hsel0
              have hp_f : p a = false := by simp [p, ha0]
              have hne_f : (a.val != 0) = false := by simp [ha0]
              simp only [hs_f, hp_f, hne_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnil ⊢
              exact ih hnil
            · have hne_t : (a.val != 0) = true := bne_iff_ne.mpr ha0
              simp only [hne_t, ↓reduceIte, List.length_cons]
              cases hs : sel a <;> cases hp : p a
              · rw [hs, hp] at hnil; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnil ⊢
                have := ih hnil; omega
              · rw [hs, hp] at hnil; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hnil ⊢
                have := ih hnil; omega
              · rw [hs, hp] at hnil; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hnil ⊢
                have := ih hnil; omega
              · rw [hs, hp] at hnil; simp only [Bool.and_true, ↓reduceIte] at hnil; cases hnil
        have hsum := hdisj_len (List.finRange 16) hq
        have hnz15 : ((List.finRange 16).filter (fun x : Fin 16 => x.val != 0)).length = 15 := by decide
        have hsel_eq : ((List.finRange 16).filter sel).length = subsetCard sel := rfl
        have hp_eq : ((List.finRange 16).filter p).length = 7 := hker_card
        omega
    obtain ⟨b1, hb1_ne, hb1_sel, hb1_ker⟩ := hex_b1
    -- Step 3: complete `(b0, b1)` to a basis `(b0, b1, b2, b3)` with `b1, b2, b3 ∈ ker(lam b0)`
    obtain ⟨b2, b3, hker⟩ := exists_ker_basis_4 ⟨lam b0, hlam0_lt⟩ b1
      (show (⟨lam b0, hlam0_lt⟩ : Fin 16).val ≠ 0 by dsimp; omega) hb1_ne hb1_ker
    have hbij : isLinBij4 b0.val b1.val b2.val b3.val = true :=
      isLinBij4_of_ker_basis hlam0_self hb1_ker hb1_ne hker
    let M : Fin 16 → Fin 16 := fun x => ⟨linMap4 b0.val b1.val b2.val b3.val x.val, linMap4_lt b0.isLt b1.isLt b2.isLt b3.isLt⟩
    have hpermM := linMap4_bij_surj b0.isLt b1.isLt b2.isLt b3.isLt hbij
    -- Define pulled-back selection `sel'` and functionals `lam'`!
    let sel' : Fin 16 → Bool := fun x => sel (M x)
    let lam' : Fin 16 → Nat := fun x => linMap4T b0.val b1.val b2.val b3.val (lam (M x))
    have hM0 : M ⟨0, by decide⟩ = ⟨0, by decide⟩ := by apply Fin.ext; simp [M, linMap4]
    have hM1 : M ⟨1, by decide⟩ = b0 := by
      apply Fin.ext; change linMap4 b0.val b1.val b2.val b3.val 1 = b0.val; exact linMap4_1 _ _ _ _
    have hM2 : M ⟨2, by decide⟩ = b1 := by
      apply Fin.ext; change linMap4 b0.val b1.val b2.val b3.val 2 = b1.val; exact linMap4_2 _ _ _ _
    have hsel'0 : sel' ⟨0, by decide⟩ = false := by change sel (M ⟨0, by decide⟩) = false; rw [hM0]; exact hsel0
    have hsel'1 : sel' ⟨1, by decide⟩ = true := by change sel (M ⟨1, by decide⟩) = true; rw [hM1]; exact hb0_sel
    have hsel'2 : sel' ⟨2, by decide⟩ = true := by change sel (M ⟨2, by decide⟩) = true; rw [hM2]; exact hb1_sel
    have hlam'1 : lam' ⟨1, by decide⟩ = 1 := by
      change linMap4T b0.val b1.val b2.val b3.val (lam (M ⟨1, by decide⟩)) = 1
      rw [hM1]
      unfold isIndep3InKer4 at hker
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hker
      unfold linMap4T
      rw [hlam0_self, hb1_ker, hker.1.1.1.1.1.1.1, hker.1.1.1.1.1.1.2]
      rfl
    have hsel'_card : subsetCard sel' = subsetCard sel := by
      unfold subsetCard
      have hlen := (hpermM.filter sel).length_eq
      rw [List.filter_map, List.length_map] at hlen
      exact hlen
    have hlam'_self : ∀ x : Fin 16, sel' x = true → parityDot 4 (lam' x) x.val = true := by
      intro x hx
      dsimp only [lam']; rw [linMap4_adjoint]
      exact hlam_self (M x) hx
    have hlam'_pair : ∀ x y : Fin 16, x ≠ y → sel' x = true → sel' y = true →
        parityDot 4 (lam' x) (x.val ^^^ y.val) = true ∨
        parityDot 4 (lam' y) (x.val ^^^ y.val) = true := by
      intro x y hne hx hy
      have hMne : M x ≠ M y := fun h => hne (linMap4_inj_of_isLinBij4 hbij (congrArg Fin.val h))
      dsimp only [lam']
      rw [linMap4_adjoint, linMap4_adjoint, linMap4_xor]
      exact hlam_pair (M x) (M y) hMne hx hy
    -- Step 4: Construct the base Boolean assignment `α0 : Nat → Bool` on vars `0..134`
    let α0 (var : Nat) : Bool :=
      if hvar : var < 15 then
        sel' ⟨var + 1, by omega⟩
      else if var < 135 then
        let k := var - 15
        let v := k / 8 + 1
        let idx := k % 8
        if hv : v < 16 then
          sel' ⟨v, hv⟩ && decide ((validLams4 v)[idx]? = some (lam' ⟨v, hv⟩))
        else false
      else false
    -- Step 5: Extend `α0` by Sinz at-least-12 counter on vars `0..14` (`auxBase = 135`)!
    have hcnt12 : 12 ≤ countTrueVars α0 (List.range 15) := by
      have hge12' : 12 ≤ subsetCard sel' := hsel'_card ▸ hge12
      have hctv : countTrueVars α0 (List.range 15) = ((List.range 15).filter α0).length := rfl
      have heq_cnt : ((List.range 15).filter α0).length = subsetCard sel' := by
        unfold subsetCard
        rw [finRange16_cons, List.filter_cons, hsel'0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have haux : ∀ l : List Nat, (hl : ∀ i ∈ l, i < 15) →
            (l.filter α0).length =
            ((l.pmap (fun i (hi : i < 15) => (⟨i + 1, by omega⟩ : Fin 16)) hl).filter sel').length := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a as ih =>
            intro hlt
            have ha : a < 15 := hlt a List.mem_cons_self
            simp only [List.pmap, List.filter_cons]
            have hα : α0 a = sel' ⟨a + 1, by omega⟩ := by simp [α0, ha]
            rw [hα]
            cases sel' ⟨a + 1, by omega⟩ <;> simp [ih (fun i hi => hlt i (List.mem_cons_of_mem a hi))]
        exact haux (List.range 15) (fun i hi => List.mem_range.mp hi)
      omega
    obtain ⟨α, hα_agree, hα_sinz⟩ := sinz_at_least_vars_extend α0 (List.range 15) 12 135
      hcnt12 (fun v hv => Or.inl (by have := List.mem_range.mp hv; omega))
    -- Every `sVar4 v` and `xVar4 v idx` is `< 135`, so `α` agrees with `α0` on all base vars!
    have hα_s : ∀ (v : Nat) (_hv1 : 1 ≤ v) (hv2 : v < 16), α (sVar4 v) = sel' ⟨v, hv2⟩ := by
      intro v hv1 hv2
      have hlt : sVar4 v < 135 := by unfold sVar4; omega
      rw [hα_agree _ (Or.inl hlt)]
      have h15 : sVar4 v < 15 := by unfold sVar4; omega
      simp only [α0, h15, ↓reduceDIte]
      congr 1; apply Fin.ext; unfold sVar4; dsimp; omega
    have hα_x : ∀ (v idx : Nat) (_hv1 : 1 ≤ v) (hv2 : v < 16) (_hidx : idx < 8),
        α (xVar4 v idx) = (sel' ⟨v, hv2⟩ && decide ((validLams4 v)[idx]? = some (lam' ⟨v, hv2⟩))) := by
      intro v idx hv1 hv2 hidx
      have hlt : xVar4 v idx < 135 := by unfold xVar4; omega
      rw [hα_agree _ (Or.inl hlt)]
      have hn15 : ¬ (xVar4 v idx < 15) := by unfold xVar4; omega
      have hsub : xVar4 v idx - 15 = 8 * (v - 1) + idx := by unfold xVar4; omega
      have hdiv : (8 * (v - 1) + idx) / 8 + 1 = v := by omega
      have hmod : (8 * (v - 1) + idx) % 8 = idx := by omega
      simp only [α0, hn15, hlt, hsub, hdiv, hmod, hv2, ↓reduceIte, ↓reduceDIte]
    -- Helper: if `sel' v = true` (`1 ≤ v < 16`), then `lam' v ∈ validLams4 v`, so `∃ idx < 8, (validLams4 v)[idx]? = some (lam' v)`.
    have hex_idx : ∀ v : Fin 16, v.val ≠ 0 → sel' v = true →
        ∃ idx : Nat, idx < 8 ∧ (validLams4 v.val)[idx]? = some (lam' v) := by
      intro v hv_ne hsel_v
      have hspec := validLams4_spec v hv_ne
      have hself := hlam'_self v hsel_v
      have hlam_nz : lam' v ≠ 0 := by
        intro hz; rw [hz, parityDot_zero_left] at hself; cases hself
      have hlam_lt_v : lam' v < 16 := linMap4T_lt _ _ _ _ _
      have hmem : lam' v ∈ validLams4 v.val :=
        (hspec.2 ⟨lam' v, hlam_lt_v⟩).mpr ⟨hlam_nz, by rw [pdot_eq_parityDot]; exact hself⟩
      obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hmem
      refine ⟨idx, hspec.1 ▸ hidx_lt, ?_⟩
      rw [List.getElem?_eq_getElem hidx_lt, hget]
    -- Also `validLams4 v` is strictly sorted (hence `Nodup`), so at most one `idx` matches!
    have hnd_vl : ∀ v : Fin 16, v.val ≠ 0 → (validLams4 v.val).Nodup := by
      intro v _
      unfold validLams4
      have hfilt : ∀ (p : Nat → Bool) (l : List Nat), l.Nodup → (l.filter p).Nodup := by
        intro p l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
          intro h; rw [List.nodup_cons] at h; simp only [List.filter_cons]
          split
          · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
          · exact ih h.2
      have hmap : ((List.range 15).map (· + 1)).Nodup := by decide
      exact hfilt _ _ hmap
    -- Step 6: Prove `evalCNF α z4Pow4Half12CNF = true`, contradicting `z4Pow4Half12_lrat_ok`!
    have hsat : evalCNF α z4Pow4Half12CNF = true := by
      unfold evalCNF z4Pow4Half12CNF
      simp only [List.all_append, Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hα_sinz⟩
      · -- 1) ALO + AMO clauses
        apply List.all_eq_true.mpr; intro cl hcl
        obtain ⟨v, hv_mem, hcl_v⟩ := List.mem_flatMap.mp hcl
        obtain ⟨rv, hrv, rfl⟩ := List.mem_map.mp hv_mem
        have hv1 : 1 ≤ rv + 1 := by omega
        have hv2 : rv + 1 < 16 := by have := List.mem_range.mp hrv; omega
        rcases List.mem_cons.mp hcl_v with rfl | hamo
        · -- ALO: `negLit (sVar4 v) :: map (posLit (xVar4 v idx)) (range 8)`
          unfold evalClause
          simp only [List.any_cons, evalLit_negLit, hα_s (rv + 1) hv1 hv2, Bool.or_eq_true]
          cases hsv : sel' ⟨rv + 1, hv2⟩
          · exact Or.inl rfl
          · right
            obtain ⟨idx, hidx_lt, hget⟩ := hex_idx ⟨rv + 1, hv2⟩ (show (⟨rv + 1, hv2⟩ : Fin 16).val ≠ 0 by dsimp; omega) hsv
            apply List.any_eq_true.mpr
            refine ⟨posLit (xVar4 (rv + 1) idx),
              List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, rfl⟩, ?_⟩
            rw [evalLit_posLit, hα_x (rv + 1) idx hv1 hv2 hidx_lt, hsv, hget]
            simp
        · -- AMO: `[negLit (xVar4 v i), negLit (xVar4 v j)]` for `i < j < 8`
          obtain ⟨i, hi_mem, hamo_i⟩ := List.mem_flatMap.mp hamo
          obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hamo_i
          have hi : i < 8 := List.mem_range.mp hi_mem
          have hj_f := List.mem_filter.mp hj_mem
          have hj : j < 8 := List.mem_range.mp hj_f.1
          have hij : i < j := of_decide_eq_true hj_f.2
          unfold evalClause
          simp only [List.any_cons, List.any_nil, Bool.or_false, evalLit_negLit,
            hα_x (rv + 1) i hv1 hv2 hi, hα_x (rv + 1) j hv1 hv2 hj, Bool.or_eq_true]
          by_cases h1 : (sel' ⟨rv + 1, hv2⟩ && decide ((validLams4 (rv + 1))[i]? = some (lam' ⟨rv + 1, hv2⟩))) = false
          · exact Or.inl (by rw [h1]; rfl)
          · right
            have ht1 : sel' ⟨rv + 1, hv2⟩ = true ∧ (validLams4 (rv + 1))[i]? = some (lam' ⟨rv + 1, hv2⟩) := by
              cases hsv : sel' ⟨rv + 1, hv2⟩ <;> simp [hsv] at h1 ⊢
              exact h1
            have hne_j : (validLams4 (rv + 1))[j]? ≠ some (lam' ⟨rv + 1, hv2⟩) := by
              intro hgj
              have hrv_ne : (⟨rv + 1, hv2⟩ : Fin 16).val ≠ 0 := by dsimp; omega
              have hlen : (validLams4 (rv + 1)).length = 8 := (validLams4_spec ⟨rv + 1, hv2⟩ hrv_ne).1
              have hgi' : (validLams4 (rv + 1))[i]'(by omega) = lam' ⟨rv + 1, hv2⟩ := by
                have := ht1.2; rw [List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
              have hgj' : (validLams4 (rv + 1))[j]'(by omega) = lam' ⟨rv + 1, hv2⟩ := by
                rw [List.getElem?_eq_getElem (by omega)] at hgj; exact Option.some.inj hgj
              have hnodup_inj : ∀ (l : List Nat), l.Nodup →
                  ∀ (p q : Nat) (hp : p < l.length) (hq : q < l.length), l[p] = l[q] → p = q := by
                intro l; induction l with
                | nil => intro _ p _ hp; simp at hp
                | cons a as ih =>
                  intro hnd' p q hp hq heq
                  rw [List.nodup_cons] at hnd'
                  cases p with
                  | zero =>
                    cases q with
                    | zero => rfl
                    | succ q' =>
                      exfalso; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                      exact hnd'.1 (heq ▸ List.getElem_mem (by simpa using hq))
                  | succ p' =>
                    cases q with
                    | zero =>
                      exfalso; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                      exact hnd'.1 (heq.symm ▸ List.getElem_mem (by simpa using hp))
                    | succ q' => congr 1; exact ih hnd'.2 p' q' (by simpa using hp) (by simpa using hq) heq
              have heq_ij := hnodup_inj _ (hnd_vl ⟨rv + 1, hv2⟩ hrv_ne) i j (by rw [hlen]; exact hi) (by rw [hlen]; exact hj) (hgi'.trans hgj'.symm)
              omega
            simp [ht1.1, hne_j]
      · -- 2) Symmetry clauses: `[[posLit (sVar4 1)], [posLit (xVar4 1 0)], [posLit (sVar4 2)]]`
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_posLit,
            hα_s 1 (by decide) (by decide), hsel'1]
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_posLit,
            hα_x 1 0 (by decide) (by decide) (by decide), hsel'1, hlam'1, validLams4_1_head,
            decide_true, Bool.and_self]
        · simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_posLit,
            hα_s 2 (by decide) (by decide), hsel'2]
      · -- 3) Edge clauses for `1 ≤ u < v ≤ 15`
        apply List.all_eq_true.mpr; intro cl hcl
        obtain ⟨u, hu_mem, hcl_u⟩ := List.mem_flatMap.mp hcl
        obtain ⟨ru, hru, rfl⟩ := List.mem_map.mp hu_mem
        obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hcl_u
        have hv_f := List.mem_filter.mp hv_mem
        obtain ⟨rv, hrv, rfl⟩ := List.mem_map.mp hv_f.1
        have hu1 : 1 ≤ ru + 1 := by omega
        have hu2 : ru + 1 < 16 := by have := List.mem_range.mp hru; omega
        have hv1 : 1 ≤ rv + 1 := by omega
        have hv2 : rv + 1 < 16 := by have := List.mem_range.mp hrv; omega
        have huv_lt : ru + 1 < rv + 1 := of_decide_eq_true hv_f.2
        unfold evalClause
        simp only [List.any_cons, evalLit_negLit, hα_s (ru + 1) hu1 hu2, hα_s (rv + 1) hv1 hv2, Bool.or_eq_true]
        cases hsu : sel' ⟨ru + 1, hu2⟩
        · exact Or.inl rfl
        · cases hsv : sel' ⟨rv + 1, hv2⟩
          · exact Or.inr (Or.inl rfl)
          · right; right
            have hne_uv : (⟨ru + 1, hu2⟩ : Fin 16) ≠ ⟨rv + 1, hv2⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            have hru_ne : (⟨ru + 1, hu2⟩ : Fin 16).val ≠ 0 := by dsimp; omega
            have hrv_ne : (⟨rv + 1, hv2⟩ : Fin 16).val ≠ 0 := by dsimp; omega
            have hmem_zip : ∀ (w : Fin 16) (hw : w.val ≠ 0) (idx : Nat) (hidx : idx < 8) (c : Nat),
                (validLams4 w.val)[idx]? = some c → (idx, c) ∈ (List.range 8).zip (validLams4 w.val) := by
              intro w hw idx hidx c hget
              have hlen := (validLams4_spec w hw).1
              have hlen_z : ((List.range 8).zip (validLams4 w.val)).length = 8 := by
                rw [List.length_zip, List.length_range, hlen]; rfl
              have hgt : ((List.range 8).zip (validLams4 w.val))[idx]'(by omega) = (idx, c) := by
                rw [List.getElem_zip, List.getElem_range]
                congr 1
                rw [List.getElem?_eq_getElem (by omega)] at hget
                exact Option.some.inj hget
              rw [← hgt]; exact List.getElem_mem (by omega)
            rcases hlam'_pair ⟨ru + 1, hu2⟩ ⟨rv + 1, hv2⟩ hne_uv hsu hsv with hpu | hpv
            · obtain ⟨idx, hidx_lt, hget⟩ := hex_idx ⟨ru + 1, hu2⟩ hru_ne hsu
              apply List.any_eq_true.mpr
              refine ⟨posLit (xVar4 (ru + 1) idx), List.mem_append_left _ ?_, ?_⟩
              · apply List.mem_filterMap.mpr
                refine ⟨(idx, lam' ⟨ru + 1, hu2⟩), hmem_zip ⟨ru + 1, hu2⟩ hru_ne idx hidx_lt _ hget, ?_⟩
                rw [pdot_eq_parityDot, hpu]; rfl
              · rw [evalLit_posLit, hα_x (ru + 1) idx hu1 hu2 hidx_lt, hsu, hget]; simp
            · obtain ⟨idx, hidx_lt, hget⟩ := hex_idx ⟨rv + 1, hv2⟩ hrv_ne hsv
              apply List.any_eq_true.mpr
              refine ⟨posLit (xVar4 (rv + 1) idx), List.mem_append_right _ ?_, ?_⟩
              · apply List.mem_filterMap.mpr
                refine ⟨(idx, lam' ⟨rv + 1, hv2⟩), hmem_zip ⟨rv + 1, hv2⟩ hrv_ne idx hidx_lt _ hget, ?_⟩
                rw [pdot_eq_parityDot, hpv]; rfl
              · rw [evalLit_posLit, hα_x (rv + 1) idx hv1 hv2 hidx_lt, hsv, hget]; simp
    exact lrat_unsat_sound 177 z4Pow4Half12CNF z4Pow4Half12Steps z4Pow4Half12_lrat_ok α hsat

/-! ## Section 5. Exact Closure `α_4((ℤ/4ℤ)^4) = 128` & Uniform Half-Fiber Rigidity -/

private theorem sumNat_eq_perm_4 (f : Fin 16 → Nat) {l1 l2 : List (Fin 16)} (hp : l1.Perm l2) :
    sumNat f l1 = sumNat f l2 := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [sumNat, ih]
  | swap _ _ _ => simp only [sumNat]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumNat_split_4 (f : Fin 16 → Nat) (p : Fin 16 → Bool) (l : List (Fin 16)) :
    sumNat f l = sumNat f (l.filter p) + sumNat f (l.filter (fun x => !p x)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumNat, List.filter_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sumNat] <;> omega

private theorem sumNat_le_4 (f g : Fin 16 → Nat) (l : List (Fin 16))
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat f l ≤ sumNat g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [sumNat]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumNat_const_4 (c : Nat) (l : List (Fin 16)) :
    sumNat (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons _ as ih => simp only [sumNat, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

/-- **Heavy-Fiber Collapse (`z4Pow4_heavy_fiber_le_124`)**:
    If ANY fiber of a 4-AP-free subset `S ⊆ (ℤ/4ℤ)^4` has size `≥ 9`, then `|S| ≤ 124 < 128`! -/
private def shift4 (c0 v : Fin 16) : Fin 16 :=
  ⟨c0.val ^^^ v.val, xor_lt_16 c0.isLt v.isLt⟩

private def predLam4 (S : Fin (2 ^ 4 * 2 ^ 4) → Bool) (c0 v : Fin 16) (l : Nat) : Bool :=
  (List.finRange 16).all (fun d => !avoidsDir 4 (sliceAt 4 S (shift4 c0 v)) d || parityDot 4 l d.val)

private def findLam4Aux (S : Fin (2 ^ 4 * 2 ^ 4) → Bool) (c0 v : Fin 16) : Nat :=
  match ((List.range 15).map (· + 1)).find? (predLam4 S c0 v) with
  | some l => l
  | none => 0

private def isZero16 (v : Fin 16) : Bool := decide (v.val = 0)

theorem z4Pow4_heavy_fiber_le_124 (S : Fin (2 ^ 4 * 2 ^ 4) → Bool)
    (hfree : (Z4Pow 4).AP4Free S)
    (c0 : Fin 16) (hheavy : 9 ≤ subsetCard (sliceAt 4 S c0)) :
    subsetCard S ≤ 124 := by
  let shift := shift4 c0
  let F : Fin 16 → (Fin 16 → Bool) := fun v => sliceAt 4 S (shift v)
  have hshift_invol : ∀ v, shift (shift v) = v := fun v => Fin.ext (by
    dsimp [shift, shift4]; rw [Nat.xor_comm c0.val v.val, Nat.xor_comm c0.val, xor_cancel_invol_4])
  have hshift_inj : ∀ u v, shift u = shift v → u = v := fun u v h => by
    have := congrArg shift h; rwa [hshift_invol, hshift_invol] at this
  have hshift_perm : ((List.finRange 16).map shift).Perm (List.finRange 16) := by
    have hnd : ((List.finRange 16).map shift).Nodup := by
      have aux : ∀ l : List (Fin 16), l.Nodup → (l.map shift).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a as ih =>
          intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact h.1 (hshift_inj y a hyx ▸ hy), ih h.2⟩
      exact aux _ (List.nodup_finRange 16)
    exact (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 16)).mpr fun y =>
      ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨shift y, List.mem_finRange _, hshift_invol y⟩⟩
  have hF0 : F ⟨0, by decide⟩ = sliceAt 4 S c0 := by
    dsimp [F, shift, shift4]; congr 1; apply Fin.ext; simp
  have hF_avoids_self : ∀ v : Fin 16, v.val ≠ 0 → avoidsDir 4 (F v) v = true := by
    intro v hv
    have hne : c0 ≠ shift v := by
      intro heq
      have h0 : c0.val ^^^ (c0.val ^^^ v.val) = 0 := xor_eq_zero_iff_4.mpr (congrArg Fin.val heq)
      have hv0 : c0.val ^^^ (c0.val ^^^ v.val) = v.val := by
        rw [Nat.xor_comm c0.val v.val, Nat.xor_comm c0.val, xor_cancel_invol_4]
      rw [hv0] at h0; exact hv h0
    rcases ap4Free_avoids_cross hfree hne with h0 | hv_av
    · exfalso
      have hle := card_le_half_of_avoids (sliceAt 4 S c0) _ h0
      omega
    · have heq_d : (⟨c0.val ^^^ (shift v).val, Nat.xor_lt_two_pow c0.isLt (shift v).isLt⟩ : Fin (2 ^ 4)) = v := by
        apply Fin.ext; dsimp [shift, shift4]
        rw [Nat.xor_comm c0.val v.val, Nat.xor_comm c0.val, xor_cancel_invol_4]
      rw [heq_d] at hv_av
      exact hv_av
  have hF_le_8 : ∀ v : Fin 16, v.val ≠ 0 → subsetCard (F v) ≤ 8 := by
    intro v hv
    have hle := @card_le_half_of_avoids 4 (F v) v (hF_avoids_self v hv)
    omega
  let sel : Fin 16 → Bool := fun v => decide (v.val ≠ 0 ∧ 6 ≤ subsetCard (F v))
  have hsel0 : sel ⟨0, by decide⟩ = false := by simp [sel]
  have hfind_spec : ∀ v : Fin 16, sel v = true →
      1 ≤ findLam4Aux S c0 v ∧ findLam4Aux S c0 v < 16 ∧
      ∀ d : Fin 16, avoidsDir 4 (F v) d = true → parityDot 4 (findLam4Aux S c0 v) d.val = true := by
    intro v hsel_v
    have hv_and := of_decide_eq_true hsel_v
    obtain ⟨lam0, hlam0_ge, hlam0_lt, _, hcov0⟩ :=
      f2_4_size6_hyperplane_cover (F v) hv_and.2 v hv_and.1 (hF_avoids_self v hv_and.1)
    have hex_pred : ∃ l ∈ (List.range 15).map (· + 1), predLam4 S c0 v l = true := by
      refine ⟨lam0, List.mem_map.mpr ⟨lam0 - 1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      apply List.all_eq_true.mpr; intro d _
      cases hav : avoidsDir 4 (F v) d
      · rfl
      · simp [hcov0 d hav]
    cases hfind : ((List.range 15).map (· + 1)).find? (predLam4 S c0 v) with
    | none =>
      exfalso
      obtain ⟨l, hl_mem, hl_p⟩ := hex_pred
      exact (List.find?_eq_none.mp hfind) l hl_mem hl_p
    | some l =>
      have hl_mem : l ∈ (List.range 15).map (· + 1) := List.mem_of_find?_eq_some hfind
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl_mem
      have hr_lt : r < 15 := List.mem_range.mp hr
      have hl_p : predLam4 S c0 v (r + 1) = true := List.find?_some hfind
      have hfl : findLam4Aux S c0 v = r + 1 := by unfold findLam4Aux; rw [hfind]
      refine ⟨by rw [hfl]; omega, by rw [hfl]; omega, fun d hd => ?_⟩
      rw [hfl]
      have hall := (List.all_eq_true.mp hl_p) d (List.mem_finRange d)
      rw [hd] at hall
      simpa using hall
  have hsel_le_11 : subsetCard sel ≤ 11 := by
    apply z4Pow4_at_most_11_half_fibers sel hsel0 (findLam4Aux S c0)
    · intro v hv; exact ⟨(hfind_spec v hv).1, (hfind_spec v hv).2.1⟩
    · intro v hv
      have hv_ne := (of_decide_eq_true hv).1
      exact (hfind_spec v hv).2.2 v (hF_avoids_self v hv_ne)
    · intro u v hne hu hv
      have hsh_ne : shift u ≠ shift v := fun h => hne (hshift_inj u v h)
      have hxor_sh : (shift u).val ^^^ (shift v).val = u.val ^^^ v.val :=
        xor_reassoc_cancel c0.val u.val v.val
      let d16 : Fin 16 := ⟨u.val ^^^ v.val, xor_lt_16 u.isLt v.isLt⟩
      have hd_eq : (⟨(shift u).val ^^^ (shift v).val,
          Nat.xor_lt_two_pow (shift u).isLt (shift v).isLt⟩ : Fin (2 ^ 4)) = d16 := Fin.ext hxor_sh
      rcases @ap4Free_avoids_cross 4 S hfree (shift u) (shift v) hsh_ne with hau | hav
      · left
        rw [hd_eq] at hau
        exact (hfind_spec u hu).2.2 d16 hau
      · right
        rw [hd_eq] at hav
        exact (hfind_spec v hv).2.2 d16 hav
  have hsum_eq : subsetCard S = sumNat (fun v => subsetCard (F v)) (List.finRange 16) := by
    rw [subsetCard_eq_sumNat_slices]
    have hmap : sumNat (fun c => subsetCard (sliceAt 4 S c)) ((List.finRange 16).map shift) =
        sumNat (fun v => subsetCard (F v)) (List.finRange 16) := by
      have aux : ∀ l : List (Fin 16),
          sumNat (fun c => subsetCard (sliceAt 4 S c)) (l.map shift) =
          sumNat (fun v => subsetCard (F v)) l := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih => simp only [List.map_cons, sumNat, ih, F]
      exact aux (List.finRange 16)
    rw [← hmap]
    exact (sumNat_eq_perm_4 (fun c => subsetCard (sliceAt 4 S c)) hshift_perm).symm
  rw [hsum_eq]
  rw [sumNat_split_4 _ isZero16, sumNat_split_4 _ sel ((List.finRange 16).filter (fun v => !isZero16 v))]
  have h0_list : (List.finRange 16).filter isZero16 = [⟨0, by decide⟩] := rfl
  have h0_sum : sumNat (fun v => subsetCard (F v)) ((List.finRange 16).filter isZero16) ≤ 16 := by
    rw [h0_list]; simp only [sumNat, Nat.add_zero]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hsel_list : ((List.finRange 16).filter (fun v => !isZero16 v)).filter sel = (List.finRange 16).filter sel := by
    rw [List.filter_filter]; apply List.filter_congr; intro v _
    by_cases hv : v.val = 0
    · have hv0 : v = ⟨0, by decide⟩ := Fin.ext hv
      rw [hv0, hsel0]; simp [isZero16]
    · simp [isZero16, hv]
  have hsel_sum : sumNat (fun v => subsetCard (F v)) (((List.finRange 16).filter (fun v => !isZero16 v)).filter sel) ≤
      subsetCard sel * 8 := by
    rw [hsel_list]
    calc _ ≤ sumNat (fun _ => 8) ((List.finRange 16).filter sel) :=
          sumNat_le_4 _ _ _ (fun v hv => hF_le_8 v (of_decide_eq_true (List.mem_filter.mp hv).2).1)
         _ = subsetCard sel * 8 := sumNat_const_4 8 _
  let remList := ((List.finRange 16).filter (fun v => !isZero16 v)).filter (fun v => !sel v)
  have hrem_sum : sumNat (fun v => subsetCard (F v)) remList ≤ remList.length * 5 := by
    calc _ ≤ sumNat (fun _ => 5) remList := sumNat_le_4 _ _ _ (fun v hv => by
            have h1 := List.mem_filter.mp hv
            have h2 := List.mem_filter.mp h1.1
            have hnz : v.val ≠ 0 := by
              intro hz; have : isZero16 v = true := decide_eq_true hz; rw [this] at h2; cases h2.2
            have hnot : sel v = false := by cases hs : sel v <;> simp [hs] at h1 ⊢
            dsimp only [sel] at hnot
            by_cases h6 : 6 ≤ subsetCard (F v)
            · have : decide (v.val ≠ 0 ∧ 6 ≤ subsetCard (F v)) = true := decide_eq_true ⟨hnz, h6⟩
              rw [this] at hnot; cases hnot
            · omega)
         _ = remList.length * 5 := sumNat_const_4 5 _
  have hrem_len : subsetCard sel + remList.length = 15 := by
    have hsplit : ∀ (p : Fin 16 → Bool) (l : List (Fin 16)),
        (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
      intro p l; induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons, List.length_cons]
        cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have h1 := hsplit sel ((List.finRange 16).filter (fun v => !isZero16 v))
    rw [hsel_list] at h1
    have h15 : ((List.finRange 16).filter (fun v => !isZero16 v)).length = 15 := rfl
    exact h1.trans h15
  have htot := Nat.add_le_add h0_sum (Nat.add_le_add hsel_sum hrem_sum)
  have h124_arith : ∀ a b : Nat, a ≤ 11 → a + b = 15 → 16 + (a * 8 + b * 5) ≤ 124 := by omega
  have h124 : 16 + (subsetCard sel * 8 + remList.length * 5) ≤ 124 :=
    h124_arith (subsetCard sel) remList.length hsel_le_11 hrem_len
  exact Nat.le_trans htot h124

/-- **Upper Bound (`upper_Z4Pow4_128`)**: Every 4-AP-free subset of `(ℤ/4ℤ)^4` has size `≤ 128`! -/
theorem upper_Z4Pow4_128 : (Z4Pow 4).UpperBound 128 := by
  intro S hfree
  by_cases hex : ∃ c0 : Fin 16, 9 ≤ subsetCard (sliceAt 4 S c0)
  · obtain ⟨c0, hc0⟩ := hex
    have := z4Pow4_heavy_fiber_le_124 S hfree c0 hc0
    omega
  · rw [subsetCard_eq_sumNat_slices]
    have hle : sumNat (fun c => subsetCard (sliceAt 4 S c)) (List.finRange 16) ≤
        sumNat (fun _ => 8) (List.finRange 16) := by
      apply sumNat_le_4; intro c _
      by_cases hc : 9 ≤ subsetCard (sliceAt 4 S c)
      · exact absurd ⟨c, hc⟩ hex
      · omega
    rw [sumNat_const_4, List.length_finRange] at hle
    exact hle

/-- **MAIN THEOREM 1 (`exact_Z4Pow4_128`) — Exact Closure of Atlas `P5 Q13`:**
    `α_4((ℤ/4ℤ)^4) = 128` (zero gap; closes the open `[120, 135]` bracket!). -/
theorem exact_Z4Pow4_128 : (Z4Pow 4).ExactMax 128 :=
  ⟨lower_Z4Pow4_128, upper_Z4Pow4_128⟩

/-- **MAIN THEOREM 2 (`z4Pow4_uniform_half_fiber_rigidity`) — Structural Extremal Rigidity:**
    Every 128-element 4-AP-free subset of `(ℤ/4ℤ)^4` MUST have ALL 16 fibers of exact size `8`! -/
theorem z4Pow4_uniform_half_fiber_rigidity (S : Fin (2 ^ 4 * 2 ^ 4) → Bool)
    (hfree : (Z4Pow 4).AP4Free S) (hcard : subsetCard S = 128) :
    ∀ c : Fin 16, subsetCard (sliceAt 4 S c) = 8 := by
  have hall_le8 : ∀ c : Fin 16, subsetCard (sliceAt 4 S c) ≤ 8 := by
    intro c
    by_cases hc : 9 ≤ subsetCard (sliceAt 4 S c)
    · have := z4Pow4_heavy_fiber_le_124 S hfree c hc; omega
    · omega
  intro c
  have hsum : sumNat (fun x => subsetCard (sliceAt 4 S x)) (List.finRange 16) = 128 := by
    rw [← subsetCard_eq_sumNat_slices]; exact hcard
  have haux : ∀ (l : List (Fin 16)) (x : Fin 16), x ∈ l →
      (∀ y ∈ l, subsetCard (sliceAt 4 S y) ≤ 8) →
      sumNat (fun y => subsetCard (sliceAt 4 S y)) l = l.length * 8 →
      subsetCard (sliceAt 4 S x) = 8 := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      intro x hm hle htot
      simp only [sumNat, List.length_cons, Nat.add_mul, Nat.one_mul] at htot
      have ha : subsetCard (sliceAt 4 S a) ≤ 8 := hle a List.mem_cons_self
      have hrest : sumNat (fun y => subsetCard (sliceAt 4 S y)) as ≤ as.length * 8 := by
        calc _ ≤ sumNat (fun _ => 8) as := sumNat_le_4 _ _ _ (fun y hy => hle y (List.mem_cons_of_mem a hy))
             _ = as.length * 8 := sumNat_const_4 8 as
      rcases List.mem_cons.mp hm with rfl | hmem
      · omega
      · exact ih x hmem (fun y hy => hle y (List.mem_cons_of_mem a hy)) (by omega)
  exact haux (List.finRange 16) c (List.mem_finRange c) (fun y _ => hall_le8 y) (by simpa using hsum)

/-! ## Section 6. `(ℤ/4ℤ)^5` All-Half-Cube UNSAT (`z4Pow5_no_all_half_cube`) -/

/-- Apply a `5 × 5` binary linear map with column vectors `(b0, b1, b2, b3, b4)` to `x < 32`. -/
def linMap5 (b0 b1 b2 b3 b4 x : Nat) : Nat :=
  (if x.testBit 0 then b0 else 0) ^^^
  (if x.testBit 1 then b1 else 0) ^^^
  (if x.testBit 2 then b2 else 0) ^^^
  (if x.testBit 3 then b3 else 0) ^^^
  (if x.testBit 4 then b4 else 0)

/-- Transpose pullback `M^T(lam)` of dual functional `lam` under `linMap5`. -/
def linMap5T (b0 b1 b2 b3 b4 lam : Nat) : Nat :=
  (if parityDot 5 lam b0 then 1 else 0) +
  (if parityDot 5 lam b1 then 2 else 0) +
  (if parityDot 5 lam b2 then 4 else 0) +
  (if parityDot 5 lam b3 then 8 else 0) +
  (if parityDot 5 lam b4 then 16 else 0)

theorem linMap5_lt {b0 b1 b2 b3 b4 x : Nat}
    (h0 : b0 < 32) (h1 : b1 < 32) (h2 : b2 < 32) (h3 : b3 < 32) (h4 : b4 < 32) :
    linMap5 b0 b1 b2 b3 b4 x < 32 := by
  unfold linMap5
  have c0 : (if x.testBit 0 then b0 else 0) < 2 ^ 5 := by split <;> omega
  have c1 : (if x.testBit 1 then b1 else 0) < 2 ^ 5 := by split <;> omega
  have c2 : (if x.testBit 2 then b2 else 0) < 2 ^ 5 := by split <;> omega
  have c3 : (if x.testBit 3 then b3 else 0) < 2 ^ 5 := by split <;> omega
  have c4 : (if x.testBit 4 then b4 else 0) < 2 ^ 5 := by split <;> omega
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow c0 c1) c2) c3) c4

theorem linMap5T_lt (b0 b1 b2 b3 b4 lam : Nat) : linMap5T b0 b1 b2 b3 b4 lam < 32 := by
  unfold linMap5T; split <;> split <;> split <;> split <;> split <;> omega

theorem linMap5_xor (b0 b1 b2 b3 b4 x y : Nat) :
    linMap5 b0 b1 b2 b3 b4 (x ^^^ y) = linMap5 b0 b1 b2 b3 b4 x ^^^ linMap5 b0 b1 b2 b3 b4 y := by
  unfold linMap5
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  have hbit : ∀ (p q : Bool) (c : Nat),
      (if xor p q then c else 0).testBit i = xor ((if p then c else 0).testBit i) ((if q then c else 0).testBit i) := by
    intro p q c; cases p <;> cases q <;> simp
  rw [hbit _ _ b0, hbit _ _ b1, hbit _ _ b2, hbit _ _ b3, hbit _ _ b4]
  have h2 : ∀ x y a b : Bool, xor (xor x y) (xor a b) = xor (xor x a) (xor y b) := by
    intro x y a b; cases x <;> cases y <;> cases a <;> cases b <;> rfl
  have hx5 : ∀ a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 : Bool,
      xor (xor (xor (xor (xor a0 c0) (xor a1 c1)) (xor a2 c2)) (xor a3 c3)) (xor a4 c4) =
      xor (xor (xor (xor (xor a0 a1) a2) a3) a4) (xor (xor (xor (xor c0 c1) c2) c3) c4) := by
    intro a0 a1 a2 a3 a4 c0 c1 c2 c3 c4
    rw [h2 a0 c0 a1 c1, h2 _ _ a2 c2, h2 _ _ a3 c3, h2 _ _ a4 c4]
  exact hx5 _ _ _ _ _ _ _ _ _ _

theorem linMap5_adjoint (b0 b1 b2 b3 b4 lam x : Nat) :
    parityDot 5 (linMap5T b0 b1 b2 b3 b4 lam) x = parityDot 5 lam (linMap5 b0 b1 b2 b3 b4 x) := by
  unfold linMap5 linMap5T
  rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right, parityDot_xor_right]
  have hterm : ∀ (b : Bool) (v : Nat),
      parityDot 5 lam (if b then v else 0) = (parityDot 5 lam v && b) := by
    intro b v; cases b <;> simp [parityDot_zero_right]
  rw [hterm _ b0, hterm _ b1, hterm _ b2, hterm _ b3, hterm _ b4]
  have hbit : ∀ (p0 p1 p2 p3 p4 : Bool) (i : Nat), i < 5 →
      ((if p0 then 1 else 0) + (if p1 then 2 else 0) + (if p2 then 4 else 0) +
       (if p3 then 8 else 0) + (if p4 then 16 else 0)).testBit i =
      match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | _ => false := by
    intro p0 p1 p2 p3 p4 i hi
    have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
      cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> rfl
  simp only [parityDot, hbit _ _ _ _ _ 0 (by decide), hbit _ _ _ _ _ 1 (by decide),
    hbit _ _ _ _ _ 2 (by decide), hbit _ _ _ _ _ 3 (by decide), hbit _ _ _ _ _ 4 (by decide), Bool.false_xor]

private theorem linMap5_2 (b0 b1 b2 b3 b4 : Nat) : linMap5 b0 b1 b2 b3 b4 2 = b1 := by
  unfold linMap5
  simp [show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl,
        show (2 : Nat).testBit 2 = false from rfl, show (2 : Nat).testBit 3 = false from rfl,
        show (2 : Nat).testBit 4 = false from rfl]

/-- Check that `(b0, b2, b3, b4)` gives `⟨lam0, b0⟩ = 1` and a 3D basis `(b2, b3, b4)` of `ker(lam0) ∩ ker(lam1)`. -/
def isBasis5Complement (lam0 lam1 b0 b2 b3 b4 : Nat) : Bool :=
  parityDot 5 lam0 b0 &&
  !parityDot 5 lam0 b2 && !parityDot 5 lam1 b2 &&
  !parityDot 5 lam0 b3 && !parityDot 5 lam1 b3 &&
  !parityDot 5 lam0 b4 && !parityDot 5 lam1 b4 &&
  (b2 != 0) &&
  (b3 != 0) && (b3 != b2) &&
  (b4 != 0) && (b4 != b2) && (b4 != b3) && (b4 != (b2 ^^^ b3))

/-- O(1) closed-form Gaussian-elimination selector of `(b0, b2, b3, b4)` for `lam0 ≠ lam1 ∈ 1..31`:
    picks pivot bit `p` of `lam0` (`b0 = 2^p`), projects the 4 remaining standard basis vectors
    into `ker(lam0)`, picks pivot `v_r` with `⟨lam1, v_r⟩ = 1`, and projects the remaining 3
    into `ker(lam0) ∩ ker(lam1)`. Zero search loops! -/
def findBasis5Complement (lam0 lam1 : Nat) : Nat × Nat × Nat × Nat :=
  let p :=
    if lam0.testBit 0 then 0 else if lam0.testBit 1 then 1
    else if lam0.testBit 2 then 2 else if lam0.testBit 3 then 3 else 4
  let b0 := 1 <<< p
  let (q0, q1, q2, q3) :=
    if p == 0 then (1, 2, 3, 4)
    else if p == 1 then (0, 2, 3, 4)
    else if p == 2 then (0, 1, 3, 4)
    else if p == 3 then (0, 1, 2, 4)
    else (0, 1, 2, 3)
  let proj0 (q : Nat) : Nat := if lam0.testBit q then (1 <<< q) ^^^ b0 else 1 <<< q
  let v0 := proj0 q0; let v1 := proj0 q1
  let v2 := proj0 q2; let v3 := proj0 q3
  let (piv, r0, r1, r2) :=
    if parityDot 5 lam1 v0 then (v0, v1, v2, v3)
    else if parityDot 5 lam1 v1 then (v1, v0, v2, v3)
    else if parityDot 5 lam1 v2 then (v2, v0, v1, v3)
    else (v3, v0, v1, v2)
  let proj1 (v : Nat) : Nat := if parityDot 5 lam1 v then v ^^^ piv else v
  (b0, proj1 r0, proj1 r1, proj1 r2)

/-- Structurally recursive inner check of `findBasis5Complement` for fixed `a` and `b ∈ 1..l1`. -/
def checkAllBasis5Inner (a l1 : Nat) : Bool :=
  match l1 with
  | 0 => true
  | b + 1 =>
    let ok :=
      if a == b + 1 then true
      else
        let (b0, b2, b3, b4) := findBasis5Complement a (b + 1)
        Nat.blt b0 32 && Nat.blt b2 32 && Nat.blt b3 32 && Nat.blt b4 32 &&
        isBasis5Complement a (b + 1) b0 b2 b3 b4
    ok && checkAllBasis5Inner a b

/-- Structurally recursive outer check of `findBasis5Complement` across all `a ∈ 1..l0`, `b ∈ 1..31`. -/
def checkAllBasis5Outer (l0 : Nat) : Bool :=
  match l0 with
  | 0 => true
  | a + 1 => checkAllBasis5Inner (a + 1) 31 && checkAllBasis5Outer a

theorem checkAllBasis5Outer_ok : checkAllBasis5Outer 31 = true := rfl

private theorem checkAllBasis5Inner_sound :
    ∀ a l1 : Nat, checkAllBasis5Inner a l1 = true →
      ∀ b : Nat, 1 ≤ b → b ≤ l1 → a ≠ b →
        let (b0, b2, b3, b4) := findBasis5Complement a b
        b0 < 32 ∧ b2 < 32 ∧ b3 < 32 ∧ b4 < 32 ∧ isBasis5Complement a b b0 b2 b3 b4 = true := by
  intro a l1
  induction l1 with
  | zero => intro _ b hb1 hb0; omega
  | succ l1 ih =>
    intro hchk b hb1 hb_le hne
    simp only [checkAllBasis5Inner, Bool.and_eq_true] at hchk
    by_cases heq : b = l1 + 1
    · subst heq
      have h1 := hchk.1
      have hne_b : (a == l1 + 1) = false := beq_false_of_ne hne
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at h1
      rcases hfc : findBasis5Complement a (l1 + 1) with ⟨b0, b2, b3, b4⟩
      rw [hfc] at h1
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
    · exact ih hchk.2 b hb1 (by omega) hne

private theorem checkAllBasis5Outer_sound :
    ∀ l0 : Nat, checkAllBasis5Outer l0 = true →
      ∀ a b : Nat, 1 ≤ a → a ≤ l0 → 1 ≤ b → b ≤ 31 → a ≠ b →
        let (b0, b2, b3, b4) := findBasis5Complement a b
        b0 < 32 ∧ b2 < 32 ∧ b3 < 32 ∧ b4 < 32 ∧ isBasis5Complement a b b0 b2 b3 b4 = true := by
  intro l0
  induction l0 with
  | zero => intro _ a _ ha1 ha0; omega
  | succ l0 ih =>
    intro hchk a b ha1 ha_le hb1 hb31 hne
    simp only [checkAllBasis5Outer, Bool.and_eq_true] at hchk
    by_cases heq : a = l0 + 1
    · subst heq
      exact checkAllBasis5Inner_sound (l0 + 1) 31 hchk.1 b hb1 hb31 hne
    · exact ih hchk.2 a b ha1 (by omega) hb1 hb31 hne

theorem findBasis5Complement_valid :
    ∀ lam0 lam1 : Fin 32, lam0.val ≠ 0 → lam1.val ≠ 0 → lam0 ≠ lam1 →
      let (b0, b2, b3, b4) := findBasis5Complement lam0.val lam1.val
      b0 < 32 ∧ b2 < 32 ∧ b3 < 32 ∧ b4 < 32 ∧
      isBasis5Complement lam0.val lam1.val b0 b2 b3 b4 = true := by
  intro lam0 lam1 h0 h1 hne
  exact checkAllBasis5Outer_sound 31 checkAllBasis5Outer_ok lam0.val lam1.val
    (by omega) (by omega) (by omega) (by omega)
    (fun heq => hne (Fin.ext heq))

private theorem linMap5_inj_of_complement {lam0 lam1 b0 b1 b2 b3 b4 : Nat}
    (hb1_0 : parityDot 5 lam0 b1 = false) (hb1_1 : parityDot 5 lam1 b1 = true)
    (hcomp : isBasis5Complement lam0 lam1 b0 b2 b3 b4 = true)
    {x y : Fin 32} (hxy : linMap5 b0 b1 b2 b3 b4 x.val = linMap5 b0 b1 b2 b3 b4 y.val) : x = y := by
  unfold isBasis5Complement at hcomp
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcomp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0_0, hb2_0⟩, hb2_1⟩, hb3_0⟩, hb3_1⟩, hb4_0⟩, hb4_1⟩,
    hb2_nz⟩, hb3_nz⟩, hb3_2⟩, hb4_nz⟩, hb4_2⟩, hb4_3⟩, hb4_23⟩ := hcomp
  by_cases h : x = y
  · exact h
  · exfalso
    let z := x.val ^^^ y.val
    have hz_ne : z ≠ 0 := fun hz => h (Fin.ext (xor_eq_zero_iff_4.mp hz))
    have hz_lt : z < 32 := xor_lt_32 x.isLt y.isLt
    have hzero : linMap5 b0 b1 b2 b3 b4 z = 0 := by
      dsimp only [z]; rw [linMap5_xor, hxy]; exact xor_eq_zero_iff_4.mpr rfl
    -- Dot with `lam0` kills `b1, b2, b3, b4`, forcing `z.testBit 0 = false`!
    have hz0 : z.testBit 0 = false := by
      have hd0 := congrArg (parityDot 5 lam0) hzero
      rw [parityDot_zero_right] at hd0
      unfold linMap5 at hd0
      rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right, parityDot_xor_right] at hd0
      cases h0 : z.testBit 0
      · rfl
      · exfalso
        cases h1 : z.testBit 1 <;> cases h2 : z.testBit 2 <;>
        cases h3 : z.testBit 3 <;> cases h4 : z.testBit 4 <;>
          simp [h0, h1, h2, h3, h4, hb0_0, hb1_0, hb2_0, hb3_0, hb4_0, parityDot_zero_right] at hd0
    -- Dot with `lam1` kills `b2, b3, b4` (and `z.testBit 0 = false`), forcing `z.testBit 1 = false`!
    have hz1 : z.testBit 1 = false := by
      have hd1 := congrArg (parityDot 5 lam1) hzero
      rw [parityDot_zero_right] at hd1
      unfold linMap5 at hd1
      rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right, parityDot_xor_right] at hd1
      cases h1 : z.testBit 1
      · rfl
      · exfalso
        cases h2 : z.testBit 2 <;> cases h3 : z.testBit 3 <;> cases h4 : z.testBit 4 <;>
          simp [hz0, h1, h2, h3, h4, hb1_1, hb2_1, hb3_1, hb4_1, parityDot_zero_right] at hd1
    -- Remaining 3 bits `(z2, z3, z4)` must be all false by independence of `(b2, b3, b4)`!
    unfold linMap5 at hzero
    cases h2 : z.testBit 2 <;> cases h3 : z.testBit 3 <;> cases h4 : z.testBit 4
    · have hz_eq0 : z = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 5
        · have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases h5 with rfl | rfl | rfl | rfl | rfl <;> simp [hz0, hz1, h2, h3, h4]
        · have hpow : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.zero_testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hz_lt hpow)]; rfl
      exact hz_ne hz_eq0
    · simp [hz0, hz1, h2, h3, h4] at hzero; exact hb4_nz hzero
    · simp [hz0, hz1, h2, h3, h4] at hzero; exact hb3_nz hzero
    · simp [hz0, hz1, h2, h3, h4] at hzero; exact hb4_3 (xor_eq_zero_iff_4.mp hzero).symm
    · simp [hz0, hz1, h2, h3, h4] at hzero; exact hb2_nz hzero
    · simp [hz0, hz1, h2, h3, h4] at hzero; exact hb4_2 (xor_eq_zero_iff_4.mp hzero).symm
    · simp [hz0, hz1, h2, h3, h4] at hzero; exact hb3_2 (xor_eq_zero_iff_4.mp hzero).symm
    · simp [hz0, hz1, h2, h3, h4] at hzero; exact hb4_23 (xor_eq_zero_iff_4.mp hzero).symm

private def predLam5 (S : Fin (2 ^ 5 * 2 ^ 5) → Bool) (c : Fin 32) (l : Nat) : Bool :=
  (List.finRange 32).all (fun d => !avoidsDir 5 (sliceAt 5 S c) d || parityDot 5 l d.val)

private def findLam5Aux (S : Fin (2 ^ 5 * 2 ^ 5) → Bool) (c : Fin 32) : Nat :=
  match ((List.range 31).map (· + 1)).find? (predLam5 S c) with
  | some l => l
  | none => 0

private theorem nodup_len_le_subset_5 {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1; induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hfilt_sub : ∀ x ∈ as, x ∈ l2.filter (fun y => decide (y ≠ a)) := by
      intro x hx
      refine List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx),
        decide_eq_true (fun hxa => hnd.1 (hxa ▸ hx))⟩
    have hih := ih _ hnd.2 hfilt_sub
    have hlt : (l2.filter (fun y => decide (y ≠ a))).length < l2.length := by
      let p : α → Bool := fun y => decide (y ≠ a)
      have hpa : p a = false := decide_eq_false (fun h => h rfl)
      have aux : ∀ l : List α, a ∈ l → (l.filter p).length < l.length := by
        intro l; induction l with
        | nil => intro hm; cases hm
        | cons b bs ihb =>
          intro hm
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hm with rfl | hmb
          · rw [hpa]; simp only [Bool.false_eq_true, ↓reduceIte]
            have := List.length_filter_le p bs; omega
          · cases hpb : p b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have := List.length_filter_le p bs; omega
            · simp only [↓reduceIte, List.length_cons]
              have := ihb hmb; omega
      exact aux l2 ha
    simp only [List.length_cons]; omega

/-- **MAIN THEOREM 3 (`z4Pow5_no_all_half_cube`) — `(ℤ/4ℤ)^5` All-Half-Cube UNSAT:**
    No 4-AP-free subset of `(ℤ/4ℤ)^5` (order `1,024`) can have ALL 32 fibers of size `16`
    (refuting uniform half-density `|S| = 512` in dimension `n = 5` via pure-kernel LRAT!). -/
theorem z4Pow5_no_all_half_cube (S : Fin (2 ^ 5 * 2 ^ 5) → Bool)
    (hfree : (Z4Pow 5).AP4Free S)
    (hall16 : ∀ c : Fin 32, subsetCard (sliceAt 5 S c) = 16) : False := by
  -- Step 1: By `half_slice_avoids_in_hyperplane`, every fiber `c` has a separating functional `findLam5Aux S c ∈ 1..31`!
  have hlam_spec : ∀ c : Fin 32,
      1 ≤ findLam5Aux S c ∧ findLam5Aux S c < 32 ∧
      ∀ d : Fin 32, avoidsDir 5 (sliceAt 5 S c) d = true → parityDot 5 (findLam5Aux S c) d.val = true := by
    intro c
    have hcard : 2 * subsetCard (sliceAt 5 S c) = 2 ^ 5 := by rw [hall16 c]
    obtain ⟨lam0, hlam0_lt, hcov0⟩ := half_slice_avoids_in_hyperplane (by decide) (sliceAt 5 S c) hcard
    let lGood := if lam0 = 0 then 1 else lam0
    have hlGood_cov : ∀ d : Fin 32, avoidsDir 5 (sliceAt 5 S c) d = true → parityDot 5 lGood d.val = true := by
      intro d hd
      by_cases h0 : lam0 = 0
      · exfalso
        have h := hcov0 d hd
        rw [h0, parityDot_zero_left] at h; cases h
      · simpa [lGood, h0] using hcov0 d hd
    have hlGood_ge : 1 ≤ lGood := by dsimp [lGood]; split <;> omega
    have hlGood_lt : lGood < 32 := by dsimp [lGood]; split <;> omega
    cases hfind : ((List.range 31).map (· + 1)).find? (predLam5 S c) with
    | none =>
      exfalso
      have hmem : lGood ∈ (List.range 31).map (· + 1) :=
        List.mem_map.mpr ⟨lGood - 1, List.mem_range.mpr (by omega), by omega⟩
      have hp : predLam5 S c lGood = true := List.all_eq_true.mpr fun d _ => by
        cases hav : avoidsDir 5 (sliceAt 5 S c) d
        · rfl
        · simp [hlGood_cov d hav]
      exact (List.find?_eq_none.mp hfind) lGood hmem hp
    | some l =>
      have hl_mem : l ∈ (List.range 31).map (· + 1) := List.mem_of_find?_eq_some hfind
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl_mem
      have hr_lt : r < 31 := List.mem_range.mp hr
      have hl_p : predLam5 S c (r + 1) = true := List.find?_some hfind
      have hfl : findLam5Aux S c = r + 1 := by unfold findLam5Aux; rw [hfind]
      refine ⟨by rw [hfl]; omega, by rw [hfl]; omega, fun d hd => ?_⟩
      rw [hfl]
      have hall := (List.all_eq_true.mp hl_p) d (List.mem_finRange d)
      rw [hd] at hall
      simpa using hall
  have hlam_pair : ∀ u v : Fin 32, u ≠ v →
      parityDot 5 (findLam5Aux S u) (u.val ^^^ v.val) = true ∨
      parityDot 5 (findLam5Aux S v) (u.val ^^^ v.val) = true := by
    intro u v hne
    let d32 : Fin 32 := ⟨u.val ^^^ v.val, xor_lt_32 u.isLt v.isLt⟩
    have hd_eq : (⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ : Fin (2 ^ 5)) = d32 := rfl
    rcases @ap4Free_avoids_cross 5 S hfree u v hne with hau | hav
    · rw [hd_eq] at hau
      exact Or.inl ((hlam_spec u).2.2 d32 hau)
    · rw [hd_eq] at hav
      exact Or.inr ((hlam_spec v).2.2 d32 hav)
  -- Step 2: Pick `b1 ∈ {1, 2, 3} ∩ ker(findLam5Aux S 0)`; edge `(0, b1)` forces `⟨findLam5Aux S b1, b1⟩ = 1`!
  let lam0 := findLam5Aux S ⟨0, by decide⟩
  have hlam0_ge := (hlam_spec ⟨0, by decide⟩).1
  have hlam0_lt := (hlam_spec ⟨0, by decide⟩).2.1
  have hex_b1 : ∃ b1 : Fin 32, b1.val ≠ 0 ∧ parityDot 5 lam0 b1.val = false := by
    cases ht0 : lam0.testBit 0
    · refine ⟨⟨1, by decide⟩, by decide, ?_⟩
      simp [parityDot, ht0, show (1 : Nat).testBit 0 = true from rfl,
        show (1 : Nat).testBit 1 = false from rfl, show (1 : Nat).testBit 2 = false from rfl,
        show (1 : Nat).testBit 3 = false from rfl, show (1 : Nat).testBit 4 = false from rfl]
    · cases ht1 : lam0.testBit 1
      · refine ⟨⟨2, by decide⟩, by decide, ?_⟩
        simp [parityDot, ht1, show (2 : Nat).testBit 0 = false from rfl,
          show (2 : Nat).testBit 1 = true from rfl, show (2 : Nat).testBit 2 = false from rfl,
          show (2 : Nat).testBit 3 = false from rfl, show (2 : Nat).testBit 4 = false from rfl]
      · refine ⟨⟨3, by decide⟩, by decide, ?_⟩
        simp [parityDot, ht0, ht1, show (3 : Nat).testBit 0 = true from rfl,
          show (3 : Nat).testBit 1 = true from rfl, show (3 : Nat).testBit 2 = false from rfl,
          show (3 : Nat).testBit 3 = false from rfl, show (3 : Nat).testBit 4 = false from rfl]
  obtain ⟨b1, hb1_ne, hb1_ker0⟩ := hex_b1
  let lam1 := findLam5Aux S b1
  have hlam1_ge := (hlam_spec b1).1
  have hlam1_lt := (hlam_spec b1).2.1
  have hb1_dot1 : parityDot 5 lam1 b1.val = true := by
    have h0ne : (⟨0, by decide⟩ : Fin 32) ≠ b1 := fun h => hb1_ne (congrArg Fin.val h).symm
    rcases hlam_pair ⟨0, by decide⟩ b1 h0ne with h0 | h1
    · simp only [Nat.zero_xor] at h0; rw [hb1_ker0] at h0; cases h0
    · simpa [Nat.zero_xor] using h1
  have hlam_ne : (⟨lam0, hlam0_lt⟩ : Fin 32) ≠ ⟨lam1, hlam1_lt⟩ := by
    intro heq
    have hv : lam0 = lam1 := congrArg Fin.val heq
    rw [← hv, hb1_ker0] at hb1_dot1; cases hb1_dot1
  -- Step 3: Build `GL(5, 𝔽_2)` basis `(b0, b1, b2, b3, b4)` normalizing `lam'(0) = 1` and `lam'(2) ∈ {2, 3}`!
  have hfb := findBasis5Complement_valid ⟨lam0, hlam0_lt⟩ ⟨lam1, hlam1_lt⟩
    (show (⟨lam0, hlam0_lt⟩ : Fin 32).val ≠ 0 by dsimp; omega)
    (show (⟨lam1, hlam1_lt⟩ : Fin 32).val ≠ 0 by dsimp; omega) hlam_ne
  rcases hfc : findBasis5Complement lam0 lam1 with ⟨b0, b2, b3, b4⟩
  rw [hfc] at hfb
  obtain ⟨hb0_lt, hb2_lt, hb3_lt, hb4_lt, hcomp⟩ := hfb
  let M : Fin 32 → Fin 32 := fun x =>
    ⟨linMap5 b0 b1.val b2 b3 b4 x.val, linMap5_lt hb0_lt b1.isLt hb2_lt hb3_lt hb4_lt⟩
  let lam' : Fin 32 → Nat := fun x => linMap5T b0 b1.val b2 b3 b4 (findLam5Aux S (M x))
  have hM0 : M ⟨0, by decide⟩ = ⟨0, by decide⟩ := by apply Fin.ext; simp [M, linMap5]
  have hM2 : M ⟨2, by decide⟩ = b1 := by
    apply Fin.ext; change linMap5 b0 b1.val b2 b3 b4 2 = b1.val; exact linMap5_2 _ _ _ _ _
  have hcomp_dots :
      parityDot 5 lam0 b0 = true ∧
      parityDot 5 lam0 b2 = false ∧ parityDot 5 lam1 b2 = false ∧
      parityDot 5 lam0 b3 = false ∧ parityDot 5 lam1 b3 = false ∧
      parityDot 5 lam0 b4 = false ∧ parityDot 5 lam1 b4 = false := by
    unfold isBasis5Complement at hcomp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcomp
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a2⟩, b2'⟩, a3⟩, b3'⟩, a4⟩, b4'⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcomp
    exact ⟨a0, a2, b2', a3, b3', a4, b4'⟩
  have hlam'0 : lam' ⟨0, by decide⟩ = 1 := by
    change linMap5T b0 b1.val b2 b3 b4 (findLam5Aux S (M ⟨0, by decide⟩)) = 1
    rw [hM0]
    unfold linMap5T
    change (if parityDot 5 lam0 b0 then 1 else 0) +
      (if parityDot 5 lam0 b1.val then 2 else 0) +
      (if parityDot 5 lam0 b2 then 4 else 0) +
      (if parityDot 5 lam0 b3 then 8 else 0) +
      (if parityDot 5 lam0 b4 then 16 else 0) = 1
    rw [hcomp_dots.1, hb1_ker0, hcomp_dots.2.1, hcomp_dots.2.2.2.1, hcomp_dots.2.2.2.2.2.1]
    rfl
  have hlam'2 : lam' ⟨2, by decide⟩ = 2 ∨ lam' ⟨2, by decide⟩ = 3 := by
    change linMap5T b0 b1.val b2 b3 b4 (findLam5Aux S (M ⟨2, by decide⟩)) = 2 ∨
      linMap5T b0 b1.val b2 b3 b4 (findLam5Aux S (M ⟨2, by decide⟩)) = 3
    rw [hM2]
    unfold linMap5T
    change ((if parityDot 5 lam1 b0 then 1 else 0) +
      (if parityDot 5 lam1 b1.val then 2 else 0) +
      (if parityDot 5 lam1 b2 then 4 else 0) +
      (if parityDot 5 lam1 b3 then 8 else 0) +
      (if parityDot 5 lam1 b4 then 16 else 0) = 2) ∨
      ((if parityDot 5 lam1 b0 then 1 else 0) +
      (if parityDot 5 lam1 b1.val then 2 else 0) +
      (if parityDot 5 lam1 b2 then 4 else 0) +
      (if parityDot 5 lam1 b3 then 8 else 0) +
      (if parityDot 5 lam1 b4 then 16 else 0) = 3)
    rw [hb1_dot1, hcomp_dots.2.2.1, hcomp_dots.2.2.2.2.1, hcomp_dots.2.2.2.2.2.2]
    cases parityDot 5 lam1 b0 <;> simp
  have hlam'_pair : ∀ x y : Fin 32, x ≠ y →
      parityDot 5 (lam' x) (x.val ^^^ y.val) = true ∨
      parityDot 5 (lam' y) (x.val ^^^ y.val) = true := by
    intro x y hne
    have hMne : M x ≠ M y := fun h =>
      hne (linMap5_inj_of_complement hb1_ker0 hb1_dot1 hcomp (congrArg Fin.val h))
    dsimp only [lam']
    rw [linMap5_adjoint, linMap5_adjoint, linMap5_xor]
    exact hlam_pair (M x) (M y) hMne
  have hlam'_ge : ∀ x : Fin 32, 1 ≤ lam' x := by
    intro x
    by_cases hz : lam' x = 0
    · exfalso
      have hMinj : ∀ a b : Fin 32, M a = M b → a = b := fun a b h =>
        linMap5_inj_of_complement hb1_ker0 hb1_dot1 hcomp (congrArg Fin.val h)
      have hndM : ((List.finRange 32).map M).Nodup := by
        have aux : ∀ l : List (Fin 32), l.Nodup → (l.map M).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a as ih =>
            intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
            exact ⟨fun hm => by obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact h.1 (hMinj y a hyx ▸ hy), ih h.2⟩
        exact aux _ (List.nodup_finRange 32)
      have hsurjM : ∀ y : Fin 32, y ∈ (List.finRange 32).map M := by
        intro y; by_cases hm : y ∈ (List.finRange 32).map M
        · exact hm
        · exfalso
          have hle := nodup_len_le_subset_5 (y :: (List.finRange 32).map M) (List.finRange 32)
            (List.nodup_cons.mpr ⟨hm, hndM⟩) (fun _ _ => List.mem_finRange _)
          simp at hle
      have hfnz := (hlam_spec (M x)).1
      have hflt := (hlam_spec (M x)).2.1
      have hfind_zero : findLam5Aux S (M x) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 5
        · have hmem : (⟨2 ^ i, Nat.pow_lt_pow_right (by decide) hi⟩ : Fin 32) ∈ (List.finRange 32).map M :=
            hsurjM _
          obtain ⟨w, _, hw⟩ := List.mem_map.mp hmem
          have hdot : parityDot 5 (findLam5Aux S (M x)) (M w).val = false := by
            rw [← linMap5_adjoint]; change parityDot 5 (lam' x) w.val = false; rw [hz, parityDot_zero_left]
          rw [hw] at hdot
          have hpow_dot : parityDot 5 (findLam5Aux S (M x)) (2 ^ i) = (findLam5Aux S (M x)).testBit i := by
            have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
            rcases h5 with rfl | rfl | rfl | rfl | rfl
            · simp [parityDot, show (1 : Nat).testBit 0 = true from rfl, show (1 : Nat).testBit 1 = false from rfl,
                    show (1 : Nat).testBit 2 = false from rfl, show (1 : Nat).testBit 3 = false from rfl,
                    show (1 : Nat).testBit 4 = false from rfl]
            · simp [parityDot, show (2 : Nat).testBit 0 = false from rfl, show (2 : Nat).testBit 1 = true from rfl,
                    show (2 : Nat).testBit 2 = false from rfl, show (2 : Nat).testBit 3 = false from rfl,
                    show (2 : Nat).testBit 4 = false from rfl]
            · simp [parityDot, show (4 : Nat).testBit 0 = false from rfl, show (4 : Nat).testBit 1 = false from rfl,
                    show (4 : Nat).testBit 2 = true from rfl, show (4 : Nat).testBit 3 = false from rfl,
                    show (4 : Nat).testBit 4 = false from rfl]
            · simp [parityDot, show (8 : Nat).testBit 0 = false from rfl, show (8 : Nat).testBit 1 = false from rfl,
                    show (8 : Nat).testBit 2 = false from rfl, show (8 : Nat).testBit 3 = true from rfl,
                    show (8 : Nat).testBit 4 = false from rfl]
            · simp [parityDot, show (16 : Nat).testBit 0 = false from rfl, show (16 : Nat).testBit 1 = false from rfl,
                    show (16 : Nat).testBit 2 = false from rfl, show (16 : Nat).testBit 3 = false from rfl,
                    show (16 : Nat).testBit 4 = true from rfl]
          rw [hpow_dot] at hdot; simpa using hdot
        · have hpow : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.zero_testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hflt hpow)]; rfl
      omega
    · omega
  -- Step 4: Build Boolean assignment `α : Nat → Bool` satisfying `z4Pow5CoreCNF`!
  have hlam'_lt : ∀ x : Fin 32, lam' x < 32 := fun x =>
    linMap5T_lt b0 b1.val b2 b3 b4 (findLam5Aux S (M x))
  let α (var : Nat) : Bool :=
    let u := var / 31
    let c := var % 31 + 1
    if hu : u < 32 then decide (lam' ⟨u, hu⟩ = c) else false
  have hα_x : ∀ (u c : Nat) (hu : u < 32), 1 ≤ c → c ≤ 31 →
      α (xVar5 u c) = decide (lam' ⟨u, hu⟩ = c) := by
    intro u c hu hc1 hc2
    unfold α xVar5
    have hdiv : (u * 31 + (c - 1)) / 31 = u := by omega
    have hmod : (u * 31 + (c - 1)) % 31 + 1 = c := by omega
    simp only [hdiv, hmod, hu, ↓reduceDIte]
  have hsat : evalCNF α z4Pow5CoreCNF = true := by
    unfold evalCNF z4Pow5CoreCNF
    rw [List.all_map]
    apply List.all_eq_true.mpr; intro tag htag
    have hval := (List.all_eq_true.mp z4Pow5CoreTags_valid) tag htag
    cases tag with
    | alo u =>
      have hu : u < 32 := of_decide_eq_true hval
      unfold Function.comp Z5ClauseTag.toClause evalClause
      apply List.any_eq_true.mpr
      have hge := hlam'_ge ⟨u, hu⟩
      have hlt := hlam'_lt ⟨u, hu⟩
      refine ⟨posLit (xVar5 u (lam' ⟨u, hu⟩)),
        List.mem_map.mpr ⟨lam' ⟨u, hu⟩,
          List.mem_map.mpr ⟨lam' ⟨u, hu⟩ - 1, List.mem_range.mpr (by omega), by omega⟩, rfl⟩, ?_⟩
      rw [evalLit_posLit, hα_x u (lam' ⟨u, hu⟩) hu hge (by omega)]
      exact decide_eq_true rfl
    | amo u c1 c2 =>
      have ⟨hu, hc1, hlt12, hc2⟩ := of_decide_eq_true hval
      unfold Function.comp Z5ClauseTag.toClause evalClause
      simp only [List.any_cons, List.any_nil, Bool.or_false, evalLit_negLit,
        hα_x u c1 hu hc1 (by omega), hα_x u c2 hu (by omega) hc2, Bool.or_eq_true]
      by_cases h1 : lam' ⟨u, hu⟩ = c1
      · right; simp [h1, show c1 ≠ c2 by omega]
      · left; simp [h1]
    | sym0 =>
      unfold Function.comp Z5ClauseTag.toClause evalClause
      simp only [List.any_cons, List.any_nil, Bool.or_false, evalLit_posLit,
        hα_x 0 1 (by decide) (by decide) (by decide)]
      exact decide_eq_true hlam'0
    | sym2 =>
      unfold Function.comp Z5ClauseTag.toClause evalClause
      simp only [List.any_cons, List.any_nil, Bool.or_false, evalLit_posLit,
        hα_x 2 2 (by decide) (by decide) (by decide),
        hα_x 2 3 (by decide) (by decide) (by decide), Bool.or_eq_true]
      rcases hlam'2 with h2 | h3
      · exact Or.inl (decide_eq_true h2)
      · exact Or.inr (decide_eq_true h3)
    | edge u v =>
      have ⟨huv, hv⟩ := of_decide_eq_true hval
      have hu : u < 32 := by omega
      unfold Function.comp Z5ClauseTag.toClause evalClause
      have hne_uv : (⟨u, hu⟩ : Fin 32) ≠ ⟨v, hv⟩ := fun h => by
        have hv' : u = v := congrArg Fin.val h; omega
      rcases hlam'_pair ⟨u, hu⟩ ⟨v, hv⟩ hne_uv with hpu | hpv
      · have hge := hlam'_ge ⟨u, hu⟩
        have hlt := hlam'_lt ⟨u, hu⟩
        apply List.any_eq_true.mpr
        refine ⟨posLit (xVar5 u (lam' ⟨u, hu⟩)), List.mem_append_left _ ?_, ?_⟩
        · apply List.mem_map.mpr
          refine ⟨lam' ⟨u, hu⟩, List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨lam' ⟨u, hu⟩ - 1, List.mem_range.mpr (by omega), by omega⟩,
             by rw [pdot_eq_parityDot]; exact hpu⟩, rfl⟩
        · rw [evalLit_posLit, hα_x u _ hu hge (by omega)]; exact decide_eq_true rfl
      · have hge := hlam'_ge ⟨v, hv⟩
        have hlt := hlam'_lt ⟨v, hv⟩
        apply List.any_eq_true.mpr
        refine ⟨posLit (xVar5 v (lam' ⟨v, hv⟩)), List.mem_append_right _ ?_, ?_⟩
        · apply List.mem_map.mpr
          refine ⟨lam' ⟨v, hv⟩, List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨lam' ⟨v, hv⟩ - 1, List.mem_range.mpr (by omega), by omega⟩,
             by rw [pdot_eq_parityDot]; exact hpv⟩, rfl⟩
        · rw [evalLit_posLit, hα_x v _ hv hge (by omega)]; exact decide_eq_true rfl
  exact lrat_unsat_sound 992 z4Pow5CoreCNF z4Pow5AllHalfSteps z4Pow5AllHalf_lrat_ok α hsat

/-! ## Section 7. Unified Three-Phase Dichotomy & Negative Tamper Controls -/

/-- **UNIFIED THREE-PHASE TRANSITION FOR `α_4((ℤ/4ℤ)^n)` (`z4Pow_three_phase_transition`):**
    1. **Phase I (`n ∈ {1, 2, 3}`):** Strictly above half-density, `α_4((ℤ/4ℤ)^n) = 2^(n-1)(2^n + 1)` (`3, 10, 36`).
    2. **Phase II (`n = 4`):** Exact half-density `α_4((ℤ/4ℤ)^4) = 128 = |G|/2` with uniform all-8 fiber rigidity.
    3. **Phase III (`n = 5` & `∀ n ≥ 8`):** Zero all-half-cube configurations in `(ℤ/4ℤ)^5`, and
       unconditional sub-half collapse `α_4((ℤ/4ℤ)^n) ≤ 2^(2n-1) - (2^(n-1) - (n+1)^2 - 1) < |G|/2`
       for EVERY `n ≥ 8`! -/
theorem z4Pow_three_phase_transition :
    (Z4.ExactMax 3 ∧ Z4xZ4.ExactMax 10 ∧ Z4xZ4xZ4.ExactMax 36) ∧
    ((Z4Pow 4).ExactMax 128 ∧
      ∀ S, (Z4Pow 4).AP4Free S → subsetCard S = 128 → ∀ c : Fin 16, subsetCard (sliceAt 4 S c) = 8) ∧
    ((∀ S, (Z4Pow 5).AP4Free S → ¬ (∀ c : Fin 32, subsetCard (sliceAt 5 S c) = 16)) ∧
      ∀ n : Nat, 8 ≤ n → ∀ S, (Z4Pow n).AP4Free S →
        subsetCard S + (2 ^ (n - 1) - (n + 1) * (n + 1) - 1) ≤ 2 ^ (2 * n - 1) ∧
        subsetCard S < 2 ^ (2 * n - 1)) :=
  ⟨z4Pow_sharp_dichotomy.2.1,
   ⟨exact_Z4Pow4_128, z4Pow4_uniform_half_fiber_rigidity⟩,
   ⟨fun S hfree hall => z4Pow5_no_all_half_cube S hfree hall,
    fun _ hn S hfree => z4Pow_sub_half_collapse_all_ge_8 hn S hfree⟩⟩

/-- Negative tamper control: adding element `1 = (c=0, v=1)` (which has `⟨11, 1⟩ = 1`)
    to `witnessZ4Pow4` increases size to `129` and immediately violates `(Z4Pow 4).AP4Free`! -/
def witnessZ4Pow4_tampered (x : Fin (2 ^ 4 * 2 ^ 4)) : Bool :=
  witnessZ4Pow4 x || decide (x.val = 1)

theorem witnessZ4Pow4_tampered_card : subsetCard witnessZ4Pow4_tampered = 129 := by
  decide

theorem witnessZ4Pow4_tampered_not_ap4Free : ¬ (Z4Pow 4).AP4Free witnessZ4Pow4_tampered := by
  intro hfree
  have hle := upper_Z4Pow4_128 witnessZ4Pow4_tampered hfree
  rw [witnessZ4Pow4_tampered_card] at hle
  omega

end Z4Pow4Exact128
