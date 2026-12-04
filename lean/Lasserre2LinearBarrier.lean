import Lasserre2Cert

/-!
# Unconditional Linear Order-2 Lasserre Barrier on `H_3(N)`: `L_2^+(H_3(N)) ≥ N / 16` (`Q7` SDP Half)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`, with `muLin_nonneg`, `muLin_sumObj`, and
`quadSOS_eq_bilinear` strictly `[propext, Quot.sound]`) proof resolving the Order-2 Lasserre /
Degree-4 Sum-of-Squares linear-blindness question (**Atlas Tier-A Open Problem `Q7`, SDP half**)
directly on the exact `Lasserre2Cert.FeasibleL2` model for **every** `N : Nat`:

## Main Theorem (`lasserre2_linear_barrier_all_N`)
For **every** `N : Nat`, there exists an explicit integer-scaled degree-4 Boolean moment vector
`muLin : Supp4 → Int` at denominator `D = 655360` such that:
1. `FeasibleL2 N 655360 muLin` (normalization `μ(∅) = 655360`, exact 3-AP vanishing `μ(S) = 0`,
   and positive semidefinite order-2 moment matrix `v^T M_2(μ) v ≥ 0` for all `v : Row2 → Int`),
2. `∀ S : Supp4, 0 ≤ muLin S` (non-negative moments, hence feasible for the stronger
   non-negative Lasserre relaxation `L_2^+(H_3(N))` as well as `L_2(H_3(N))`),
3. `16 * sumObj N muLin = (N : Int) * 655360`, i.e., `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 16`.

## Proof Architecture (Purely Rational Physical-Space Sum-of-Squares + Diagonal Dominance)
At density `α = 1/16` scaled by `D = 655360 = 10 * 256^2`:
- `μ(∅) = 655360`, `μ({i}) = 40960`, `μ({i, j}) = 2560`,
- `μ({a, b, c}) = 160` if 3-AP-free else `0`,
- `μ({a, b, c, d}) = 10 + 2 * S_mm(Q) + S_ee(Q)` if 3-AP-free else `0`,
where `S_mm(Q)` counts additive-quadruple pairings (`a + d = b + c`) and `S_ee(Q)` counts
shared outer 3-AP completions (`2 x₁ - x₂ = 2 y₁ - y₂`) across the three partitions of `Q`.

The exact quadratic form `quadL2 N muLin v` decomposes identically as:
```
  quadL2 N muLin v
    = 10 * (256 v_∅ + 16 ∑ v_i + ∑ v_e)^2
    +  2 * ∑_{z ∈ [-N, 2N)} (80 v_z + 5 A_z - M_{2z})^2
    +  1 * ∑_{z ∈ [-N, 2N)} (160 v_z + 10 A_z - E_z)^2
    +  2 * ∑_{s odd} M_s^2
    +  1 * ∑_{d=1}^{N-1} (G_d + G_{2d})^2  +  ∑_{d odd} G_d^2
    +  1 * ∑_{z=0}^{3N-1} W_z^2
    +  ∑_{e} 2242 * v_e^2  +  ∑_{e ≠ f} R(e, f) * v_e * v_f.
```
All entries involving `∅` or singletons cancel identically (`0` error); all disjoint 3-AP-free
pair-pair entries cancel identically (`0` error); and for every pair `e = (a, b)`, every
nonzero residual `R(e, f)` lies on an intersection of two distinct lines among 4 overlap,
12 3-AP, and 12 shadow lines, yielding the uniform row-sum bound
`∑_{f ≠ e} |R(e, f)| ≤ 1928 ≤ 2242` for all `N : Nat`. Elementary integer Cauchy–Schwarz
(`2 * R * x * y + |R| * (x^2 + y^2) ≥ 0`) closes `quadL2 N muLin v ≥ 0` with zero Fourier
transforms, zero primes, zero floating point, and zero external dependencies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2LinearBarrier

open Lasserre2Cert

/-! ## Section 1. Elementary Integer & Sum Helpers -/

def bInt (p : Prop) [Decidable p] : Int := if p then 1 else 0

theorem bInt_nonneg (p : Prop) [Decidable p] : 0 ≤ bInt p := by
  unfold bInt; split <;> omega

theorem bInt_le_one (p : Prop) [Decidable p] : bInt p ≤ 1 := by
  unfold bInt; split <;> omega

theorem bInt_pos {p : Prop} [Decidable p] (h : p) : bInt p = 1 := by
  unfold bInt; exact ite_eq_left h

theorem bInt_neg {p : Prop} [Decidable p] (h : ¬ p) : bInt p = 0 := by
  unfold bInt; exact ite_eq_right h

theorem bInt_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bInt p = bInt q := by
  by_cases hp : p
  · rw [bInt_pos hp, bInt_pos (h.mp hp)]
  · rw [bInt_neg hp, bInt_neg (fun hq => hp (h.mpr hq))]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h1 := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h1
    exact h1

theorem abs_int_def (x : Int) : (Int.natAbs x : Int) = if 0 ≤ x then x else -x := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
    simp [hneg]

theorem neg_abs_mul_le (r x y : Int) :
    -(Int.natAbs r : Int) * (x * x + y * y) ≤ 2 * (x * y * r) := by
  have habs := abs_int_def r
  by_cases hr : 0 ≤ r
  · rw [ite_eq_left hr] at habs
    rw [habs]
    have hsq : 0 ≤ (x + y) * (x + y) := sq_nonneg (x + y)
    have hmul : 0 ≤ r * ((x + y) * (x + y)) := Int.mul_nonneg hr hsq
    have hexp : r * ((x + y) * (x + y)) = r * (x * x + y * y) + 2 * (x * y * r) := by
      have h1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
        omega
      rw [h1, Int.mul_add]
      have h2 : r * (2 * (x * y)) = 2 * (x * y * r) := by ac_rfl
      rw [h2]
    have hnm : -r * (x * x + y * y) = -(r * (x * x + y * y)) := Int.neg_mul r _
    omega
  · rw [ite_eq_right hr] at habs
    rw [habs]
    have hmr : 0 ≤ -r := by omega
    have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
    have hmul : 0 ≤ (-r) * ((x - y) * (x - y)) := Int.mul_nonneg hmr hsq
    have hexp : (-r) * ((x - y) * (x - y)) = (-r) * (x * x + y * y) + 2 * (x * y * r) := by
      have h1 : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
        omega
      rw [h1, Int.mul_sub]
      have h2 : (-r) * (2 * (x * y)) = -(2 * (x * y * r)) := by
        rw [Int.neg_mul]; congr 1; ac_rfl
      rw [h2]; omega
    have hnm : -(-r) * (x * x + y * y) = -((-r) * (x * x + y * y)) := Int.neg_mul (-r) _
    omega

theorem sumRange_sub_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i - g i) = sumRange N f - sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumPairs_sub_fn (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun a b => f a b - g a b) = sumPairs N f - sumPairs N g := by
  unfold sumPairs
  rw [← sumRange_sub_fn]
  exact sumRange_congr (fun b _ => sumRange_sub_fn b _ _)

theorem sumPairs_nonneg {N : Nat} {f : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → 0 ≤ f a b) : 0 ≤ sumPairs N f := by
  unfold sumPairs
  exact sumRange_nonneg (fun b hb => sumRange_nonneg (fun a ha => h a b ha hb))

theorem sumPairs_eq_zero {N : Nat} {f : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b = 0) : sumPairs N f = 0 := by
  unfold sumPairs
  exact sumRange_eq_zero (fun b hb => sumRange_eq_zero (fun a ha => h a b ha hb))

theorem sumPairs_swap (N : Nat) (f : Nat → Nat → Nat → Nat → Int) :
    sumPairs N (fun a b => sumPairs N (fun c d => f a b c d)) =
    sumPairs N (fun c d => sumPairs N (fun a b => f a b c d)) := by
  rw [sumPairs_eq_sumRange]
  have h1 : ∀ a, a < N →
      sumRange N (fun b => if a < b then sumPairs N (fun c d => f a b c d) else 0) =
      sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
        if a < b ∧ c < d then f a b c d else 0))) := by
    intro a _
    apply sumRange_congr; intro b _
    by_cases hab : a < b
    · rw [ite_eq_left hab, sumPairs_eq_sumRange]
      apply sumRange_congr; intro c _
      apply sumRange_congr; intro d _
      by_cases hcd : c < d <;> simp [hab, hcd]
    · rw [ite_eq_right hab]
      symm
      exact sumRange_eq_zero (fun c _ => sumRange_eq_zero (fun d _ => by simp [hab]))
  rw [sumRange_congr h1]
  have s1 : ∀ a, a < N →
      sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
        if a < b ∧ c < d then f a b c d else 0))) =
      sumRange N (fun c => sumRange N (fun b => sumRange N (fun d =>
        if a < b ∧ c < d then f a b c d else 0))) :=
    fun a _ => sumRange_swap N N _
  rw [sumRange_congr s1, sumRange_swap]
  have s2 : ∀ c, c < N →
      sumRange N (fun a => sumRange N (fun b => sumRange N (fun d =>
        if a < b ∧ c < d then f a b c d else 0))) =
      sumRange N (fun a => sumRange N (fun d => sumRange N (fun b =>
        if a < b ∧ c < d then f a b c d else 0))) :=
    fun c _ => sumRange_congr (fun a _ => sumRange_swap N N _)
  rw [sumRange_congr s2]
  have s3 : ∀ c, c < N →
      sumRange N (fun a => sumRange N (fun d => sumRange N (fun b =>
        if a < b ∧ c < d then f a b c d else 0))) =
      sumRange N (fun d => sumRange N (fun a => sumRange N (fun b =>
        if a < b ∧ c < d then f a b c d else 0))) :=
    fun c _ => sumRange_swap N N _
  rw [sumRange_congr s3]
  symm
  rw [sumPairs_eq_sumRange]
  apply sumRange_congr; intro c _
  apply sumRange_congr; intro d _
  by_cases hcd : c < d
  · rw [ite_eq_left hcd, sumPairs_eq_sumRange]
    apply sumRange_congr; intro a _
    apply sumRange_congr; intro b _
    by_cases hab : a < b <;> simp [hab, hcd]
  · rw [ite_eq_right hcd]
    symm
    exact sumRange_eq_zero (fun a _ => sumRange_eq_zero (fun b _ => by simp [hcd]))

theorem sumPairs_single {N a b : Nat} (hab : a < b) (hb : b < N) (f : Nat → Nat → Int) :
    sumPairs N (fun c d => if c = a ∧ d = b then f c d else 0) = f a b := by
  unfold sumPairs
  have hc : ∀ d, d < N →
      sumRange d (fun c => if c = a ∧ d = b then f c d else 0) =
      if d = b then f a b else 0 := by
    intro d _
    by_cases hdb : d = b
    · subst hdb
      have hi : ∀ c, c < d → (if c = a ∧ d = d then f c d else 0) = if c = a then f c d else 0 := by
        intro c _; simp
      rw [sumRange_congr hi, sumRange_single hab]
      simp
    · simp only [ite_eq_right hdb]
      exact sumRange_eq_zero (fun c _ => by simp [hdb])
  rw [sumRange_congr hc, sumRange_single hb]

theorem sumRange_bInt_unique {K : Nat} {P : Nat → Prop} [∀ k, Decidable (P k)]
    (huniq : ∀ k₁ k₂, k₁ < K → k₂ < K → P k₁ → P k₂ → k₁ = k₂) :
    sumRange K (fun k => bInt (P k)) ≤ 1 := by
  induction K with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ]
    by_cases hm : P m
    · have hzero : sumRange m (fun k => bInt (P k)) = 0 := by
        apply sumRange_eq_zero; intro k hk
        have hnot : ¬ P k := fun hpk => by
          have := huniq k m (by omega) (by omega) hpk hm; omega
        exact bInt_neg hnot
      rw [hzero]
      have := bInt_le_one (P m)
      omega
    · rw [bInt_neg hm]
      have hih := ih (fun k₁ k₂ h1 h2 hp1 hp2 => huniq k₁ k₂ (by omega) (by omega) hp1 hp2)
      omega

theorem sumPairs_bInt_unique {N : Nat} {P : Nat → Nat → Prop} [∀ c d, Decidable (P c d)]
    (huniq : ∀ c₁ d₁ c₂ d₂, c₁ < d₁ → d₁ < N → c₂ < d₂ → d₂ < N →
      P c₁ d₁ → P c₂ d₂ → c₁ = c₂ ∧ d₁ = d₂) :
    sumPairs N (fun c d => bInt (P c d)) ≤ 1 := by
  unfold sumPairs
  have step : ∀ M, M ≤ N →
      sumRange M (fun d => sumRange d (fun c => bInt (P c d))) ≤ 1 := by
    intro M hMN
    induction M with
    | zero => simp [sumRange]
    | succ m ih =>
      rw [sumRange_succ]
      by_cases hex : ∃ c, c < m ∧ P c m
      · rcases hex with ⟨c0, hc0, hpc0⟩
        have hprev : sumRange m (fun d => sumRange d (fun c => bInt (P c d))) = 0 := by
          apply sumRange_eq_zero; intro d hd
          apply sumRange_eq_zero; intro c hc
          have hnot : ¬ P c d := fun hpc => by
            have := huniq c d c0 m hc (by omega) hc0 (by omega) hpc hpc0
            omega
          exact bInt_neg hnot
        have hrow : sumRange m (fun c => bInt (P c m)) ≤ 1 := by
          apply sumRange_bInt_unique
          intro c₁ c₂ h1 h2 hp1 hp2
          exact (huniq c₁ m c₂ m h1 (by omega) h2 (by omega) hp1 hp2).1
        rw [hprev]; omega
      · have hrow : sumRange m (fun c => bInt (P c m)) = 0 := by
          apply sumRange_eq_zero; intro c hc
          have hnot : ¬ P c m := fun hpc => hex ⟨c, hc, hpc⟩
          exact bInt_neg hnot
        rw [hrow]
        have hih := ih (by omega)
        omega
  exact step N (Nat.le_refl N)

theorem sumRange_ite_eq (K k0 : Nat) (hk0 : k0 < K) :
    sumRange K (fun k => bInt (k = k0)) = 1 := by
  have hc : ∀ k, k < K → bInt (k = k0) = if k = k0 then 1 else 0 := fun _ _ => rfl
  rw [sumRange_congr hc, sumRange_single hk0]

theorem sumRange_ite_eq_int (K : Nat) (t : Int) (hlo : 0 ≤ t) (hhi : t < (K : Int)) :
    sumRange K (fun k => bInt ((k : Int) = t)) = 1 := by
  have hk0 : t.toNat < K := by omega
  have hc : ∀ k, k < K → bInt ((k : Int) = t) = bInt (k = t.toNat) :=
    fun k _ => bInt_iff (by omega)
  rw [sumRange_congr hc, sumRange_ite_eq K t.toNat hk0]

theorem sumRange_ite_eq_int_shift (N : Nat) (t : Int) (hlo : -(N : Int) ≤ t) (hhi : t < 2 * (N : Int)) :
    sumRange (3 * N) (fun z => bInt ((z : Int) - (N : Int) = t)) = 1 := by
  have hc : ∀ z, z < 3 * N →
      bInt ((z : Int) - (N : Int) = t) = bInt ((z : Int) = t + (N : Int)) :=
    fun z _ => bInt_iff (by omega)
  rw [sumRange_congr hc, sumRange_ite_eq_int (3 * N) (t + (N : Int)) (by omega) (by omega)]

/-! ## Section 2. The Explicit Moment Vector `muLin` (`D = 655360`, Density `1/16`) -/

/-- Count shared outer 3-AP endpoints between two pairs `(x1, x2)` and `(y1, y2)` in `ℤ`. -/
def pairEE (x1 x2 y1 y2 : Int) : Int :=
  bInt (2 * x1 - x2 = 2 * y1 - y2) +
  bInt (2 * x1 - x2 = 2 * y2 - y1) +
  bInt (2 * x2 - x1 = 2 * y1 - y2) +
  bInt (2 * x2 - x1 = 2 * y2 - y1)

/-- Total shared outer 3-AP endpoints across all 3 partitions of a sorted 4-set `{a, b, c, d}`. -/
def see4 (a b c d : Nat) : Int :=
  pairEE a b c d + pairEE a c b d + pairEE a d b c

/-- Additive-quadruple indicator on a sorted 4-set `a < b < c < d`: only `a + d = b + c` is possible. -/
def smm4 (a b c d : Nat) : Int :=
  bInt (a + d = b + c)

/-- Explicit integer-scaled degree-4 moment functional at denominator `D = 655360` (`α = 1/16`). -/
def muLin : Supp4 → Int
  | .s0 => 655360
  | .s1 _ => 40960
  | .s2 _ _ => 2560
  | .s3 a b c => if a + c == 2 * b then 0 else 160
  | .s4 a b c d =>
      if (a + c == 2 * b) || (a + d == 2 * b) || (a + d == 2 * c) || (b + d == 2 * c) then 0
      else 10 + 2 * smm4 a b c d + see4 a b c d

theorem muLin_nonneg (S : Supp4) : 0 ≤ muLin S := by
  cases S with
  | s0 => change (0 : Int) ≤ 655360; omega
  | s1 _ => change (0 : Int) ≤ 40960; omega
  | s2 _ _ => change (0 : Int) ≤ 2560; omega
  | s3 a b c =>
    change 0 ≤ if (a + c == 2 * b) = true then (0 : Int) else 160
    split <;> omega
  | s4 a b c d =>
    change 0 ≤ if ((a + c == 2 * b) || (a + d == 2 * b) || (a + d == 2 * c) || (b + d == 2 * c)) = true
               then (0 : Int) else 10 + 2 * smm4 a b c d + see4 a b c d
    split
    · omega
    · unfold smm4 see4 pairEE
      have h0 := bInt_nonneg (a + d = b + c)
      have h1 := bInt_nonneg (2 * (a : Int) - b = 2 * c - d)
      have h2 := bInt_nonneg (2 * (a : Int) - b = 2 * d - c)
      have h3 := bInt_nonneg (2 * (b : Int) - a = 2 * c - d)
      have h4 := bInt_nonneg (2 * (b : Int) - a = 2 * d - c)
      have h5 := bInt_nonneg (2 * (a : Int) - c = 2 * b - d)
      have h6 := bInt_nonneg (2 * (a : Int) - c = 2 * d - b)
      have h7 := bInt_nonneg (2 * (c : Int) - a = 2 * b - d)
      have h8 := bInt_nonneg (2 * (c : Int) - a = 2 * d - b)
      have h9 := bInt_nonneg (2 * (a : Int) - d = 2 * b - c)
      have h10 := bInt_nonneg (2 * (a : Int) - d = 2 * c - b)
      have h11 := bInt_nonneg (2 * (d : Int) - a = 2 * b - c)
      have h12 := bInt_nonneg (2 * (d : Int) - a = 2 * c - b)
      omega

theorem muLin_ap_zero (S : Supp4) (h : S.has3AP = true) : muLin S = 0 := by
  cases S with
  | s0 | s1 _ | s2 _ _ => simp [Supp4.has3AP] at h
  | s3 a b c => simp [Supp4.has3AP] at h; simp [muLin, h]
  | s4 a b c d => simp [Supp4.has3AP] at h; simp [muLin, h]

theorem muLin_sumObj (N : Nat) : 16 * sumObj N muLin = (N : Int) * 655360 := by
  unfold sumObj
  have hc : ∀ i, i < N → muLin (.s1 i) = 40960 := fun _ _ => rfl
  rw [sumRange_congr hc, sumRange_const]
  omega

/-! ## Section 3. Explicit Physical-Space Sum-of-Squares Kernel `Q_SOS` -/

def w0 : Row2 → Int
  | .empty => 256
  | .one _ => 16
  | .two _ _ => 1

def w1a (N z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => if (i : Int) = (z : Int) - (N : Int) then 80 else 0
  | .two a b =>
      5 * (bInt ((a : Int) = (z : Int) - (N : Int)) + bInt ((b : Int) = (z : Int) - (N : Int)))
      - bInt ((a : Int) + (b : Int) = 2 * ((z : Int) - (N : Int)))

def w1b (N z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => if (i : Int) = (z : Int) - (N : Int) then 160 else 0
  | .two a b =>
      10 * (bInt ((a : Int) = (z : Int) - (N : Int)) + bInt ((b : Int) = (z : Int) - (N : Int)))
      - (bInt (2 * (a : Int) - (b : Int) = (z : Int) - (N : Int))
         + bInt (2 * (b : Int) - (a : Int) = (z : Int) - (N : Int)))

def wOddM (s : Nat) : Row2 → Int
  | .two a b => if s % 2 = 1 ∧ a + b = s then 1 else 0
  | _ => 0

def wGap (d : Nat) : Row2 → Int
  | .two a b => if 0 < d ∧ (b - a = d ∨ b - a = 2 * d) then 1 else 0
  | _ => 0

def wOddGap (d : Nat) : Row2 → Int
  | .two a b => if d % 2 = 1 ∧ b - a = d then 1 else 0
  | _ => 0

def wW (z : Nat) : Row2 → Int
  | .two a b => bInt (2 * a + b = z) + bInt (a + 2 * b = z)
  | _ => 0

def quadSOS (N : Nat) (v : Row2 → Int) : Int :=
  10 * (sumRows N (fun I => w0 I * v I)) * (sumRows N (fun I => w0 I * v I))
  + 2 * sumRange (3 * N) (fun z =>
      let s := sumRows N (fun I => w1a N z I * v I); s * s)
  + sumRange (3 * N) (fun z =>
      let s := sumRows N (fun I => w1b N z I * v I); s * s)
  + 2 * sumRange (2 * N) (fun s =>
      let t := sumRows N (fun I => wOddM s I * v I); t * t)
  + sumRange N (fun d =>
      let t := sumRows N (fun I => wGap d I * v I); t * t)
  + sumRange N (fun d =>
      let t := sumRows N (fun I => wOddGap d I * v I); t * t)
  + sumRange (3 * N) (fun z =>
      let t := sumRows N (fun I => wW z I * v I); t * t)

theorem quadSOS_nonneg (N : Nat) (v : Row2 → Int) : 0 ≤ quadSOS N v := by
  unfold quadSOS
  have h0 : 0 ≤ 10 * (sumRows N (fun I => w0 I * v I)) * (sumRows N (fun I => w0 I * v I)) := by
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (by decide) (sq_nonneg _)
  have h1 : 0 ≤ 2 * sumRange (3 * N) (fun z =>
      (sumRows N (fun I => w1a N z I * v I)) * (sumRows N (fun I => w1a N z I * v I))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sq_nonneg _))
  have h2 : 0 ≤ sumRange (3 * N) (fun z =>
      (sumRows N (fun I => w1b N z I * v I)) * (sumRows N (fun I => w1b N z I * v I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ 2 * sumRange (2 * N) (fun s =>
      (sumRows N (fun I => wOddM s I * v I)) * (sumRows N (fun I => wOddM s I * v I))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sq_nonneg _))
  have h4 : 0 ≤ sumRange N (fun d =>
      (sumRows N (fun I => wGap d I * v I)) * (sumRows N (fun I => wGap d I * v I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  have h5 : 0 ≤ sumRange N (fun d =>
      (sumRows N (fun I => wOddGap d I * v I)) * (sumRows N (fun I => wOddGap d I * v I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  have h6 : 0 ≤ sumRange (3 * N) (fun z =>
      (sumRows N (fun I => wW z I * v I)) * (sumRows N (fun I => wW z I * v I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  dsimp only
  omega

def qMat (N : Nat) (I J : Row2) : Int :=
  10 * w0 I * w0 J
  + 2 * sumRange (3 * N) (fun z => w1a N z I * w1a N z J)
  + sumRange (3 * N) (fun z => w1b N z I * w1b N z J)
  + 2 * sumRange (2 * N) (fun s => wOddM s I * wOddM s J)
  + sumRange N (fun d => wGap d I * wGap d J)
  + sumRange N (fun d => wOddGap d I * wOddGap d J)
  + sumRange (3 * N) (fun z => wW z I * wW z J)

private theorem expand_sq_family (N K : Nat) (w : Nat → Row2 → Int) (v : Row2 → Int) :
    sumRange K (fun k => (sumRows N (fun I => w k I * v I)) * (sumRows N (fun I => w k I * v I))) =
    sumRows N (fun I => sumRows N (fun J => v I * v J * sumRange K (fun k => w k I * w k J))) := by
  have h1 : ∀ k, k < K →
      (sumRows N (fun I => w k I * v I)) * (sumRows N (fun I => w k I * v I)) =
      sumRows N (fun I => sumRows N (fun J => (w k I * v I) * (w k J * v J))) :=
    fun k _ => (sumRows_mul_sumRows N (fun I => w k I * v I) (fun J => w k J * v J)).symm
  rw [sumRange_congr h1, ← sumRows_swap_sumRange]
  apply sumRows_congr; intro I _
  rw [← sumRows_swap_sumRange]
  apply sumRows_congr; intro J _
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro k _
  ac_rfl

theorem quadSOS_eq_bilinear (N : Nat) (v : Row2 → Int) :
    quadSOS N v = sumRows N (fun I => sumRows N (fun J => v I * v J * qMat N I J)) := by
  unfold quadSOS qMat
  have h0 : 10 * (sumRows N (fun I => w0 I * v I)) * (sumRows N (fun I => w0 I * v I)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (10 * w0 I * w0 J))) := by
    rw [Int.mul_assoc, ← sumRows_mul_sumRows, ← sumRows_mul_left]
    apply sumRows_congr; intro I _
    rw [← sumRows_mul_left]
    apply sumRows_congr; intro J _
    ac_rfl
  have h1 := expand_sq_family N (3 * N) (w1a N) v
  have h2 := expand_sq_family N (3 * N) (w1b N) v
  have h3 := expand_sq_family N (2 * N) wOddM v
  have h4 := expand_sq_family N N wGap v
  have h5 := expand_sq_family N N wOddGap v
  have h6 := expand_sq_family N (3 * N) wW v
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6]
  have hm2 : ∀ (f : Row2 → Row2 → Int),
      2 * sumRows N (fun I => sumRows N (fun J => f I J)) =
      sumRows N (fun I => sumRows N (fun J => 2 * f I J)) := by
    intro f
    rw [← sumRows_mul_left]
    exact sumRows_congr (fun I _ => (sumRows_mul_left N 2 (f I)).symm)
  rw [hm2, hm2]
  have hadd : ∀ (f g : Row2 → Row2 → Int),
      sumRows N (fun I => sumRows N (fun J => f I J)) +
      sumRows N (fun I => sumRows N (fun J => g I J)) =
      sumRows N (fun I => sumRows N (fun J => f I J + g I J)) := by
    intro f g
    rw [← sumRows_add_fn]
    exact sumRows_congr (fun I _ => (sumRows_add_fn N (f I) (g I)).symm)
  rw [hadd, hadd, hadd, hadd, hadd, hadd]
  apply sumRows_congr; intro I _
  apply sumRows_congr; intro J _
  simp only [Int.mul_add]
  have a1 : 2 * (v I * v J * sumRange (3 * N) (fun z => w1a N z I * w1a N z J)) =
      v I * v J * (2 * sumRange (3 * N) (fun z => w1a N z I * w1a N z J)) := by ac_rfl
  have a2 : 2 * (v I * v J * sumRange (2 * N) (fun s => wOddM s I * wOddM s J)) =
      v I * v J * (2 * sumRange (2 * N) (fun s => wOddM s I * wOddM s J)) := by ac_rfl
  rw [a1, a2]

/-! ## Section 4. Exact Closed-Form Evaluation of `qMat N I J` -/

def ovCount (a b c d : Nat) : Int :=
  bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d)

def crossCount (a b c d : Nat) : Int :=
  bInt (a + b = 2 * c) + bInt (a + b = 2 * d) +
  bInt (c + d = 2 * a) + bInt (c + d = 2 * b) +
  bInt (2 * (a : Int) - b = c) + bInt (2 * (b : Int) - a = c) +
  bInt (2 * (a : Int) - b = d) + bInt (2 * (b : Int) - a = d) +
  bInt (2 * (c : Int) - d = a) + bInt (2 * (d : Int) - c = a) +
  bInt (2 * (c : Int) - d = b) + bInt (2 * (d : Int) - c = b)

def shadowSum (a b c d : Nat) : Int :=
  2 * bInt (a + b = c + d) + pairEE a b c d +
  2 * bInt (b - a = d - c) + bInt (b - a = 2 * (d - c)) + bInt (d - c = 2 * (b - a)) +
  bInt (2 * a + b = 2 * c + d) + bInt (2 * a + b = c + 2 * d) +
  bInt (a + 2 * b = 2 * c + d) + bInt (a + 2 * b = c + 2 * d)

def qPair (a b c d : Nat) : Int :=
  10 + 150 * ovCount a b c d - 10 * crossCount a b c d + shadowSum a b c d

private theorem sumRange_bInt_pair_eq (K : Nat) (u v : Int)
    (hlo : 0 ≤ u) (hhi : u < (K : Int)) :
    sumRange K (fun k => bInt ((k : Int) = u) * bInt ((k : Int) = v)) = bInt (u = v) := by
  by_cases huv : u = v
  · subst huv
    have hc : ∀ k, k < K → bInt ((k : Int) = u) * bInt ((k : Int) = u) = bInt ((k : Int) = u) := by
      intro k _; unfold bInt; split <;> decide
    rw [sumRange_congr hc, sumRange_ite_eq_int K u hlo hhi, bInt_pos rfl]
  · have hc : ∀ k, k < K → bInt ((k : Int) = u) * bInt ((k : Int) = v) = 0 := by
      intro k _
      by_cases hku : (k : Int) = u
      · rw [bInt_neg (show ¬ ((k : Int) = v) by omega), Int.mul_zero]
      · rw [bInt_neg hku, Int.zero_mul]
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl), bInt_neg huv]

private theorem sumRange_bInt_shift_eq (N : Nat) (u v : Int)
    (hlo : -(N : Int) ≤ u) (hhi : u < 2 * (N : Int)) :
    sumRange (3 * N) (fun z =>
      bInt (u = (z : Int) - (N : Int)) * bInt (v = (z : Int) - (N : Int))) = bInt (u = v) := by
  have hc : ∀ z, z < 3 * N →
      bInt (u = (z : Int) - (N : Int)) * bInt (v = (z : Int) - (N : Int)) =
      bInt ((z : Int) = u + (N : Int)) * bInt ((z : Int) = v + (N : Int)) := by
    intro z _
    rw [bInt_iff (show (u = (z : Int) - N) ↔ ((z : Int) = u + N) by omega),
        bInt_iff (show (v = (z : Int) - N) ↔ ((z : Int) = v + N) by omega)]
  rw [sumRange_congr hc, sumRange_bInt_pair_eq (3 * N) (u + (N : Int)) (v + (N : Int)) (by omega) (by omega)]
  exact bInt_iff (by omega)

private theorem sumRange_bInt_shift_even (N : Nat) (s t : Int)
    (hlo : 0 ≤ s) (hhi : s < 2 * (N : Int)) :
    sumRange (3 * N) (fun z =>
      bInt (s = 2 * ((z : Int) - (N : Int))) * bInt (t = 2 * ((z : Int) - (N : Int)))) =
    bInt (s = t ∧ s % 2 = 0) := by
  by_cases heven : s % 2 = 0
  · let half : Int := s / 2
    have hc : ∀ z, z < 3 * N →
        bInt (s = 2 * ((z : Int) - (N : Int))) * bInt (t = 2 * ((z : Int) - (N : Int))) =
        bInt ((z : Int) - (N : Int) = half) * bInt (s = t) := by
      intro z _
      by_cases hz : (z : Int) - (N : Int) = half
      · rw [bInt_pos hz, bInt_pos (show s = 2 * ((z : Int) - N) by omega),
            Int.one_mul, Int.one_mul]
        exact bInt_iff (by omega)
      · rw [bInt_neg hz, bInt_neg (show ¬ (s = 2 * ((z : Int) - N)) by omega),
            Int.zero_mul, Int.zero_mul]
    rw [sumRange_congr hc, sumRange_mul_right,
        sumRange_ite_eq_int_shift N half (by omega) (by omega), Int.one_mul]
    exact bInt_iff (by simp [heven])
  · have hc : ∀ z, z < 3 * N →
        bInt (s = 2 * ((z : Int) - (N : Int))) * bInt (t = 2 * ((z : Int) - (N : Int))) = 0 := by
      intro z _
      rw [bInt_neg (show ¬ (s = 2 * ((z : Int) - N)) by omega), Int.zero_mul]
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl),
        bInt_neg (show ¬ (s = t ∧ s % 2 = 0) by simp [heven])]

private theorem sumRange_bInt_shift_half (N : Nat) (u s : Int)
    (hlo : -(N : Int) ≤ u) (hhi : u < 2 * (N : Int)) :
    sumRange (3 * N) (fun z =>
      bInt (u = (z : Int) - (N : Int)) * bInt (s = 2 * ((z : Int) - (N : Int)))) =
    bInt (s = 2 * u) := by
  have hc : ∀ z, z < 3 * N →
      bInt (u = (z : Int) - (N : Int)) * bInt (s = 2 * ((z : Int) - (N : Int))) =
      bInt ((z : Int) - (N : Int) = u) * bInt (s = 2 * u) := by
    intro z _
    by_cases hz : (z : Int) - (N : Int) = u
    · rw [bInt_pos hz, bInt_pos hz.symm, Int.one_mul, Int.one_mul]
      exact bInt_iff (by omega)
    · rw [bInt_neg hz, bInt_neg (fun h => hz h.symm), Int.zero_mul, Int.zero_mul]
  rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq_int_shift N u hlo hhi, Int.one_mul]

theorem qMat_empty_right {N : Nat} {I : Row2} (_ : I.valid N) :
    qMat N I .empty = muLin (unionRow2 I .empty) := by
  have h1a : sumRange (3 * N) (fun z => w1a N z I * w1a N z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [w1a])
  have h1b : sumRange (3 * N) (fun z => w1b N z I * w1b N z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [w1b])
  have hom : sumRange (2 * N) (fun s => wOddM s I * wOddM s .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have hg : sumRange N (fun d => wGap d I * wGap d .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have hog : sumRange N (fun d => wOddGap d I * wOddGap d .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have hw : sumRange (3 * N) (fun z => wW z I * wW z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  unfold qMat
  rw [h1a, h1b, hom, hg, hog, hw]
  cases I <;> simp [w0, unionRow2, Supp4.ofRow2, muLin]

theorem qMat_symm (N : Nat) (I J : Row2) : qMat N I J = qMat N J I := by
  unfold qMat
  have h0 : 10 * w0 I * w0 J = 10 * w0 J * w0 I := by ac_rfl
  rw [h0,
      sumRange_congr (fun z _ => Int.mul_comm (w1a N z I) (w1a N z J)),
      sumRange_congr (fun z _ => Int.mul_comm (w1b N z I) (w1b N z J)),
      sumRange_congr (fun s _ => Int.mul_comm (wOddM s I) (wOddM s J)),
      sumRange_congr (fun d _ => Int.mul_comm (wGap d I) (wGap d J)),
      sumRange_congr (fun d _ => Int.mul_comm (wOddGap d I) (wOddGap d J)),
      sumRange_congr (fun z _ => Int.mul_comm (wW z I) (wW z J))]

theorem qMat_one_one {N i j : Nat} (hi : i < N) (_hj : j < N) :
    qMat N (.one i) (.one j) = muLin (unionRow2 (.one i) (.one j)) := by
  have hom : sumRange (2 * N) (fun s => wOddM s (.one i) * wOddM s (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have hg : sumRange N (fun d => wGap d (.one i) * wGap d (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have hog : sumRange N (fun d => wOddGap d (.one i) * wOddGap d (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have hw : sumRange (3 * N) (fun z => wW z (.one i) * wW z (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  have h1a : sumRange (3 * N) (fun z => w1a N z (.one i) * w1a N z (.one j)) =
      6400 * bInt ((i : Int) = (j : Int)) := by
    have hc : ∀ z, z < 3 * N →
        w1a N z (.one i) * w1a N z (.one j) =
        6400 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((j : Int) = (z : Int) - (N : Int))) := by
      intro z _; unfold w1a bInt
      by_cases a : (i : Int) = (z : Int) - (N : Int) <;>
        by_cases b : (j : Int) = (z : Int) - (N : Int) <;> simp [a, b]
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_shift_eq N i j (by omega) (by omega)]
  have h1b : sumRange (3 * N) (fun z => w1b N z (.one i) * w1b N z (.one j)) =
      25600 * bInt ((i : Int) = (j : Int)) := by
    have hc : ∀ z, z < 3 * N →
        w1b N z (.one i) * w1b N z (.one j) =
        25600 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((j : Int) = (z : Int) - (N : Int))) := by
      intro z _; unfold w1b bInt
      by_cases a : (i : Int) = (z : Int) - (N : Int) <;>
        by_cases b : (j : Int) = (z : Int) - (N : Int) <;> simp [a, b]
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_shift_eq N i j (by omega) (by omega)]
  unfold qMat
  rw [h1a, h1b, hom, hg, hog, hw]
  simp only [w0, unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases hlt : j < i
  · rw [ite_eq_left hlt, bInt_neg (by omega)]; rfl
  · by_cases heq : j = i
    · subst heq; rw [ite_eq_right hlt, ite_eq_left rfl, bInt_pos rfl]; rfl
    · rw [ite_eq_right hlt, ite_eq_right heq, bInt_neg (by omega)]; rfl

theorem qMat_one_two {N i a b : Nat} (hi : i < N) (hab : a < b) (hb : b < N) :
    qMat N (.one i) (.two a b) = muLin (unionRow2 (.one i) (.two a b)) := by
  have hom : sumRange (2 * N) (fun s => wOddM s (.one i) * wOddM s (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have hg : sumRange N (fun d => wGap d (.one i) * wGap d (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have hog : sumRange N (fun d => wOddGap d (.one i) * wOddGap d (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have hw : sumRange (3 * N) (fun z => wW z (.one i) * wW z (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  have h1a : sumRange (3 * N) (fun z => w1a N z (.one i) * w1a N z (.two a b)) =
      400 * (bInt ((i : Int) = a) + bInt ((i : Int) = b)) - 80 * bInt ((a : Int) + b = 2 * i) := by
    have hc : ∀ z, z < 3 * N →
        w1a N z (.one i) * w1a N z (.two a b) =
        400 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((a : Int) = (z : Int) - (N : Int))) +
        400 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((b : Int) = (z : Int) - (N : Int))) -
        80 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((a : Int) + b = 2 * ((z : Int) - (N : Int)))) := by
      intro z _; unfold w1a
      by_cases hz : (i : Int) = (z : Int) - (N : Int)
      · simp only [ite_eq_left hz, bInt]; split <;> split <;> split <;> omega
      · simp only [ite_eq_right hz, bInt, Int.zero_mul]; omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq N i a (by omega) (by omega),
        sumRange_bInt_shift_eq N i b (by omega) (by omega),
        sumRange_bInt_shift_half N i ((a : Int) + b) (by omega) (by omega)]
    omega
  have h1b : sumRange (3 * N) (fun z => w1b N z (.one i) * w1b N z (.two a b)) =
      1600 * (bInt ((i : Int) = a) + bInt ((i : Int) = b))
      - 160 * (bInt ((i : Int) = 2 * a - b) + bInt ((i : Int) = 2 * b - a)) := by
    have hc : ∀ z, z < 3 * N →
        w1b N z (.one i) * w1b N z (.two a b) =
        1600 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((a : Int) = (z : Int) - (N : Int))) +
        1600 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((b : Int) = (z : Int) - (N : Int))) -
        160 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt (2 * (a : Int) - b = (z : Int) - (N : Int))) -
        160 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt (2 * (b : Int) - a = (z : Int) - (N : Int))) := by
      intro z _; unfold w1b
      by_cases hz : (i : Int) = (z : Int) - (N : Int)
      · simp only [ite_eq_left hz, bInt]; split <;> split <;> split <;> split <;> omega
      · simp only [ite_eq_right hz, bInt, Int.zero_mul]; omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq N i a (by omega) (by omega),
        sumRange_bInt_shift_eq N i b (by omega) (by omega),
        sumRange_bInt_shift_eq N i (2 * (a : Int) - b) (by omega) (by omega),
        sumRange_bInt_shift_eq N i (2 * (b : Int) - a) (by omega) (by omega)]
    omega
  unfold qMat
  rw [h1a, h1b, hom, hg, hog, hw]
  simp only [w0]
  have hI : Row2.valid N (.one i) := hi
  have hJ : Row2.valid N (.two a b) := ⟨hab, hb⟩
  rw [unionRow2_symm hI hJ]
  simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases h1 : i < a
  · simp only [ite_eq_left h1, muLin]
    rw [bInt_neg (show ¬ ((i : Int) = a) by omega),
        bInt_neg (show ¬ ((i : Int) = b) by omega),
        bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega),
        bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
    by_cases hap : i + b = 2 * a
    · rw [beq_iff_eq.mpr hap, bInt_pos (by omega)]; rfl
    · rw [beq_false_of_ne hap, bInt_neg (by omega)]; rfl
  · by_cases h2 : i = a
    · subst h2
      rw [ite_eq_right h1, ite_eq_left rfl]
      rw [bInt_pos rfl,
          bInt_neg (show ¬ ((i : Int) = b) by omega),
          bInt_neg (show ¬ ((i : Int) + b = 2 * i) by omega),
          bInt_neg (show ¬ ((i : Int) = 2 * i - b) by omega),
          bInt_neg (show ¬ ((i : Int) = 2 * b - i) by omega)]
      rfl
    · by_cases h3 : i < b
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, muLin]
        rw [bInt_neg (show ¬ ((i : Int) = a) by omega),
            bInt_neg (show ¬ ((i : Int) = b) by omega),
            bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega),
            bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
        by_cases hap : a + b = 2 * i
        · rw [beq_iff_eq.mpr hap, bInt_pos (by omega)]; rfl
        · rw [beq_false_of_ne hap, bInt_neg (by omega)]; rfl
      · by_cases h4 : i = b
        · subst h4
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]
          rw [bInt_neg (show ¬ ((i : Int) = a) by omega),
              bInt_pos rfl,
              bInt_neg (show ¬ ((a : Int) + i = 2 * i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * a - i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * i - a) by omega)]
          rfl
        · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, muLin]
          rw [bInt_neg (show ¬ ((i : Int) = a) by omega),
              bInt_neg (show ¬ ((i : Int) = b) by omega),
              bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega)]
          by_cases hap : a + i = 2 * b
          · rw [beq_iff_eq.mpr hap, bInt_pos (by omega)]; rfl
          · rw [beq_false_of_ne hap, bInt_neg (by omega)]; rfl

theorem qMat_two_two {N a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) :
    qMat N (.two a b) (.two c d) = qPair a b c d := by
  let ia : Int := a; let ib : Int := b; let ic : Int := c; let id : Int := d
  have h1a : sumRange (3 * N) (fun z => w1a N z (.two a b) * w1a N z (.two c d)) =
      25 * (bInt (ia = ic) + bInt (ia = id) + bInt (ib = ic) + bInt (ib = id))
      - 5 * (bInt (ic + id = 2 * ia) + bInt (ic + id = 2 * ib)
             + bInt (ia + ib = 2 * ic) + bInt (ia + ib = 2 * id))
      + bInt (ia + ib = ic + id ∧ (ia + ib) % 2 = 0) := by
    have hc : ∀ z, z < 3 * N →
        w1a N z (.two a b) * w1a N z (.two c d) =
        25 * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        25 * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        25 * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        25 * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) -
        5 * (bInt (ia = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) -
        5 * (bInt (ib = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) -
        5 * (bInt (ic = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) -
        5 * (bInt (id = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) +
        (bInt (ia + ib = 2 * ((z : Int) - N)) * bInt (ic + id = 2 * ((z : Int) - N))) := by
      intro z _; unfold w1a
      let p1 := bInt (ia = (z : Int) - N); let p2 := bInt (ib = (z : Int) - N)
      let p3 := bInt (ia + ib = 2 * ((z : Int) - N))
      let q1 := bInt (ic = (z : Int) - N); let q2 := bInt (id = (z : Int) - N)
      let q3 := bInt (ic + id = 2 * ((z : Int) - N))
      change (5 * (p1 + p2) - p3) * (5 * (q1 + q2) - q3) =
        25 * (p1 * q1) + 25 * (p1 * q2) + 25 * (p2 * q1) + 25 * (p2 * q2)
        - 5 * (p1 * q3) - 5 * (p2 * q3) - 5 * (q1 * p3) - 5 * (q2 * p3) + p3 * q3
      have h5 : ∀ x y : Int, (5 * x) * (5 * y) = 25 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (5 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      have h5r : ∀ x y : Int, (5 * x) * y = 5 * (x * y) := fun x y => Int.mul_assoc 5 x y
      have h5l : ∀ x y : Int, x * (5 * y) = 5 * (y * x) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 5 p1 p2, Int.mul_add 5 q1 q2]
      repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
      rw [h5, h5, h5, h5, h5r, h5r, h5l, h5l]
      omega
    rw [sumRange_congr hc, sumRange_add_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq N ib id (by omega) (by omega),
        sumRange_bInt_shift_half N ia (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half N ib (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half N ic (ia + ib) (by omega) (by omega),
        sumRange_bInt_shift_half N id (ia + ib) (by omega) (by omega),
        sumRange_bInt_shift_even N (ia + ib) (ic + id) (by omega) (by omega)]
    omega
  have h1b : sumRange (3 * N) (fun z => w1b N z (.two a b) * w1b N z (.two c d)) =
      100 * (bInt (ia = ic) + bInt (ia = id) + bInt (ib = ic) + bInt (ib = id))
      - 10 * (bInt (ia = 2 * ic - id) + bInt (ia = 2 * id - ic)
              + bInt (ib = 2 * ic - id) + bInt (ib = 2 * id - ic)
              + bInt (ic = 2 * ia - ib) + bInt (ic = 2 * ib - ia)
              + bInt (id = 2 * ia - ib) + bInt (id = 2 * ib - ia))
      + pairEE ia ib ic id := by
    have hc : ∀ z, z < 3 * N →
        w1b N z (.two a b) * w1b N z (.two c d) =
        100 * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        100 * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        100 * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        100 * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) -
        10 * (bInt (ia = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) -
        10 * (bInt (ia = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) -
        10 * (bInt (ib = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) -
        10 * (bInt (ib = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) -
        10 * (bInt (ic = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) -
        10 * (bInt (ic = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) -
        10 * (bInt (id = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) -
        10 * (bInt (id = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) +
        (bInt (2 * ia - ib = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) +
        (bInt (2 * ia - ib = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) +
        (bInt (2 * ib - ia = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) +
        (bInt (2 * ib - ia = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) := by
      intro z _; unfold w1b
      let p1 := bInt (ia = (z : Int) - N); let p2 := bInt (ib = (z : Int) - N)
      let p3 := bInt (2 * ia - ib = (z : Int) - N); let p4 := bInt (2 * ib - ia = (z : Int) - N)
      let q1 := bInt (ic = (z : Int) - N); let q2 := bInt (id = (z : Int) - N)
      let q3 := bInt (2 * ic - id = (z : Int) - N); let q4 := bInt (2 * id - ic = (z : Int) - N)
      change (10 * (p1 + p2) - (p3 + p4)) * (10 * (q1 + q2) - (q3 + q4)) =
        100 * (p1 * q1) + 100 * (p1 * q2) + 100 * (p2 * q1) + 100 * (p2 * q2)
        - 10 * (p1 * q3) - 10 * (p1 * q4) - 10 * (p2 * q3) - 10 * (p2 * q4)
        - 10 * (q1 * p3) - 10 * (q1 * p4) - 10 * (q2 * p3) - 10 * (q2 * p4)
        + p3 * q3 + p3 * q4 + p4 * q3 + p4 * q4
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 10 p1 p2, Int.mul_add 10 q1 q2]
      repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
      have h10 : ∀ x y : Int, (10 * x) * (10 * y) = 100 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (10 * y), Int.mul_assoc,
                       Int.mul_comm y x, ← Int.mul_assoc]; rfl
      have h10r : ∀ x y : Int, (10 * x) * y = 10 * (x * y) := fun x y => Int.mul_assoc 10 x y
      have h10l : ∀ x y : Int, x * (10 * y) = 10 * (y * x) := by
        intro x y; rw [Int.mul_comm x, Int.mul_assoc]
      rw [h10, h10, h10, h10, h10r, h10r, h10r, h10r, h10l, h10l, h10l, h10l]
      omega
    rw [sumRange_congr hc,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq N ib id (by omega) (by omega),
        sumRange_bInt_shift_eq N ia (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq N ia (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq N ib (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq N ib (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq N ic (2 * ia - ib) (by omega) (by omega),
        sumRange_bInt_shift_eq N ic (2 * ib - ia) (by omega) (by omega),
        sumRange_bInt_shift_eq N id (2 * ia - ib) (by omega) (by omega),
        sumRange_bInt_shift_eq N id (2 * ib - ia) (by omega) (by omega),
        sumRange_bInt_shift_eq N (2 * ia - ib) (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq N (2 * ia - ib) (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq N (2 * ib - ia) (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq N (2 * ib - ia) (2 * id - ic) (by omega) (by omega)]
    unfold pairEE
    omega
  have hom : sumRange (2 * N) (fun s => wOddM s (.two a b) * wOddM s (.two c d)) =
      bInt (a + b = c + d ∧ (a + b) % 2 = 1) := by
    by_cases hodd : (a + b) % 2 = 1
    · have hc : ∀ s, s < 2 * N →
          wOddM s (.two a b) * wOddM s (.two c d) = bInt (s = a + b) * bInt (a + b = c + d) := by
        intro s _; dsimp only [wOddM, bInt]
        by_cases hs : s = a + b
        · subst hs
          by_cases he : a + b = c + d
          · rw [ite_eq_left ⟨hodd, rfl⟩, ite_eq_left ⟨hodd, he.symm⟩, ite_eq_left rfl, ite_eq_left he]
          · have hne : ¬ (c + d = a + b) := fun h => he h.symm
            rw [ite_eq_left ⟨hodd, rfl⟩, ite_eq_right (fun h => hne h.2), ite_eq_left rfl, ite_eq_right he]
        · have hne : ¬ (a + b = s) := fun h => hs h.symm
          simp [hs, hne]
      rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq (2 * N) (a + b) (by omega), Int.one_mul]
      exact bInt_iff (by simp [hodd])
    · have hc : ∀ s, s < 2 * N → wOddM s (.two a b) * wOddM s (.two c d) = 0 := by
        intro s _; unfold wOddM
        by_cases h : s % 2 = 1 ∧ a + b = s
        · omega
        · simp [h]
      rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl),
          bInt_neg (show ¬ (a + b = c + d ∧ (a + b) % 2 = 1) by simp [hodd])]
  have hgap : sumRange N (fun k => wGap k (.two a b) * wGap k (.two c d))
      + sumRange N (fun k => wOddGap k (.two a b) * wOddGap k (.two c d)) =
      2 * bInt (b - a = d - c) + bInt (b - a = 2 * (d - c)) + bInt (d - c = 2 * (b - a)) := by
    let g1 := b - a; let g2 := d - c
    have hg1 : 0 < g1 ∧ g1 < N := by omega
    have hg2 : 0 < g2 ∧ g2 < N := by omega
    have hwg : ∀ k, k < N →
        wGap k (.two a b) * wGap k (.two c d) =
        bInt (k = g1 ∧ k = g2) + bInt (k = g1 ∧ 2 * k = g2) +
        bInt (2 * k = g1 ∧ k = g2) + bInt (2 * k = g1 ∧ 2 * k = g2) := by
      intro k _; unfold wGap bInt
      change (if 0 < k ∧ (g1 = k ∨ g1 = 2 * k) then (1 : Int) else 0) *
             (if 0 < k ∧ (g2 = k ∨ g2 = 2 * k) then (1 : Int) else 0) = _
      split <;> split <;> split <;> split <;> split <;> split <;> omega
    rw [sumRange_congr hwg, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn]
    have s1 : sumRange N (fun k => bInt (k = g1 ∧ k = g2)) = bInt (g1 = g2) := by
      have hc : ∀ k, k < N → bInt (k = g1 ∧ k = g2) = bInt (k = g1) * bInt (g1 = g2) := by
        intro k _; unfold bInt; by_cases h : k = g1 <;> by_cases h2 : g1 = g2 <;> simp_all
      rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N g1 hg1.2, Int.one_mul]
    have s2 : sumRange N (fun k => bInt (k = g1 ∧ 2 * k = g2)) = bInt (g2 = 2 * g1) := by
      have hc : ∀ k, k < N → bInt (k = g1 ∧ 2 * k = g2) = bInt (k = g1) * bInt (g2 = 2 * g1) := by
        intro k _; unfold bInt
        by_cases h : k = g1
        · subst h; by_cases h2 : g2 = 2 * g1 <;> simp_all [eq_comm]
        · simp [h]
      rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N g1 hg1.2, Int.one_mul]
    have s3 : sumRange N (fun k => bInt (2 * k = g1 ∧ k = g2)) = bInt (g1 = 2 * g2) := by
      have hc : ∀ k, k < N → bInt (2 * k = g1 ∧ k = g2) = bInt (k = g2) * bInt (g1 = 2 * g2) := by
        intro k _; unfold bInt
        by_cases h : k = g2
        · subst h; by_cases h2 : g1 = 2 * g2 <;> simp_all [eq_comm]
        · simp [h]
      rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N g2 hg2.2, Int.one_mul]
    have s4 : sumRange N (fun k => bInt (2 * k = g1 ∧ 2 * k = g2)) =
        bInt (g1 = g2 ∧ g1 % 2 = 0) := by
      by_cases hev : g1 % 2 = 0
      · have hc : ∀ k, k < N → bInt (2 * k = g1 ∧ 2 * k = g2) = bInt (k = g1 / 2) * bInt (g1 = g2) := by
          intro k _; unfold bInt
          by_cases h : k = g1 / 2
          · by_cases h2 : g1 = g2 <;> (split <;> omega)
          · split <;> omega
        rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N (g1 / 2) (by omega), Int.one_mul]
        exact bInt_iff (by simp [hev])
      · have hc : ∀ k, k < N → bInt (2 * k = g1 ∧ 2 * k = g2) = 0 := by
          intro k _; unfold bInt; split <;> omega
        rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl),
            bInt_neg (show ¬ (g1 = g2 ∧ g1 % 2 = 0) by simp [hev])]
    have s5 : sumRange N (fun k => wOddGap k (.two a b) * wOddGap k (.two c d)) =
        bInt (g1 = g2 ∧ g1 % 2 = 1) := by
      by_cases hodd : g1 % 2 = 1
      · have hc : ∀ k, k < N →
            wOddGap k (.two a b) * wOddGap k (.two c d) = bInt (k = g1) * bInt (g1 = g2) := by
          intro k _; unfold wOddGap bInt
          change (if k % 2 = 1 ∧ g1 = k then (1 : Int) else 0) *
                 (if k % 2 = 1 ∧ g2 = k then (1 : Int) else 0) = _
          split <;> split <;> split <;> split <;> omega
        rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N g1 hg1.2, Int.one_mul]
        exact bInt_iff (by simp [hodd])
      · have hc : ∀ k, k < N → wOddGap k (.two a b) * wOddGap k (.two c d) = 0 := by
          intro k _; unfold wOddGap
          change (if k % 2 = 1 ∧ g1 = k then (1 : Int) else 0) *
                 (if k % 2 = 1 ∧ g2 = k then (1 : Int) else 0) = 0
          split <;> omega
        rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl),
            bInt_neg (show ¬ (g1 = g2 ∧ g1 % 2 = 1) by simp [hodd])]
    rw [s1, s2, s3, s4, s5]
    unfold bInt
    by_cases h12 : g1 = g2 <;> by_cases hp : g1 % 2 = 0 <;> simp [h12, hp] <;> omega
  have hw : sumRange (3 * N) (fun z => wW z (.two a b) * wW z (.two c d)) =
      bInt (2 * a + b = 2 * c + d) + bInt (2 * a + b = c + 2 * d) +
      bInt (a + 2 * b = 2 * c + d) + bInt (a + 2 * b = c + 2 * d) := by
    have hc : ∀ z, z < 3 * N →
        wW z (.two a b) * wW z (.two c d) =
        bInt ((z : Int) = (2 * a + b : Nat)) * bInt ((z : Int) = (2 * c + d : Nat)) +
        bInt ((z : Int) = (2 * a + b : Nat)) * bInt ((z : Int) = (c + 2 * d : Nat)) +
        bInt ((z : Int) = (a + 2 * b : Nat)) * bInt ((z : Int) = (2 * c + d : Nat)) +
        bInt ((z : Int) = (a + 2 * b : Nat)) * bInt ((z : Int) = (c + 2 * d : Nat)) := by
      intro z _; dsimp only [wW]
      have e1 : bInt (2 * a + b = z) = bInt ((z : Int) = (2 * a + b : Nat)) := bInt_iff (by omega)
      have e2 : bInt (a + 2 * b = z) = bInt ((z : Int) = (a + 2 * b : Nat)) := bInt_iff (by omega)
      have e3 : bInt (2 * c + d = z) = bInt ((z : Int) = (2 * c + d : Nat)) := bInt_iff (by omega)
      have e4 : bInt (c + 2 * d = z) = bInt ((z : Int) = (c + 2 * d : Nat)) := bInt_iff (by omega)
      rw [e1, e2, e3, e4]
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    rw [sumRange_congr hc, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_bInt_pair_eq (3 * N) _ _ (by omega) (by omega),
        sumRange_bInt_pair_eq (3 * N) _ _ (by omega) (by omega),
        sumRange_bInt_pair_eq (3 * N) _ _ (by omega) (by omega),
        sumRange_bInt_pair_eq (3 * N) _ _ (by omega) (by omega)]
    rw [bInt_iff (show (((2 * a + b : Nat) : Int) = ((2 * c + d : Nat) : Int)) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_iff (show (((2 * a + b : Nat) : Int) = ((c + 2 * d : Nat) : Int)) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (((a + 2 * b : Nat) : Int) = ((2 * c + d : Nat) : Int)) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (((a + 2 * b : Nat) : Int) = ((c + 2 * d : Nat) : Int)) ↔ a + 2 * b = c + 2 * d by omega)]
  unfold qMat qPair ovCount crossCount shadowSum
  rw [h1a, h1b, hom, hw]
  have hcast : ∀ x y : Nat, bInt ((x : Int) = (y : Int)) = bInt (x = y) :=
    fun x y => bInt_iff (by omega)
  have hsym : ∀ x y : Int, bInt (x = y) = bInt (y = x) :=
    fun x y => bInt_iff eq_comm
  have hsm : bInt (ia + ib = ic + id ∧ (ia + ib) % 2 = 0) + bInt (a + b = c + d ∧ (a + b) % 2 = 1) =
      bInt (a + b = c + d) := by
    unfold bInt
    by_cases h1 : a + b = c + d <;> by_cases h2 : (a + b) % 2 = 0
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left h1]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left ⟨h1, by omega⟩, ite_eq_left h1]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1]; rfl
  rw [hcast, hcast, hcast, hcast,
      bInt_iff (show (ic + id = 2 * ia) ↔ c + d = 2 * a by omega),
      bInt_iff (show (ic + id = 2 * ib) ↔ c + d = 2 * b by omega),
      bInt_iff (show (ia + ib = 2 * ic) ↔ a + b = 2 * c by omega),
      bInt_iff (show (ia + ib = 2 * id) ↔ a + b = 2 * d by omega),
      hsym ia (2 * ic - id), hsym ia (2 * id - ic),
      hsym ib (2 * ic - id), hsym ib (2 * id - ic),
      hsym ic (2 * ia - ib), hsym ic (2 * ib - ia),
      hsym id (2 * ia - ib), hsym id (2 * ib - ia)]
  simp only [w0]
  dsimp only [ia, ib, ic, id] at h1a h1b hsm ⊢
  omega

/-! ## Section 5. Exact Pair-Pair Residual Analysis & Zero-Casework Row-Sum Bound -/

def rPair (a b c d : Nat) : Int :=
  muLin (unionRow2 (.two a b) (.two c d)) - qPair a b c d

theorem rPair_symm {N a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) :
    rPair a b c d = rPair c d a b := by
  unfold rPair
  have hI : Row2.valid N (.two a b) := ⟨hab, hb⟩
  have hJ : Row2.valid N (.two c d) := ⟨hcd, hd⟩
  rw [unionRow2_symm hI hJ, ← qMat_two_two hab hb hcd hd,
      qMat_symm, qMat_two_two hcd hd hab hb]

theorem rPair_diag {a b : Nat} (hab : a < b) : rPair a b a b = 2242 := by
  unfold rPair
  have hu : unionRow2 (.two a b) (.two a b) = .s2 a b :=
    unionRow2_self (N := b + 1) (I := .two a b) ⟨hab, Nat.lt_succ_self b⟩
  rw [hu]
  dsimp only [muLin, qPair, ovCount, crossCount, shadowSum, pairEE]
  rw [bInt_pos (show a = a from rfl), bInt_neg (show ¬ a = b by omega),
      bInt_neg (show ¬ b = a by omega), bInt_pos (show b = b from rfl),
      bInt_neg (show ¬ a + b = 2 * a by omega), bInt_neg (show ¬ a + b = 2 * b by omega),
      bInt_neg (show ¬ 2 * (a : Int) - b = a by omega), bInt_neg (show ¬ 2 * (b : Int) - a = a by omega),
      bInt_neg (show ¬ 2 * (a : Int) - b = b by omega), bInt_neg (show ¬ 2 * (b : Int) - a = b by omega),
      bInt_pos (show a + b = a + b from rfl),
      bInt_pos (show 2 * (a : Int) - b = 2 * a - b from rfl),
      bInt_neg (show ¬ 2 * (a : Int) - b = 2 * b - a by omega),
      bInt_neg (show ¬ 2 * (b : Int) - a = 2 * a - b by omega),
      bInt_pos (show 2 * (b : Int) - a = 2 * b - a from rfl),
      bInt_pos (show b - a = b - a from rfl),
      bInt_neg (show ¬ b - a = 2 * (b - a) by omega),
      bInt_pos (show 2 * a + b = 2 * a + b from rfl),
      bInt_neg (show ¬ 2 * a + b = a + 2 * b by omega),
      bInt_neg (show ¬ a + 2 * b = 2 * a + b by omega),
      bInt_pos (show a + 2 * b = a + 2 * b from rfl)]
  omega

/-- Exact identity between `2 * smm4 + see4` on any sorted ordering of `{a, b, c, d}` and `shadowSum a b c d`! -/
private theorem shadowSum_eq_sorted {a b c d p0 p1 p2 p3 : Nat}
    (hab : a < b) (hcd : c < d)
    (hord : (p0 = a ∧ p1 = b ∧ p2 = c ∧ p3 = d ∧ b < c) ∨
            (p0 = a ∧ p1 = c ∧ p2 = b ∧ p3 = d ∧ a < c ∧ c < b ∧ b < d) ∨
            (p0 = a ∧ p1 = c ∧ p2 = d ∧ p3 = b ∧ a < c ∧ d < b) ∨
            (p0 = c ∧ p1 = a ∧ p2 = b ∧ p3 = d ∧ c < a ∧ b < d) ∨
            (p0 = c ∧ p1 = a ∧ p2 = d ∧ p3 = b ∧ c < a ∧ a < d ∧ d < b) ∨
            (p0 = c ∧ p1 = d ∧ p2 = a ∧ p3 = b ∧ d < a)) :
    2 * smm4 p0 p1 p2 p3 + see4 p0 p1 p2 p3 = shadowSum a b c d := by
  have pEE_norm : ∀ x1 x2 y1 y2 : Nat, x1 < x2 → y1 < y2 →
      pairEE x1 x2 y1 y2 =
      bInt (2 * (x1 : Int) - x2 = 2 * y1 - y2) +
      bInt (2 * (x1 : Int) - x2 = 2 * y2 - y1) +
      bInt (2 * (x2 : Int) - x1 = 2 * y1 - y2) +
      bInt (2 * (x2 : Int) - x1 = 2 * y2 - y1) := fun _ _ _ _ _ _ => rfl
  rcases hord with ⟨hp0, hp1, hp2, hp3, h1⟩ | ⟨hp0, hp1, hp2, hp3, h1, h2, h3⟩ |
                   ⟨hp0, hp1, hp2, hp3, h1, h2⟩ | ⟨hp0, hp1, hp2, hp3, h1, h2⟩ |
                   ⟨hp0, hp1, hp2, hp3, h1, h2, h3⟩ | ⟨hp0, hp1, hp2, hp3, h1⟩
  all_goals (rw [hp0, hp1, hp2, hp3])
  · -- a < b < c < d
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (a + d = b + c) ↔ b - a = d - c by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2*(a:Int)-c = 2*d-b) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*b-d) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*b-c) by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*c-b) by omega),
        bInt_iff (show (2*(d:Int)-a = 2*b-c) ↔ a + 2 * b = c + 2 * d by omega),
        bInt_neg (show ¬ (2*(d:Int)-a = 2*c-b) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega)]
    omega
  · -- a < c < b < d
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (a + d = c + b) ↔ b - a = d - c by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2*(a:Int)-c = 2*d-b) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*b-d) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*c-b) by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*b-c) by omega),
        bInt_neg (show ¬ (2*(d:Int)-a = 2*c-b) by omega),
        bInt_iff (show (2*(d:Int)-a = 2*b-c) ↔ a + 2 * b = c + 2 * d by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega)]
    omega
  · -- a < c < d < b
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (a + b = c + d) ↔ a + b = c + d by rfl),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*d-b) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*b-d) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (2*(a:Int)-d = 2*c-b) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*b-c) by omega),
        bInt_neg (show ¬ (2*(d:Int)-a = 2*c-b) by omega),
        bInt_iff (show (2*(d:Int)-a = 2*b-c) ↔ a + 2 * b = c + 2 * d by omega)]
    -- Note `d - c = 2 * (b - a)` is also false since `d - c < b - a`!
    rw [bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega)]
    omega
  · -- c < a < b < d
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (c + d = a + b) ↔ a + b = c + d by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*b-d) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*d-b) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (2*(c:Int)-b = 2*a-d) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*d-a) by omega),
        bInt_neg (show ¬ (2*(b:Int)-c = 2*a-d) by omega),
        bInt_iff (show (2*(b:Int)-c = 2*d-a) ↔ a + 2 * b = c + 2 * d by omega),
        bInt_iff (show (2*(c:Int)-d = 2*a-b) ↔ 2*(a:Int)-b = 2*c-d by omega),
        bInt_iff (show (2*(c:Int)-d = 2*b-a) ↔ 2*(b:Int)-a = 2*c-d by omega),
        bInt_iff (show (2*(d:Int)-c = 2*a-b) ↔ 2*(a:Int)-b = 2*d-c by omega),
        bInt_iff (show (2*(d:Int)-c = 2*b-a) ↔ 2*(b:Int)-a = 2*d-c by omega)]
    rw [bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega)]
    omega
  · -- c < a < d < b
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (c + b = a + d) ↔ b - a = d - c by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (2*(c:Int)-a = 2*b-d) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*d-b) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*a-d) by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*d-a) by omega),
        bInt_iff (show (2*(b:Int)-c = 2*a-d) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2*(b:Int)-c = 2*d-a) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega),
        bInt_iff (show (2*(c:Int)-d = 2*a-b) ↔ 2*(a:Int)-b = 2*c-d by omega),
        bInt_iff (show (2*(c:Int)-d = 2*b-a) ↔ 2*(b:Int)-a = 2*c-d by omega),
        bInt_iff (show (2*(d:Int)-c = 2*a-b) ↔ 2*(a:Int)-b = 2*d-c by omega),
        bInt_iff (show (2*(d:Int)-c = 2*b-a) ↔ 2*(b:Int)-a = 2*d-c by omega)]
    omega
  · -- c < d < a < b
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (c + b = d + a) ↔ b - a = d - c by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (2*(c:Int)-a = 2*b-d) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*d-b) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*d-a) by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*a-d) by omega),
        bInt_neg (show ¬ (2*(b:Int)-c = 2*d-a) by omega),
        bInt_iff (show (2*(b:Int)-c = 2*a-d) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega),
        bInt_iff (show (2*(c:Int)-d = 2*a-b) ↔ 2*(a:Int)-b = 2*c-d by omega),
        bInt_iff (show (2*(c:Int)-d = 2*b-a) ↔ 2*(b:Int)-a = 2*c-d by omega),
        bInt_iff (show (2*(d:Int)-c = 2*a-b) ↔ 2*(a:Int)-b = 2*d-c by omega),
        bInt_iff (show (2*(d:Int)-c = 2*b-a) ↔ 2*(b:Int)-a = 2*d-c by omega)]
    omega

/-- Disjoint 4-set classification: `unionRow2 (.two a b) (.two c d)` is `.s4 p0 p1 p2 p3`
    in one of the 6 sorted orderings, and `has3AP = true ↔ crossCount a b c d ≥ 1`. -/
private theorem disjoint_union_cases {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    ∃ p0 p1 p2 p3,
      unionRow2 (.two a b) (.two c d) = .s4 p0 p1 p2 p3 ∧
      ((p0 = a ∧ p1 = b ∧ p2 = c ∧ p3 = d ∧ b < c) ∨
       (p0 = a ∧ p1 = c ∧ p2 = b ∧ p3 = d ∧ a < c ∧ c < b ∧ b < d) ∨
       (p0 = a ∧ p1 = c ∧ p2 = d ∧ p3 = b ∧ a < c ∧ d < b) ∨
       (p0 = c ∧ p1 = a ∧ p2 = b ∧ p3 = d ∧ c < a ∧ b < d) ∨
       (p0 = c ∧ p1 = a ∧ p2 = d ∧ p3 = b ∧ c < a ∧ a < d ∧ d < b) ∨
       (p0 = c ∧ p1 = d ∧ p2 = a ∧ p3 = b ∧ d < a)) ∧
      ((Supp4.s4 p0 p1 p2 p3).has3AP = true ↔ 1 ≤ crossCount a b c d) := by
  have hcc_iff : ∀ p0 p1 p2 p3,
      ((p0 = a ∧ p1 = b ∧ p2 = c ∧ p3 = d ∧ b < c) ∨
       (p0 = a ∧ p1 = c ∧ p2 = b ∧ p3 = d ∧ a < c ∧ c < b ∧ b < d) ∨
       (p0 = a ∧ p1 = c ∧ p2 = d ∧ p3 = b ∧ a < c ∧ d < b) ∨
       (p0 = c ∧ p1 = a ∧ p2 = b ∧ p3 = d ∧ c < a ∧ b < d) ∨
       (p0 = c ∧ p1 = a ∧ p2 = d ∧ p3 = b ∧ c < a ∧ a < d ∧ d < b) ∨
       (p0 = c ∧ p1 = d ∧ p2 = a ∧ p3 = b ∧ d < a)) →
      ((Supp4.s4 p0 p1 p2 p3).has3AP = true ↔ 1 ≤ crossCount a b c d) := by
    intro p0 p1 p2 p3 hor
    unfold Supp4.has3AP crossCount
    rcases hor with ⟨hp0, hp1, hp2, hp3, h1⟩ | ⟨hp0, hp1, hp2, hp3, h1, h2, h3⟩ |
                    ⟨hp0, hp1, hp2, hp3, h1, h2⟩ | ⟨hp0, hp1, hp2, hp3, h1, h2⟩ |
                    ⟨hp0, hp1, hp2, hp3, h1, h2, h3⟩ | ⟨hp0, hp1, hp2, hp3, h1⟩
    all_goals
      rw [hp0, hp1, hp2, hp3]
      simp only [Bool.or_eq_true, beq_iff_eq]
      have hge : ∀ P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 : Prop,
          [Decidable P1] → [Decidable P2] → [Decidable P3] → [Decidable P4] →
          [Decidable P5] → [Decidable P6] → [Decidable P7] → [Decidable P8] →
          [Decidable P9] → [Decidable P10] → [Decidable P11] → [Decidable P12] →
          (1 ≤ bInt P1 + bInt P2 + bInt P3 + bInt P4 + bInt P5 + bInt P6 +
               bInt P7 + bInt P8 + bInt P9 + bInt P10 + bInt P11 + bInt P12 ↔
           P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ P8 ∨ P9 ∨ P10 ∨ P11 ∨ P12) := by
        intro P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 _ _ _ _ _ _ _ _ _ _ _ _
        have h1 := bInt_nonneg P1; have h2 := bInt_nonneg P2; have h3 := bInt_nonneg P3
        have h4 := bInt_nonneg P4; have h5 := bInt_nonneg P5; have h6 := bInt_nonneg P6
        have h7 := bInt_nonneg P7; have h8 := bInt_nonneg P8; have h9 := bInt_nonneg P9
        have h10 := bInt_nonneg P10; have h11 := bInt_nonneg P11; have h12 := bInt_nonneg P12
        constructor
        · intro hs
          by_cases p1 : P1; · exact Or.inl p1
          by_cases p2 : P2; · exact Or.inr (Or.inl p2)
          by_cases p3 : P3; · exact Or.inr (Or.inr (Or.inl p3))
          by_cases p4 : P4; · exact Or.inr (Or.inr (Or.inr (Or.inl p4)))
          by_cases p5 : P5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p5))))
          by_cases p6 : P6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p6)))))
          by_cases p7 : P7; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p7))))))
          by_cases p8 : P8; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p8)))))))
          by_cases p9 : P9; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p9))))))))
          by_cases p10 : P10; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p10)))))))))
          by_cases p11 : P11; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p11))))))))))
          by_cases p12 : P12; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p12))))))))))
          rw [bInt_neg p1, bInt_neg p2, bInt_neg p3, bInt_neg p4, bInt_neg p5, bInt_neg p6,
              bInt_neg p7, bInt_neg p8, bInt_neg p9, bInt_neg p10, bInt_neg p11, bInt_neg p12] at hs
          omega
        · rintro (p|p|p|p|p|p|p|p|p|p|p|p) <;> (rw [bInt_pos p]; omega)
      rw [hge]; omega
  by_cases h1 : c < a
  · by_cases h2 : d < a
    · refine ⟨c, d, a, b, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, h2⟩)))),
              hcc_iff _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, h2⟩)))))⟩
      dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      dsimp only
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    · by_cases h3 : d < b
      · refine ⟨c, a, d, b, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h1, by omega, h3⟩)))),
                hcc_iff _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h1, by omega, h3⟩)))))⟩
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · refine ⟨c, a, b, d, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h1, by omega⟩))),
                hcc_iff _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h1, by omega⟩))))⟩
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  · by_cases h2 : c < b
    · by_cases h3 : d < b
      · refine ⟨a, c, d, b, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, h3⟩)),
                hcc_iff _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, h3⟩)))⟩
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · refine ⟨a, c, b, d, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, h2, by omega⟩),
                hcc_iff _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, h2, by omega⟩))⟩
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    · refine ⟨a, b, c, d, ?_, Or.inl ⟨rfl, rfl, rfl, rfl, by omega⟩,
              hcc_iff _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl, by omega⟩)⟩
      dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      dsimp only
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])

/-- The 12 3-AP lines, 12 shadow lines, and 4 overlap lines against fixed `(a, b)`. -/
def apLine : Nat → Nat → Nat → Nat → Nat → Prop
  | 0, a, b, c, _ => a + b = 2 * c
  | 1, a, b, _, d => a + b = 2 * d
  | 2, a, _, c, d => c + d = 2 * a
  | 3, _, b, c, d => c + d = 2 * b
  | 4, a, b, c, _ => 2 * (a : Int) - b = c
  | 5, a, b, c, _ => 2 * (b : Int) - a = c
  | 6, a, b, _, d => 2 * (a : Int) - b = d
  | 7, a, b, _, d => 2 * (b : Int) - a = d
  | 8, a, _, c, d => 2 * (c : Int) - d = a
  | 9, a, _, c, d => 2 * (d : Int) - c = a
  | 10, _, b, c, d => 2 * (c : Int) - d = b
  | _, _, b, c, d => 2 * (d : Int) - c = b

instance : ∀ (k a b c d : Nat), Decidable (apLine k a b c d)
  | 0, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 1, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 2, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 3, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 4, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 5, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 6, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 7, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 8, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 9, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 10, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | _ + 11, _, _, _, _ => inferInstanceAs (Decidable (_ = _))

def shLine : Nat → Nat → Nat → Nat → Nat → Prop
  | 0, a, b, c, d => a + b = c + d
  | 1, a, b, c, d => 2 * (a : Int) - b = 2 * c - d
  | 2, a, b, c, d => 2 * (a : Int) - b = 2 * d - c
  | 3, a, b, c, d => 2 * (b : Int) - a = 2 * c - d
  | 4, a, b, c, d => 2 * (b : Int) - a = 2 * d - c
  | 5, a, b, c, d => b - a = d - c
  | 6, a, b, c, d => b - a = 2 * (d - c)
  | 7, a, b, c, d => d - c = 2 * (b - a)
  | 8, a, b, c, d => 2 * a + b = 2 * c + d
  | 9, a, b, c, d => 2 * a + b = c + 2 * d
  | 10, a, b, c, d => a + 2 * b = 2 * c + d
  | _, a, b, c, d => a + 2 * b = c + 2 * d

instance : ∀ (s a b c d : Nat), Decidable (shLine s a b c d)
  | 0, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 1, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 2, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 3, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 4, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 5, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 6, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 7, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 8, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 9, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 10, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | _ + 11, _, _, _, _ => inferInstanceAs (Decidable (_ = _))

def shWeight : Nat → Int
  | 0 => 2
  | 5 => 2
  | _ => 1

def ovLine : Nat → Nat → Nat → Nat → Nat → Prop
  | 0, a, _, c, _ => a = c
  | 1, a, _, _, d => a = d
  | 2, _, b, c, _ => b = c
  | _, _, b, _, d => b = d

instance : ∀ (o a b c d : Nat), Decidable (ovLine o a b c d)
  | 0, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 1, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | 2, _, _, _, _ => inferInstanceAs (Decidable (_ = _))
  | _ + 3, _, _, _, _ => inferInstanceAs (Decidable (_ = _))

def ovAPLine : Nat → Nat → Nat → Nat → Nat → Prop
  | 0, a, b, c, d => (d : Int) = a ∧ (c : Int) = 2 * (a : Int) - b
  | 1, a, b, c, d => (d : Int) = b ∧ (c : Int) = 2 * (a : Int) - b
  | 2, a, b, c, d => (c : Int) = a ∧ 2 * (d : Int) = (a : Int) + b
  | 3, a, b, c, d => (c : Int) = a ∧ (d : Int) = 2 * (b : Int) - a
  | 4, a, b, c, d => (d : Int) = b ∧ 2 * (c : Int) = (a : Int) + b
  | _, a, b, c, d => (c : Int) = b ∧ (d : Int) = 2 * (b : Int) - a

instance : ∀ (k a b c d : Nat), Decidable (ovAPLine k a b c d)
  | 0, _, _, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | 1, _, _, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | 2, _, _, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | 3, _, _, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | 4, _, _, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | _ + 5, _, _, _, _ => inferInstanceAs (Decidable (_ ∧ _))

theorem crossCount_eq_sum (a b c d : Nat) :
    crossCount a b c d = sumRange 12 (fun k => bInt (apLine k a b c d)) := by
  simp only [crossCount, sumRange, apLine]
  omega

theorem shadowSum_eq_sum (a b c d : Nat) :
    shadowSum a b c d = sumRange 12 (fun s => shWeight s * bInt (shLine s a b c d)) := by
  simp only [shadowSum, pairEE, sumRange, shWeight, shLine]
  omega

theorem crossCount_nonneg (a b c d : Nat) : 0 ≤ crossCount a b c d := by
  rw [crossCount_eq_sum]
  exact sumRange_nonneg (fun _ _ => bInt_nonneg _)

theorem shadowSum_nonneg (a b c d : Nat) : 0 ≤ shadowSum a b c d := by
  rw [shadowSum_eq_sum]
  apply sumRange_nonneg; intro s _
  have hw : 0 ≤ shWeight s := by unfold shWeight; split <;> omega
  exact Int.mul_nonneg hw (bInt_nonneg _)

theorem shadowSum_le_14 (a b c d : Nat) : shadowSum a b c d ≤ 14 := by
  rw [shadowSum_eq_sum]
  have h : sumRange 12 (fun s => shWeight s * bInt (shLine s a b c d)) ≤
           sumRange 12 (fun s => shWeight s) := by
    apply sumRange_le; intro s _
    have h1 := bInt_le_one (shLine s a b c d)
    unfold shWeight; split <;> omega
  have h14 : sumRange 12 (fun s => shWeight s) = 14 := by decide
  omega

/-- Every pair of distinct 3-AP lines intersects in at most one pair `(c, d)`. -/
theorem apLine_apLine_unique {a b : Nat} (hab : a < b) {i j : Nat} (hi : i < 12) (hj : j < 12) (hij : i < j)
    {c₁ d₁ c₂ d₂ : Nat} (h1 : apLine i a b c₁ d₁ ∧ apLine j a b c₁ d₁)
    (h2 : apLine i a b c₂ d₂ ∧ apLine j a b c₂ d₂) : c₁ = c₂ ∧ d₁ = d₂ := by
  rcases h1 with ⟨ha1, hb1⟩; rcases h2 with ⟨ha2, hb2⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
             j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [apLine] at ha1 hb1 ha2 hb2; omega)

/-- Every (3-AP line, shadow line) pair intersects in at most one pair `(c, d)` (`c < d`). -/
theorem apLine_shLine_unique {a b : Nat} (hab : a < b) {i s : Nat} (hi : i < 12) (hs : s < 12)
    {c₁ d₁ c₂ d₂ : Nat} (hcd1 : c₁ < d₁) (hcd2 : c₂ < d₂)
    (h1 : apLine i a b c₁ d₁ ∧ shLine s a b c₁ d₁)
    (h2 : apLine i a b c₂ d₂ ∧ shLine s a b c₂ d₂) : c₁ = c₂ ∧ d₁ = d₂ := by
  rcases h1 with ⟨ha1, hb1⟩; rcases h2 with ⟨ha2, hb2⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨
             s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [apLine, shLine] at ha1 hb1 ha2 hb2; omega)

/-- Every (overlap line, shadow line) pair intersects in at most one pair `(c, d)` (`c < d`). -/
theorem ovLine_shLine_unique {a b : Nat} (hab : a < b) {o s : Nat} (ho : o < 4) (hs : s < 12)
    {c₁ d₁ c₂ d₂ : Nat} (hcd1 : c₁ < d₁) (hcd2 : c₂ < d₂)
    (h1 : ovLine o a b c₁ d₁ ∧ shLine s a b c₁ d₁)
    (h2 : ovLine o a b c₂ d₂ ∧ shLine s a b c₂ d₂) : c₁ = c₂ ∧ d₁ = d₂ := by
  rcases h1 with ⟨ha1, hb1⟩; rcases h2 with ⟨ha2, hb2⟩
  have ho' : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨
             s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by omega
  rcases ho' with rfl | rfl | rfl | rfl <;>
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [ovLine, shLine] at ha1 hb1 ha2 hb2; omega)

theorem ovAPLine_unique {a b : Nat} {k : Nat} (hk : k < 6)
    {c₁ d₁ c₂ d₂ : Nat} (h1 : ovAPLine k a b c₁ d₁) (h2 : ovAPLine k a b c₂ d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [ovAPLine] at h1 h2; omega)

/-- Pointwise upper bound on `|rPair a b c d|` for EVERY `(c, d) ≠ (a, b)`! -/
def rBound (a b c d : Nat) : Int :=
  174 * sumRange 6 (fun k => bInt (ovAPLine k a b c d))
  + sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d)))
  + 10 * sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d)))
  + sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d)))

/-- Combinatorial identity: for any `K` booleans `P 0 .. P (K-1)`,
    if `∑ P ≥ 1` then `(∑ P) - 1 ≤ ∑_{i < j} (P i ∧ P j)`. -/
private theorem sumRange_sub_one_le_pairs (K : Nat) (P : Nat → Prop) [∀ i, Decidable (P i)]
    (hpos : 1 ≤ sumRange K (fun i => bInt (P i))) :
    sumRange K (fun i => bInt (P i)) - 1 ≤
    sumRange K (fun j => sumRange j (fun i => bInt (P i ∧ P j))) := by
  induction K with
  | zero => simp [sumRange] at hpos
  | succ m ih =>
    rw [sumRange_succ] at hpos
    rw [sumRange_succ, sumRange_succ]
    by_cases hm : P m
    · rw [bInt_pos hm]
      have hc : ∀ i, i < m → bInt (P i ∧ P m) = bInt (P i) :=
        fun i _ => bInt_iff (by simp [hm])
      rw [sumRange_congr hc]
      have hnn : 0 ≤ sumRange m (fun j => sumRange j (fun i => bInt (P i ∧ P j))) :=
        sumRange_nonneg (fun j _ => sumRange_nonneg (fun i _ => bInt_nonneg _))
      omega
    · rw [bInt_neg hm] at hpos ⊢
      have hzm : sumRange m (fun i => bInt (P i ∧ P m)) = 0 :=
        sumRange_eq_zero (fun i _ => bInt_neg (fun h => hm h.2))
      rw [hzm]
      have := ih (by omega)
      omega

/-- If `∑_{i < K} P i ≥ 1` and `0 ≤ w`, then `w * bInt Q ≤ ∑_{i < K} w * bInt (P i ∧ Q)`. -/
private theorem mul_bInt_le_sumRange_and (K : Nat) (P : Nat → Prop) [∀ i, Decidable (P i)]
    (Q : Prop) [Decidable Q] (w : Int) (hw : 0 ≤ w)
    (hpos : 1 ≤ sumRange K (fun i => bInt (P i))) :
    w * bInt Q ≤ sumRange K (fun i => w * bInt (P i ∧ Q)) := by
  by_cases hq : Q
  · rw [bInt_pos hq, Int.mul_one]
    have hc : ∀ i, i < K → w * bInt (P i ∧ Q) = w * bInt (P i) :=
      fun i _ => by rw [bInt_iff (show (P i ∧ Q) ↔ P i by simp [hq])]
    rw [sumRange_congr hc, sumRange_mul_left]
    have := Int.mul_le_mul_of_nonneg_left hpos hw
    omega
  · rw [bInt_neg hq, Int.mul_zero]
    exact sumRange_nonneg (fun i _ => Int.mul_nonneg hw (bInt_nonneg _))

private theorem crossCount_eq_zero {a b c d : Nat}
    (h1 : a + b ≠ 2 * c) (h2 : a + b ≠ 2 * d)
    (h3 : c + d ≠ 2 * a) (h4 : c + d ≠ 2 * b)
    (h5 : 2 * (a : Int) - b ≠ c) (h6 : 2 * (b : Int) - a ≠ c)
    (h7 : 2 * (a : Int) - b ≠ d) (h8 : 2 * (b : Int) - a ≠ d)
    (h9 : 2 * (c : Int) - d ≠ a) (h10 : 2 * (d : Int) - c ≠ a)
    (h11 : 2 * (c : Int) - d ≠ b) (h12 : 2 * (d : Int) - c ≠ b) :
    crossCount a b c d = 0 := by
  unfold crossCount
  rw [bInt_neg h1, bInt_neg h2, bInt_neg h3, bInt_neg h4,
      bInt_neg h5, bInt_neg h6, bInt_neg h7, bInt_neg h8,
      bInt_neg h9, bInt_neg h10, bInt_neg h11, bInt_neg h12]
  rfl

private theorem sumRange_bInt_ge_one {K k0 : Nat} {P : Nat → Prop} [∀ k, Decidable (P k)]
    (hk0 : k0 < K) (hp : P k0) : 1 ≤ sumRange K (fun k => bInt (P k)) := by
  have hle : sumRange K (fun k => bInt (k = k0)) ≤ sumRange K (fun k => bInt (P k)) := by
    apply sumRange_le; intro k _
    by_cases he : k = k0
    · subst he; rw [bInt_pos rfl, bInt_pos hp]; omega
    · rw [bInt_neg he]; exact bInt_nonneg _
  rw [sumRange_ite_eq K k0 hk0] at hle
  exact hle

theorem rPair_abs_le_rBound {a b c d : Nat} (hab : a < b) (hcd : c < d) (hne : ¬ (c = a ∧ d = b)) :
    (Int.natAbs (rPair a b c d) : Int) ≤ rBound a b c d := by
  -- Pre-prove nonnegativity of each of the 4 blocks of `rBound`
  have hb1 : 0 ≤ 174 * sumRange 6 (fun k => bInt (ovAPLine k a b c d)) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => bInt_nonneg _))
  have hb2 : 0 ≤ sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d))) :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ =>
      Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)))
  have hb3 : 0 ≤ 10 * sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => bInt_nonneg _)))
  have hb4 : 0 ≤ sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d))) :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ =>
      Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)))
  by_cases hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  · -- Case 1: Disjoint pairs
    obtain ⟨p0, p1, p2, p3, hu, hord, hcc⟩ := disjoint_union_cases hab hcd hdisj
    have hov : ovCount a b c d = 0 := by
      unfold ovCount
      rw [bInt_neg hdisj.1, bInt_neg hdisj.2.1, bInt_neg hdisj.2.2.1, bInt_neg hdisj.2.2.2]; rfl
    by_cases hap : (Supp4.s4 p0 p1 p2 p3).has3AP = true
    · -- Disjoint with 3-AP: `muLin = 0`, `crossCount ≥ 1`
      have hcross1 : 1 ≤ crossCount a b c d := hcc.mp hap
      have hr : rPair a b c d = -(10 - 10 * crossCount a b c d + shadowSum a b c d) := by
        unfold rPair qPair
        rw [hu, muLin_ap_zero _ hap, hov]
        omega
      have habs : (Int.natAbs (rPair a b c d) : Int) ≤ 10 * (crossCount a b c d - 1) + shadowSum a b c d := by
        have hsh0 := shadowSum_nonneg a b c d
        rw [abs_int_def, hr]
        split <;> omega
      have hterm3 : 10 * (crossCount a b c d - 1) ≤
          10 * sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))) := by
        have h1 := sumRange_sub_one_le_pairs 12 (fun i => apLine i a b c d)
          (by rw [← crossCount_eq_sum]; exact hcross1)
        rw [← crossCount_eq_sum] at h1
        omega
      have hterm4 : shadowSum a b c d ≤
          sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d))) := by
        rw [shadowSum_eq_sum, sumRange_swap]
        apply sumRange_le; intro s _
        have hw : 0 ≤ shWeight s := by unfold shWeight; split <;> omega
        exact mul_bInt_le_sumRange_and 12 (fun i => apLine i a b c d) (shLine s a b c d) (shWeight s) hw
          (by rw [← crossCount_eq_sum]; exact hcross1)
      unfold rBound; omega
    · -- Disjoint, 3-AP-free: EXACT ZERO!
      have hcc0 : crossCount a b c d = 0 := by
        have hnn := crossCount_nonneg a b c d
        have hlt : ¬ (1 ≤ crossCount a b c d) := fun h => hap (hcc.mpr h)
        omega
      have hmu : muLin (.s4 p0 p1 p2 p3) = 10 + 2 * smm4 p0 p1 p2 p3 + see4 p0 p1 p2 p3 := by
        unfold Supp4.has3AP at hap
        have hbf : ((p0 + p2 == 2 * p1) || (p0 + p3 == 2 * p1) ||
                    (p0 + p3 == 2 * p2) || (p1 + p3 == 2 * p2)) = false := by
          cases h : ((p0 + p2 == 2 * p1) || (p0 + p3 == 2 * p1) ||
                     (p0 + p3 == 2 * p2) || (p1 + p3 == 2 * p2))
          · rfl
          · exact False.elim (hap h)
        dsimp only [muLin]; rw [hbf]; rfl
      have hsh := shadowSum_eq_sorted hab hcd hord
      have hr0 : rPair a b c d = 0 := by
        unfold rPair qPair
        rw [hu, hmu, hov, hcc0]
        omega
      rw [hr0]; unfold rBound; omega
  · -- Case 2: Overlap `|e ∩ f| = 1` (since `¬ (c = a ∧ d = b)`)
    have hov_sum : 1 ≤ sumRange 4 (fun o => bInt (ovLine o a b c d)) := by
      simp only [sumRange, ovLine]
      have h0 := bInt_nonneg (a = c); have h1 := bInt_nonneg (a = d)
      have h2 := bInt_nonneg (b = c); have h3 := bInt_nonneg (b = d)
      by_cases e0 : a = c
      · rw [bInt_pos e0]; omega
      · by_cases e1 : a = d
        · rw [bInt_pos e1]; omega
        · by_cases e2 : b = c
          · rw [bInt_pos e2]; omega
          · have e3 : b = d := by omega
            rw [bInt_pos e3]; omega
    have hov1 : ovCount a b c d = 1 := by
      unfold ovCount
      by_cases e0 : a = c
      · rw [bInt_pos e0, bInt_neg (by omega), bInt_neg (by omega), bInt_neg (by omega)]; rfl
      · by_cases e1 : a = d
        · rw [bInt_neg e0, bInt_pos e1, bInt_neg (by omega), bInt_neg (by omega)]; rfl
        · by_cases e2 : b = c
          · rw [bInt_neg e0, bInt_neg e1, bInt_pos e2, bInt_neg (by omega)]; rfl
          · have e3 : b = d := by omega
            rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_pos e3]; rfl
    have hsh0 := shadowSum_nonneg a b c d
    have hsh14 := shadowSum_le_14 a b c d
    have hcc_le : crossCount a b c d ≤ 12 := by
      rw [crossCount_eq_sum]
      have := sumRange_le (N := 12) (f := fun k => bInt (apLine k a b c d)) (g := fun _ => 1)
        (fun _ _ => bInt_le_one _)
      rw [sumRange_const] at this; omega
    have hcc_ge := crossCount_nonneg a b c d
    have hsh_le : shadowSum a b c d ≤
        sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d))) := by
      rw [shadowSum_eq_sum, sumRange_swap]
      apply sumRange_le; intro s _
      have hw : 0 ≤ shWeight s := by unfold shWeight; split <;> omega
      exact mul_bInt_le_sumRange_and 4 (fun o => ovLine o a b c d) (shLine s a b c d) (shWeight s) hw hov_sum
    have hclose_ap : ∀ x y z, unionRow2 (.two a b) (.two c d) = .s3 x y z → x + z = 2 * y →
        1 ≤ sumRange 6 (fun k => bInt (ovAPLine k a b c d)) →
        (Int.natAbs (rPair a b c d) : Int) ≤ rBound a b c d := by
      intro x y z hu hap3 hovap
      have hmu0 : muLin (.s3 x y z) = 0 := by
        dsimp only [muLin]; rw [beq_iff_eq.mpr hap3]; rfl
      have hr_abs : (Int.natAbs (rPair a b c d) : Int) ≤ 174 := by
        unfold rPair qPair; rw [hu, hmu0, hov1, abs_int_def]; split <;> omega
      unfold rBound; omega
    have hclose_noap : ∀ x y z, unionRow2 (.two a b) (.two c d) = .s3 x y z → x + z ≠ 2 * y →
        crossCount a b c d = 0 →
        (Int.natAbs (rPair a b c d) : Int) ≤ rBound a b c d := by
      intro x y z hu hnoap3 hcc0
      have hmu160 : muLin (.s3 x y z) = 160 := by
        dsimp only [muLin]; rw [beq_false_of_ne hnoap3]; rfl
      have hr_abs : (Int.natAbs (rPair a b c d) : Int) ≤ shadowSum a b c d := by
        unfold rPair qPair; rw [hu, hmu160, hov1, hcc0, abs_int_def]; split <;> omega
      unfold rBound; omega
    -- Handle all 6 ordered overlap cases cleanly
    by_cases h1 : c = a
    · subst h1
      by_cases hdb : d < b
      · have hu : unionRow2 (.two c b) (.two c d) = .s3 c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + b = 2 * d
        · exact hclose_ap c d b hu hap (sumRange_bInt_ge_one (K := 6) (k0 := 2) (by omega)
            (show (c : Int) = c ∧ 2 * (d : Int) = (c : Int) + b by omega))
        · exact hclose_noap c d b hu hap (crossCount_eq_zero
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · have hu : unionRow2 (.two c b) (.two c d) = .s3 c b d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + d = 2 * b
        · exact hclose_ap c b d hu hap (sumRange_bInt_ge_one (K := 6) (k0 := 3) (by omega)
            (show (c : Int) = c ∧ (d : Int) = 2 * (b : Int) - c by omega))
        · exact hclose_noap c b d hu hap (crossCount_eq_zero
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · by_cases h2 : d = a
      · subst h2
        have hu : unionRow2 (.two d b) (.two c d) = .s3 c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + b = 2 * d
        · exact hclose_ap c d b hu hap (sumRange_bInt_ge_one (K := 6) (k0 := 0) (by omega)
            (show (d : Int) = d ∧ (c : Int) = 2 * (d : Int) - b by omega))
        · exact hclose_noap c d b hu hap (crossCount_eq_zero
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · by_cases h3 : c = b
        · subst h3
          have hu : unionRow2 (.two a c) (.two c d) = .s3 a c d := by
            dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            dsimp only
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          by_cases hap : a + d = 2 * c
          · exact hclose_ap a c d hu hap (sumRange_bInt_ge_one (K := 6) (k0 := 5) (by omega)
              (show (c : Int) = c ∧ (d : Int) = 2 * (c : Int) - a by omega))
          · exact hclose_noap a c d hu hap (crossCount_eq_zero
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        · have h4 : d = b := by omega
          subst h4
          by_cases hca : c < a
          · have hu : unionRow2 (.two a d) (.two c d) = .s3 c a d := by
              dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
              dsimp only
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            by_cases hap : c + d = 2 * a
            · exact hclose_ap c a d hu hap (sumRange_bInt_ge_one (K := 6) (k0 := 1) (by omega)
                (show (d : Int) = d ∧ (c : Int) = 2 * (a : Int) - d by omega))
            · exact hclose_noap c a d hu hap (crossCount_eq_zero
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          · have hu : unionRow2 (.two a d) (.two c d) = .s3 a c d := by
              dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
              dsimp only
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            by_cases hap : a + d = 2 * c
            · exact hclose_ap a c d hu hap (sumRange_bInt_ge_one (K := 6) (k0 := 4) (by omega)
                (show (d : Int) = d ∧ 2 * (c : Int) = (a : Int) + d by omega))
            · exact hclose_noap a c d hu hap (crossCount_eq_zero
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Uniform zero-casework row-sum bound: `∑_{(c,d) ≠ (a,b)} |rPair a b c d| ≤ 1928 ≤ 2242`. -/
theorem rPair_off_diag_row_sum_le {N a b : Nat} (hab : a < b) (_hb : b < N) :
    sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair a b c d) : Int)) ≤ 1928 := by
  have hle : sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair a b c d) : Int)) ≤
             sumPairs N (fun c d => rBound a b c d) := by
    apply sumPairs_le; intro c d hcd hd
    by_cases hne : c = a ∧ d = b
    · rw [ite_eq_left hne]
      unfold rBound
      have h1 : 0 ≤ 174 * sumRange 6 (fun k => bInt (ovAPLine k a b c d)) :=
        Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => bInt_nonneg _))
      have h2 : 0 ≤ sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ =>
          Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)))
      have h3 : 0 ≤ 10 * sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))) :=
        Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => bInt_nonneg _)))
      have h4 : 0 ≤ sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ =>
          Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)))
      omega
    · rw [ite_eq_right hne]
      exact rPair_abs_le_rBound hab hcd hne
  -- Swap `sumPairs` with `sumRange` helper
  have swapPR : ∀ (K : Nat) (f : Nat → Nat → Nat → Int),
      sumPairs N (fun c d => sumRange K (fun k => f k c d)) =
      sumRange K (fun k => sumPairs N (fun c d => f k c d)) := by
    intro K f
    induction K with
    | zero => simp [sumRange]; exact sumPairs_eq_zero (fun _ _ _ _ => rfl)
    | succ m ih =>
      rw [sumRange_succ, ← ih, ← sumPairs_add_fn]
      exact sumPairs_congr (fun c d _ _ => sumRange_succ m (fun k => f k c d))
  unfold rBound at hle
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
      sumPairs_mul_left, sumPairs_mul_left] at hle
  -- Term 1: `≤ 174 * 6 = 1044`
  have t1 : sumPairs N (fun c d => sumRange 6 (fun k => bInt (ovAPLine k a b c d))) ≤ 6 := by
    rw [swapPR]
    have h := sumRange_le (N := 6) (f := fun k => sumPairs N (fun c d => bInt (ovAPLine k a b c d)))
      (g := fun _ => 1) (fun k hk => sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ovAPLine_unique hk h1 h2))
    rw [sumRange_const] at h; omega
  -- Term 2: `≤ 4 * 14 = 56`
  have t2 : sumPairs N (fun c d => sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d)))) ≤ 56 := by
    rw [swapPR]
    have h := sumRange_le (N := 4)
      (f := fun o => sumPairs N (fun c d => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d))))
      (g := fun _ => 14) (fun o ho => by
        rw [swapPR]
        have h12 := sumRange_le (N := 12)
          (f := fun s => sumPairs N (fun c d => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d)))
          (g := fun s => shWeight s) (fun s hs => by
            rw [sumPairs_mul_left]
            have hu : sumPairs N (fun c d => bInt (ovLine o a b c d ∧ shLine s a b c d)) ≤ 1 :=
              sumPairs_bInt_unique (fun _ _ _ _ hcd1 _ hcd2 _ h1 h2 =>
                ovLine_shLine_unique hab ho hs hcd1 hcd2 h1 h2)
            unfold shWeight; split <;> omega)
        have h14 : sumRange 12 (fun s => shWeight s) = 14 := by decide
        omega)
    rw [sumRange_const] at h; omega
  -- Term 3: `≤ 66` (`10 * 66 = 660`)
  have t3 : sumPairs N (fun c d => sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d)))) ≤ 66 := by
    rw [swapPR]
    have h := sumRange_le (N := 12)
      (f := fun j => sumPairs N (fun c d => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))))
      (g := fun j => (j : Int)) (fun j hj => by
        rw [swapPR]
        have hj' := sumRange_le (N := j)
          (f := fun i => sumPairs N (fun c d => bInt (apLine i a b c d ∧ apLine j a b c d)))
          (g := fun _ => 1) (fun i hi =>
            sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 =>
              apLine_apLine_unique hab (by omega) hj hi h1 h2))
        rw [sumRange_const] at hj'; omega)
    have h66 : sumRange 12 (fun j => (j : Int)) = 66 := by decide
    omega
  -- Term 4: `≤ 12 * 14 = 168`
  have t4 : sumPairs N (fun c d => sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d)))) ≤ 168 := by
    rw [swapPR]
    have h := sumRange_le (N := 12)
      (f := fun i => sumPairs N (fun c d => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d))))
      (g := fun _ => 14) (fun i hi => by
        rw [swapPR]
        have h12 := sumRange_le (N := 12)
          (f := fun s => sumPairs N (fun c d => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d)))
          (g := fun s => shWeight s) (fun s hs => by
            rw [sumPairs_mul_left]
            have hu : sumPairs N (fun c d => bInt (apLine i a b c d ∧ shLine s a b c d)) ≤ 1 :=
              sumPairs_bInt_unique (fun _ _ _ _ hcd1 _ hcd2 _ h1 h2 =>
                apLine_shLine_unique hab hi hs hcd1 hcd2 h1 h2)
            unfold shWeight; split <;> omega)
        have h14 : sumRange 12 (fun s => shWeight s) = 14 := by decide
        omega)
    rw [sumRange_const] at h; omega
  omega

/-! ## Section 6. Diagonal Dominance & Main All-`N` Linear Barrier Theorem -/

/-- The residual quadratic form `∑_{e, f} v_e v_f R(e, f)` is non-negative by strict diagonal dominance. -/
theorem quadResidual_nonneg (N : Nat) (v : Row2 → Int) :
    0 ≤ sumPairs N (fun a b => sumPairs N (fun c d =>
          v (.two a b) * v (.two c d) * rPair a b c d)) := by
  -- Split diagonal `(c = a ∧ d = b)` and off-diagonal, multiply by 2, and apply `neg_abs_mul_le`.
  have hsplit : ∀ a b, a < b → b < N →
      sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair a b c d) =
      2242 * (v (.two a b) * v (.two a b)) +
      sumPairs N (fun c d => if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair a b c d) := by
    intro a b hab hb
    have hfn : ∀ c d, c < d → d < N →
        v (.two a b) * v (.two c d) * rPair a b c d =
        (if c = a ∧ d = b then v (.two a b) * v (.two c d) * rPair a b c d else 0) +
        (if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair a b c d) := by
      intro c d _ _; by_cases h : c = a ∧ d = b <;> simp [h]
    rw [sumPairs_congr hfn, sumPairs_add_fn, sumPairs_single hab hb, rPair_diag hab]
    have hcomm : v (.two a b) * v (.two a b) * 2242 = 2242 * (v (.two a b) * v (.two a b)) :=
      Int.mul_comm _ 2242
    rw [hcomm]
  rw [sumPairs_congr hsplit, sumPairs_add_fn]
  -- Show `2 * (diag + off) ≥ 0`
  have h2 : 0 ≤ 2 * (sumPairs N (fun a b => 2242 * (v (.two a b) * v (.two a b))) +
                     sumPairs N (fun a b => sumPairs N (fun c d =>
                       if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair a b c d))) := by
    let offAbs (a b c d : Nat) : Int :=
      if c = a ∧ d = b then 0 else (Int.natAbs (rPair a b c d) : Int)
    have hcs :
        -(sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))))) ≤
        2 * sumPairs N (fun a b => sumPairs N (fun c d =>
            if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair a b c d)) := by
      rw [← sumPairs_mul_left]
      have hl : -(sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))))) =
          sumPairs N (fun a b => sumPairs N (fun c d =>
            -(offAbs a b c d) * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) := by
        have hneg : ∀ (f : Nat → Nat → Int), -(sumPairs N f) = sumPairs N (fun x y => -(f x y)) := by
          intro f
          have h1 := sumPairs_mul_left N (-1) f
          have h2 : ∀ x y, x < y → y < N → -1 * f x y = -(f x y) := fun x y _ _ => by omega
          rw [sumPairs_congr h2] at h1
          omega
        rw [hneg]
        apply sumPairs_congr; intro a b _ _
        rw [hneg]
        apply sumPairs_congr; intro c d _ _
        rw [Int.neg_mul]
      rw [hl]
      apply sumPairs_le; intro a b _ _
      rw [← sumPairs_mul_left]
      apply sumPairs_le; intro c d _ _
      dsimp only [offAbs]
      by_cases h : c = a ∧ d = b
      · simp [h]
      · simp only [ite_eq_right h]
        exact neg_abs_mul_le (rPair a b c d) (v (.two a b)) (v (.two c d))
    -- By symmetry of `offAbs`, the sum of `offAbs * (v_e^2 + v_f^2)` equals `2 * ∑_e (∑_f offAbs) v_e^2`!
    have hsym_abs :
        sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) =
        2 * sumPairs N (fun a b =>
            (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) := by
      have hexp : ∀ a b, a < b → b < N →
          sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))) =
          sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b))) +
          sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d))) := by
        intro a b _ _
        rw [← sumPairs_add_fn]
        exact sumPairs_congr (fun c d _ _ => Int.mul_add _ _ _)
      rw [sumPairs_congr hexp, sumPairs_add_fn]
      have h1 : sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b)))) =
                sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) :=
        sumPairs_congr (fun a b _ _ => sumPairs_mul_right N _ _)
      have h2' : sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d)))) =
                 sumPairs N (fun c d => (sumPairs N (fun a b => offAbs c d a b)) * (v (.two c d) * v (.two c d))) := by
        rw [sumPairs_swap]
        apply sumPairs_congr; intro c d hcd hd
        rw [← sumPairs_mul_right]
        apply sumPairs_congr; intro a b hab hb
        have hso : offAbs a b c d = offAbs c d a b := by
          dsimp only [offAbs]
          by_cases h : c = a ∧ d = b
          · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
          · have h' : ¬ (a = c ∧ b = d) := fun ⟨e1, e2⟩ => h ⟨e1.symm, e2.symm⟩
            rw [ite_eq_right h, ite_eq_right h', rPair_symm hab hb hcd hd]
        rw [hso]
      rw [h1, h2']
      omega
    -- Finally bound `∑_f offAbs a b c d ≤ 1928 ≤ 2242` pointwise!
    have hdom :
        sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) ≤
        sumPairs N (fun a b => 2242 * (v (.two a b) * v (.two a b))) := by
      apply sumPairs_le; intro a b hab hb
      have hrow : sumPairs N (fun c d => offAbs a b c d) ≤ 1928 := rPair_off_diag_row_sum_le hab hb
      exact Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
    omega
  omega

/-- Exact decomposition `quadL2 N muLin v = quadSOS N v + quadResidual N v`. -/
theorem quadL2_muLin_eq_sos_plus_res (N : Nat) (v : Row2 → Int) :
    quadL2 N muLin v =
    quadSOS N v + sumPairs N (fun a b => sumPairs N (fun c d =>
      v (.two a b) * v (.two c d) * rPair a b c d)) := by
  rw [quadSOS_eq_bilinear]
  unfold quadL2
  -- Rewrite `quadL2 - quadSOS` term-by-term as `sumRows (fun I => sumRows (fun J => v I * v J * (μ - qMat)))`
  have hdiff :
      sumRows N (fun I => sumRows N (fun J => v I * v J * muLin (unionRow2 I J))) -
      sumRows N (fun I => sumRows N (fun J => v I * v J * qMat N I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (muLin (unionRow2 I J) - qMat N I J))) := by
    have hsub : ∀ f g : Row2 → Int, sumRows N (fun x => f x - g x) = sumRows N f - sumRows N g := by
      intro f g; dsimp only [sumRows]; rw [sumRange_sub_fn, sumPairs_sub_fn]; omega
    rw [← hsub]
    apply sumRows_congr; intro I _
    rw [← hsub]
    apply sumRows_congr; intro J _
    rw [Int.mul_sub]
  have honly_pp :
      sumRows N (fun I => sumRows N (fun J => v I * v J * (muLin (unionRow2 I J) - qMat N I J))) =
      sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair a b c d)) := by
    have hzero_row : ∀ I J : Row2, I.valid N → J.valid N →
        (match I, J with | .two _ _, .two _ _ => False | _, _ => True) →
        muLin (unionRow2 I J) - qMat N I J = 0 := by
      intro I J hI hJ hnot
      cases I with
      | empty =>
        rw [qMat_symm, qMat_empty_right hJ, unionRow2_symm (show Row2.valid N .empty from trivial) hJ]; omega
      | one i =>
        cases J with
        | empty => rw [qMat_empty_right hI]; omega
        | one j => rw [qMat_one_one hI hJ]; omega
        | two a b => rw [qMat_one_two hI hJ.1 hJ.2]; omega
      | two a b =>
        cases J with
        | empty => rw [qMat_empty_right hI]; omega
        | one j =>
          rw [qMat_symm, qMat_one_two hJ hI.1 hI.2, unionRow2_symm (N := N) hI hJ]; omega
        | two _ _ => exact False.elim hnot
    dsimp only [sumRows]
    have he : v .empty * v .empty * (muLin (unionRow2 .empty .empty) - qMat N .empty .empty) +
        sumRange N (fun j => v .empty * v (.one j) * (muLin (unionRow2 .empty (.one j)) - qMat N .empty (.one j))) +
        sumPairs N (fun c d => v .empty * v (.two c d) * (muLin (unionRow2 .empty (.two c d)) - qMat N .empty (.two c d))) = 0 := by
      have h0 : v .empty * v .empty * (muLin (unionRow2 .empty .empty) - qMat N .empty .empty) = 0 := by
        rw [hzero_row .empty .empty trivial trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v .empty * v (.one j) * (muLin (unionRow2 .empty (.one j)) - qMat N .empty (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row .empty (.one j) trivial hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v .empty * v (.two c d) * (muLin (unionRow2 .empty (.two c d)) - qMat N .empty (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row .empty (.two c d) trivial ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have ho : sumRange N (fun i =>
        v (.one i) * v .empty * (muLin (unionRow2 (.one i) .empty) - qMat N (.one i) .empty) +
        sumRange N (fun j => v (.one i) * v (.one j) * (muLin (unionRow2 (.one i) (.one j)) - qMat N (.one i) (.one j))) +
        sumPairs N (fun c d => v (.one i) * v (.two c d) * (muLin (unionRow2 (.one i) (.two c d)) - qMat N (.one i) (.two c d)))) = 0 := by
      apply sumRange_eq_zero; intro i hi
      have h0 : v (.one i) * v .empty * (muLin (unionRow2 (.one i) .empty) - qMat N (.one i) .empty) = 0 := by
        rw [hzero_row (.one i) .empty hi trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.one i) * v (.one j) * (muLin (unionRow2 (.one i) (.one j)) - qMat N (.one i) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.one i) (.one j) hi hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.one i) * v (.two c d) * (muLin (unionRow2 (.one i) (.two c d)) - qMat N (.one i) (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row (.one i) (.two c d) hi ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have hp : sumPairs N (fun a b =>
        v (.two a b) * v .empty * (muLin (unionRow2 (.two a b) .empty) - qMat N (.two a b) .empty) +
        sumRange N (fun j => v (.two a b) * v (.one j) * (muLin (unionRow2 (.two a b) (.one j)) - qMat N (.two a b) (.one j))) +
        sumPairs N (fun c d => v (.two a b) * v (.two c d) * (muLin (unionRow2 (.two a b) (.two c d)) - qMat N (.two a b) (.two c d)))) =
        sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair a b c d)) := by
      apply sumPairs_congr; intro a b hab hb
      have h0 : v (.two a b) * v .empty * (muLin (unionRow2 (.two a b) .empty) - qMat N (.two a b) .empty) = 0 := by
        rw [hzero_row (.two a b) .empty ⟨hab, hb⟩ trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.two a b) * v (.one j) * (muLin (unionRow2 (.two a b) (.one j)) - qMat N (.two a b) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.two a b) (.one j) ⟨hab, hb⟩ hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.two a b) * v (.two c d) * (muLin (unionRow2 (.two a b) (.two c d)) - qMat N (.two a b) (.two c d))) =
                sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair a b c d) :=
        sumPairs_congr (fun c d hcd hd => by rw [qMat_two_two hab hb hcd hd]; rfl)
      rw [h0, h1, h2]; omega
    rw [he, ho, hp]; omega
  omega

/-- **Unconditional Feasibility of `muLin` for Order-2 Lasserre on `[0, N)` (All `N : Nat`)**. -/
theorem muLin_feasible (N : Nat) : FeasibleL2 N 655360 muLin where
  D_pos := by decide
  norm := rfl
  ap_zero := fun S _ h => muLin_ap_zero S h
  psd := fun v => by
    rw [quadL2_muLin_eq_sos_plus_res]
    have h1 := quadSOS_nonneg N v
    have h2 := quadResidual_nonneg N v
    omega

/-- **Master Theorem (`Q7` SDP Half — Linear Order-2 Lasserre Barrier on `H_3(N)`)**:
    For **every** `N : Nat`, there exists a non-negative Order-2 Lasserre feasible moment vector
    `μ` at denominator `D = 655360` with exact objective `sumObj N μ / D = N / 16`:
    `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 16` for all `N : Nat`. -/
theorem lasserre2_linear_barrier_all_N (N : Nat) :
    ∃ μ : Supp4 → Int,
      FeasibleL2 N 655360 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      16 * sumObj N μ = (N : Int) * 655360 :=
  ⟨muLin, muLin_feasible N, muLin_nonneg, muLin_sumObj N⟩

/-- Non-vacuity witness at `N = 1000`: `L_2^+(H_3(1000)) ≥ 62.5` (exact `sumObj = 40960000`, `D = 655360`). -/
theorem lasserre2_linear_barrier_nonvacuity :
    FeasibleL2 1000 655360 muLin ∧ sumObj 1000 muLin = 40960000 :=
  ⟨muLin_feasible 1000, by have h := muLin_sumObj 1000; omega⟩

end Lasserre2LinearBarrier
