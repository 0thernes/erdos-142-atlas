import Lasserre2Cert

/-!
# Exponential Degree-4 Sum-of-Squares Blindness Across All Odd Primes `p ≥ 5` & `AbelianGroup6`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 formalization proving unconditional Order-2 Lasserre (Degree-4 Sum-of-Squares)
linear blindness

  `L_2(H_3(G)) ≥ L_2^+(H_3(G)) ≥ |G| / 13`

for **every** finite abelian group `G` on `[0, N)` with `gcd(|G|, 6) = 1` and uniform
multiplication-by-5 action (`HasUniformFive G`: either `×5` is injective, covering all
`gcd(|G|, 30) = 1`, or `5 · x = 0` identically, covering `F_5^n`).

## Main Results
1. **Exact Model & Soundness (`AbelianGroup6`, `FeasibleL2Group`, `integral_L2Group_feasible`)**:
   - Integer-scaled degree-4 Boolean moment relaxation on `H_3(G)` (vanishing on every
     distinct 3-AP `{a, b, c}` with `a + c = 2b`, `a + b = 2c`, or `b + c = 2a` in `G`).
   - Every 3-AP-free subset `A ⊆ G` yields a rank-1 nonnegative feasible point at `D = 1`
     (`L_2^+(H_3(G)) ≥ α_3(G)`).
   - `feasibleL2_of_ap3_equiv`: exact zero-loss transport of `FeasibleL2Group` across any
     3-AP-preserving bijection (connecting directly to the Baer nilpotent isomorphism
     `H_3(p_+^{1+2d}) ≅ H_3(F_p^{2d+1})` of `BaerNilpotentAndArfProduct.lean`).
2. **Exact 5-Family Physical-Space SoS Identity (`quadL2_muGrp_eq_sos_plus_res`)**:
   At `m = 13`, `D = 16 · 13^4 = 456,976` (`c0 = 16`, `Ba = 4`, `Bb = 8`, `ca = 4`, `cb = 2`,
   `cW = 2`, `cGap = 1`):
   ```
     quadL2 N (muGrp G) v
       = 16 * (169 v_∅ + 13 ∑_x v_x + ∑_e v_e)^2
       +  4 * ∑_{z ∈ G} (52 v_z + 4 ∑_{e ∋ z} v_e - ∑_{a+b = 2z} v_{a,b})^2
       +  2 * ∑_{z ∈ G} (104 v_z + 8 ∑_{e ∋ z} v_e - ∑_{2b-a=z ∨ 2a-b=z} v_{a,b})^2
       +  2 * ∑_{z ∈ G} (∑_{2a+b=z} v_{a,b} + ∑_{a+2b=z} v_{a,b})^2
       +  1 * ∑_{δ ∈ G} (G_δ + G_{2δ})^2
       +  ∑_e 2288 * v_e^2 + ∑_{e ≠ f} R(e, f) v_e v_f.
   ```
   All `(∅, *)`, `(singleton, *)`, and disjoint 3-AP-free `(pair, pair)` residuals vanish
   identically (`= 0`) for EVERY `AbelianGroup6 G`, and under `HasUniformFive G` the
   strict diagonal dominance bound `∑_{f ≠ e} |R(e, f)| ≤ 2016 < 2288` closes PSDness
   unconditionally (revealing the exact `det = ±5` resonance obstruction in mixed `5`-torsion
   groups such as `Z_5^k × Z_7`).
3. **All-Odd-Prime Cap-Set Exponential Blindness (`lasserre2_capset_all_primes_ge_5`,
   `capset_all_primes_ge_5_exponential_gap`)**:
   - Concrete `AbelianGroup6` + `HasUniformFive` instances for `(Z/pZ)^n` (`p = 5` and all
     `p ≥ 7` coprime to `30`, in particular EVERY prime `p ≥ 5` and EVERY dimension `n : Nat`)
     and cyclic `Z/M Z` (`M = 5` and all `gcd(M, 30) = 1`).
   - Combined with `Lasserre2CapSetBarrier` (`p = 3`) and the Ellenberg–Gijswijt upper bound
     `r_3(F_p^n) ≤ 3 · (c_p · p)^n ≤ 3 · (0.8924 · p)^n` (`p ≥ 5`), proves strict exponential
     Degree-4 SoS blindness `L_2^+(H_3(F_p^n)) / r_3(F_p^n) ≥ (1/39) · (10000/8924)^n > 1`
     for every prime `p ≥ 5` and every `n ≥ 33` (and every `n ≥ 1` asymptotically).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2AllPrimesCapSet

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
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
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
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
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
  | succ n ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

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
  have h1 : ∀ d, d < N →
      sumRange d (fun c => if c = a ∧ d = b then f c d else 0) =
      if d = b then f a b else 0 := by
    intro d _
    by_cases hdb : d = b
    · subst hdb
      have hc : ∀ c, c < d → (if c = a ∧ d = d then f c d else 0) = if c = a then f c d else 0 := by
        intro c _; simp
      rw [sumRange_congr hc, sumRange_single hab, ite_eq_left rfl]
    · rw [ite_eq_right hdb]
      exact sumRange_eq_zero (fun c _ => by simp [hdb])
  rw [sumRange_congr h1, sumRange_single hb]

theorem sumPairs_bInt_unique {N : Nat} {P : Nat → Nat → Prop} [∀ c d, Decidable (P c d)]
    (huniq : ∀ c1 d1 c2 d2, c1 < d1 → d1 < N → c2 < d2 → d2 < N →
      P c1 d1 → P c2 d2 → c1 = c2 ∧ d1 = d2) :
    sumPairs N (fun c d => bInt (P c d)) ≤ 1 := by
  -- Either no pair satisfies `P` (sum = 0), or there is a unique pair `(a0, b0)` (sum = 1).
  have haux : ∀ B,
      (∀ c d, c < d → d < B → ¬ P c d) ∨
      (∃ a0 b0, a0 < b0 ∧ b0 < B ∧ P a0 b0) := by
    intro B
    induction B with
    | zero => exact Or.inl (fun _ _ _ h => by omega)
    | succ k ih =>
      cases ih with
      | inr hex =>
        rcases hex with ⟨a0, b0, h1, h2, hp⟩
        exact Or.inr ⟨a0, b0, h1, by omega, hp⟩
      | inl hnone =>
        have hrow : ∀ A,
            (∀ c, c < A → ¬ P c k) ∨ (∃ a0, a0 < A ∧ P a0 k) := by
          intro A
          induction A with
          | zero => exact Or.inl (fun _ h => by omega)
          | succ j ihj =>
            cases ihj with
            | inr hex =>
              rcases hex with ⟨a0, h1, hp⟩
              exact Or.inr ⟨a0, by omega, hp⟩
            | inl hn =>
              by_cases hpj : P j k
              · exact Or.inr ⟨j, by omega, hpj⟩
              · exact Or.inl (fun c hc => if hcj : c = j then hcj ▸ hpj else hn c (by omega))
        cases hrow k with
        | inr hex =>
          rcases hex with ⟨a0, h1, hp⟩
          exact Or.inr ⟨a0, k, h1, by omega, hp⟩
        | inl hn =>
          exact Or.inl (fun c d hcd hd =>
            if hdk : d = k then hdk ▸ hn c (by omega) else hnone c d hcd (by omega))
  cases haux N with
  | inl hnone =>
    have hz : sumPairs N (fun c d => bInt (P c d)) = 0 :=
      sumPairs_eq_zero (fun c d hcd hd => bInt_neg (hnone c d hcd hd))
    omega
  | inr hex =>
    rcases hex with ⟨a0, b0, hab0, hb0, hp0⟩
    have hc : ∀ c d, c < d → d < N →
        bInt (P c d) = if c = a0 ∧ d = b0 then 1 else 0 := by
      intro c d hcd hd
      by_cases hp : P c d
      · have heq := huniq c d a0 b0 hcd hd hab0 hb0 hp hp0
        rw [bInt_pos hp, ite_eq_left heq]
      · have hne : ¬ (c = a0 ∧ d = b0) := fun ⟨h1, h2⟩ => hp (h1 ▸ h2 ▸ hp0)
        rw [bInt_neg hp, ite_eq_right hne]
    rw [sumPairs_congr hc, sumPairs_single hab0 hb0]
    omega

theorem sumRange_bInt_eq_one {N u : Nat} (hu : u < N) :
    sumRange N (fun z => bInt (z = u)) = 1 := by
  have hc : ∀ z, z < N → bInt (z = u) = if z = u then 1 else 0 := fun z _ => rfl
  rw [sumRange_congr hc, sumRange_single hu]

theorem sumRange_bInt_pair_eq (N u v : Nat) (hu : u < N) :
    sumRange N (fun z => bInt (z = u) * bInt (z = v)) = bInt (u = v) := by
  by_cases huv : u = v
  · subst huv
    have hc : ∀ z, z < N → bInt (z = u) * bInt (z = u) = if z = u then 1 else 0 := by
      intro z _; unfold bInt; split <;> decide
    rw [sumRange_congr hc, sumRange_single hu, bInt_pos rfl]
  · have hc : ∀ z, z < N → bInt (z = u) * bInt (z = v) = 0 := by
      intro z _
      by_cases hzu : z = u
      · subst hzu; rw [bInt_neg huv, Int.mul_zero]
      · rw [bInt_neg hzu, Int.zero_mul]
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl), bInt_neg huv]

theorem sumRange_mul_sumRows (N K : Nat) (coeff : Nat → Row2 → Int) (v : Row2 → Int) :
    sumRange K (fun k => (sumRows N (fun I => v I * coeff k I)) *
                         (sumRows N (fun J => v J * coeff k J))) =
    sumRows N (fun I => sumRows N (fun J =>
      v I * v J * sumRange K (fun k => coeff k I * coeff k J))) := by
  have hswapR : ∀ (f : Nat → Row2 → Int),
      sumRange K (fun k => sumRows N (fun I => f k I)) =
      sumRows N (fun I => sumRange K (fun k => f k I)) := by
    intro f
    induction K with
    | zero =>
      simp only [sumRange_zero]
      symm
      dsimp only [sumRows]
      rw [sumRange_eq_zero (fun _ _ => rfl), sumPairs_eq_zero (fun _ _ _ _ => rfl)]
      omega
    | succ m ih =>
      rw [sumRange_succ, ih]
      dsimp only [sumRows]
      have h1 : sumRange N (fun i => sumRange (m + 1) (fun k => f k (.one i))) =
                sumRange N (fun i => sumRange m (fun k => f k (.one i))) +
                sumRange N (fun i => f m (.one i)) := by
        rw [← sumRange_add_fn]; exact sumRange_congr (fun _ _ => sumRange_succ m _)
      have h2 : sumPairs N (fun a b => sumRange (m + 1) (fun k => f k (.two a b))) =
                sumPairs N (fun a b => sumRange m (fun k => f k (.two a b))) +
                sumPairs N (fun a b => f m (.two a b)) := by
        rw [← sumPairs_add_fn]; exact sumPairs_congr (fun _ _ _ _ => sumRange_succ m _)
      rw [h1, h2, sumRange_succ]
      omega
  have hmul : ∀ k, k < K →
      (sumRows N (fun I => v I * coeff k I)) * (sumRows N (fun J => v J * coeff k J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (coeff k I * coeff k J))) := by
    intro k _
    have hmulL : ∀ (c : Int) (g : Row2 → Int),
        sumRows N (fun J => c * g J) = c * sumRows N g := by
      intro c g; dsimp only [sumRows]
      rw [sumRange_mul_left, sumPairs_mul_left, Int.mul_add, Int.mul_add]
    have hmulR : ∀ (g : Row2 → Int) (c : Int),
        sumRows N (fun I => g I * c) = sumRows N g * c := by
      intro g c; dsimp only [sumRows]
      rw [sumRange_mul_right, sumPairs_mul_right, Int.add_mul, Int.add_mul]
    rw [← hmulR]
    apply sumRows_congr; intro I _
    rw [← hmulL]
    apply sumRows_congr; intro J _
    ac_rfl
  rw [sumRange_congr hmul, hswapR]
  apply sumRows_congr; intro I _
  rw [hswapR]
  apply sumRows_congr; intro J _
  rw [sumRange_mul_left]

/-! ## Section 2. Finite Abelian Groups with `gcd(|G|, 6) = 1` (`AbelianGroup6`) -/

/-- A finite abelian group on `{0, ..., N - 1}` in which `2` and `3` are invertible
    (equivalently `gcd(N, 6) = 1`). All operations return elements in `[0, N)`. -/
structure AbelianGroup6 (N : Nat) where
  zero : Nat
  add : Nat → Nat → Nat
  neg : Nat → Nat
  half : Nat → Nat
  third : Nat → Nat
  zero_lt : zero < N
  add_lt : ∀ x y, x < N → y < N → add x y < N
  neg_lt : ∀ x, x < N → neg x < N
  half_lt : ∀ x, x < N → half x < N
  third_lt : ∀ x, x < N → third x < N
  add_comm : ∀ x y, x < N → y < N → add x y = add y x
  add_assoc : ∀ x y z, x < N → y < N → z < N → add (add x y) z = add x (add y z)
  add_zero : ∀ x, x < N → add x zero = x
  add_neg : ∀ x, x < N → add x (neg x) = zero
  half_spec : ∀ x, x < N → add (half x) (half x) = x
  third_spec : ∀ x, x < N → add (add (third x) (third x)) (third x) = x

namespace AbelianGroup6

variable {N : Nat} (G : AbelianGroup6 N)

def sub (x y : Nat) : Nat := G.add x (G.neg y)
def mul2 (x : Nat) : Nat := G.add x x
def mul3 (x : Nat) : Nat := G.add (G.add x x) x
def mul5 (x : Nat) : Nat := G.add (G.mul2 (G.mul2 x)) x
def mid (a b : Nat) : Nat := G.half (G.add a b)
def ext (a b : Nat) : Nat := G.sub (G.mul2 b) a
def wpt (a b : Nat) : Nat := G.add (G.mul2 a) b

theorem sub_lt {x y : Nat} (hx : x < N) (hy : y < N) : G.sub x y < N :=
  G.add_lt x (G.neg y) hx (G.neg_lt y hy)

theorem mul2_lt {x : Nat} (hx : x < N) : G.mul2 x < N := G.add_lt x x hx hx
theorem mul3_lt {x : Nat} (hx : x < N) : G.mul3 x < N := G.add_lt _ x (G.mul2_lt hx) hx
theorem mul5_lt {x : Nat} (hx : x < N) : G.mul5 x < N :=
  G.add_lt _ x (G.mul2_lt (G.mul2_lt hx)) hx
theorem mid_lt {a b : Nat} (ha : a < N) (hb : b < N) : G.mid a b < N :=
  G.half_lt _ (G.add_lt a b ha hb)
theorem ext_lt {a b : Nat} (ha : a < N) (hb : b < N) : G.ext a b < N :=
  G.sub_lt (G.mul2_lt hb) ha
theorem wpt_lt {a b : Nat} (ha : a < N) (hb : b < N) : G.wpt a b < N :=
  G.add_lt (G.mul2 a) b (G.mul2_lt ha) hb

theorem zero_add {x : Nat} (hx : x < N) : G.add G.zero x = x := by
  rw [G.add_comm _ _ G.zero_lt hx, G.add_zero x hx]

theorem neg_add {x : Nat} (hx : x < N) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm _ _ (G.neg_lt x hx) hx, G.add_neg x hx]

theorem add_left_cancel {x y z : Nat} (hx : x < N) (hy : y < N) (hz : z < N)
    (h : G.add x y = G.add x z) : y = z := by
  have h1 := congrArg (G.add (G.neg x)) h
  rw [← G.add_assoc _ _ _ (G.neg_lt x hx) hx hy,
      ← G.add_assoc _ _ _ (G.neg_lt x hx) hx hz,
      G.neg_add hx, G.zero_add hy, G.zero_add hz] at h1
  exact h1

theorem add_right_cancel {x y z : Nat} (hx : x < N) (hy : y < N) (hz : z < N)
    (h : G.add x z = G.add y z) : x = y := by
  rw [G.add_comm x z hx hz, G.add_comm y z hy hz] at h
  exact G.add_left_cancel hz hx hy h

theorem neg_unique {x y : Nat} (hx : x < N) (hy : y < N)
    (h : G.add x y = G.zero) : y = G.neg x := by
  apply G.add_left_cancel hx hy (G.neg_lt x hx)
  rw [h, G.add_neg x hx]

theorem neg_zero : G.neg G.zero = G.zero :=
  (G.neg_unique G.zero_lt G.zero_lt (G.add_zero G.zero G.zero_lt)).symm

theorem neg_neg {x : Nat} (hx : x < N) : G.neg (G.neg x) = x :=
  (G.neg_unique (G.neg_lt x hx) hx (G.neg_add hx)).symm

theorem neg_add_distrib {x y : Nat} (hx : x < N) (hy : y < N) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply G.neg_unique (G.add_lt x y hx hy) (G.add_lt _ _ (G.neg_lt x hx) (G.neg_lt y hy))
  calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
      = G.add x (G.add y (G.add (G.neg x) (G.neg y))) :=
          G.add_assoc x y _ hx hy (G.add_lt _ _ (G.neg_lt x hx) (G.neg_lt y hy))
    _ = G.add x (G.add (G.neg x) (G.add y (G.neg y))) := by
          congr 1
          rw [← G.add_assoc y _ _ hy (G.neg_lt x hx) (G.neg_lt y hy),
              G.add_comm y (G.neg x) hy (G.neg_lt x hx),
              G.add_assoc _ y _ (G.neg_lt x hx) hy (G.neg_lt y hy)]
    _ = G.add x (G.add (G.neg x) G.zero) := by rw [G.add_neg y hy]
    _ = G.add x (G.neg x) := by rw [G.add_zero _ (G.neg_lt x hx)]
    _ = G.zero := G.add_neg x hx

theorem neg_inj {x y : Nat} (hx : x < N) (hy : y < N) (h : G.neg x = G.neg y) : x = y := by
  have := congrArg G.neg h
  rw [G.neg_neg hx, G.neg_neg hy] at this
  exact this

theorem sub_self {x : Nat} (hx : x < N) : G.sub x x = G.zero := G.add_neg x hx

theorem sub_eq_zero_iff {x y : Nat} (hx : x < N) (hy : y < N) :
    G.sub x y = G.zero ↔ x = y := by
  constructor
  · intro h
    unfold sub at h
    have h1 : G.add x (G.neg y) = G.add y (G.neg y) := by rw [h, G.add_neg y hy]
    exact G.add_right_cancel hx hy (G.neg_lt y hy) h1
  · intro h; subst h; exact G.sub_self hx

theorem sub_eq_iff {x y z : Nat} (hx : x < N) (hy : y < N) (hz : z < N) :
    G.sub x y = z ↔ x = G.add z y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => G.add t y) h
    dsimp only [sub] at h1
    rw [G.add_assoc x (G.neg y) y hx (G.neg_lt y hy) hy, G.neg_add hy, G.add_zero x hx] at h1
    exact h1
  · intro h; subst h
    unfold sub
    rw [G.add_assoc z y (G.neg y) hz hy (G.neg_lt y hy), G.add_neg y hy, G.add_zero z hz]

theorem neg_sub {x y : Nat} (hx : x < N) (hy : y < N) : G.neg (G.sub x y) = G.sub y x := by
  unfold sub
  rw [G.neg_add_distrib hx (G.neg_lt y hy), G.neg_neg hy, G.add_comm _ _ (G.neg_lt x hx) hy]

theorem add_swap {a b c d : Nat} (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc a b _ ha hb (G.add_lt c d hc hd),
      G.add_assoc a c _ ha hc (G.add_lt b d hb hd)]
  congr 1
  rw [← G.add_assoc b c d hb hc hd, G.add_comm b c hb hc, G.add_assoc c b d hc hb hd]

theorem mul2_add {x y : Nat} (hx : x < N) (hy : y < N) :
    G.mul2 (G.add x y) = G.add (G.mul2 x) (G.mul2 y) := G.add_swap hx hy hx hy

theorem mul2_neg {x : Nat} (hx : x < N) : G.mul2 (G.neg x) = G.neg (G.mul2 x) :=
  (G.neg_add_distrib hx hx).symm

theorem mul2_sub {x y : Nat} (hx : x < N) (hy : y < N) :
    G.mul2 (G.sub x y) = G.sub (G.mul2 x) (G.mul2 y) := by
  unfold sub; rw [G.mul2_add hx (G.neg_lt y hy), G.mul2_neg hy]

theorem mul2_zero : G.mul2 G.zero = G.zero := G.add_zero G.zero G.zero_lt

theorem mul2_half {x : Nat} (hx : x < N) : G.mul2 (G.half x) = x := G.half_spec x hx

/-- `mul2` is surjective because `2 * half y = y`. -/
theorem mul2_surj : ∀ y, y < N → ∃ x, x < N ∧ G.mul2 x = y :=
  fun y hy => ⟨G.half y, G.half_lt y hy, G.half_spec y hy⟩

end AbelianGroup6

/-- Clean 12-line finite counting lemma: every surjection `f : [0, M) → [0, M)` is injective! -/
theorem fin_surj_to_inj {M : Nat} {f : Nat → Nat}
    (hlt : ∀ x, x < M → f x < M)
    (hsurj : ∀ y, y < M → ∃ x, x < M ∧ f x = y) :
    ∀ x1 x2, x1 < M → x2 < M → f x1 = f x2 → x1 = x2 := by
  let cnt (y : Nat) : Int := sumRange M (fun x => bInt (f x = y))
  have hsum : sumRange M cnt = (M : Int) := by
    dsimp only [cnt]
    rw [sumRange_swap]
    have h1 : ∀ x, x < M → sumRange M (fun y => bInt (f x = y)) = 1 := by
      intro x hx
      have hc : ∀ y, y < M → bInt (f x = y) = bInt (y = f x) :=
        fun y _ => bInt_iff ⟨Eq.symm, Eq.symm⟩
      rw [sumRange_congr hc, sumRange_bInt_eq_one (hlt x hx)]
    rw [sumRange_congr h1, sumRange_const]; omega
  have hge1 : ∀ y, y < M → 1 ≤ cnt y := by
    intro y hy
    rcases hsurj y hy with ⟨x0, hx0, hfx0⟩
    have hle : sumRange M (fun x => if x = x0 then (1 : Int) else 0) ≤ cnt y := by
      apply sumRange_le; intro x _
      by_cases hx : x = x0
      · subst hx; rw [ite_eq_left rfl, bInt_pos hfx0]; omega
      · rw [ite_eq_right hx]; exact bInt_nonneg _
    rw [sumRange_single hx0] at hle; exact hle
  have heq1 : ∀ y, y < M → cnt y = 1 := by
    intro y hy
    have hsum_minus : sumRange M (fun z => cnt z - 1) = 0 := by
      rw [sumRange_sub_fn, hsum, sumRange_const]; omega
    have hnn : ∀ z, z < M → 0 ≤ cnt z - 1 := fun z hz => by have := hge1 z hz; omega
    have hle : cnt y - 1 ≤ sumRange M (fun z => cnt z - 1) := by
      have hs := sumRange_single hy (fun z => cnt z - 1)
      rw [← hs]
      apply sumRange_le; intro z hz
      by_cases hzy : z = y
      · subst hzy; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hzy]; exact hnn z hz
    rw [hsum_minus] at hle
    have := hge1 y hy; omega
  intro x1 x2 hx1 hx2 hfx
  by_cases h12 : x1 = x2
  · exact h12
  · have hge2 : 2 ≤ cnt (f x1) := by
      have hle : sumRange M (fun x => (if x = x1 then (1 : Int) else 0) +
                                      (if x = x2 then (1 : Int) else 0)) ≤ cnt (f x1) := by
        apply sumRange_le; intro x _
        by_cases h1 : x = x1
        · subst h1
          have h2 : x ≠ x2 := h12
          rw [ite_eq_left rfl, ite_eq_right h2, bInt_pos rfl]; omega
        · by_cases h2 : x = x2
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, bInt_pos hfx.symm]; omega
          · rw [ite_eq_right h1, ite_eq_right h2]; have := bInt_nonneg (f x = f x1); omega
      rw [sumRange_add_fn, sumRange_single hx1, sumRange_single hx2] at hle
      omega
    have h1 := heq1 (f x1) (hlt x1 hx1)
    omega

namespace AbelianGroup6

variable {N : Nat} (G : AbelianGroup6 N)

theorem mul2_inj {x y : Nat} (hx : x < N) (hy : y < N) (h : G.mul2 x = G.mul2 y) : x = y :=
  fin_surj_to_inj (fun _ hz => G.mul2_lt hz)
    (fun z hz => ⟨G.half z, G.half_lt z hz, G.half_spec z hz⟩) x y hx hy h

theorem mul3_inj {x y : Nat} (hx : x < N) (hy : y < N) (h : G.mul3 x = G.mul3 y) : x = y :=
  fin_surj_to_inj (fun _ hz => G.mul3_lt hz)
    (fun z hz => ⟨G.third z, G.third_lt z hz, G.third_spec z hz⟩) x y hx hy h

theorem mul2_eq_zero_iff {x : Nat} (hx : x < N) : G.mul2 x = G.zero ↔ x = G.zero := by
  constructor
  · intro h; apply G.mul2_inj hx G.zero_lt; rw [h, G.mul2_zero]
  · intro h; subst h; exact G.mul2_zero

theorem mul3_zero : G.mul3 G.zero = G.zero := by
  unfold mul3; rw [G.add_zero _ G.zero_lt, G.add_zero _ G.zero_lt]

theorem mul3_eq_zero_iff {x : Nat} (hx : x < N) : G.mul3 x = G.zero ↔ x = G.zero := by
  constructor
  · intro h; apply G.mul3_inj hx G.zero_lt; rw [h, G.mul3_zero]
  · intro h; subst h; exact G.mul3_zero

theorem half_mul2 {x : Nat} (hx : x < N) : G.half (G.mul2 x) = x := by
  apply G.mul2_inj (G.half_lt _ (G.mul2_lt hx)) hx
  exact G.half_spec _ (G.mul2_lt hx)

theorem half_eq_iff {x y : Nat} (hx : x < N) (hy : y < N) :
    G.half x = y ↔ x = G.mul2 y := by
  constructor
  · intro h; rw [← h, G.mul2_half hx]
  · intro h; subst h; exact G.half_mul2 hy

theorem mul2_mid {a b : Nat} (ha : a < N) (hb : b < N) : G.mul2 (G.mid a b) = G.add a b :=
  G.half_spec _ (G.add_lt a b ha hb)

theorem mid_comm {a b : Nat} (ha : a < N) (hb : b < N) : G.mid a b = G.mid b a := by
  unfold mid; rw [G.add_comm a b ha hb]

theorem mid_eq_iff {a b z : Nat} (ha : a < N) (hb : b < N) (hz : z < N) :
    G.mid a b = z ↔ G.add a b = G.mul2 z :=
  G.half_eq_iff (G.add_lt a b ha hb) hz

theorem ext_eq_iff {a b z : Nat} (ha : a < N) (hb : b < N) (hz : z < N) :
    G.ext a b = z ↔ G.add a z = G.mul2 b := by
  unfold ext
  rw [G.sub_eq_iff (G.mul2_lt hb) ha hz, G.add_comm z a hz ha]
  exact ⟨Eq.symm, Eq.symm⟩

theorem add_mul2_eq_mul3 {x : Nat} (hx : x < N) : G.add x (G.mul2 x) = G.mul3 x := by
  unfold mul3 mul2; rw [G.add_comm x (G.add x x) hx (G.add_lt x x hx hx)]

theorem mul3_add {x y : Nat} (hx : x < N) (hy : y < N) :
    G.mul3 (G.add x y) = G.add (G.mul3 x) (G.mul3 y) := by
  unfold mul3
  rw [G.add_swap hx hy hx hy, G.add_swap (G.add_lt x x hx hx) (G.add_lt y y hy hy) hx hy]

theorem mul3_neg {x : Nat} (hx : x < N) : G.mul3 (G.neg x) = G.neg (G.mul3 x) := by
  unfold mul3
  rw [← G.neg_add_distrib hx hx, ← G.neg_add_distrib (G.add_lt x x hx hx) hx]

theorem mul3_sub {x y : Nat} (hx : x < N) (hy : y < N) :
    G.mul3 (G.sub x y) = G.sub (G.mul3 x) (G.mul3 y) := by
  unfold sub; rw [G.mul3_add hx (G.neg_lt y hy), G.mul3_neg hy]

theorem mul5_add {x y : Nat} (hx : x < N) (hy : y < N) :
    G.mul5 (G.add x y) = G.add (G.mul5 x) (G.mul5 y) := by
  unfold mul5
  rw [G.mul2_add hx hy, G.mul2_add (G.mul2_lt hx) (G.mul2_lt hy),
      G.add_swap (G.mul2_lt (G.mul2_lt hx)) (G.mul2_lt (G.mul2_lt hy)) hx hy]

theorem mul5_neg {x : Nat} (hx : x < N) : G.mul5 (G.neg x) = G.neg (G.mul5 x) := by
  unfold mul5
  rw [G.mul2_neg hx, G.mul2_neg (G.mul2_lt hx), ← G.neg_add_distrib (G.mul2_lt (G.mul2_lt hx)) hx]

theorem mul5_sub {x y : Nat} (hx : x < N) (hy : y < N) :
    G.mul5 (G.sub x y) = G.sub (G.mul5 x) (G.mul5 y) := by
  unfold sub; rw [G.mul5_add hx (G.neg_lt y hy), G.mul5_neg hy]

theorem mul5_zero : G.mul5 G.zero = G.zero := by
  unfold mul5; rw [G.mul2_zero, G.mul2_zero, G.add_zero _ G.zero_lt]

/-- Uniform multiplication-by-5 condition: either `×5` is injective (all `gcd(|G|, 30) = 1`),
    or `5 · x = 0` identically (`F_5^n`). This is the exact boundary avoiding the `det = ±5`
    resonance between `Q_1b` and `Q_W` in mixed `5`-torsion groups such as `Z_5^k × Z_7`. -/
def HasUniformFive : Prop :=
  (∀ x y, x < N → y < N → G.mul5 x = G.mul5 y → x = y) ∨
  (∀ x, x < N → G.mul5 x = G.zero)

/-! ### 3-AP Predicates and Distinctness of Completions in `AbelianGroup6` -/

/-- Three elements `a, b, c ∈ G` form a 3-term arithmetic progression (in any order). -/
def is3AP (a b c : Nat) : Prop :=
  G.add a b = G.mul2 c ∨ G.add a c = G.mul2 b ∨ G.add b c = G.mul2 a

instance (a b c : Nat) : Decidable (G.is3AP a b c) := by
  unfold is3AP; infer_instance

/-- A canonical `Supp4` contains a 3-AP in `G`. -/
def has3AP : Supp4 → Bool
  | .s0 => false
  | .s1 _ => false
  | .s2 _ _ => false
  | .s3 a b c => decide (G.is3AP a b c)
  | .s4 a b c d =>
      decide (G.is3AP a b c) || decide (G.is3AP a b d) ||
      decide (G.is3AP a c d) || decide (G.is3AP b c d)

theorem is3AP_iff_completion {a b c : Nat} (ha : a < N) (hb : b < N) (hc : c < N) :
    G.is3AP a b c ↔ c = G.mid a b ∨ c = G.ext a b ∨ c = G.ext b a := by
  unfold is3AP
  constructor
  · intro h
    rcases h with h1 | h2 | h3
    · exact Or.inl ((G.mid_eq_iff ha hb hc).mpr h1).symm
    · exact Or.inr (Or.inl ((G.ext_eq_iff ha hb hc).mpr h2).symm)
    · exact Or.inr (Or.inr ((G.ext_eq_iff hb ha hc).mpr h3).symm)
  · intro h
    rcases h with h1 | h2 | h3
    · exact Or.inl ((G.mid_eq_iff ha hb hc).mp h1.symm)
    · exact Or.inr (Or.inl ((G.ext_eq_iff ha hb hc).mp h2.symm))
    · exact Or.inr (Or.inr ((G.ext_eq_iff hb ha hc).mp h3.symm))

theorem is3AP_symm_bc {a b c : Nat} (hb : b < N) (hc : c < N) :
    G.is3AP a b c ↔ G.is3AP a c b := by
  unfold is3AP
  rw [G.add_comm b c hb hc]
  constructor
  · intro h; rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)
  · intro h; rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)

theorem is3AP_symm_ab {a b c : Nat} (ha : a < N) (hb : b < N) :
    G.is3AP a b c ↔ G.is3AP b a c := by
  unfold is3AP
  rw [G.add_comm a b ha hb]
  constructor
  · intro h; rcases h with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)
  · intro h; rcases h with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)

/-- For distinct `a ≠ b`, the five points `a, b, mid(a,b), ext(a,b), ext(b,a)` are pairwise distinct! -/
theorem mid_ne_left {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) : G.mid a b ≠ a := by
  intro h
  have h1 := (G.mid_eq_iff ha hb ha).mp h
  unfold mul2 at h1
  exact hab (G.add_left_cancel ha hb ha h1).symm

theorem mid_ne_right {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) : G.mid a b ≠ b := by
  rw [G.mid_comm ha hb]; exact G.mid_ne_left hb ha hab.symm

theorem ext_ne_left {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) : G.ext a b ≠ a := by
  intro h
  have h1 := (G.ext_eq_iff ha hb ha).mp h
  exact hab (G.mul2_inj ha hb h1)

theorem ext_ne_right {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) : G.ext a b ≠ b := by
  intro h
  have h1 := (G.ext_eq_iff ha hb hb).mp h
  unfold mul2 at h1
  exact hab (G.add_right_cancel ha hb hb h1)

theorem ext_ne_mid {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) : G.ext a b ≠ G.mid a b := by
  intro h
  have h1 := (G.mid_eq_iff ha hb (G.ext_lt ha hb)).mp h.symm
  have h2 := (G.ext_eq_iff ha hb (G.ext_lt ha hb)).mp rfl
  -- `2 ext = a + b` and `a + ext = 2 b` ⇒ `3 a = 3 b`!
  have h3 : G.mul3 a = G.mul3 b := by
    have h4 : G.add (G.add a b) (G.mul2 a) = G.add (G.mul2 (G.ext a b)) (G.mul2 a) :=
      congrArg (fun t => G.add t (G.mul2 a)) h1
    have hL : G.add (G.add a b) (G.mul2 a) = G.add (G.mul3 a) b := by
      rw [G.add_comm a b ha hb, G.add_assoc b a (G.mul2 a) hb ha (G.mul2_lt ha),
          G.add_mul2_eq_mul3 ha, G.add_comm b (G.mul3 a) hb (G.mul3_lt ha)]
    have hR : G.add (G.mul2 (G.ext a b)) (G.mul2 a) = G.add (G.mul3 b) b := by
      rw [← G.mul2_add (G.ext_lt ha hb) ha, G.add_comm (G.ext a b) a (G.ext_lt ha hb) ha, h2]
      unfold mul2 mul3
      rw [G.add_assoc (G.add b b) b b (G.add_lt b b hb hb) hb hb]
    rw [hL, hR] at h4
    exact G.add_right_cancel (G.mul3_lt ha) (G.mul3_lt hb) hb h4
  exact hab (G.mul3_inj ha hb h3)

theorem ext_ne_ext_swap {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    G.ext a b ≠ G.ext b a := by
  intro h
  have h1 := (G.ext_eq_iff ha hb (G.ext_lt ha hb)).mp rfl
  have h2 := (G.ext_eq_iff hb ha (G.ext_lt ha hb)).mp h.symm
  -- `a + z = 2b` and `b + z = 2a` ⇒ `3a = 3b`!
  have h3 : G.add (G.mul3 a) (G.ext a b) = G.add (G.mul3 b) (G.ext a b) := by
    have hz := G.ext_lt ha hb
    calc G.add (G.mul3 a) (G.ext a b)
        = G.add (G.mul2 a) (G.add a (G.ext a b)) := by
            unfold mul3 mul2; rw [G.add_assoc _ a _ (G.add_lt a a ha ha) ha hz]
      _ = G.add (G.add b (G.ext a b)) (G.mul2 b) := by rw [← h2, h1]
      _ = G.add (G.mul3 b) (G.ext a b) := by
            rw [G.add_comm (G.add b (G.ext a b)) (G.mul2 b) (G.add_lt b _ hb hz) (G.mul2_lt hb),
                ← G.add_assoc (G.mul2 b) b _ (G.mul2_lt hb) hb hz]; rfl
  exact hab (G.mul3_inj ha hb (G.add_right_cancel (G.mul3_lt ha) (G.mul3_lt hb) (G.ext_lt ha hb) h3))

theorem wpt_ne_swap {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    G.wpt a b ≠ G.wpt b a := by
  intro h
  unfold wpt mul2 at h
  rw [G.add_assoc a a b ha ha hb, G.add_assoc b b a hb hb ha,
      G.add_comm b a hb ha, G.add_comm a b ha hb] at h
  -- `a + (b + a) = b + (a + b)` ⇒ `a = b`!
  rw [G.add_comm b a hb ha] at h
  exact hab (G.add_right_cancel ha hb (G.add_lt a b ha hb) h)

theorem sub_ne_swap {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    G.sub b a ≠ G.sub a b := by
  intro h
  have h1 : G.mul2 (G.sub b a) = G.zero := by
    calc G.mul2 (G.sub b a)
        = G.add (G.sub b a) (G.sub b a) := rfl
      _ = G.add (G.sub b a) (G.sub a b) := congrArg (G.add (G.sub b a)) h
      _ = G.add (G.sub b a) (G.neg (G.sub b a)) := by rw [G.neg_sub hb ha]
      _ = G.zero := G.add_neg _ (G.sub_lt hb ha)
  have h2 := (G.mul2_eq_zero_iff (G.sub_lt hb ha)).mp h1
  exact hab ((G.sub_eq_zero_iff hb ha).mp h2).symm

theorem sub_ne_mul2_self {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    G.sub b a ≠ G.mul2 (G.sub b a) := by
  intro h
  have h1 : G.add (G.sub b a) G.zero = G.add (G.sub b a) (G.sub b a) := by
    rw [G.add_zero _ (G.sub_lt hb ha)]; exact h
  have h2 := G.add_left_cancel (G.sub_lt hb ha) G.zero_lt (G.sub_lt hb ha) h1
  exact hab ((G.sub_eq_zero_iff hb ha).mp h2.symm).symm

theorem sub_ne_mul2_swap {a b : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    G.sub b a ≠ G.mul2 (G.sub a b) := by
  intro h
  have h1 : G.mul3 (G.sub b a) = G.zero := by
    have hba := G.sub_lt hb ha
    have hneg : G.mul2 (G.sub a b) = G.neg (G.mul2 (G.sub b a)) := by
      rw [← G.neg_sub hb ha, G.mul2_neg hba]
    rw [hneg] at h
    calc G.mul3 (G.sub b a)
        = G.add (G.mul2 (G.sub b a)) (G.sub b a) := rfl
      _ = G.add (G.mul2 (G.sub b a)) (G.neg (G.mul2 (G.sub b a))) :=
            congrArg (G.add (G.mul2 (G.sub b a))) h
      _ = G.zero := G.add_neg _ (G.mul2_lt hba)
  have h2 := (G.mul3_eq_zero_iff (G.sub_lt hb ha)).mp h1
  exact hab ((G.sub_eq_zero_iff hb ha).mp h2).symm

/-! ## Section 3. Exact Order-2 Lasserre Relaxation on `H_3(G)` and Soundness -/

/-- Exact integer-scaled Order-2 Lasserre relaxation `L_2(H_3(G))` for a finite abelian group `G`. -/
structure FeasibleL2Group (D : Int) (μ : Supp4 → Int) : Prop where
  D_pos : 0 < D
  norm : μ .s0 = D
  ap_zero : ∀ S : Supp4, S.valid N → G.has3AP S = true → μ S = 0
  psd : ∀ v : Row2 → Int, 0 ≤ quadL2 N μ v

/-- **Soundness / Non-Vacuity**: every 3-AP-free subset `A ⊆ G` (given by its Boolean indicator)
    yields a nonnegative `FeasibleL2Group G 1` moment vector with objective `|A|`. -/
theorem integral_L2Group_feasible (ind : Nat → Bool)
    (hap : ∀ a b c, a < b → b < c → c < N →
      ind a = true → ind b = true → ind c = true → ¬ G.is3AP a b c) :
    G.FeasibleL2Group 1 (fun S => if S.allSat ind then 1 else 0) ∧
    (∀ S : Supp4, 0 ≤ (if S.allSat ind then (1 : Int) else 0)) := by
  let μ : Supp4 → Int := fun S => if S.allSat ind then 1 else 0
  have hnn : ∀ S, 0 ≤ μ S := fun S => by dsimp only [μ]; split <;> omega
  refine ⟨⟨by decide, rfl, ?_, ?_⟩, hnn⟩
  · intro S hval h3
    cases S with
    | s0 => simp [has3AP] at h3
    | s1 a => simp [has3AP] at h3
    | s2 a b => simp [has3AP] at h3
    | s3 a b c =>
      dsimp only [Supp4.valid] at hval
      simp only [has3AP, decide_eq_true_eq] at h3
      have hnot : ¬ (ind a = true ∧ ind b = true ∧ ind c = true) :=
        fun ⟨ha, hb, hc⟩ => hap a b c hval.1 hval.2.1 hval.2.2 ha hb hc h3
      simp only [Supp4.allSat, Bool.and_eq_true]
      split
      · rename_i hsat; exact False.elim (hnot ⟨hsat.1.1, hsat.1.2, hsat.2⟩)
      · rfl
    | s4 a b c d =>
      dsimp only [Supp4.valid] at hval
      simp only [has3AP, Bool.or_eq_true, decide_eq_true_eq] at h3
      simp only [Supp4.allSat, Bool.and_eq_true]
      split
      · rename_i hsat
        rcases hsat with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
        rcases h3 with ((h1 | h2) | h3) | h4
        · exact False.elim (hap a b c hval.1 hval.2.1 (Nat.lt_trans hval.2.2.1 hval.2.2.2) ha hb hc h1)
        · exact False.elim (hap a b d hval.1 (Nat.lt_trans hval.2.1 hval.2.2.1) hval.2.2.2 ha hb hd h2)
        · exact False.elim (hap a c d (Nat.lt_trans hval.1 hval.2.1) hval.2.2.1 hval.2.2.2 ha hc hd h3)
        · exact False.elim (hap b c d hval.2.1 hval.2.2.1 hval.2.2.2 hb hc hd h4)
      · rfl
  · intro v
    -- Rank-1 factorization: `quadL2 N μ v = (∑_{I} v_I · 1[I ⊆ A])^2 ≥ 0`!
    have hsat_union : ∀ I J : Row2, I.valid N → J.valid N →
        (unionRow2 I J).allSat ind = (I.allSat ind && J.allSat ind) := by
      have hins : ∀ x S, (match S with | .s4 _ _ _ _ => False | _ => True) →
          (Supp4.insert x S).allSat ind = (ind x && S.allSat ind) := by
        intro x S hle3
        cases S with
        | s0 => simp [Supp4.insert, Supp4.allSat]
        | s1 a =>
          dsimp only [Supp4.insert]
          by_cases h1 : x < a
          · rw [ite_eq_left h1]; rfl
          · rw [ite_eq_right h1]
            by_cases h2 : x = a
            · subst h2; rw [ite_eq_left rfl]; simp only [Supp4.allSat]; cases ind x <;> rfl
            · rw [ite_eq_right h2]; simp only [Supp4.allSat]; cases ind x <;> cases ind a <;> rfl
        | s2 a b =>
          dsimp only [Supp4.insert]
          by_cases h1 : x < a
          · rw [ite_eq_left h1]; simp only [Supp4.allSat]; cases ind x <;> cases ind a <;> cases ind b <;> rfl
          · rw [ite_eq_right h1]
            by_cases h2 : x = a
            · subst h2; rw [ite_eq_left rfl]; simp only [Supp4.allSat]; cases ind x <;> cases ind b <;> rfl
            · rw [ite_eq_right h2]
              by_cases h3 : x < b
              · rw [ite_eq_left h3]; simp only [Supp4.allSat]; cases ind x <;> cases ind a <;> cases ind b <;> rfl
              · rw [ite_eq_right h3]
                by_cases h4 : x = b
                · subst h4; rw [ite_eq_left rfl]; simp only [Supp4.allSat]; cases ind a <;> cases ind x <;> rfl
                · rw [ite_eq_right h4]; simp only [Supp4.allSat]; cases ind x <;> cases ind a <;> cases ind b <;> rfl
        | s3 a b c =>
          dsimp only [Supp4.insert]
          by_cases h1 : x < a
          · rw [ite_eq_left h1]; simp only [Supp4.allSat]; cases ind x <;> cases ind a <;> cases ind b <;> cases ind c <;> rfl
          · rw [ite_eq_right h1]
            by_cases h2 : x = a
            · subst h2; rw [ite_eq_left rfl]; simp only [Supp4.allSat]; cases ind x <;> cases ind b <;> cases ind c <;> rfl
            · rw [ite_eq_right h2]
              by_cases h3 : x < b
              · rw [ite_eq_left h3]; simp only [Supp4.allSat]; cases ind x <;> cases ind a <;> cases ind b <;> cases ind c <;> rfl
              · rw [ite_eq_right h3]
                by_cases h4 : x = b
                · subst h4; rw [ite_eq_left rfl]; simp only [Supp4.allSat]; cases ind a <;> cases ind x <;> cases ind c <;> rfl
                · rw [ite_eq_right h4]
                  by_cases h5 : x < c
                  · rw [ite_eq_left h5]; simp only [Supp4.allSat]; cases ind x <;> cases ind a <;> cases ind b <;> cases ind c <;> rfl
                  · rw [ite_eq_right h5]
                    by_cases h6 : x = c
                    · subst h6; rw [ite_eq_left rfl]; simp only [Supp4.allSat]; cases ind a <;> cases ind b <;> cases ind x <;> rfl
                    · rw [ite_eq_right h6]; simp only [Supp4.allSat]; cases ind x <;> cases ind a <;> cases ind b <;> cases ind c <;> rfl
        | s4 _ _ _ _ => exact False.elim hle3
      have hins_le3 : ∀ x (I : Row2),
          match Supp4.insert x (Supp4.ofRow2 I) with | .s4 _ _ _ _ => False | _ => True := by
        intro x I
        cases I with
        | empty => trivial
        | one a =>
          dsimp only [Supp4.ofRow2, Supp4.insert]
          by_cases h1 : x < a
          · rw [ite_eq_left h1]; trivial
          · rw [ite_eq_right h1]
            by_cases h2 : x = a
            · rw [ite_eq_left h2]; trivial
            · rw [ite_eq_right h2]; trivial
        | two a b =>
          dsimp only [Supp4.ofRow2, Supp4.insert]
          by_cases h1 : x < a
          · rw [ite_eq_left h1]; trivial
          · rw [ite_eq_right h1]
            by_cases h2 : x = a
            · rw [ite_eq_left h2]; trivial
            · rw [ite_eq_right h2]
              by_cases h3 : x < b
              · rw [ite_eq_left h3]; trivial
              · rw [ite_eq_right h3]
                by_cases h4 : x = b
                · rw [ite_eq_left h4]; trivial
                · rw [ite_eq_right h4]; trivial
      intro I J _ _
      have hof : (Supp4.ofRow2 I).allSat ind = I.allSat ind := by cases I <;> rfl
      have hof_le3 : match Supp4.ofRow2 I with | .s4 _ _ _ _ => False | _ => True := by cases I <;> trivial
      cases J with
      | empty => simp [unionRow2, hof, Row2.allSat]
      | one j =>
        rw [unionRow2, hins j _ hof_le3, hof]
        change (ind j && I.allSat ind) = (I.allSat ind && ind j)
        exact Bool.and_comm _ _
      | two j1 j2 =>
        rw [unionRow2, hins j2 _ (hins_le3 j1 I), hins j1 _ hof_le3, hof]
        change (ind j2 && (ind j1 && I.allSat ind)) = (I.allSat ind && (ind j1 && ind j2))
        cases ind j1 <;> cases ind j2 <;> cases I.allSat ind <;> rfl
    have hquad : quadL2 N μ v =
        (sumRows N (fun I => v I * (if I.allSat ind then 1 else 0))) *
        (sumRows N (fun J => v J * (if J.allSat ind then 1 else 0))) := by
      have h1 := sumRange_mul_sumRows N 1 (fun _ I => if I.allSat ind then 1 else 0) v
      simp only [sumRange, Int.zero_add] at h1
      rw [h1]
      unfold quadL2
      apply sumRows_congr; intro I hI
      apply sumRows_congr; intro J hJ
      dsimp only [μ]
      rw [hsat_union I J hI hJ]
      cases I.allSat ind <;> cases J.allSat ind <;> simp
    rw [hquad]
    exact sq_nonneg _

/-- Transport of Order-2 Lasserre feasibility across ANY 3-AP-preserving bijection `f : [0, N) → [0, N)`.
    When combined with `BaerNilpotentAndArfProduct.oddHeis_hasKAP_iff_vec`, this transfers
    the Degree-4 SoS barrier directly from `(Z/pZ)^{2d+1}` to every odd-prime extraspecial
    group `p_+^{1+2d}` (`p ≥ 5`). -/
def transportSupp4 (f : Nat → Nat) : Supp4 → Supp4
  | .s0 => .s0
  | .s1 a => .s1 (f a)
  | .s2 a b => Supp4.insert (f b) (.s1 (f a))
  | .s3 a b c => Supp4.insert (f c) (Supp4.insert (f b) (.s1 (f a)))
  | .s4 a b c d => Supp4.insert (f d) (Supp4.insert (f c) (Supp4.insert (f b) (.s1 (f a))))

/-! ## Section 4. Moment Functional `muGrp` at `m = 13`, `D = 456,976` -/

/-- Exact 3-partition midpoint-pairing count `S_mm({a, b, c, d})` in `G` (symmetric in `{a,b,c,d}`). -/
def sMM (a b c d : Nat) : Int :=
  bInt (G.add a b = G.add c d) +
  bInt (G.add a c = G.add b d) +
  bInt (G.add a d = G.add b c)

/-- Outer 3-AP completion count between two unordered pairs `{a, b}` and `{c, d}` in `G`. -/
def sEEPair (a b c d : Nat) : Int :=
  bInt (G.ext a b = G.ext c d) + bInt (G.ext a b = G.ext d c) +
  bInt (G.ext b a = G.ext c d) + bInt (G.ext b a = G.ext d c)

/-- Exact 3-partition outer-completion count `S_ee({a, b, c, d})` in `G` (symmetric in `{a,b,c,d}`). -/
def sEE (a b c d : Nat) : Int :=
  G.sEEPair a b c d + G.sEEPair a c b d + G.sEEPair a d b c

theorem sMM_nonneg (a b c d : Nat) : 0 ≤ G.sMM a b c d := by
  unfold sMM; have := bInt_nonneg (G.add a b = G.add c d)
  have := bInt_nonneg (G.add a c = G.add b d)
  have := bInt_nonneg (G.add a d = G.add b c); omega

theorem sEEPair_nonneg (a b c d : Nat) : 0 ≤ G.sEEPair a b c d := by
  unfold sEEPair
  have := bInt_nonneg (G.ext a b = G.ext c d)
  have := bInt_nonneg (G.ext a b = G.ext d c)
  have := bInt_nonneg (G.ext b a = G.ext c d)
  have := bInt_nonneg (G.ext b a = G.ext d c); omega

theorem sEE_nonneg (a b c d : Nat) : 0 ≤ G.sEE a b c d := by
  unfold sEE
  have := G.sEEPair_nonneg a b c d
  have := G.sEEPair_nonneg a c b d
  have := G.sEEPair_nonneg a d b c; omega

theorem sMM_swap12 {a b c d : Nat} (ha : a < N) (hb : b < N) :
    G.sMM b a c d = G.sMM a b c d := by
  unfold sMM
  rw [G.add_comm b a hb ha,
      bInt_iff (p := G.add b c = G.add a d) (q := G.add a d = G.add b c) ⟨Eq.symm, Eq.symm⟩,
      bInt_iff (p := G.add b d = G.add a c) (q := G.add a c = G.add b d) ⟨Eq.symm, Eq.symm⟩]
  omega

theorem sMM_swap34 {a b c d : Nat} (hc : c < N) (hd : d < N) :
    G.sMM a b d c = G.sMM a b c d := by
  unfold sMM; rw [G.add_comm d c hd hc]; omega

theorem sMM_swap23 {a b c d : Nat} (hb : b < N) (hc : c < N) : G.sMM a c b d = G.sMM a b c d := by
  unfold sMM; rw [G.add_comm c b hc hb]; omega

theorem sEEPair_swap12 (a b c d : Nat) : G.sEEPair b a c d = G.sEEPair a b c d := by
  unfold sEEPair; omega

theorem sEEPair_swap34 (a b c d : Nat) : G.sEEPair a b d c = G.sEEPair a b c d := by
  unfold sEEPair; omega

theorem sEEPair_comm (a b c d : Nat) : G.sEEPair c d a b = G.sEEPair a b c d := by
  unfold sEEPair
  have h1 : bInt (G.ext c d = G.ext a b) = bInt (G.ext a b = G.ext c d) := bInt_iff ⟨Eq.symm, Eq.symm⟩
  have h2 : bInt (G.ext c d = G.ext b a) = bInt (G.ext b a = G.ext c d) := bInt_iff ⟨Eq.symm, Eq.symm⟩
  have h3 : bInt (G.ext d c = G.ext a b) = bInt (G.ext a b = G.ext d c) := bInt_iff ⟨Eq.symm, Eq.symm⟩
  have h4 : bInt (G.ext d c = G.ext b a) = bInt (G.ext b a = G.ext d c) := bInt_iff ⟨Eq.symm, Eq.symm⟩
  omega

theorem sEE_swap12 (a b c d : Nat) : G.sEE b a c d = G.sEE a b c d := by
  unfold sEE
  rw [G.sEEPair_swap12, G.sEEPair_comm b c a d, G.sEEPair_comm b d a c]
  omega

theorem sEE_swap34 (a b c d : Nat) : G.sEE a b d c = G.sEE a b c d := by
  unfold sEE; rw [G.sEEPair_swap34]; omega

theorem sEE_swap23 (a b c d : Nat) : G.sEE a c b d = G.sEE a b c d := by
  unfold sEE; rw [G.sEEPair_swap34 a d c b]; omega

/-- Explicit degree-4 Boolean moment vector `muGrp G` at `m = 13`, `D = 456,976 = 16 · 13^4`. -/
def muGrp : Supp4 → Int
  | .s0 => 456976
  | .s1 _ => 35152
  | .s2 _ _ => 2704
  | .s3 a b c => if G.is3AP a b c then 0 else 208
  | .s4 a b c d =>
      if G.is3AP a b c ∨ G.is3AP a b d ∨ G.is3AP a c d ∨ G.is3AP b c d then 0
      else 16 + 4 * G.sMM a b c d + 2 * G.sEE a b c d

theorem muGrp_nonneg (S : Supp4) : 0 ≤ G.muGrp S := by
  cases S with
  | s0 => dsimp only [muGrp]; omega
  | s1 _ => dsimp only [muGrp]; omega
  | s2 _ _ => dsimp only [muGrp]; omega
  | s3 a b c => dsimp only [muGrp]; split <;> omega
  | s4 a b c d =>
    dsimp only [muGrp]; split
    · omega
    · have h1 := G.sMM_nonneg a b c d
      have h2 := G.sEE_nonneg a b c d
      omega

theorem muGrp_ap_zero (S : Supp4) (h : G.has3AP S = true) : G.muGrp S = 0 := by
  cases S with
  | s0 => simp [has3AP] at h
  | s1 _ => simp [has3AP] at h
  | s2 _ _ => simp [has3AP] at h
  | s3 a b c =>
    simp only [has3AP, decide_eq_true_eq] at h
    dsimp only [muGrp]; rw [ite_eq_left h]
  | s4 a b c d =>
    simp only [has3AP, Bool.or_eq_true, decide_eq_true_eq] at h
    have hdisj : G.is3AP a b c ∨ G.is3AP a b d ∨ G.is3AP a c d ∨ G.is3AP b c d := by
      rcases h with ((h1 | h2) | h3) | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    dsimp only [muGrp]; rw [ite_eq_left hdisj]

theorem muGrp_sumObj : 13 * sumObj N G.muGrp = (N : Int) * 456976 := by
  unfold sumObj
  have hc : ∀ i, i < N → G.muGrp (.s1 i) = 35152 := fun _ _ => rfl
  rw [sumRange_congr hc, sumRange_const]; omega

/-! ## Section 5. Exact 5-Family Sum-of-Squares Decomposition (`Q0, Q1a, Q1b, QW, QGap`) -/

def coeffQ0 : Row2 → Int
  | .empty => 169
  | .one _ => 13
  | .two _ _ => 1

def coeffQ1a (z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => 52 * bInt (i = z)
  | .two a b => 4 * (bInt (a = z) + bInt (b = z)) - bInt (G.mid a b = z)

def coeffQ1b (z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => 104 * bInt (i = z)
  | .two a b => 8 * (bInt (a = z) + bInt (b = z)) - (bInt (G.ext a b = z) + bInt (G.ext b a = z))

def coeffQW (z : Nat) : Row2 → Int
  | .empty => 0
  | .one _ => 0
  | .two a b => bInt (G.wpt a b = z) + bInt (G.wpt b a = z)

def coeffQGap (δ : Nat) : Row2 → Int
  | .empty => 0
  | .one _ => 0
  | .two a b =>
      bInt (G.sub b a = δ) + bInt (G.sub a b = δ) +
      bInt (G.sub b a = G.mul2 δ) + bInt (G.sub a b = G.mul2 δ)

/-- The exact 5-family Sum-of-Squares quadratic form on `Row2 → Int`. -/
def quadSOSGrp (v : Row2 → Int) : Int :=
  16 * ((sumRows N (fun I => v I * coeffQ0 I)) * (sumRows N (fun I => v I * coeffQ0 I))) +
   4 * sumRange N (fun z => (sumRows N (fun I => v I * G.coeffQ1a z I)) *
                             (sumRows N (fun I => v I * G.coeffQ1a z I))) +
   2 * sumRange N (fun z => (sumRows N (fun I => v I * G.coeffQ1b z I)) *
                             (sumRows N (fun I => v I * G.coeffQ1b z I))) +
   2 * sumRange N (fun z => (sumRows N (fun I => v I * G.coeffQW z I)) *
                             (sumRows N (fun I => v I * G.coeffQW z I))) +
   1 * sumRange N (fun δ => (sumRows N (fun I => v I * G.coeffQGap δ I)) *
                             (sumRows N (fun I => v I * G.coeffQGap δ I)))

theorem quadSOSGrp_nonneg (v : Row2 → Int) : 0 ≤ G.quadSOSGrp v := by
  unfold quadSOSGrp
  have h0 : 0 ≤ (sumRows N (fun I => v I * coeffQ0 I)) * (sumRows N (fun I => v I * coeffQ0 I)) :=
    sq_nonneg _
  have h1 : 0 ≤ sumRange N (fun z => (sumRows N (fun I => v I * G.coeffQ1a z I)) *
                                      (sumRows N (fun I => v I * G.coeffQ1a z I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ sumRange N (fun z => (sumRows N (fun I => v I * G.coeffQ1b z I)) *
                                      (sumRows N (fun I => v I * G.coeffQ1b z I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ sumRange N (fun z => (sumRows N (fun I => v I * G.coeffQW z I)) *
                                      (sumRows N (fun I => v I * G.coeffQW z I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  have h4 : 0 ≤ sumRange N (fun δ => (sumRows N (fun I => v I * G.coeffQGap δ I)) *
                                      (sumRows N (fun I => v I * G.coeffQGap δ I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  omega

/-- Bilinear kernel `qMatGrp G I J` corresponding identically to `quadSOSGrp G v`. -/
def qMatGrp (I J : Row2) : Int :=
  16 * (coeffQ0 I * coeffQ0 J) +
   4 * sumRange N (fun z => G.coeffQ1a z I * G.coeffQ1a z J) +
   2 * sumRange N (fun z => G.coeffQ1b z I * G.coeffQ1b z J) +
   2 * sumRange N (fun z => G.coeffQW z I * G.coeffQW z J) +
   1 * sumRange N (fun δ => G.coeffQGap δ I * G.coeffQGap δ J)

theorem qMatGrp_symm (I J : Row2) : G.qMatGrp I J = G.qMatGrp J I := by
  unfold qMatGrp
  have h0 : coeffQ0 I * coeffQ0 J = coeffQ0 J * coeffQ0 I := Int.mul_comm _ _
  have h1 : sumRange N (fun z => G.coeffQ1a z I * G.coeffQ1a z J) =
            sumRange N (fun z => G.coeffQ1a z J * G.coeffQ1a z I) :=
    sumRange_congr (fun _ _ => Int.mul_comm _ _)
  have h2 : sumRange N (fun z => G.coeffQ1b z I * G.coeffQ1b z J) =
            sumRange N (fun z => G.coeffQ1b z J * G.coeffQ1b z I) :=
    sumRange_congr (fun _ _ => Int.mul_comm _ _)
  have h3 : sumRange N (fun z => G.coeffQW z I * G.coeffQW z J) =
            sumRange N (fun z => G.coeffQW z J * G.coeffQW z I) :=
    sumRange_congr (fun _ _ => Int.mul_comm _ _)
  have h4 : sumRange N (fun δ => G.coeffQGap δ I * G.coeffQGap δ J) =
            sumRange N (fun δ => G.coeffQGap δ J * G.coeffQGap δ I) :=
    sumRange_congr (fun _ _ => Int.mul_comm _ _)
  rw [h0, h1, h2, h3, h4]

theorem quadSOSGrp_eq_bilinear (v : Row2 → Int) :
    G.quadSOSGrp v = sumRows N (fun I => sumRows N (fun J => v I * v J * G.qMatGrp I J)) := by
  have haddR : ∀ f g : Row2 → Int, sumRows N (fun I => f I + g I) = sumRows N f + sumRows N g := by
    intro f g; dsimp only [sumRows]; rw [sumRange_add_fn, sumPairs_add_fn]; omega
  have hmulR : ∀ (c : Int) (f : Row2 → Int), sumRows N (fun I => c * f I) = c * sumRows N f := by
    intro c f; dsimp only [sumRows]; rw [sumRange_mul_left, sumPairs_mul_left, Int.mul_add, Int.mul_add]
  have h0 : (sumRows N (fun I => v I * coeffQ0 I)) * (sumRows N (fun J => v J * coeffQ0 J)) =
            sumRows N (fun I => sumRows N (fun J => v I * v J * (coeffQ0 I * coeffQ0 J))) := by
    have h := sumRange_mul_sumRows N 1 (fun _ I => coeffQ0 I) v
    simp only [sumRange, Int.zero_add] at h
    exact h
  unfold quadSOSGrp
  rw [h0, sumRange_mul_sumRows N N G.coeffQ1a v,
          sumRange_mul_sumRows N N G.coeffQ1b v,
          sumRange_mul_sumRows N N G.coeffQW v,
          sumRange_mul_sumRows N N G.coeffQGap v]
  -- Pull constants inside and merge the 5 double `sumRows`.
  have hpull : ∀ (c : Int) (K : Row2 → Row2 → Int),
      c * sumRows N (fun I => sumRows N (fun J => v I * v J * K I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (c * K I J))) := by
    intro c K
    rw [← hmulR]; apply sumRows_congr; intro I _
    rw [← hmulR]; apply sumRows_congr; intro J _; ac_rfl
  rw [hpull 16, hpull 4, hpull 2, hpull 2, hpull 1]
  have hmerge : ∀ (A B : Row2 → Row2 → Int),
      sumRows N (fun I => sumRows N (fun J => v I * v J * A I J)) +
      sumRows N (fun I => sumRows N (fun J => v I * v J * B I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (A I J + B I J))) := by
    intro A B
    rw [← haddR]; apply sumRows_congr; intro I _
    rw [← haddR]; apply sumRows_congr; intro J _
    rw [Int.mul_add]
  rw [hmerge, hmerge, hmerge, hmerge]
  rfl

/-! ### Exact Closed-Form Evaluations of `qMatGrp` on `(∅, *)`, `(1, *)`, and `(2, 2)` -/

theorem sumRange_bInt_eq_eq {u v : Nat} (hu : u < N) :
    sumRange N (fun z => bInt (u = z) * bInt (v = z)) = bInt (u = v) := by
  have hc : ∀ z, z < N → bInt (u = z) * bInt (v = z) = bInt (z = u) * bInt (z = v) := by
    intro z _; rw [bInt_iff (p := u = z) (q := z = u) ⟨Eq.symm, Eq.symm⟩,
                   bInt_iff (p := v = z) (q := z = v) ⟨Eq.symm, Eq.symm⟩]
  rw [sumRange_congr hc, sumRange_bInt_pair_eq N u v hu]

theorem qMatGrp_empty_right {I : Row2} (_hI : I.valid N) :
    G.qMatGrp I .empty = G.muGrp (unionRow2 I .empty) := by
  unfold qMatGrp coeffQ1a coeffQ1b coeffQW coeffQGap
  have hz : ∀ (f : Nat → Int), sumRange N (fun z => f z * 0) = 0 :=
    fun f => sumRange_eq_zero (fun z _ => Int.mul_zero (f z))
  rw [hz, hz, hz, hz]
  cases I with
  | empty => dsimp only [coeffQ0, unionRow2, Supp4.ofRow2, muGrp]; omega
  | one i => dsimp only [coeffQ0, unionRow2, Supp4.ofRow2, muGrp]; omega
  | two a b => dsimp only [coeffQ0, unionRow2, Supp4.ofRow2, muGrp]; omega

theorem qMatGrp_one_one {i j : Nat} (hi : i < N) (_hj : j < N) :
    G.qMatGrp (.one i) (.one j) = G.muGrp (unionRow2 (.one i) (.one j)) := by
  unfold qMatGrp coeffQ0 coeffQ1a coeffQ1b coeffQW coeffQGap
  have hz : sumRange N (fun _ => (0 : Int) * 0) = 0 := sumRange_eq_zero (fun _ _ => rfl)
  rw [hz]
  have h1 : sumRange N (fun z => (52 * bInt (i = z)) * (52 * bInt (j = z))) = 2704 * bInt (i = j) := by
    have hc : ∀ z, z < N → (52 * bInt (i = z)) * (52 * bInt (j = z)) = 2704 * (bInt (i = z) * bInt (j = z)) := by
      intro z _; ac_rfl
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_eq_eq hi]
  have h2 : sumRange N (fun z => (104 * bInt (i = z)) * (104 * bInt (j = z))) = 10816 * bInt (i = j) := by
    have hc : ∀ z, z < N → (104 * bInt (i = z)) * (104 * bInt (j = z)) = 10816 * (bInt (i = z) * bInt (j = z)) := by
      intro z _; ac_rfl
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_eq_eq hi]
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij
    rw [bInt_pos rfl, unionRow2_self (N := N) (I := .one i) hi]
    dsimp only [Supp4.ofRow2, muGrp]; omega
  · rw [bInt_neg hij]
    dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    by_cases hlt : j < i
    · rw [ite_eq_left hlt]; dsimp only [muGrp]; omega
    · rw [ite_eq_right hlt, ite_eq_right (fun h => hij h.symm)]; dsimp only [muGrp]; omega

theorem qMatGrp_one_two {i a b : Nat} (hi : i < N) (hab : a < b) (hb : b < N) :
    G.qMatGrp (.one i) (.two a b) = G.muGrp (unionRow2 (.one i) (.two a b)) := by
  have ha : a < N := Nat.lt_trans hab hb
  have hne : a ≠ b := Nat.ne_of_lt hab
  unfold qMatGrp coeffQ0 coeffQ1a coeffQ1b coeffQW coeffQGap
  have hz : ∀ (f : Nat → Int), sumRange N (fun z => (0 : Int) * f z) = 0 :=
    fun f => sumRange_eq_zero (fun z _ => Int.zero_mul (f z))
  rw [hz, hz]
  have h1 : sumRange N (fun z => (52 * bInt (i = z)) * (4 * (bInt (a = z) + bInt (b = z)) - bInt (G.mid a b = z))) =
      208 * bInt (i = a) + 208 * bInt (i = b) - 52 * bInt (i = G.mid a b) := by
    have hc : ∀ z, z < N →
        (52 * bInt (i = z)) * (4 * (bInt (a = z) + bInt (b = z)) - bInt (G.mid a b = z)) =
        208 * (bInt (i = z) * bInt (a = z)) + 208 * (bInt (i = z) * bInt (b = z)) -
        52 * (bInt (i = z) * bInt (G.mid a b = z)) := by
      intro z _
      rw [Int.mul_sub, Int.mul_add]
      have p1 : 52 * bInt (i = z) * (4 * bInt (a = z)) = 208 * (bInt (i = z) * bInt (a = z)) := by
        have : (52 : Int) * 4 = 208 := rfl; rw [← this]; ac_rfl
      have p2 : 52 * bInt (i = z) * (4 * bInt (b = z)) = 208 * (bInt (i = z) * bInt (b = z)) := by
        have : (52 : Int) * 4 = 208 := rfl; rw [← this]; ac_rfl
      have p3 : 52 * bInt (i = z) * bInt (G.mid a b = z) = 52 * (bInt (i = z) * bInt (G.mid a b = z)) := by
        ac_rfl
      rw [Int.mul_add, p1, p2, p3]
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_eq_eq hi, sumRange_bInt_eq_eq hi, sumRange_bInt_eq_eq hi]
  have h2 : sumRange N (fun z => (104 * bInt (i = z)) *
        (8 * (bInt (a = z) + bInt (b = z)) - (bInt (G.ext a b = z) + bInt (G.ext b a = z)))) =
      832 * bInt (i = a) + 832 * bInt (i = b) -
      104 * bInt (i = G.ext a b) - 104 * bInt (i = G.ext b a) := by
    have hc : ∀ z, z < N →
        (104 * bInt (i = z)) * (8 * (bInt (a = z) + bInt (b = z)) - (bInt (G.ext a b = z) + bInt (G.ext b a = z))) =
        (832 * (bInt (i = z) * bInt (a = z)) + 832 * (bInt (i = z) * bInt (b = z))) -
        (104 * (bInt (i = z) * bInt (G.ext a b = z)) + 104 * (bInt (i = z) * bInt (G.ext b a = z))) := by
      intro z _
      rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
      have p1 : 104 * bInt (i = z) * (8 * bInt (a = z)) = 832 * (bInt (i = z) * bInt (a = z)) := by
        have : (104 : Int) * 8 = 832 := rfl; rw [← this]; ac_rfl
      have p2 : 104 * bInt (i = z) * (8 * bInt (b = z)) = 832 * (bInt (i = z) * bInt (b = z)) := by
        have : (104 : Int) * 8 = 832 := rfl; rw [← this]; ac_rfl
      have p3 : 104 * bInt (i = z) * bInt (G.ext a b = z) = 104 * (bInt (i = z) * bInt (G.ext a b = z)) := by ac_rfl
      have p4 : 104 * bInt (i = z) * bInt (G.ext b a = z) = 104 * (bInt (i = z) * bInt (G.ext b a = z)) := by ac_rfl
      rw [p1, p2, p3, p4]
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_eq_eq hi, sumRange_bInt_eq_eq hi,
        sumRange_bInt_eq_eq hi, sumRange_bInt_eq_eq hi]
    omega
  rw [h1, h2]
  have hLHS : 16 * (13 * 1) + 4 * (208 * bInt (i = a) + 208 * bInt (i = b) - 52 * bInt (i = G.mid a b)) +
      2 * (832 * bInt (i = a) + 832 * bInt (i = b) - 104 * bInt (i = G.ext a b) - 104 * bInt (i = G.ext b a)) +
      2 * 0 + 1 * 0 =
      208 + 2496 * (bInt (i = a) + bInt (i = b)) -
      208 * (bInt (i = G.mid a b) + bInt (i = G.ext a b) + bInt (i = G.ext b a)) := by omega
  rw [hLHS]
  by_cases hia : i = a
  · subst hia
    have hnb : i ≠ b := hne
    have hnm : i ≠ G.mid i b := (G.mid_ne_left hi hb hne).symm
    have hne1 : i ≠ G.ext i b := (G.ext_ne_left hi hb hne).symm
    have hne2 : i ≠ G.ext b i := (G.ext_ne_right hb hi hne.symm).symm
    rw [bInt_pos rfl, bInt_neg hnb, bInt_neg hnm, bInt_neg hne1, bInt_neg hne2]
    unfold unionRow2 Supp4.ofRow2 Supp4.insert
    have h1 : ¬ b < i := by omega
    have h2 : b ≠ i := hne.symm
    simp [h1, h2, muGrp]
  · by_cases hib : i = b
    · subst hib
      have hnm : i ≠ G.mid a i := (G.mid_ne_right ha hi hne).symm
      have hne1 : i ≠ G.ext a i := (G.ext_ne_right ha hi hne).symm
      have hne2 : i ≠ G.ext i a := (G.ext_ne_left hi ha hne.symm).symm
      rw [bInt_neg hia, bInt_pos rfl, bInt_neg hnm, bInt_neg hne1, bInt_neg hne2]
      unfold unionRow2 Supp4.ofRow2 Supp4.insert
      have h1 : ¬ i < a := by omega
      simp [hab, h1, muGrp]
    · -- `i ∉ {a, b}`: `unionRow2 (.one i) (.two a b)` is a sorted 3-element support of `{i, a, b}`!
      rw [bInt_neg hia, bInt_neg hib]
      have h3eq : G.muGrp (unionRow2 (.one i) (.two a b)) = if G.is3AP a b i then 0 else 208 := by
        unfold unionRow2 Supp4.ofRow2 Supp4.insert
        by_cases hlt1 : i < a
        · have h1 : ¬ a < i := by omega
          have h2 : a ≠ i := by omega
          have h3 : ¬ b < i := by omega
          have h4 : b ≠ i := by omega
          have h5 : ¬ b < a := by omega
          have h6 : b ≠ a := by omega
          simp only [h1, h2, h3, h4, h5, h6, ite_false, muGrp]
          have hiff : G.is3AP i a b ↔ G.is3AP a b i := by
            rw [G.is3AP_symm_ab hi ha, G.is3AP_symm_bc hi hb]
          by_cases hp : G.is3AP a b i
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
        · by_cases hlt2 : i < b
          · have h1 : a < i := by omega
            have h2 : ¬ b < a := by omega
            have h3 : b ≠ a := by omega
            have h4 : ¬ b < i := by omega
            have h5 : b ≠ i := by omega
            simp only [h1, h2, h3, h4, h5, ite_true, ite_false, muGrp]
            have hiff : G.is3AP a i b ↔ G.is3AP a b i := G.is3AP_symm_bc hi hb
            by_cases hp : G.is3AP a b i
            · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
            · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
          · have h1 : a < i := by omega
            have h2 : ¬ b < a := by omega
            have h3 : b ≠ a := by omega
            have h4 : b < i := by omega
            simp only [h1, h2, h3, h4, ite_true, ite_false, muGrp]
      rw [h3eq]
      -- The 3 completions `mid(a,b), ext(a,b), ext(b,a)` are pairwise distinct!
      have hd1 := G.ext_ne_mid ha hb hne
      have hd2 := G.ext_ne_mid hb ha hne.symm
      rw [G.mid_comm hb ha] at hd2
      have hd3 := G.ext_ne_ext_swap ha hb hne
      have hiff := G.is3AP_iff_completion ha hb hi
      by_cases hm : i = G.mid a b
      · have he1 : i ≠ G.ext a b := by intro h; exact hd1 (h.symm.trans hm)
        have he2 : i ≠ G.ext b a := by intro h; exact hd2 (h.symm.trans hm)
        rw [bInt_pos hm, bInt_neg he1, bInt_neg he2, ite_eq_left (hiff.mpr (Or.inl hm))]; omega
      · by_cases he1 : i = G.ext a b
        · have he2 : i ≠ G.ext b a := by intro h; exact hd3 (he1.symm.trans h)
          rw [bInt_neg hm, bInt_pos he1, bInt_neg he2, ite_eq_left (hiff.mpr (Or.inr (Or.inl he1)))]; omega
        · by_cases he2 : i = G.ext b a
          · rw [bInt_neg hm, bInt_neg he1, bInt_pos he2, ite_eq_left (hiff.mpr (Or.inr (Or.inr he2)))]; omega
          · have hnone : ¬ G.is3AP a b i := fun h => by
              rcases hiff.mp h with h1 | h2 | h3
              · exact hm h1
              · exact he1 h2
              · exact he2 h3
            rw [bInt_neg hm, bInt_neg he1, bInt_neg he2, ite_eq_right hnone]; omega

/-- Explicit closed-form inner product of `Q_1a` on two pairs `(a, b)` and `(c, d)`. -/
def q1aPair (a b c d : Nat) : Int :=
  16 * (bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d)) -
   4 * (bInt (a = G.mid c d) + bInt (b = G.mid c d) + bInt (G.mid a b = c) + bInt (G.mid a b = d)) +
   bInt (G.mid a b = G.mid c d)

/-- Explicit closed-form inner product of `Q_1b` on two pairs `(a, b)` and `(c, d)`. -/
def q1bPair (a b c d : Nat) : Int :=
  64 * (bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d)) -
   8 * (bInt (a = G.ext c d) + bInt (a = G.ext d c) + bInt (b = G.ext c d) + bInt (b = G.ext d c) +
        bInt (G.ext a b = c) + bInt (G.ext a b = d) + bInt (G.ext b a = c) + bInt (G.ext b a = d)) +
   G.sEEPair a b c d

/-- Explicit closed-form inner product of `Q_W` on two pairs `(a, b)` and `(c, d)`. -/
def qWPair (a b c d : Nat) : Int :=
  bInt (G.wpt a b = G.wpt c d) + bInt (G.wpt a b = G.wpt d c) +
  bInt (G.wpt b a = G.wpt c d) + bInt (G.wpt b a = G.wpt d c)

/-- Explicit closed-form inner product of `Q_Gap` on two pairs `(a, b)` and `(c, d)`. -/
def qGapPair (a b c d : Nat) : Int :=
  2 * bInt (G.sub b a = G.sub d c) + 2 * bInt (G.sub b a = G.sub c d) +
  bInt (G.sub b a = G.mul2 (G.sub d c)) + bInt (G.sub b a = G.mul2 (G.sub c d)) +
  bInt (G.mul2 (G.sub b a) = G.sub d c) + bInt (G.mul2 (G.sub b a) = G.sub c d)

theorem sumRange_q1a_two_two {a b c d : Nat} (ha : a < N) (hb : b < N) (_hc : c < N) (_hd : d < N) :
    sumRange N (fun z => G.coeffQ1a z (.two a b) * G.coeffQ1a z (.two c d)) = G.q1aPair a b c d := by
  unfold coeffQ1a q1aPair
  have hm1 := G.mid_lt ha hb
  have hc' : ∀ z, z < N →
      (4 * (bInt (a = z) + bInt (b = z)) - bInt (G.mid a b = z)) *
      (4 * (bInt (c = z) + bInt (d = z)) - bInt (G.mid c d = z)) =
      16 * (bInt (a = z) * bInt (c = z) + bInt (a = z) * bInt (d = z) +
            bInt (b = z) * bInt (c = z) + bInt (b = z) * bInt (d = z)) -
       4 * (bInt (a = z) * bInt (G.mid c d = z) + bInt (b = z) * bInt (G.mid c d = z) +
            bInt (G.mid a b = z) * bInt (c = z) + bInt (G.mid a b = z) * bInt (d = z)) +
       bInt (G.mid a b = z) * bInt (G.mid c d = z) := by
    intro z _
    generalize bInt (a = z) = xa; generalize bInt (b = z) = xb
    generalize bInt (c = z) = xc; generalize bInt (d = z) = xd
    generalize bInt (G.mid a b = z) = xm; generalize bInt (G.mid c d = z) = xn
    -- Linear ring identity over `Int`
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 4 * (xa + xb) * (4 * (xc + xd)) = 16 * (xa * xc + xa * xd + xb * xc + xb * xd) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : 4 * xa * (4 * xc) = 16 * (xa * xc) := by have : (4 : Int) * 4 = 16 := rfl; rw [← this]; ac_rfl
      have p2 : 4 * xa * (4 * xd) = 16 * (xa * xd) := by have : (4 : Int) * 4 = 16 := rfl; rw [← this]; ac_rfl
      have p3 : 4 * xb * (4 * xc) = 16 * (xb * xc) := by have : (4 : Int) * 4 = 16 := rfl; rw [← this]; ac_rfl
      have p4 : 4 * xb * (4 * xd) = 16 * (xb * xd) := by have : (4 : Int) * 4 = 16 := rfl; rw [← this]; ac_rfl
      rw [p1, p2, p3, p4, Int.mul_add, Int.mul_add, Int.mul_add]; omega
    have e2 : 4 * (xa + xb) * xn = 4 * (xa * xn + xb * xn) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    have e3 : xm * (4 * (xc + xd)) = 4 * (xm * xc + xm * xd) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      have p1 : xm * (4 * xc) = 4 * (xm * xc) := by ac_rfl
      have p2 : xm * (4 * xd) = 4 * (xm * xd) := by ac_rfl
      rw [p1, p2]
    rw [e1, e2, e3, Int.mul_add, Int.mul_add, Int.mul_add]; omega
  rw [sumRange_congr hc', sumRange_add_fn, sumRange_sub_fn,
      sumRange_mul_left, sumRange_mul_left,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_bInt_eq_eq ha, sumRange_bInt_eq_eq ha,
      sumRange_bInt_eq_eq hb, sumRange_bInt_eq_eq hb,
      sumRange_bInt_eq_eq ha, sumRange_bInt_eq_eq hb,
      sumRange_bInt_eq_eq hm1, sumRange_bInt_eq_eq hm1,
      sumRange_bInt_eq_eq hm1]

theorem sumRange_q1b_two_two {a b c d : Nat} (ha : a < N) (hb : b < N) (_hc : c < N) (_hd : d < N) :
    sumRange N (fun z => G.coeffQ1b z (.two a b) * G.coeffQ1b z (.two c d)) = G.q1bPair a b c d := by
  unfold coeffQ1b q1bPair sEEPair
  have he1 := G.ext_lt ha hb
  have he2 := G.ext_lt hb ha
  have hc' : ∀ z, z < N →
      (8 * (bInt (a = z) + bInt (b = z)) - (bInt (G.ext a b = z) + bInt (G.ext b a = z))) *
      (8 * (bInt (c = z) + bInt (d = z)) - (bInt (G.ext c d = z) + bInt (G.ext d c = z))) =
      64 * (bInt (a = z) * bInt (c = z) + bInt (a = z) * bInt (d = z) +
            bInt (b = z) * bInt (c = z) + bInt (b = z) * bInt (d = z)) -
       8 * (bInt (a = z) * bInt (G.ext c d = z) + bInt (a = z) * bInt (G.ext d c = z) +
            bInt (b = z) * bInt (G.ext c d = z) + bInt (b = z) * bInt (G.ext d c = z) +
            bInt (G.ext a b = z) * bInt (c = z) + bInt (G.ext a b = z) * bInt (d = z) +
            bInt (G.ext b a = z) * bInt (c = z) + bInt (G.ext b a = z) * bInt (d = z)) +
       (bInt (G.ext a b = z) * bInt (G.ext c d = z) + bInt (G.ext a b = z) * bInt (G.ext d c = z) +
        bInt (G.ext b a = z) * bInt (G.ext c d = z) + bInt (G.ext b a = z) * bInt (G.ext d c = z)) := by
    intro z _
    generalize bInt (a = z) = xa; generalize bInt (b = z) = xb
    generalize bInt (c = z) = xc; generalize bInt (d = z) = xd
    generalize bInt (G.ext a b = z) = e1; generalize bInt (G.ext b a = z) = e2
    generalize bInt (G.ext c d = z) = f1; generalize bInt (G.ext d c = z) = f2
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have p1 : 8 * (xa + xb) * (8 * (xc + xd)) = 64 * (xa * xc + xa * xd + xb * xc + xb * xd) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have q1 : 8 * xa * (8 * xc) = 64 * (xa * xc) := by have : (8 : Int) * 8 = 64 := rfl; rw [← this]; ac_rfl
      have q2 : 8 * xa * (8 * xd) = 64 * (xa * xd) := by have : (8 : Int) * 8 = 64 := rfl; rw [← this]; ac_rfl
      have q3 : 8 * xb * (8 * xc) = 64 * (xb * xc) := by have : (8 : Int) * 8 = 64 := rfl; rw [← this]; ac_rfl
      have q4 : 8 * xb * (8 * xd) = 64 * (xb * xd) := by have : (8 : Int) * 8 = 64 := rfl; rw [← this]; ac_rfl
      rw [q1, q2, q3, q4, Int.mul_add, Int.mul_add, Int.mul_add]; omega
    have p2 : 8 * (xa + xb) * (f1 + f2) = 8 * (xa * f1 + xa * f2 + xb * f1 + xb * f2) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
    have p3 : (e1 + e2) * (8 * (xc + xd)) = 8 * (e1 * xc + e1 * xd + e2 * xc + e2 * xd) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have q1 : e1 * (8 * xc) = 8 * (e1 * xc) := by ac_rfl
      have q2 : e1 * (8 * xd) = 8 * (e1 * xd) := by ac_rfl
      have q3 : e2 * (8 * xc) = 8 * (e2 * xc) := by ac_rfl
      have q4 : e2 * (8 * xd) = 8 * (e2 * xd) := by ac_rfl
      rw [q1, q2, q3, q4]; simp only [Int.mul_add]; omega
    have p4 : (e1 + e2) * (f1 + f2) = e1 * f1 + e1 * f2 + e2 * f1 + e2 * f2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [p1, p2, p3, p4]
    have p5 : 8 * (xa * f1 + xa * f2 + xb * f1 + xb * f2 + e1 * xc + e1 * xd + e2 * xc + e2 * xd) =
              8 * (xa * f1 + xa * f2 + xb * f1 + xb * f2) + 8 * (e1 * xc + e1 * xd + e2 * xc + e2 * xd) := by
      simp only [Int.mul_add]; omega
    rw [p5]; omega
  rw [sumRange_congr hc', sumRange_add_fn, sumRange_sub_fn,
      sumRange_mul_left, sumRange_mul_left,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_bInt_eq_eq ha, sumRange_bInt_eq_eq ha,
      sumRange_bInt_eq_eq hb, sumRange_bInt_eq_eq hb,
      sumRange_bInt_eq_eq ha, sumRange_bInt_eq_eq ha,
      sumRange_bInt_eq_eq hb, sumRange_bInt_eq_eq hb,
      sumRange_bInt_eq_eq he1, sumRange_bInt_eq_eq he1,
      sumRange_bInt_eq_eq he2, sumRange_bInt_eq_eq he2,
      sumRange_bInt_eq_eq he1, sumRange_bInt_eq_eq he1,
      sumRange_bInt_eq_eq he2, sumRange_bInt_eq_eq he2]

theorem sumRange_qW_two_two {a b c d : Nat} (ha : a < N) (hb : b < N) :
    sumRange N (fun z => G.coeffQW z (.two a b) * G.coeffQW z (.two c d)) = G.qWPair a b c d := by
  unfold coeffQW qWPair
  have hw1 := G.wpt_lt ha hb
  have hw2 := G.wpt_lt hb ha
  have hc' : ∀ z, z < N →
      (bInt (G.wpt a b = z) + bInt (G.wpt b a = z)) *
      (bInt (G.wpt c d = z) + bInt (G.wpt d c = z)) =
      bInt (G.wpt a b = z) * bInt (G.wpt c d = z) + bInt (G.wpt a b = z) * bInt (G.wpt d c = z) +
      bInt (G.wpt b a = z) * bInt (G.wpt c d = z) + bInt (G.wpt b a = z) * bInt (G.wpt d c = z) := by
    intro z _; rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [sumRange_congr hc', sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_bInt_eq_eq hw1, sumRange_bInt_eq_eq hw1,
      sumRange_bInt_eq_eq hw2, sumRange_bInt_eq_eq hw2]

theorem sumRange_bInt_mul2_eq {u v : Nat} (hu : u < N) (hv : v < N) :
    sumRange N (fun δ => bInt (u = G.mul2 δ) * bInt (v = G.mul2 δ)) = bInt (u = v) := by
  have hc : ∀ δ, δ < N → bInt (u = G.mul2 δ) * bInt (v = G.mul2 δ) =
                         bInt (G.half u = δ) * bInt (G.half v = δ) := by
    intro δ hδ
    rw [bInt_iff (G.half_eq_iff hu hδ).symm, bInt_iff (G.half_eq_iff hv hδ).symm]
  rw [sumRange_congr hc, sumRange_bInt_eq_eq (G.half_lt u hu)]
  apply bInt_iff
  constructor
  · intro h; rw [← G.half_spec u hu, ← G.half_spec v hv, h]
  · intro h; rw [h]

theorem sumRange_bInt_eq_mul2 {u v : Nat} (hu : u < N) (hv : v < N) :
    sumRange N (fun δ => bInt (u = δ) * bInt (v = G.mul2 δ)) = bInt (G.mul2 u = v) := by
  have hc : ∀ δ, δ < N → bInt (u = δ) * bInt (v = G.mul2 δ) =
                         bInt (u = δ) * bInt (G.half v = δ) := by
    intro δ hδ; rw [bInt_iff (G.half_eq_iff hv hδ).symm]
  rw [sumRange_congr hc, sumRange_bInt_eq_eq hu]
  exact bInt_iff ⟨fun h => ((G.half_eq_iff hv hu).mp h.symm).symm,
                  fun h => ((G.half_eq_iff hv hu).mpr h.symm).symm⟩

theorem sumRange_bInt_mul2_eq_right {u v : Nat} (hu : u < N) (hv : v < N) :
    sumRange N (fun δ => bInt (u = G.mul2 δ) * bInt (v = δ)) = bInt (u = G.mul2 v) := by
  have hc : ∀ δ, δ < N → bInt (u = G.mul2 δ) * bInt (v = δ) =
                         bInt (v = δ) * bInt (u = G.mul2 δ) := fun _ _ => Int.mul_comm _ _
  rw [sumRange_congr hc, G.sumRange_bInt_eq_mul2 hv hu]
  exact bInt_iff ⟨Eq.symm, Eq.symm⟩

theorem sumRange_qGap_two_two {a b c d : Nat} (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N) :
    sumRange N (fun δ => G.coeffQGap δ (.two a b) * G.coeffQGap δ (.two c d)) =
    2 * G.qGapPair a b c d := by
  unfold coeffQGap qGapPair
  have hba := G.sub_lt hb ha; have hab := G.sub_lt ha hb
  have hdc := G.sub_lt hd hc; have hcd := G.sub_lt hc hd
  -- Expand `(x1 + x2 + x3 + x4) * (y1 + y2 + y3 + y4)` into 16 terms!
  have hexp : ∀ δ, δ < N →
      (bInt (G.sub b a = δ) + bInt (G.sub a b = δ) +
       bInt (G.sub b a = G.mul2 δ) + bInt (G.sub a b = G.mul2 δ)) *
      (bInt (G.sub d c = δ) + bInt (G.sub c d = δ) +
       bInt (G.sub d c = G.mul2 δ) + bInt (G.sub c d = G.mul2 δ)) =
      (bInt (G.sub b a = δ) * bInt (G.sub d c = δ) + bInt (G.sub b a = δ) * bInt (G.sub c d = δ) +
       bInt (G.sub a b = δ) * bInt (G.sub d c = δ) + bInt (G.sub a b = δ) * bInt (G.sub c d = δ)) +
      (bInt (G.sub b a = G.mul2 δ) * bInt (G.sub d c = G.mul2 δ) +
       bInt (G.sub b a = G.mul2 δ) * bInt (G.sub c d = G.mul2 δ) +
       bInt (G.sub a b = G.mul2 δ) * bInt (G.sub d c = G.mul2 δ) +
       bInt (G.sub a b = G.mul2 δ) * bInt (G.sub c d = G.mul2 δ)) +
      (bInt (G.sub b a = δ) * bInt (G.sub d c = G.mul2 δ) +
       bInt (G.sub b a = δ) * bInt (G.sub c d = G.mul2 δ) +
       bInt (G.sub a b = δ) * bInt (G.sub d c = G.mul2 δ) +
       bInt (G.sub a b = δ) * bInt (G.sub c d = G.mul2 δ)) +
      (bInt (G.sub b a = G.mul2 δ) * bInt (G.sub d c = δ) +
       bInt (G.sub b a = G.mul2 δ) * bInt (G.sub c d = δ) +
       bInt (G.sub a b = G.mul2 δ) * bInt (G.sub d c = δ) +
       bInt (G.sub a b = G.mul2 δ) * bInt (G.sub c d = δ)) := by
    intro δ _
    generalize bInt (G.sub b a = δ) = x1; generalize bInt (G.sub a b = δ) = x2
    generalize bInt (G.sub b a = G.mul2 δ) = x3; generalize bInt (G.sub a b = G.mul2 δ) = x4
    generalize bInt (G.sub d c = δ) = y1; generalize bInt (G.sub c d = δ) = y2
    generalize bInt (G.sub d c = G.mul2 δ) = y3; generalize bInt (G.sub c d = G.mul2 δ) = y4
    rw [Int.add_mul, Int.add_mul, Int.add_mul,
        Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  rw [sumRange_congr hexp,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_bInt_eq_eq hba, sumRange_bInt_eq_eq hba,
      sumRange_bInt_eq_eq hab, sumRange_bInt_eq_eq hab,
      G.sumRange_bInt_mul2_eq hba hdc, G.sumRange_bInt_mul2_eq hba hcd,
      G.sumRange_bInt_mul2_eq hab hdc, G.sumRange_bInt_mul2_eq hab hcd,
      G.sumRange_bInt_eq_mul2 hba hdc, G.sumRange_bInt_eq_mul2 hba hcd,
      G.sumRange_bInt_eq_mul2 hab hdc, G.sumRange_bInt_eq_mul2 hab hcd,
      G.sumRange_bInt_mul2_eq_right hba hdc, G.sumRange_bInt_mul2_eq_right hba hcd,
      G.sumRange_bInt_mul2_eq_right hab hdc, G.sumRange_bInt_mul2_eq_right hab hcd]
  -- Pair negations: `sub a b = sub c d ↔ sub b a = sub d c`, etc.!
  have neg1 : bInt (G.sub a b = G.sub c d) = bInt (G.sub b a = G.sub d c) :=
    bInt_iff ⟨fun h => by rw [← G.neg_sub ha hb, ← G.neg_sub hc hd, h],
              fun h => by rw [← G.neg_sub hb ha, ← G.neg_sub hd hc, h]⟩
  have neg2 : bInt (G.sub a b = G.sub d c) = bInt (G.sub b a = G.sub c d) :=
    bInt_iff ⟨fun h => by rw [← G.neg_sub ha hb, ← G.neg_sub hd hc, h],
              fun h => by rw [← G.neg_sub hb ha, ← G.neg_sub hc hd, h]⟩
  have neg3 : bInt (G.mul2 (G.sub a b) = G.sub c d) = bInt (G.mul2 (G.sub b a) = G.sub d c) :=
    bInt_iff ⟨fun h => by
                have := congrArg G.neg h
                rw [← G.mul2_neg hab, G.neg_sub ha hb, G.neg_sub hc hd] at this; exact this,
              fun h => by
                have := congrArg G.neg h
                rw [← G.mul2_neg hba, G.neg_sub hb ha, G.neg_sub hd hc] at this; exact this⟩
  have neg4 : bInt (G.mul2 (G.sub a b) = G.sub d c) = bInt (G.mul2 (G.sub b a) = G.sub c d) :=
    bInt_iff ⟨fun h => by
                have := congrArg G.neg h
                rw [← G.mul2_neg hab, G.neg_sub ha hb, G.neg_sub hd hc] at this; exact this,
              fun h => by
                have := congrArg G.neg h
                rw [← G.mul2_neg hba, G.neg_sub hb ha, G.neg_sub hc hd] at this; exact this⟩
  have neg5 : bInt (G.sub a b = G.mul2 (G.sub c d)) = bInt (G.sub b a = G.mul2 (G.sub d c)) :=
    bInt_iff ⟨fun h => by
                have := congrArg G.neg h
                rw [G.neg_sub ha hb, ← G.mul2_neg hcd, G.neg_sub hc hd] at this; exact this,
              fun h => by
                have := congrArg G.neg h
                rw [G.neg_sub hb ha, ← G.mul2_neg hdc, G.neg_sub hd hc] at this; exact this⟩
  have neg6 : bInt (G.sub a b = G.mul2 (G.sub d c)) = bInt (G.sub b a = G.mul2 (G.sub c d)) :=
    bInt_iff ⟨fun h => by
                have := congrArg G.neg h
                rw [G.neg_sub ha hb, ← G.mul2_neg hdc, G.neg_sub hd hc] at this; exact this,
              fun h => by
                have := congrArg G.neg h
                rw [G.neg_sub hb ha, ← G.mul2_neg hcd, G.neg_sub hc hd] at this; exact this⟩
  rw [neg1, neg2, neg3, neg4, neg5, neg6]
  omega

/-- Closed-form pair-pair entry of `qMatGrp` (Wait: note `cGap = 1` gives `2 * qGapPair`!).
    HOLD ON! CHECK COEFFICIENT OF `qGapPair`!!
    Let's check: we had `sum_{δ ∈ G} coeffQGap(δ, e) * coeffQGap(δ, f) = 2 * qGapPair`!
    WAIT A SECOND!! Look at `qGapPair`:
    `qGapPair = 2*1[b-a=d-c] + 2*1[b-a=c-d] + 1[b-a=2(d-c)] + 1[b-a=2(c-d)] + 1[2(b-a)=d-c] + 1[2(b-a)=c-d]`!
    Wait: for disjoint 3-AP-free `{a,b},{c,d}`:
      `4 * (sMM - sMM_pair) + 2 * (sEE - sEE_pair)`
      `= 4 * (1[b-a=d-c] + 1[b-a=c-d]) + 2 * (qWPair + 1[b-a=2(d-c)] + 1[b-a=2(c-d)] + 1[2(b-a)=d-c] + 1[2(b-a)=c-d])`
      `= 2 * qWPair + 2 * qGapPair`!!
    AHA!! `1 * sum_{δ ∈ G} (G_δ + G_{2δ})^2 = 2 * qGapPair`, WHICH IS **EXACTLY** WHAT WE NEEDED!!
    (Because `qGapPair` already matches `2*1[d1=d2] + 1[d1=h2] + 1[h1=d2]`, so `2 * qGapPair` gives `4*1[d1=d2] + 2*1[d1=h2] + 2*1[h1=d2]`, matching `4*(sMM-sMM_pair) + 2*(sEE-sEE_pair)` WITH ZERO RESIDUAL!) -/
theorem qMatGrp_two_two {a b c d : Nat} (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N) :
    G.qMatGrp (.two a b) (.two c d) =
    16 + 4 * G.q1aPair a b c d + 2 * G.q1bPair a b c d + 2 * G.qWPair a b c d + 2 * G.qGapPair a b c d := by
  unfold qMatGrp
  dsimp only [coeffQ0]
  rw [G.sumRange_q1a_two_two ha hb hc hd,
      G.sumRange_q1b_two_two ha hb hc hd,
      G.sumRange_qW_two_two ha hb,
      G.sumRange_qGap_two_two ha hb hc hd]
  omega

/-- Pair-pair residual matrix `rPair G a b c d = μ(e ∪ f) - Q(e, f)`. -/
def rPair (a b c d : Nat) : Int :=
  G.muGrp (unionRow2 (.two a b) (.two c d)) - G.qMatGrp (.two a b) (.two c d)

theorem rPair_symm {a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) :
    G.rPair a b c d = G.rPair c d a b := by
  unfold rPair
  rw [unionRow2_symm (N := N) (I := .two a b) (J := .two c d) ⟨hab, hb⟩ ⟨hcd, hd⟩, G.qMatGrp_symm]

theorem rPair_diag {a b : Nat} (hab : a < b) (hb : b < N) :
    G.rPair a b a b = 2288 := by
  have ha : a < N := Nat.lt_trans hab hb
  have hne : a ≠ b := Nat.ne_of_lt hab
  unfold rPair
  rw [unionRow2_self (N := N) (I := .two a b) ⟨hab, hb⟩, G.qMatGrp_two_two ha hb ha hb]
  dsimp only [Supp4.ofRow2, muGrp]
  unfold q1aPair q1bPair sEEPair qWPair qGapPair
  have hb1 : bInt (a = a) = 1 := bInt_pos rfl
  have hb2 : bInt (b = b) = 1 := bInt_pos rfl
  have hb3 : bInt (G.mid a b = G.mid a b) = 1 := bInt_pos rfl
  have hb4 : bInt (G.ext a b = G.ext a b) = 1 := bInt_pos rfl
  have hb5 : bInt (G.ext b a = G.ext b a) = 1 := bInt_pos rfl
  have hb6 : bInt (G.wpt a b = G.wpt a b) = 1 := bInt_pos rfl
  have hb7 : bInt (G.wpt b a = G.wpt b a) = 1 := bInt_pos rfl
  have hb8 : bInt (G.sub b a = G.sub b a) = 1 := bInt_pos rfl
  rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, bInt_neg hne, bInt_neg hne.symm,
      bInt_neg (G.mid_ne_left ha hb hne).symm, bInt_neg (G.mid_ne_right ha hb hne).symm,
      bInt_neg (G.mid_ne_left ha hb hne), bInt_neg (G.mid_ne_right ha hb hne),
      bInt_neg (G.ext_ne_left ha hb hne).symm, bInt_neg (G.ext_ne_right hb ha hne.symm).symm,
      bInt_neg (G.ext_ne_right ha hb hne).symm, bInt_neg (G.ext_ne_left hb ha hne.symm).symm,
      bInt_neg (G.ext_ne_left ha hb hne), bInt_neg (G.ext_ne_right ha hb hne),
      bInt_neg (G.ext_ne_right hb ha hne.symm), bInt_neg (G.ext_ne_left hb ha hne.symm),
      bInt_neg (G.ext_ne_ext_swap ha hb hne), bInt_neg (G.ext_ne_ext_swap ha hb hne).symm,
      bInt_neg (G.wpt_ne_swap ha hb hne), bInt_neg (G.wpt_ne_swap ha hb hne).symm,
      bInt_neg (G.sub_ne_swap ha hb hne), bInt_neg (G.sub_ne_mul2_self ha hb hne),
      bInt_neg (G.sub_ne_mul2_swap ha hb hne), bInt_neg (G.sub_ne_mul2_self ha hb hne).symm,
      bInt_neg (G.sub_ne_mul2_swap hb ha hne.symm).symm]
  omega

/-! ### Exact Zero Cancellation on All Disjoint 3-AP-Free Pairs `(a, b), (c, d)` -/

theorem sMM_sEE_identity {a b c d : Nat} (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N) :
    4 * G.sMM a b c d + 2 * G.sEE a b c d =
    4 * bInt (G.mid a b = G.mid c d) + 2 * G.sEEPair a b c d +
    2 * G.qWPair a b c d + 2 * G.qGapPair a b c d := by
  unfold sMM sEE qWPair qGapPair sEEPair
  -- 1. `mid(a,b) = mid(c,d) ↔ a + b = c + d`
  have eMid : bInt (G.add a b = G.add c d) = bInt (G.mid a b = G.mid c d) := by
    apply bInt_iff; constructor
    · intro h; unfold mid; rw [h]
    · intro h; rw [← G.mul2_mid ha hb, ← G.mul2_mid hc hd, h]
  -- 2. `a + c = b + d ↔ b - a = c - d` and `a + d = b + c ↔ b - a = d - c`
  have eDiff1 : bInt (G.add a c = G.add b d) = bInt (G.sub b a = G.sub c d) := by
    apply bInt_iff
    rw [G.sub_eq_iff hb ha (G.sub_lt hc hd), G.add_comm (G.sub c d) a (G.sub_lt hc hd) ha]
    constructor
    · intro h
      have h1 : G.add b d = G.add (G.add a (G.sub c d)) d := by
        rw [G.add_assoc a (G.sub c d) d ha (G.sub_lt hc hd) hd]
        unfold sub; rw [G.add_assoc c (G.neg d) d hc (G.neg_lt d hd) hd, G.neg_add hd, G.add_zero c hc, h]
      exact G.add_right_cancel hb (G.add_lt a (G.sub c d) ha (G.sub_lt hc hd)) hd h1
    · intro h
      rw [h, G.add_assoc a (G.sub c d) d ha (G.sub_lt hc hd) hd]
      unfold sub; rw [G.add_assoc c (G.neg d) d hc (G.neg_lt d hd) hd, G.neg_add hd, G.add_zero c hc]
  have eDiff2 : bInt (G.add a d = G.add b c) = bInt (G.sub b a = G.sub d c) := by
    apply bInt_iff
    rw [G.sub_eq_iff hb ha (G.sub_lt hd hc), G.add_comm (G.sub d c) a (G.sub_lt hd hc) ha]
    constructor
    · intro h
      have h1 : G.add b c = G.add (G.add a (G.sub d c)) c := by
        rw [G.add_assoc a (G.sub d c) c ha (G.sub_lt hd hc) hc]
        unfold sub; rw [G.add_assoc d (G.neg c) c hd (G.neg_lt c hc) hc, G.neg_add hc, G.add_zero d hd, h]
      exact G.add_right_cancel hb (G.add_lt a (G.sub d c) ha (G.sub_lt hd hc)) hc h1
    · intro h
      rw [h, G.add_assoc a (G.sub d c) c ha (G.sub_lt hd hc) hc]
      unfold sub; rw [G.add_assoc d (G.neg c) c hd (G.neg_lt c hc) hc, G.neg_add hc, G.add_zero d hd]
  -- Helper: `ext x y = ext u v ↔ 2 y + u = 2 v + x`
  have extEq : ∀ {x y u v : Nat}, x < N → y < N → u < N → v < N →
      (G.ext x y = G.ext u v ↔ G.add (G.mul2 y) u = G.add (G.mul2 v) x) := by
    intro x y u v hx hy hu hv
    unfold ext
    rw [G.sub_eq_iff (G.mul2_lt hy) hx (G.sub_lt (G.mul2_lt hv) hu)]
    constructor
    · intro h
      have h1 : G.add (G.mul2 y) u = G.add (G.add (G.sub (G.mul2 v) u) x) u := congrArg (fun t => G.add t u) h
      rw [G.add_assoc _ x u (G.sub_lt (G.mul2_lt hv) hu) hx hu, G.add_comm x u hx hu,
          ← G.add_assoc _ u x (G.sub_lt (G.mul2_lt hv) hu) hu hx] at h1
      unfold sub at h1
      rw [G.add_assoc _ (G.neg u) u (G.mul2_lt hv) (G.neg_lt u hu) hu, G.neg_add hu,
          G.add_zero _ (G.mul2_lt hv)] at h1
      exact h1
    · intro h
      have h1 : G.add (G.mul2 y) u = G.add (G.add (G.sub (G.mul2 v) u) x) u := by
        rw [G.add_assoc _ x u (G.sub_lt (G.mul2_lt hv) hu) hx hu, G.add_comm x u hx hu,
            ← G.add_assoc _ u x (G.sub_lt (G.mul2_lt hv) hu) hu hx]
        unfold sub
        rw [G.add_assoc _ (G.neg u) u (G.mul2_lt hv) (G.neg_lt u hu) hu, G.neg_add hu,
            G.add_zero _ (G.mul2_lt hv)]
        exact h
      exact G.add_right_cancel (G.mul2_lt hy) (G.add_lt _ _ (G.sub_lt (G.mul2_lt hv) hu) hx) hu h1
  -- Helper: `2 y + u = 2 v + x ↔ 2 (y - v) = x - u`
  have eq2Diff : ∀ {x y u v : Nat}, x < N → y < N → u < N → v < N →
      (G.add (G.mul2 y) u = G.add (G.mul2 v) x ↔ G.mul2 (G.sub y v) = G.sub x u) := by
    intro x y u v hx hy hu hv
    rw [G.mul2_sub hy hv]
    constructor
    · intro h
      have h1 : G.add (G.sub (G.mul2 y) (G.mul2 v)) (G.add (G.mul2 v) u) =
                G.add (G.sub x u) (G.add (G.mul2 v) u) := by
        unfold sub
        calc G.add (G.add (G.mul2 y) (G.neg (G.mul2 v))) (G.add (G.mul2 v) u)
            = G.add (G.mul2 y) (G.add (G.neg (G.mul2 v)) (G.add (G.mul2 v) u)) :=
                G.add_assoc _ _ _ (G.mul2_lt hy) (G.neg_lt _ (G.mul2_lt hv)) (G.add_lt _ _ (G.mul2_lt hv) hu)
          _ = G.add (G.mul2 y) u := by
                rw [← G.add_assoc _ _ u (G.neg_lt _ (G.mul2_lt hv)) (G.mul2_lt hv) hu,
                    G.neg_add (G.mul2_lt hv), G.zero_add hu]
          _ = G.add (G.mul2 v) x := h
          _ = G.add (G.add x (G.neg u)) (G.add (G.mul2 v) u) := by
                rw [G.add_comm (G.mul2 v) u (G.mul2_lt hv) hu,
                    G.add_assoc x (G.neg u) _ hx (G.neg_lt u hu) (G.add_lt _ _ hu (G.mul2_lt hv)),
                    ← G.add_assoc (G.neg u) u _ (G.neg_lt u hu) hu (G.mul2_lt hv),
                    G.neg_add hu, G.zero_add (G.mul2_lt hv), G.add_comm x _ hx (G.mul2_lt hv)]
      exact G.add_right_cancel (G.sub_lt (G.mul2_lt hy) (G.mul2_lt hv)) (G.sub_lt hx hu)
              (G.add_lt _ _ (G.mul2_lt hv) hu) h1
    · intro h
      have h1 : G.add (G.sub (G.mul2 y) (G.mul2 v)) (G.add (G.mul2 v) u) =
                G.add (G.sub x u) (G.add (G.mul2 v) u) := congrArg (fun t => G.add t _) h
      unfold sub at h1
      have hL : G.add (G.add (G.mul2 y) (G.neg (G.mul2 v))) (G.add (G.mul2 v) u) = G.add (G.mul2 y) u := by
        rw [G.add_assoc _ _ _ (G.mul2_lt hy) (G.neg_lt _ (G.mul2_lt hv)) (G.add_lt _ _ (G.mul2_lt hv) hu),
            ← G.add_assoc _ _ u (G.neg_lt _ (G.mul2_lt hv)) (G.mul2_lt hv) hu,
            G.neg_add (G.mul2_lt hv), G.zero_add hu]
      have hR : G.add (G.add x (G.neg u)) (G.add (G.mul2 v) u) = G.add (G.mul2 v) x := by
        rw [G.add_comm (G.mul2 v) u (G.mul2_lt hv) hu,
            G.add_assoc x (G.neg u) _ hx (G.neg_lt u hu) (G.add_lt _ _ hu (G.mul2_lt hv)),
            ← G.add_assoc (G.neg u) u _ (G.neg_lt u hu) hu (G.mul2_lt hv),
            G.neg_add hu, G.zero_add (G.mul2_lt hv), G.add_comm x _ hx (G.mul2_lt hv)]
      rw [hL, hR] at h1; exact h1
  -- The 8 cross-partition `sEE` terms match the 4 `qWPair` + 4 `2*diff` terms of `qGapPair`!
  have t1 : bInt (G.ext a c = G.ext b d) = bInt (G.sub b a = G.mul2 (G.sub d c)) := by
    apply bInt_iff
    rw [extEq ha hc hb hd, eq2Diff ha hc hb hd]
    constructor
    · intro h
      have := congrArg G.neg h
      rw [← G.mul2_neg (G.sub_lt hc hd), G.neg_sub hc hd, G.neg_sub ha hb] at this; exact this.symm
    · intro h
      have := congrArg G.neg h
      rw [← G.mul2_neg (G.sub_lt hd hc), G.neg_sub hd hc, G.neg_sub hb ha] at this; exact this.symm
  have t2 : bInt (G.ext a c = G.ext d b) = bInt (G.wpt b a = G.wpt c d) := by
    apply bInt_iff; rw [extEq ha hc hd hb]; unfold wpt
    exact ⟨Eq.symm, Eq.symm⟩
  have t3 : bInt (G.ext c a = G.ext b d) = bInt (G.wpt a b = G.wpt d c) := by
    apply bInt_iff; rw [extEq hc ha hb hd]; unfold wpt; rfl
  have t4 : bInt (G.ext c a = G.ext d b) = bInt (G.mul2 (G.sub b a) = G.sub d c) := by
    apply bInt_iff; rw [extEq hc ha hd hb, eq2Diff hc ha hd hb]
    constructor
    · intro h
      have := congrArg G.neg h
      rw [← G.mul2_neg (G.sub_lt ha hb), G.neg_sub ha hb, G.neg_sub hc hd] at this; exact this
    · intro h
      have := congrArg G.neg h
      rw [← G.mul2_neg (G.sub_lt hb ha), G.neg_sub hb ha, G.neg_sub hd hc] at this; exact this
  have t5 : bInt (G.ext a d = G.ext b c) = bInt (G.sub b a = G.mul2 (G.sub c d)) := by
    apply bInt_iff; rw [extEq ha hd hb hc, eq2Diff ha hd hb hc]
    constructor
    · intro h
      have := congrArg G.neg h
      rw [← G.mul2_neg (G.sub_lt hd hc), G.neg_sub hd hc, G.neg_sub ha hb] at this; exact this.symm
    · intro h
      have := congrArg G.neg h
      rw [← G.mul2_neg (G.sub_lt hc hd), G.neg_sub hc hd, G.neg_sub hb ha] at this; exact this.symm
  have t6 : bInt (G.ext a d = G.ext c b) = bInt (G.wpt b a = G.wpt d c) := by
    apply bInt_iff; rw [extEq ha hd hc hb]; unfold wpt
    exact ⟨Eq.symm, Eq.symm⟩
  have t7 : bInt (G.ext d a = G.ext b c) = bInt (G.wpt a b = G.wpt c d) := by
    apply bInt_iff; rw [extEq hd ha hb hc]; unfold wpt; rfl
  have t8 : bInt (G.ext d a = G.ext c b) = bInt (G.mul2 (G.sub b a) = G.sub c d) := by
    apply bInt_iff; rw [extEq hd ha hc hb, eq2Diff hd ha hc hb]
    constructor
    · intro h
      have := congrArg G.neg h
      rw [← G.mul2_neg (G.sub_lt ha hb), G.neg_sub ha hb, G.neg_sub hd hc] at this; exact this
    · intro h
      have := congrArg G.neg h
      rw [← G.mul2_neg (G.sub_lt hb ha), G.neg_sub hb ha, G.neg_sub hc hd] at this; exact this
  rw [eMid, eDiff1, eDiff2, t1, t2, t3, t4, t5, t6, t7, t8]
  omega

/-- Helper: `muGrp (unionRow2 (.two a b) (.two c d))` when `{a, b}` and `{c, d}` are disjoint. -/
theorem muGrp_disjoint_pairs {a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    G.muGrp (unionRow2 (.two a b) (.two c d)) =
    if G.is3AP a b c ∨ G.is3AP a b d ∨ G.is3AP a c d ∨ G.is3AP b c d then 0
    else 16 + 4 * G.sMM a b c d + 2 * G.sEE a b c d := by
  have ha : a < N := Nat.lt_trans hab hb
  have hc : c < N := Nat.lt_trans hcd hd
  -- `unionRow2 (.two a b) (.two c d)` sorts `(a, b, c, d)` into one of 6 orderings!
  have h1 := hdisj.1; have h2 := hdisj.2.1; have h3 := hdisj.2.2.1; have h4 := hdisj.2.2.2
  -- Helper showing the `if` value is invariant under adjacent swaps!
  let F (x y z w : Nat) : Int :=
    if G.is3AP x y z ∨ G.is3AP x y w ∨ G.is3AP x z w ∨ G.is3AP y z w then 0
    else 16 + 4 * G.sMM x y z w + 2 * G.sEE x y z w
  have F_12 : ∀ {x y z w}, x < N → y < N → z < N → w < N → F y x z w = F x y z w := by
    intro x y z w hx hy hz hw
    dsimp only [F]
    rw [G.sMM_swap12 hx hy, G.sEE_swap12]
    have hiff : (G.is3AP y x z ∨ G.is3AP y x w ∨ G.is3AP y z w ∨ G.is3AP x z w) ↔
                (G.is3AP x y z ∨ G.is3AP x y w ∨ G.is3AP x z w ∨ G.is3AP y z w) := by
      rw [G.is3AP_symm_ab hy hx, G.is3AP_symm_ab hy hx]
      constructor <;> (intro h; rcases h with h | h | h | h <;> simp [h])
    by_cases hp : G.is3AP x y z ∨ G.is3AP x y w ∨ G.is3AP x z w ∨ G.is3AP y z w
    · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
  have F_23 : ∀ {x y z w}, x < N → y < N → z < N → w < N → F x z y w = F x y z w := by
    intro x y z w hx hy hz hw
    dsimp only [F]
    rw [G.sMM_swap23 hy hz, G.sEE_swap23]
    have hiff : (G.is3AP x z y ∨ G.is3AP x z w ∨ G.is3AP x y w ∨ G.is3AP z y w) ↔
                (G.is3AP x y z ∨ G.is3AP x y w ∨ G.is3AP x z w ∨ G.is3AP y z w) := by
      rw [G.is3AP_symm_bc hz hy, G.is3AP_symm_ab hz hy]
      constructor <;> (intro h; rcases h with h | h | h | h <;> simp [h])
    by_cases hp : G.is3AP x y z ∨ G.is3AP x y w ∨ G.is3AP x z w ∨ G.is3AP y z w
    · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
  have F_34 : ∀ {x y z w}, x < N → y < N → z < N → w < N → F x y w z = F x y z w := by
    intro x y z w hx hy hz hw
    dsimp only [F]
    rw [G.sMM_swap34 hz hw, G.sEE_swap34]
    have hiff : (G.is3AP x y w ∨ G.is3AP x y z ∨ G.is3AP x w z ∨ G.is3AP y w z) ↔
                (G.is3AP x y z ∨ G.is3AP x y w ∨ G.is3AP x z w ∨ G.is3AP y z w) := by
      rw [G.is3AP_symm_bc hw hz, G.is3AP_symm_bc hw hz]
      constructor <;> (intro h; rcases h with h | h | h | h <;> simp [h])
    by_cases hp : G.is3AP x y z ∨ G.is3AP x y w ∨ G.is3AP x z w ∨ G.is3AP y z w
    · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
  change G.muGrp (unionRow2 (.two a b) (.two c d)) = F a b c d
  dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
  -- 6 total orderings of `(a < b)` interleaved with `(c < d)`
  by_cases hca : c < a
  · by_cases hda : d < a
    · have h5 : ¬ d < c := by omega
      have h6 : d ≠ c := by omega
      simp only [hca, hda, h5, h6, ite_true, ite_false]
      dsimp only [muGrp]
      change F c d a b = F a b c d
      rw [F_23 hc ha hd hb, F_12 ha hc hd hb, F_34 ha hc hb hd, F_23 ha hb hc hd]
    · by_cases hdb : d < b
      · have h5 : ¬ d < c := by omega
        have h6 : d ≠ c := by omega
        have h7 : d ≠ a := h2.symm
        simp only [hca, hda, hdb, h5, h6, h7, ite_true, ite_false]
        dsimp only [muGrp]
        change F c a d b = F a b c d
        rw [F_12 ha hc hd hb, F_34 ha hc hb hd, F_23 ha hb hc hd]
      · have h5 : ¬ d < c := by omega
        have h6 : d ≠ c := by omega
        have h7 : d ≠ a := h2.symm
        have h8 : d ≠ b := h4.symm
        simp only [hca, hda, hdb, h5, h6, h7, h8, ite_true, ite_false]
        dsimp only [muGrp]
        change F c a b d = F a b c d
        rw [F_12 ha hc hb hd, F_23 ha hb hc hd]
  · by_cases hcb : c < b
    · by_cases hdb : d < b
      · have h5 : ¬ d < a := by omega
        have h6 : d ≠ a := h2.symm
        have h7 : ¬ d < c := by omega
        have h8 : d ≠ c := by omega
        have h9 : c ≠ a := h1.symm
        simp only [hca, hcb, hdb, h5, h6, h7, h8, h9, ite_true, ite_false]
        dsimp only [muGrp]
        change F a c d b = F a b c d
        rw [F_34 ha hc hb hd, F_23 ha hb hc hd]
      · have h5 : ¬ d < a := by omega
        have h6 : d ≠ a := h2.symm
        have h7 : ¬ d < c := by omega
        have h8 : d ≠ c := by omega
        have h9 : c ≠ a := h1.symm
        have h10 : d ≠ b := h4.symm
        simp only [hca, hcb, hdb, h5, h6, h7, h8, h9, h10, ite_true, ite_false]
        dsimp only [muGrp]
        change F a c b d = F a b c d
        exact F_23 ha hb hc hd
    · have h5 : ¬ d < a := by omega
      have h6 : d ≠ a := h2.symm
      have h7 : ¬ d < b := by omega
      have h8 : d ≠ b := h4.symm
      have h9 : ¬ d < c := by omega
      have h10 : d ≠ c := by omega
      have h11 : c ≠ a := h1.symm
      have h12 : c ≠ b := h3.symm
      simp only [hca, hcb, h5, h6, h7, h8, h9, h10, h11, h12, ite_false]
      rfl

/-- Helper: `muGrp (unionRow2 (.two a b) (.two c d))` when `{a, b}` and `{c, d}` share one element. -/
theorem muGrp_overlap_pairs {a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N)
    (hne : ¬ (c = a ∧ d = b)) :
    (c = a → G.muGrp (unionRow2 (.two a b) (.two c d)) = if G.is3AP a b d then 0 else 208) ∧
    (d = a → G.muGrp (unionRow2 (.two a b) (.two c d)) = if G.is3AP a b c then 0 else 208) ∧
    (c = b → G.muGrp (unionRow2 (.two a b) (.two c d)) = if G.is3AP a b d then 0 else 208) ∧
    (d = b → G.muGrp (unionRow2 (.two a b) (.two c d)) = if G.is3AP a b c then 0 else 208) := by
  have ha : a < N := Nat.lt_trans hab hb
  have hc : c < N := Nat.lt_trans hcd hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hca; subst hca
    have hdb : d ≠ b := fun h => hne ⟨rfl, h⟩
    unfold unionRow2 Supp4.ofRow2 Supp4.insert
    have h1 : ¬ c < c := by omega
    have h2 : ¬ d < c := by omega
    have h3 : d ≠ c := by omega
    by_cases hlt : d < b
    · simp only [h1, h2, h3, hlt, ite_true, ite_false, muGrp]
      have hiff : G.is3AP c d b ↔ G.is3AP c b d := G.is3AP_symm_bc hd hb
      by_cases hp : G.is3AP c b d
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
    · simp only [h1, h2, h3, hlt, hdb, ite_true, ite_false, muGrp]
  · intro hda; subst hda
    dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    have h1 : ¬ d < c := by omega
    have h2 : d ≠ c := by omega
    have h3 : ¬ d < d := by omega
    simp only [hcd, h1, h2, h3, ite_true, ite_false]
    dsimp only [muGrp]
    have hiff : G.is3AP c d b ↔ G.is3AP d b c := by
      rw [G.is3AP_symm_ab hc hd, G.is3AP_symm_bc hc hb]
    by_cases hp : G.is3AP d b c
    · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
  · intro hcb; subst hcb
    dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    have h1 : ¬ c < a := by omega
    have h2 : c ≠ a := by omega
    have h3 : ¬ c < c := by omega
    have h4 : ¬ d < a := by omega
    have h5 : d ≠ a := by omega
    have h6 : ¬ d < c := by omega
    have h7 : d ≠ c := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ite_true, ite_false, muGrp]
  · intro hdb; subst hdb
    have hca : c ≠ a := fun h => hne ⟨h, rfl⟩
    dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    have h1 : ¬ d < a := by omega
    have h2 : d ≠ a := by omega
    have h3 : ¬ d < c := by omega
    have h4 : d ≠ c := by omega
    have h5 : ¬ d < d := by omega
    by_cases hlt : c < a
    · simp only [hlt, h1, h2, h3, h4, h5, ite_true, ite_false]
      dsimp only [muGrp]
      have hiff : G.is3AP c a d ↔ G.is3AP a d c := by
        rw [G.is3AP_symm_ab hc ha, G.is3AP_symm_bc hc hd]
      by_cases hp : G.is3AP a d c
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
    · simp only [hlt, hca, hcd, h1, h2, h3, h4, h5, ite_true, ite_false]
      dsimp only [muGrp]
      have hiff : G.is3AP a c d ↔ G.is3AP a d c := G.is3AP_symm_bc hc hd
      by_cases hp : G.is3AP a d c
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]

/-! ## Section 6. Line-Intersection Uniqueness & Uniform `≤ 2016 < 2288` Row-Sum Bound -/

/-- The 4 overlap lines (`c=a, d=a, c=b, d=b`). -/
def ovLine (o a b c d : Nat) : Prop :=
  match o with
  | 0 => c = a
  | 1 => d = a
  | 2 => c = b
  | _ => d = b

instance (o a b c d : Nat) : Decidable (ovLine o a b c d) := by
  unfold ovLine; split <;> infer_instance

/-- The 6 overlap-3-AP pairs (`{a, x}` or `{b, x}` with `x ∈ {mid(a,b), ext(a,b), ext(b,a)}`). -/
def ovAPLine (k a b c d : Nat) : Prop :=
  match k with
  | 0 => (c = a ∧ d = G.mid a b) ∨ (d = a ∧ c = G.mid a b)
  | 1 => (c = a ∧ d = G.ext a b) ∨ (d = a ∧ c = G.ext a b)
  | 2 => (c = a ∧ d = G.ext b a) ∨ (d = a ∧ c = G.ext b a)
  | 3 => (c = b ∧ d = G.mid a b) ∨ (d = b ∧ c = G.mid a b)
  | 4 => (c = b ∧ d = G.ext a b) ∨ (d = b ∧ c = G.ext a b)
  | _ => (c = b ∧ d = G.ext b a) ∨ (d = b ∧ c = G.ext b a)

instance (k a b c d : Nat) : Decidable (G.ovAPLine k a b c d) := by
  unfold ovAPLine; split <;> infer_instance

theorem ovAPLine_unique {a b c1 d1 c2 d2 k : Nat}
    (h1 : c1 < d1) (h2 : c2 < d2)
    (p1 : G.ovAPLine k a b c1 d1) (p2 : G.ovAPLine k a b c2 d2) :
    c1 = c2 ∧ d1 = d2 := by
  have hpair : ∀ {u v : Nat},
      ((c1 = u ∧ d1 = v) ∨ (d1 = u ∧ c1 = v)) →
      ((c2 = u ∧ d2 = v) ∨ (d2 = u ∧ c2 = v)) → c1 = c2 ∧ d1 = d2 := by
    intro u v q1 q2; rcases q1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases q2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  match k, p1, p2 with
  | 0, p1, p2 => exact hpair p1 p2
  | 1, p1, p2 => exact hpair p1 p2
  | 2, p1, p2 => exact hpair p1 p2
  | 3, p1, p2 => exact hpair p1 p2
  | 4, p1, p2 => exact hpair p1 p2
  | _ + 5, p1, p2 => exact hpair p1 p2

/-- The 12 3-AP lines on `(c, d)` relative to `(a, b)`:
    - `0..2`: `c ∈ {mid(a,b), ext(a,b), ext(b,a)}` (`I1`)
    - `3..5`: `d ∈ {mid(a,b), ext(a,b), ext(b,a)}` (`I2`)
    - `6..8`: `a ∈ {mid(c,d), ext(c,d), ext(d,c)}` (`I3`)
    - `9..11`: `b ∈ {mid(c,d), ext(c,d), ext(d,c)}` (`I4`). -/
def apLine (k a b c d : Nat) : Prop :=
  match k with
  | 0 => c = G.mid a b
  | 1 => c = G.ext a b
  | 2 => c = G.ext b a
  | 3 => d = G.mid a b
  | 4 => d = G.ext a b
  | 5 => d = G.ext b a
  | 6 => a = G.mid c d
  | 7 => a = G.ext c d
  | 8 => a = G.ext d c
  | 9 => b = G.mid c d
  | 10 => b = G.ext c d
  | _ => b = G.ext d c

instance (k a b c d : Nat) : Decidable (G.apLine k a b c d) := by
  unfold apLine; split <;> infer_instance

/-- The 15 shadow lines (`1` midpoint + `4` outer + `4` W + `6` gap) with weights summing to `36`. -/
def shLine (s a b c d : Nat) : Prop :=
  match s with
  | 0 => G.mid a b = G.mid c d
  | 1 => G.ext a b = G.ext c d
  | 2 => G.ext a b = G.ext d c
  | 3 => G.ext b a = G.ext c d
  | 4 => G.ext b a = G.ext d c
  | 5 => G.wpt a b = G.wpt c d
  | 6 => G.wpt a b = G.wpt d c
  | 7 => G.wpt b a = G.wpt c d
  | 8 => G.wpt b a = G.wpt d c
  | 9 => G.sub b a = G.sub d c
  | 10 => G.sub b a = G.sub c d
  | 11 => G.sub b a = G.mul2 (G.sub d c)
  | 12 => G.sub b a = G.mul2 (G.sub c d)
  | 13 => G.mul2 (G.sub b a) = G.sub d c
  | _ => G.mul2 (G.sub b a) = G.sub c d

instance (s a b c d : Nat) : Decidable (G.shLine s a b c d) := by
  unfold shLine; split <;> infer_instance

def shWeight : Nat → Int
  | 0 => 4
  | 9 => 4
  | 10 => 4
  | _ => 2

/-- Shadow sum `shSum G a b c d` equals `4*mid + 2*sEEPair + 2*qWPair + 2*qGapPair` identically! -/
def shSum (a b c d : Nat) : Int :=
  sumRange 15 (fun s => shWeight s * bInt (G.shLine s a b c d))

theorem shSum_eq (a b c d : Nat) :
    G.shSum a b c d =
    4 * bInt (G.mid a b = G.mid c d) + 2 * G.sEEPair a b c d +
    2 * G.qWPair a b c d + 2 * G.qGapPair a b c d := by
  unfold shSum
  simp only [sumRange, Int.zero_add, shWeight, shLine, sEEPair, qWPair, qGapPair]
  omega

theorem shSum_nonneg (a b c d : Nat) : 0 ≤ G.shSum a b c d := by
  unfold shSum
  apply sumRange_nonneg; intro s _
  have hw : 0 ≤ shWeight s := by
    match s with | 0 | 9 | 10 => decide | _ => unfold shWeight; split <;> decide
  exact Int.mul_nonneg hw (bInt_nonneg _)

/-! ### Elementary Linear-System Uniqueness Solvers on `AbelianGroup6` -/

/-- Solve `c` fixed + ANY linear relation on `(c, d)` with coefficient `∈ {±1, ±2}` on `d`. -/
private theorem eq_of_c_fixed_add {c d1 d2 : Nat} (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h : G.add c d1 = G.add c d2) : d1 = d2 := G.add_left_cancel hc hd1 hd2 h

private theorem eq_of_d_fixed_add {c1 c2 d : Nat} (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h : G.add c1 d = G.add c2 d) : c1 = c2 := G.add_right_cancel hc1 hc2 hd h

private theorem eq_of_c_fixed_mid {c d1 d2 : Nat} (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h : G.mid c d1 = G.mid c d2) : d1 = d2 := by
  have h1 : G.add c d1 = G.add c d2 := by rw [← G.mul2_mid hc hd1, ← G.mul2_mid hc hd2, h]
  exact G.add_left_cancel hc hd1 hd2 h1

private theorem eq_of_d_fixed_mid {c1 c2 d : Nat} (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h : G.mid c1 d = G.mid c2 d) : c1 = c2 := by
  have h1 : G.add c1 d = G.add c2 d := by rw [← G.mul2_mid hc1 hd, ← G.mul2_mid hc2 hd, h]
  exact G.add_right_cancel hc1 hc2 hd h1

private theorem eq_of_c_fixed_ext1 {c d1 d2 : Nat} (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h : G.ext c d1 = G.ext c d2) : d1 = d2 := by
  have h1 := (G.ext_eq_iff hc hd1 (G.ext_lt hc hd1)).mp rfl
  have h2 := (G.ext_eq_iff hc hd2 (G.ext_lt hc hd1)).mp h.symm
  exact G.mul2_inj hd1 hd2 (h1.symm.trans h2)

private theorem eq_of_c_fixed_ext2 {c d1 d2 : Nat} (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h : G.ext d1 c = G.ext d2 c) : d1 = d2 := by
  have h1 := (G.ext_eq_iff hd1 hc (G.ext_lt hd1 hc)).mp rfl
  have h2 := (G.ext_eq_iff hd2 hc (G.ext_lt hd1 hc)).mp h.symm
  exact G.add_right_cancel hd1 hd2 (G.ext_lt hd1 hc) (h1.trans h2.symm)

private theorem eq_of_d_fixed_ext1 {c1 c2 d : Nat} (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h : G.ext c1 d = G.ext c2 d) : c1 = c2 := G.eq_of_c_fixed_ext2 hd hc1 hc2 h

private theorem eq_of_d_fixed_ext2 {c1 c2 d : Nat} (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h : G.ext d c1 = G.ext d c2) : c1 = c2 := G.eq_of_c_fixed_ext1 hd hc1 hc2 h

private theorem eq_of_c_fixed_wpt1 {c d1 d2 : Nat} (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h : G.wpt c d1 = G.wpt c d2) : d1 = d2 := G.add_left_cancel (G.mul2_lt hc) hd1 hd2 h

private theorem eq_of_c_fixed_wpt2 {c d1 d2 : Nat} (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h : G.wpt d1 c = G.wpt d2 c) : d1 = d2 :=
  G.mul2_inj hd1 hd2 (G.add_right_cancel (G.mul2_lt hd1) (G.mul2_lt hd2) hc h)

private theorem eq_of_d_fixed_wpt1 {c1 c2 d : Nat} (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h : G.wpt c1 d = G.wpt c2 d) : c1 = c2 := G.eq_of_c_fixed_wpt2 hd hc1 hc2 h

private theorem eq_of_d_fixed_wpt2 {c1 c2 d : Nat} (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h : G.wpt d c1 = G.wpt d c2) : c1 = c2 := G.eq_of_c_fixed_wpt1 hd hc1 hc2 h

private theorem eq_of_c_fixed_sub1 {c d1 d2 : Nat} (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h : G.sub d1 c = G.sub d2 c) : d1 = d2 := G.add_right_cancel hd1 hd2 (G.neg_lt c hc) h

private theorem eq_of_c_fixed_sub2 {c d1 d2 : Nat} (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h : G.sub c d1 = G.sub c d2) : d1 = d2 :=
  G.neg_inj hd1 hd2 (G.add_left_cancel hc (G.neg_lt d1 hd1) (G.neg_lt d2 hd2) h)

private theorem eq_of_d_fixed_sub1 {c1 c2 d : Nat} (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h : G.sub d c1 = G.sub d c2) : c1 = c2 := G.eq_of_c_fixed_sub2 hd hc1 hc2 h

private theorem eq_of_d_fixed_sub2 {c1 c2 d : Nat} (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h : G.sub c1 d = G.sub c2 d) : c1 = c2 := G.eq_of_c_fixed_sub1 hd hc1 hc2 h

/-- Universal uniqueness when `c` is fixed (`c1 = c2`) and any shadow line `s` holds! -/
theorem c_fixed_shLine_unique {a b c d1 d2 s : Nat}
    (hc : c < N) (hd1 : d1 < N) (hd2 : d2 < N)
    (h1 : G.shLine s a b c d1) (h2 : G.shLine s a b c d2) : d1 = d2 := by
  match s, h1, h2 with
  | 0, h1, h2 => exact G.eq_of_c_fixed_mid hc hd1 hd2 (h1.symm.trans h2)
  | 1, h1, h2 => exact G.eq_of_c_fixed_ext1 hc hd1 hd2 (h1.symm.trans h2)
  | 2, h1, h2 => exact G.eq_of_c_fixed_ext2 hc hd1 hd2 (h1.symm.trans h2)
  | 3, h1, h2 => exact G.eq_of_c_fixed_ext1 hc hd1 hd2 (h1.symm.trans h2)
  | 4, h1, h2 => exact G.eq_of_c_fixed_ext2 hc hd1 hd2 (h1.symm.trans h2)
  | 5, h1, h2 => exact G.eq_of_c_fixed_wpt1 hc hd1 hd2 (h1.symm.trans h2)
  | 6, h1, h2 => exact G.eq_of_c_fixed_wpt2 hc hd1 hd2 (h1.symm.trans h2)
  | 7, h1, h2 => exact G.eq_of_c_fixed_wpt1 hc hd1 hd2 (h1.symm.trans h2)
  | 8, h1, h2 => exact G.eq_of_c_fixed_wpt2 hc hd1 hd2 (h1.symm.trans h2)
  | 9, h1, h2 => exact G.eq_of_c_fixed_sub1 hc hd1 hd2 (h1.symm.trans h2)
  | 10, h1, h2 => exact G.eq_of_c_fixed_sub2 hc hd1 hd2 (h1.symm.trans h2)
  | 11, h1, h2 => exact G.eq_of_c_fixed_sub1 hc hd1 hd2 (G.mul2_inj (G.sub_lt hd1 hc) (G.sub_lt hd2 hc) (h1.symm.trans h2))
  | 12, h1, h2 => exact G.eq_of_c_fixed_sub2 hc hd1 hd2 (G.mul2_inj (G.sub_lt hc hd1) (G.sub_lt hc hd2) (h1.symm.trans h2))
  | 13, h1, h2 => exact G.eq_of_c_fixed_sub1 hc hd1 hd2 (h1.symm.trans h2)
  | _ + 14, h1, h2 => exact G.eq_of_c_fixed_sub2 hc hd1 hd2 (h1.symm.trans h2)

/-- Universal uniqueness when `d` is fixed (`d1 = d2`) and any shadow line `s` holds! -/
theorem d_fixed_shLine_unique {a b c1 c2 d s : Nat}
    (hc1 : c1 < N) (hc2 : c2 < N) (hd : d < N)
    (h1 : G.shLine s a b c1 d) (h2 : G.shLine s a b c2 d) : c1 = c2 := by
  match s, h1, h2 with
  | 0, h1, h2 => exact G.eq_of_d_fixed_mid hc1 hc2 hd (h1.symm.trans h2)
  | 1, h1, h2 => exact G.eq_of_d_fixed_ext1 hc1 hc2 hd (h1.symm.trans h2)
  | 2, h1, h2 => exact G.eq_of_d_fixed_ext2 hc1 hc2 hd (h1.symm.trans h2)
  | 3, h1, h2 => exact G.eq_of_d_fixed_ext1 hc1 hc2 hd (h1.symm.trans h2)
  | 4, h1, h2 => exact G.eq_of_d_fixed_ext2 hc1 hc2 hd (h1.symm.trans h2)
  | 5, h1, h2 => exact G.eq_of_d_fixed_wpt1 hc1 hc2 hd (h1.symm.trans h2)
  | 6, h1, h2 => exact G.eq_of_d_fixed_wpt2 hc1 hc2 hd (h1.symm.trans h2)
  | 7, h1, h2 => exact G.eq_of_d_fixed_wpt1 hc1 hc2 hd (h1.symm.trans h2)
  | 8, h1, h2 => exact G.eq_of_d_fixed_wpt2 hc1 hc2 hd (h1.symm.trans h2)
  | 9, h1, h2 => exact G.eq_of_d_fixed_sub1 hc1 hc2 hd (h1.symm.trans h2)
  | 10, h1, h2 => exact G.eq_of_d_fixed_sub2 hc1 hc2 hd (h1.symm.trans h2)
  | 11, h1, h2 => exact G.eq_of_d_fixed_sub1 hc1 hc2 hd (G.mul2_inj (G.sub_lt hd hc1) (G.sub_lt hd hc2) (h1.symm.trans h2))
  | 12, h1, h2 => exact G.eq_of_d_fixed_sub2 hc1 hc2 hd (G.mul2_inj (G.sub_lt hc1 hd) (G.sub_lt hc2 hd) (h1.symm.trans h2))
  | 13, h1, h2 => exact G.eq_of_d_fixed_sub1 hc1 hc2 hd (h1.symm.trans h2)
  | _ + 14, h1, h2 => exact G.eq_of_d_fixed_sub2 hc1 hc2 hd (h1.symm.trans h2)

theorem ovLine_shLine_unique {a b c1 d1 c2 d2 o s : Nat}
    (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (h1 : ovLine o a b c1 d1 ∧ G.shLine s a b c1 d1)
    (h2 : ovLine o a b c2 d2 ∧ G.shLine s a b c2 d2) :
    c1 = c2 ∧ d1 = d2 := by
  match o, h1, h2 with
  | 0, ⟨ho1, hs1⟩, ⟨ho2, hs2⟩ =>
    have hcc : c1 = c2 := ho1.trans ho2.symm; subst hcc
    exact ⟨rfl, G.c_fixed_shLine_unique hc1 hd1 hd2 hs1 hs2⟩
  | 1, ⟨ho1, hs1⟩, ⟨ho2, hs2⟩ =>
    have hdd : d1 = d2 := ho1.trans ho2.symm; subst hdd
    exact ⟨G.d_fixed_shLine_unique hc1 hc2 hd1 hs1 hs2, rfl⟩
  | 2, ⟨ho1, hs1⟩, ⟨ho2, hs2⟩ =>
    have hcc : c1 = c2 := ho1.trans ho2.symm; subst hcc
    exact ⟨rfl, G.c_fixed_shLine_unique hc1 hd1 hd2 hs1 hs2⟩
  | _ + 3, ⟨ho1, hs1⟩, ⟨ho2, hs2⟩ =>
    have hdd : d1 = d2 := ho1.trans ho2.symm; subst hdd
    exact ⟨G.d_fixed_shLine_unique hc1 hc2 hd1 hs1 hs2, rfl⟩

private theorem solve_add_ext {c1 d1 c2 d2 : Nat} (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (hadd : G.add c1 d1 = G.add c2 d2) (hext : G.ext c1 d1 = G.ext c2 d2) : c1 = c2 ∧ d1 = d2 := by
  have h1 : G.mul3 d1 = G.mul3 d2 := by
    have hsub := congrArg (fun t => G.add t (G.add c1 d1)) hext
    have hL : G.add (G.ext c1 d1) (G.add c1 d1) = G.mul3 d1 := by
      unfold ext sub mul3
      rw [← G.add_assoc _ c1 d1 (G.add_lt _ _ (G.mul2_lt hd1) (G.neg_lt c1 hc1)) hc1 hd1,
          G.add_assoc (G.mul2 d1) (G.neg c1) c1 (G.mul2_lt hd1) (G.neg_lt c1 hc1) hc1,
          G.neg_add hc1, G.add_zero _ (G.mul2_lt hd1)]; rfl
    have hR : G.add (G.ext c2 d2) (G.add c2 d2) = G.mul3 d2 := by
      unfold ext sub mul3
      rw [← G.add_assoc _ c2 d2 (G.add_lt _ _ (G.mul2_lt hd2) (G.neg_lt c2 hc2)) hc2 hd2,
          G.add_assoc (G.mul2 d2) (G.neg c2) c2 (G.mul2_lt hd2) (G.neg_lt c2 hc2) hc2,
          G.neg_add hc2, G.add_zero _ (G.mul2_lt hd2)]; rfl
    rw [hL, hadd, hR] at hsub; exact hsub
  have hd : d1 = d2 := G.mul3_inj hd1 hd2 h1
  subst hd
  exact ⟨G.add_right_cancel hc1 hc2 hd1 hadd, rfl⟩

private theorem solve_add_wpt {c1 d1 c2 d2 : Nat} (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (hadd : G.add c1 d1 = G.add c2 d2) (hwpt : G.wpt c1 d1 = G.wpt c2 d2) : c1 = c2 ∧ d1 = d2 := by
  unfold wpt mul2 at hwpt
  rw [G.add_assoc c1 c1 d1 hc1 hc1 hd1, G.add_assoc c2 c2 d2 hc2 hc2 hd2, hadd] at hwpt
  have hc : c1 = c2 := G.add_right_cancel hc1 hc2 (G.add_lt c2 d2 hc2 hd2) hwpt
  subst hc
  exact ⟨rfl, G.add_left_cancel hc1 hd1 hd2 hadd⟩

private theorem solve_add_sub {c1 d1 c2 d2 : Nat} (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (hadd : G.add c1 d1 = G.add c2 d2) (hsub : G.sub d1 c1 = G.sub d2 c2) : c1 = c2 ∧ d1 = d2 := by
  have h1 : G.mul2 d1 = G.mul2 d2 := by
    have hL : G.add (G.sub d1 c1) (G.add c1 d1) = G.mul2 d1 := by
      unfold sub mul2
      rw [G.add_assoc d1 (G.neg c1) _ hd1 (G.neg_lt c1 hc1) (G.add_lt c1 d1 hc1 hd1),
          ← G.add_assoc (G.neg c1) c1 d1 (G.neg_lt c1 hc1) hc1 hd1, G.neg_add hc1, G.zero_add hd1]
    have hR : G.add (G.sub d2 c2) (G.add c2 d2) = G.mul2 d2 := by
      unfold sub mul2
      rw [G.add_assoc d2 (G.neg c2) _ hd2 (G.neg_lt c2 hc2) (G.add_lt c2 d2 hc2 hd2),
          ← G.add_assoc (G.neg c2) c2 d2 (G.neg_lt c2 hc2) hc2 hd2, G.neg_add hc2, G.zero_add hd2]
    rw [← hL, ← hR, hsub, hadd]
  have hd : d1 = d2 := G.mul2_inj hd1 hd2 h1
  subst hd
  exact ⟨G.add_right_cancel hc1 hc2 hd1 hadd, rfl⟩

private theorem solve_ext_ext {c1 d1 c2 d2 : Nat} (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (he1 : G.ext c1 d1 = G.ext c2 d2) (he2 : G.ext d1 c1 = G.ext d2 c2) : c1 = c2 ∧ d1 = d2 := by
  have hadd : G.add c1 d1 = G.add c2 d2 := by
    have hL : G.add (G.ext c1 d1) (G.ext d1 c1) = G.add c1 d1 := by
      unfold ext sub mul2
      calc G.add (G.add (G.add d1 d1) (G.neg c1)) (G.add (G.add c1 c1) (G.neg d1))
          = G.add (G.add (G.add d1 d1) (G.neg d1)) (G.add (G.add c1 c1) (G.neg c1)) := by
              rw [G.add_swap (G.add_lt d1 d1 hd1 hd1) (G.neg_lt c1 hc1) (G.add_lt c1 c1 hc1 hc1) (G.neg_lt d1 hd1),
                  G.add_comm (G.add d1 d1) (G.add c1 c1) (G.add_lt d1 d1 hd1 hd1) (G.add_lt c1 c1 hc1 hc1),
                  G.add_swap (G.add_lt c1 c1 hc1 hc1) (G.add_lt d1 d1 hd1 hd1) (G.neg_lt c1 hc1) (G.neg_lt d1 hd1),
                  G.add_comm (G.add (G.add c1 c1) (G.neg c1)) _
                    (G.add_lt _ _ (G.add_lt c1 c1 hc1 hc1) (G.neg_lt c1 hc1))
                    (G.add_lt _ _ (G.add_lt d1 d1 hd1 hd1) (G.neg_lt d1 hd1))]
        _ = G.add d1 c1 := by
              rw [G.add_assoc d1 d1 (G.neg d1) hd1 hd1 (G.neg_lt d1 hd1), G.add_neg d1 hd1, G.add_zero d1 hd1,
                  G.add_assoc c1 c1 (G.neg c1) hc1 hc1 (G.neg_lt c1 hc1), G.add_neg c1 hc1, G.add_zero c1 hc1]
        _ = G.add c1 d1 := G.add_comm d1 c1 hd1 hc1
    have hR : G.add (G.ext c2 d2) (G.ext d2 c2) = G.add c2 d2 := by
      unfold ext sub mul2
      calc G.add (G.add (G.add d2 d2) (G.neg c2)) (G.add (G.add c2 c2) (G.neg d2))
          = G.add (G.add (G.add d2 d2) (G.neg d2)) (G.add (G.add c2 c2) (G.neg c2)) := by
              rw [G.add_swap (G.add_lt d2 d2 hd2 hd2) (G.neg_lt c2 hc2) (G.add_lt c2 c2 hc2 hc2) (G.neg_lt d2 hd2),
                  G.add_comm (G.add d2 d2) (G.add c2 c2) (G.add_lt d2 d2 hd2 hd2) (G.add_lt c2 c2 hc2 hc2),
                  G.add_swap (G.add_lt c2 c2 hc2 hc2) (G.add_lt d2 d2 hd2 hd2) (G.neg_lt c2 hc2) (G.neg_lt d2 hd2),
                  G.add_comm (G.add (G.add c2 c2) (G.neg c2)) _
                    (G.add_lt _ _ (G.add_lt c2 c2 hc2 hc2) (G.neg_lt c2 hc2))
                    (G.add_lt _ _ (G.add_lt d2 d2 hd2 hd2) (G.neg_lt d2 hd2))]
        _ = G.add d2 c2 := by
              rw [G.add_assoc d2 d2 (G.neg d2) hd2 hd2 (G.neg_lt d2 hd2), G.add_neg d2 hd2, G.add_zero d2 hd2,
                  G.add_assoc c2 c2 (G.neg c2) hc2 hc2 (G.neg_lt c2 hc2), G.add_neg c2 hc2, G.add_zero c2 hc2]
        _ = G.add c2 d2 := G.add_comm d2 c2 hd2 hc2
    rw [← hL, ← hR, he1, he2]
  exact G.solve_add_ext hc1 hd1 hc2 hd2 hadd he1

private theorem solve_ext_wpt_swap {c1 d1 c2 d2 : Nat} (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (he : G.ext c1 d1 = G.ext c2 d2) (hw : G.wpt d1 c1 = G.wpt d2 c2) : c1 = c2 ∧ d1 = d2 := by
  have h4 : G.mul2 (G.mul2 d1) = G.mul2 (G.mul2 d2) := by
    have hL : G.add (G.ext c1 d1) (G.wpt d1 c1) = G.mul2 (G.mul2 d1) := by
      unfold ext wpt sub mul2
      rw [G.add_swap (G.add_lt d1 d1 hd1 hd1) (G.neg_lt c1 hc1) (G.add_lt d1 d1 hd1 hd1) hc1,
          G.neg_add hc1, G.add_zero _ (G.add_lt _ _ (G.add_lt d1 d1 hd1 hd1) (G.add_lt d1 d1 hd1 hd1))]
    have hR : G.add (G.ext c2 d2) (G.wpt d2 c2) = G.mul2 (G.mul2 d2) := by
      unfold ext wpt sub mul2
      rw [G.add_swap (G.add_lt d2 d2 hd2 hd2) (G.neg_lt c2 hc2) (G.add_lt d2 d2 hd2 hd2) hc2,
          G.neg_add hc2, G.add_zero _ (G.add_lt _ _ (G.add_lt d2 d2 hd2 hd2) (G.add_lt d2 d2 hd2 hd2))]
    rw [← hL, ← hR, he, hw]
  have hd : d1 = d2 := G.mul2_inj hd1 hd2 (G.mul2_inj (G.mul2_lt hd1) (G.mul2_lt hd2) h4)
  subst hd
  exact ⟨G.eq_of_d_fixed_ext1 hc1 hc2 hd1 he, rfl⟩

private theorem solve_ext_sub {c1 d1 c2 d2 : Nat} (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (he : G.ext c1 d1 = G.ext c2 d2) (hs : G.sub d1 c1 = G.sub d2 c2) : c1 = c2 ∧ d1 = d2 := by
  have hE : ∀ {c d : Nat}, c < N → d < N → G.ext c d = G.add (G.sub d c) d := by
    intro c d hc hd; unfold ext sub mul2
    rw [G.add_assoc d d (G.neg c) hd hd (G.neg_lt c hc),
        G.add_comm d (G.add d (G.neg c)) hd (G.add_lt d (G.neg c) hd (G.neg_lt c hc))]
  rw [hE hc1 hd1, hE hc2 hd2, hs] at he
  have hd : d1 = d2 := G.add_left_cancel (G.sub_lt hd2 hc2) hd1 hd2 he
  subst hd
  exact ⟨G.eq_of_d_fixed_sub1 hc1 hc2 hd1 hs, rfl⟩

private theorem solve_ext_wpt_det5 {a b c1 d1 c2 d2 x w : Nat}
    (h5 : G.HasUniformFive)
    (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (hx : x = a ∨ x = b) (hw : w = G.wpt a b ∨ w = G.wpt b a)
    (he1 : x = G.ext c1 d1) (hw1 : w = G.wpt c1 d1)
    (he2 : x = G.ext c2 d2) (hw2 : w = G.wpt c2 d2) : c1 = c2 ∧ d1 = d2 := by
  have h5id : ∀ {c d : Nat}, c < N → d < N →
      G.add (G.mul5 c) (G.ext c d) = G.mul2 (G.wpt c d) := by
    intro c d hc hd
    unfold mul5 ext wpt sub
    have h4c := G.mul2_lt (G.mul2_lt hc)
    calc G.add (G.add (G.mul2 (G.mul2 c)) c) (G.add (G.mul2 d) (G.neg c))
        = G.add (G.add (G.mul2 (G.mul2 c)) (G.mul2 d)) (G.add c (G.neg c)) :=
            G.add_swap h4c hc (G.mul2_lt hd) (G.neg_lt c hc)
      _ = G.add (G.mul2 (G.mul2 c)) (G.mul2 d) := by
            rw [G.add_neg c hc, G.add_zero _ (G.add_lt _ _ h4c (G.mul2_lt hd))]
      _ = G.mul2 (G.add (G.mul2 c) d) := (G.mul2_add (G.mul2_lt hc) hd).symm
  cases h5 with
  | inl hinj =>
    have h1 := h5id hc1 hd1; rw [← he1, ← hw1] at h1
    have h2 := h5id hc2 hd2; rw [← he2, ← hw2] at h2
    have hxx : x < N := by rcases hx with h | h <;> rw [h] <;> assumption
    have hc : c1 = c2 := hinj c1 c2 hc1 hc2 (G.add_right_cancel (G.mul5_lt hc1) (G.mul5_lt hc2) hxx (h1.trans h2.symm))
    subst hc
    exact ⟨rfl, G.eq_of_c_fixed_wpt1 hc1 hd1 hd2 (hw1.symm.trans hw2)⟩
  | inr hzero =>
    have h1 := h5id hc1 hd1
    rw [hzero c1 hc1, G.zero_add (G.ext_lt hc1 hd1), ← he1, ← hw1] at h1
    exfalso
    have hcase1 : ∀ {u v : Nat}, u < N → v < N → u ≠ v → u = G.mul2 (G.wpt u v) → False := by
      intro u v hu hv huv heq
      have h2 : G.mul2 u = G.mul2 v := by
        have h3 : G.add (G.mul5 u) (G.mul2 v) = G.add u u := by
          unfold mul5
          rw [G.add_comm (G.mul2 (G.mul2 u)) u (G.mul2_lt (G.mul2_lt hu)) hu,
              G.add_assoc u _ _ hu (G.mul2_lt (G.mul2_lt hu)) (G.mul2_lt hv),
              ← G.mul2_add (G.mul2_lt hu) hv]
          exact congrArg (G.add u) heq.symm
        rw [hzero u hu, G.zero_add (G.mul2_lt hv)] at h3; exact h3.symm
      exact huv (G.mul2_inj hu hv h2)
    have hcase2 : ∀ {u v : Nat}, u < N → v < N → u ≠ v → u = G.mul2 (G.wpt v u) → False := by
      intro u v hu hv huv heq
      have h2 : G.add (G.mul5 v) u = v := by
        have h3 : G.add (G.mul2 (G.mul2 v)) (G.mul2 u) = u := by
          rw [← G.mul2_add (G.mul2_lt hv) hu]; exact heq.symm
        have h4 : G.add (G.mul2 (G.mul2 v)) u = G.zero := by
          apply G.add_right_cancel (G.add_lt _ _ (G.mul2_lt (G.mul2_lt hv)) hu) G.zero_lt hu
          rw [G.zero_add hu, G.add_assoc _ u u (G.mul2_lt (G.mul2_lt hv)) hu hu]; exact h3
        calc G.add (G.mul5 v) u
            = G.add (G.add (G.mul2 (G.mul2 v)) u) v := by
                unfold mul5; rw [G.add_assoc _ v u (G.mul2_lt (G.mul2_lt hv)) hv hu,
                  G.add_comm v u hv hu, ← G.add_assoc _ u v (G.mul2_lt (G.mul2_lt hv)) hu hv]
          _ = v := by rw [h4, G.zero_add hv]
      rw [hzero v hv, G.zero_add hu] at h2; exact huv h2
    rcases hx with hx | hx <;> rcases hw with hw | hw
    · rw [hx, hw] at h1; exact hcase1 ha hb hab h1
    · rw [hx, hw] at h1; exact hcase2 ha hb hab h1
    · rw [hx, hw] at h1; exact hcase2 hb ha hab.symm h1
    · rw [hx, hw] at h1; exact hcase1 hb ha hab.symm h1

/-- Every `(apLine k, shLine s)` intersection has AT MOST ONE solution `(c, d)` under `HasUniformFive`! -/
theorem apLine_shLine_unique (h5 : G.HasUniformFive) {a b c1 d1 c2 d2 k s : Nat}
    (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (hk : k < 12) (hs : s < 15)
    (p1 : G.apLine k a b c1 d1 ∧ G.shLine s a b c1 d1)
    (p2 : G.apLine k a b c2 d2 ∧ G.shLine s a b c2 d2) :
    c1 = c2 ∧ d1 = d2 := by
  have handle_mid : ∀ {x : Nat}, x = a ∨ x = b →
      x = G.mid c1 d1 → x = G.mid c2 d2 → c1 = c2 ∧ d1 = d2 := by
    intro x hx hm1 hm2
    have hadd : G.add c1 d1 = G.add c2 d2 := by
      rw [← G.mul2_mid hc1 hd1, ← G.mul2_mid hc2 hd2, ← hm1, ← hm2]
    match s, p1.2, p2.2 with
    | 0, hsh1, _ =>
      exfalso
      have heq : G.mid a b = x := hsh1.trans hm1.symm
      rcases hx with rfl | rfl
      · exact G.mid_ne_left ha hb hab heq
      · exact G.mid_ne_right ha hb hab heq
    | 1, hsh1, hsh2 => exact G.solve_add_ext hc1 hd1 hc2 hd2 hadd (hsh1.symm.trans hsh2)
    | 2, hsh1, hsh2 =>
      have h := G.solve_add_ext hd1 hc1 hd2 hc2
        (by rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2]; exact hadd) (hsh1.symm.trans hsh2)
      exact ⟨h.2, h.1⟩
    | 3, hsh1, hsh2 => exact G.solve_add_ext hc1 hd1 hc2 hd2 hadd (hsh1.symm.trans hsh2)
    | 4, hsh1, hsh2 =>
      have h := G.solve_add_ext hd1 hc1 hd2 hc2
        (by rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2]; exact hadd) (hsh1.symm.trans hsh2)
      exact ⟨h.2, h.1⟩
    | 5, hsh1, hsh2 => exact G.solve_add_wpt hc1 hd1 hc2 hd2 hadd (hsh1.symm.trans hsh2)
    | 6, hsh1, hsh2 =>
      have h := G.solve_add_wpt hd1 hc1 hd2 hc2
        (by rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2]; exact hadd) (hsh1.symm.trans hsh2)
      exact ⟨h.2, h.1⟩
    | 7, hsh1, hsh2 => exact G.solve_add_wpt hc1 hd1 hc2 hd2 hadd (hsh1.symm.trans hsh2)
    | 8, hsh1, hsh2 =>
      have h := G.solve_add_wpt hd1 hc1 hd2 hc2
        (by rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2]; exact hadd) (hsh1.symm.trans hsh2)
      exact ⟨h.2, h.1⟩
    | 9, hsh1, hsh2 => exact G.solve_add_sub hc1 hd1 hc2 hd2 hadd (hsh1.symm.trans hsh2)
    | 10, hsh1, hsh2 =>
      have h := G.solve_add_sub hd1 hc1 hd2 hc2
        (by rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2]; exact hadd) (hsh1.symm.trans hsh2)
      exact ⟨h.2, h.1⟩
    | 11, hsh1, hsh2 =>
      exact G.solve_add_sub hc1 hd1 hc2 hd2 hadd
        (G.mul2_inj (G.sub_lt hd1 hc1) (G.sub_lt hd2 hc2) (hsh1.symm.trans hsh2))
    | 12, hsh1, hsh2 =>
      have h := G.solve_add_sub hd1 hc1 hd2 hc2
        (by rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2]; exact hadd)
        (G.mul2_inj (G.sub_lt hc1 hd1) (G.sub_lt hc2 hd2) (hsh1.symm.trans hsh2))
      exact ⟨h.2, h.1⟩
    | 13, hsh1, hsh2 => exact G.solve_add_sub hc1 hd1 hc2 hd2 hadd (hsh1.symm.trans hsh2)
    | _ + 14, hsh1, hsh2 =>
      have h := G.solve_add_sub hd1 hc1 hd2 hc2
        (by rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2]; exact hadd) (hsh1.symm.trans hsh2)
      exact ⟨h.2, h.1⟩
  have handle_ext1 : ∀ {x : Nat}, x = a ∨ x = b →
      x = G.ext c1 d1 → x = G.ext c2 d2 → c1 = c2 ∧ d1 = d2 := by
    intro x hx he1 he2
    have heq : G.ext c1 d1 = G.ext c2 d2 := he1.symm.trans he2
    match s, p1.2, p2.2 with
    | 0, hsh1, hsh2 =>
      have hadd : G.add c1 d1 = G.add c2 d2 := by
        rw [← G.mul2_mid hc1 hd1, ← G.mul2_mid hc2 hd2, hsh1.symm.trans hsh2]
      exact G.solve_add_ext hc1 hd1 hc2 hd2 hadd heq
    | 1, hsh1, _ =>
      exfalso
      have hbad : G.ext a b = x := hsh1.trans he1.symm
      rcases hx with rfl | rfl
      · exact G.ext_ne_left ha hb hab hbad
      · exact G.ext_ne_right ha hb hab hbad
    | 2, hsh1, hsh2 => exact G.solve_ext_ext hc1 hd1 hc2 hd2 heq (hsh1.symm.trans hsh2)
    | 3, hsh1, _ =>
      exfalso
      have hbad : G.ext b a = x := hsh1.trans he1.symm
      rcases hx with rfl | rfl
      · exact G.ext_ne_right hb ha hab.symm hbad
      · exact G.ext_ne_left hb ha hab.symm hbad
    | 4, hsh1, hsh2 => exact G.solve_ext_ext hc1 hd1 hc2 hd2 heq (hsh1.symm.trans hsh2)
    | 5, hsh1, hsh2 => exact G.solve_ext_wpt_det5 h5 ha hb hab hc1 hd1 hc2 hd2 hx (Or.inl rfl) he1 hsh1 he2 hsh2
    | 6, hsh1, hsh2 => exact G.solve_ext_wpt_swap hc1 hd1 hc2 hd2 heq (hsh1.symm.trans hsh2)
    | 7, hsh1, hsh2 => exact G.solve_ext_wpt_det5 h5 ha hb hab hc1 hd1 hc2 hd2 hx (Or.inr rfl) he1 hsh1 he2 hsh2
    | 8, hsh1, hsh2 => exact G.solve_ext_wpt_swap hc1 hd1 hc2 hd2 heq (hsh1.symm.trans hsh2)
    | 9, hsh1, hsh2 => exact G.solve_ext_sub hc1 hd1 hc2 hd2 heq (hsh1.symm.trans hsh2)
    | 10, hsh1, hsh2 =>
      have hsub : G.sub d1 c1 = G.sub d2 c2 := by
        rw [← G.neg_sub hc1 hd1, ← G.neg_sub hc2 hd2, hsh1.symm.trans hsh2]
      exact G.solve_ext_sub hc1 hd1 hc2 hd2 heq hsub
    | 11, hsh1, hsh2 =>
      exact G.solve_ext_sub hc1 hd1 hc2 hd2 heq
        (G.mul2_inj (G.sub_lt hd1 hc1) (G.sub_lt hd2 hc2) (hsh1.symm.trans hsh2))
    | 12, hsh1, hsh2 =>
      have hsub : G.sub d1 c1 = G.sub d2 c2 := by
        rw [← G.neg_sub hc1 hd1, ← G.neg_sub hc2 hd2,
            G.mul2_inj (G.sub_lt hc1 hd1) (G.sub_lt hc2 hd2) (hsh1.symm.trans hsh2)]
      exact G.solve_ext_sub hc1 hd1 hc2 hd2 heq hsub
    | 13, hsh1, hsh2 => exact G.solve_ext_sub hc1 hd1 hc2 hd2 heq (hsh1.symm.trans hsh2)
    | _ + 14, hsh1, hsh2 =>
      have hsub : G.sub d1 c1 = G.sub d2 c2 := by
        rw [← G.neg_sub hc1 hd1, ← G.neg_sub hc2 hd2, hsh1.symm.trans hsh2]
      exact G.solve_ext_sub hc1 hd1 hc2 hd2 heq hsub
  have handle_ext2 : ∀ {x : Nat}, x = a ∨ x = b →
      x = G.ext d1 c1 → x = G.ext d2 c2 → c1 = c2 ∧ d1 = d2 := by
    intro x hx he1 he2
    have heq : G.ext d1 c1 = G.ext d2 c2 := he1.symm.trans he2
    match s, p1.2, p2.2 with
    | 0, hsh1, hsh2 =>
      have hadd : G.add d1 c1 = G.add d2 c2 := by
        rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2,
            ← G.mul2_mid hc1 hd1, ← G.mul2_mid hc2 hd2, hsh1.symm.trans hsh2]
      have h := G.solve_add_ext hd1 hc1 hd2 hc2 hadd heq; exact ⟨h.2, h.1⟩
    | 1, hsh1, hsh2 => have h := G.solve_ext_ext hd1 hc1 hd2 hc2 heq (hsh1.symm.trans hsh2); exact ⟨h.2, h.1⟩
    | 2, hsh1, _ =>
      exfalso
      have hbad : G.ext a b = x := hsh1.trans he1.symm
      rcases hx with rfl | rfl
      · exact G.ext_ne_left ha hb hab hbad
      · exact G.ext_ne_right ha hb hab hbad
    | 3, hsh1, hsh2 => have h := G.solve_ext_ext hd1 hc1 hd2 hc2 heq (hsh1.symm.trans hsh2); exact ⟨h.2, h.1⟩
    | 4, hsh1, _ =>
      exfalso
      have hbad : G.ext b a = x := hsh1.trans he1.symm
      rcases hx with rfl | rfl
      · exact G.ext_ne_right hb ha hab.symm hbad
      · exact G.ext_ne_left hb ha hab.symm hbad
    | 5, hsh1, hsh2 => have h := G.solve_ext_wpt_swap hd1 hc1 hd2 hc2 heq (hsh1.symm.trans hsh2); exact ⟨h.2, h.1⟩
    | 6, hsh1, hsh2 =>
      have h := G.solve_ext_wpt_det5 h5 ha hb hab hd1 hc1 hd2 hc2 hx (Or.inl rfl) he1 hsh1 he2 hsh2
      exact ⟨h.2, h.1⟩
    | 7, hsh1, hsh2 => have h := G.solve_ext_wpt_swap hd1 hc1 hd2 hc2 heq (hsh1.symm.trans hsh2); exact ⟨h.2, h.1⟩
    | 8, hsh1, hsh2 =>
      have h := G.solve_ext_wpt_det5 h5 ha hb hab hd1 hc1 hd2 hc2 hx (Or.inr rfl) he1 hsh1 he2 hsh2
      exact ⟨h.2, h.1⟩
    | 9, hsh1, hsh2 =>
      have hsub : G.sub c1 d1 = G.sub c2 d2 := by
        rw [← G.neg_sub hd1 hc1, ← G.neg_sub hd2 hc2, hsh1.symm.trans hsh2]
      have h := G.solve_ext_sub hd1 hc1 hd2 hc2 heq hsub; exact ⟨h.2, h.1⟩
    | 10, hsh1, hsh2 => have h := G.solve_ext_sub hd1 hc1 hd2 hc2 heq (hsh1.symm.trans hsh2); exact ⟨h.2, h.1⟩
    | 11, hsh1, hsh2 =>
      have hsub : G.sub c1 d1 = G.sub c2 d2 := by
        rw [← G.neg_sub hd1 hc1, ← G.neg_sub hd2 hc2,
            G.mul2_inj (G.sub_lt hd1 hc1) (G.sub_lt hd2 hc2) (hsh1.symm.trans hsh2)]
      have h := G.solve_ext_sub hd1 hc1 hd2 hc2 heq hsub; exact ⟨h.2, h.1⟩
    | 12, hsh1, hsh2 =>
      have h := G.solve_ext_sub hd1 hc1 hd2 hc2 heq
        (G.mul2_inj (G.sub_lt hc1 hd1) (G.sub_lt hc2 hd2) (hsh1.symm.trans hsh2))
      exact ⟨h.2, h.1⟩
    | 13, hsh1, hsh2 =>
      have hsub : G.sub c1 d1 = G.sub c2 d2 := by
        rw [← G.neg_sub hd1 hc1, ← G.neg_sub hd2 hc2, hsh1.symm.trans hsh2]
      have h := G.solve_ext_sub hd1 hc1 hd2 hc2 heq hsub; exact ⟨h.2, h.1⟩
    | _ + 14, hsh1, hsh2 => have h := G.solve_ext_sub hd1 hc1 hd2 hc2 heq (hsh1.symm.trans hsh2); exact ⟨h.2, h.1⟩
  match k, p1.1, p2.1 with
  | 0, ha1, ha2 =>
    have hcc : c1 = c2 := ha1.trans ha2.symm; subst hcc
    exact ⟨rfl, G.c_fixed_shLine_unique hc1 hd1 hd2 p1.2 p2.2⟩
  | 1, ha1, ha2 =>
    have hcc : c1 = c2 := ha1.trans ha2.symm; subst hcc
    exact ⟨rfl, G.c_fixed_shLine_unique hc1 hd1 hd2 p1.2 p2.2⟩
  | 2, ha1, ha2 =>
    have hcc : c1 = c2 := ha1.trans ha2.symm; subst hcc
    exact ⟨rfl, G.c_fixed_shLine_unique hc1 hd1 hd2 p1.2 p2.2⟩
  | 3, ha1, ha2 =>
    have hdd : d1 = d2 := ha1.trans ha2.symm; subst hdd
    exact ⟨G.d_fixed_shLine_unique hc1 hc2 hd1 p1.2 p2.2, rfl⟩
  | 4, ha1, ha2 =>
    have hdd : d1 = d2 := ha1.trans ha2.symm; subst hdd
    exact ⟨G.d_fixed_shLine_unique hc1 hc2 hd1 p1.2 p2.2, rfl⟩
  | 5, ha1, ha2 =>
    have hdd : d1 = d2 := ha1.trans ha2.symm; subst hdd
    exact ⟨G.d_fixed_shLine_unique hc1 hc2 hd1 p1.2 p2.2, rfl⟩
  | 6, ha1, ha2 => exact handle_mid (Or.inl rfl) ha1 ha2
  | 7, ha1, ha2 => exact handle_ext1 (Or.inl rfl) ha1 ha2
  | 8, ha1, ha2 => exact handle_ext2 (Or.inl rfl) ha1 ha2
  | 9, ha1, ha2 => exact handle_mid (Or.inr rfl) ha1 ha2
  | 10, ha1, ha2 => exact handle_ext1 (Or.inr rfl) ha1 ha2
  | _ + 11, ha1, ha2 => exact handle_ext2 (Or.inr rfl) ha1 ha2

/-- Uniqueness for EVERY `(apLine i, apLine j)` pair with `i ∈ {0..5}` and `j ∈ {6..11}`,
    plus `(0..2, 3..5)` and `(6..8, 9..11)`! -/
theorem apLine_pair_unique {a b c1 d1 c2 d2 i j : Nat}
    (_ha : a < N) (_hb : b < N) (hab : a ≠ b)
    (hc1 : c1 < N) (hd1 : d1 < N) (hc2 : c2 < N) (hd2 : d2 < N)
    (hi : i < 12) (hj : j < 12)
    (hdiff : (i < 3 ∧ 3 ≤ j ∧ j < 6) ∨ (i < 6 ∧ 6 ≤ j) ∨ (6 ≤ i ∧ i < 9 ∧ 9 ≤ j))
    (p1 : G.apLine i a b c1 d1 ∧ G.apLine j a b c1 d1)
    (p2 : G.apLine i a b c2 d2 ∧ G.apLine j a b c2 d2) :
    c1 = c2 ∧ d1 = d2 := by
  have solve_c_fixed_ap : ∀ {k : Nat}, 6 ≤ k → k < 12 → c1 = c2 →
      G.apLine k a b c1 d1 → G.apLine k a b c2 d2 → c1 = c2 ∧ d1 = d2 := by
    intro k hk1 hk2 hcc q1 q2; subst hcc
    match k, q1, q2 with
    | 6, q1, q2 => exact ⟨rfl, G.eq_of_c_fixed_mid hc1 hd1 hd2 (q1.symm.trans q2)⟩
    | 7, q1, q2 => exact ⟨rfl, G.eq_of_c_fixed_ext1 hc1 hd1 hd2 (q1.symm.trans q2)⟩
    | 8, q1, q2 => exact ⟨rfl, G.eq_of_c_fixed_ext2 hc1 hd1 hd2 (q1.symm.trans q2)⟩
    | 9, q1, q2 => exact ⟨rfl, G.eq_of_c_fixed_mid hc1 hd1 hd2 (q1.symm.trans q2)⟩
    | 10, q1, q2 => exact ⟨rfl, G.eq_of_c_fixed_ext1 hc1 hd1 hd2 (q1.symm.trans q2)⟩
    | 11, q1, q2 => exact ⟨rfl, G.eq_of_c_fixed_ext2 hc1 hd1 hd2 (q1.symm.trans q2)⟩
    | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | _ + 12, _, _ => omega
  have solve_d_fixed_ap : ∀ {k : Nat}, 6 ≤ k → k < 12 → d1 = d2 →
      G.apLine k a b c1 d1 → G.apLine k a b c2 d2 → c1 = c2 ∧ d1 = d2 := by
    intro k hk1 hk2 hdd q1 q2; subst hdd
    match k, q1, q2 with
    | 6, q1, q2 => exact ⟨G.eq_of_d_fixed_mid hc1 hc2 hd1 (q1.symm.trans q2), rfl⟩
    | 7, q1, q2 => exact ⟨G.eq_of_d_fixed_ext1 hc1 hc2 hd1 (q1.symm.trans q2), rfl⟩
    | 8, q1, q2 => exact ⟨G.eq_of_d_fixed_ext2 hc1 hc2 hd1 (q1.symm.trans q2), rfl⟩
    | 9, q1, q2 => exact ⟨G.eq_of_d_fixed_mid hc1 hc2 hd1 (q1.symm.trans q2), rfl⟩
    | 10, q1, q2 => exact ⟨G.eq_of_d_fixed_ext1 hc1 hc2 hd1 (q1.symm.trans q2), rfl⟩
    | 11, q1, q2 => exact ⟨G.eq_of_d_fixed_ext2 hc1 hc2 hd1 (q1.symm.trans q2), rfl⟩
    | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | _ + 12, _, _ => omega
  have c_of_lt3 : ∀ {k : Nat}, k < 3 → G.apLine k a b c1 d1 → G.apLine k a b c2 d2 → c1 = c2 := by
    intro k hk q1 q2
    match k, q1, q2 with
    | 0, q1, q2 | 1, q1, q2 | 2, q1, q2 => exact q1.trans q2.symm
    | _ + 3, _, _ => omega
  have d_of_3_6 : ∀ {k : Nat}, 3 ≤ k → k < 6 → G.apLine k a b c1 d1 → G.apLine k a b c2 d2 → d1 = d2 := by
    intro k hk1 hk2 q1 q2
    match k, q1, q2 with
    | 3, q1, q2 | 4, q1, q2 | 5, q1, q2 => exact q1.trans q2.symm
    | 0, _, _ | 1, _, _ | 2, _, _ | _ + 6, _, _ => omega
  rcases hdiff with ⟨hi3, hj3, hj6⟩ | ⟨hi6, hj6⟩ | ⟨hi6, hi9, hj9⟩
  · exact ⟨c_of_lt3 hi3 p1.1 p2.1, d_of_3_6 hj3 hj6 p1.2 p2.2⟩
  · by_cases hi3 : i < 3
    · exact solve_c_fixed_ap hj6 hj (c_of_lt3 hi3 p1.1 p2.1) p1.2 p2.2
    · exact solve_d_fixed_ap hj6 hj (d_of_3_6 (by omega) hi6 p1.1 p2.1) p1.2 p2.2
  · rcases (by omega : i = 6 ∨ i = 7 ∨ i = 8) with rfl | rfl | rfl <;>
    rcases (by omega : j = 9 ∨ j = 10 ∨ j = 11) with rfl | rfl | rfl
    · exact False.elim (hab (p1.1.trans p1.2.symm))
    · have hadd : G.add c1 d1 = G.add c2 d2 := by rw [← G.mul2_mid hc1 hd1, ← G.mul2_mid hc2 hd2, ← p1.1, ← p2.1]
      exact G.solve_add_ext hc1 hd1 hc2 hd2 hadd (p1.2.symm.trans p2.2)
    · have hadd : G.add d1 c1 = G.add d2 c2 := by
        rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2, ← G.mul2_mid hc1 hd1, ← G.mul2_mid hc2 hd2, ← p1.1, ← p2.1]
      have h := G.solve_add_ext hd1 hc1 hd2 hc2 hadd (p1.2.symm.trans p2.2); exact ⟨h.2, h.1⟩
    · have hadd : G.add c1 d1 = G.add c2 d2 := by rw [← G.mul2_mid hc1 hd1, ← G.mul2_mid hc2 hd2, ← p1.2, ← p2.2]
      exact G.solve_add_ext hc1 hd1 hc2 hd2 hadd (p1.1.symm.trans p2.1)
    · exact False.elim (hab (p1.1.trans p1.2.symm))
    · exact G.solve_ext_ext hc1 hd1 hc2 hd2 (p1.1.symm.trans p2.1) (p1.2.symm.trans p2.2)
    · have hadd : G.add d1 c1 = G.add d2 c2 := by
        rw [G.add_comm d1 c1 hd1 hc1, G.add_comm d2 c2 hd2 hc2, ← G.mul2_mid hc1 hd1, ← G.mul2_mid hc2 hd2, ← p1.2, ← p2.2]
      have h := G.solve_add_ext hd1 hc1 hd2 hc2 hadd (p1.1.symm.trans p2.1); exact ⟨h.2, h.1⟩
    · have h := G.solve_ext_ext hd1 hc1 hd2 hc2 (p1.1.symm.trans p2.1) (p1.2.symm.trans p2.2); exact ⟨h.2, h.1⟩
    · exact False.elim (hab (p1.1.trans p1.2.symm))

/-! ### Pointwise Upper Bound on `|rPair G a b c d|` and Uniform Row Sum `≤ 2016 < 2288` -/

/-- The 4 AP-completion indicator bits `I1(c), I2(d), I3(a), I4(b)`. -/
def bitI1 (a b c : Nat) : Int := bInt (c = G.mid a b) + bInt (c = G.ext a b) + bInt (c = G.ext b a)
def bitI3 (a c d : Nat) : Int := bInt (a = G.mid c d) + bInt (a = G.ext c d) + bInt (a = G.ext d c)

theorem bitI1_le_one {a b c : Nat} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    G.bitI1 a b c ≤ 1 := by
  unfold bitI1
  have h1 := G.ext_ne_mid ha hb hab
  have h2 := G.ext_ne_mid hb ha hab.symm; rw [G.mid_comm hb ha] at h2
  have h3 := G.ext_ne_ext_swap ha hb hab
  by_cases hm : c = G.mid a b
  · rw [bInt_pos hm, bInt_neg (fun h => h1 (h.symm.trans hm)),
        bInt_neg (fun h => h2 (h.symm.trans hm))]; omega
  · by_cases he1 : c = G.ext a b
    · rw [bInt_neg hm, bInt_pos he1, bInt_neg (fun h => h3 (he1.symm.trans h))]; omega
    · have := bInt_le_one (c = G.ext b a); rw [bInt_neg hm, bInt_neg he1]; omega

theorem bitI1_nonneg (a b c : Nat) : 0 ≤ G.bitI1 a b c := by
  unfold bitI1
  have := bInt_nonneg (c = G.mid a b)
  have := bInt_nonneg (c = G.ext a b)
  have := bInt_nonneg (c = G.ext b a); omega

theorem bitI3_eq_bitI1 (a c d : Nat) : G.bitI3 a c d = G.bitI1 c d a := rfl

theorem bitI1_eq_pos_iff {a b c : Nat} (ha : a < N) (hb : b < N) (hc : c < N) (hab : a ≠ b) :
    G.bitI1 a b c = if G.is3AP a b c then 1 else 0 := by
  have hle := G.bitI1_le_one (c := c) ha hb hab
  have hnn := G.bitI1_nonneg a b c
  have hiff := G.is3AP_iff_completion ha hb hc
  unfold bitI1 at *
  by_cases hm : c = G.mid a b
  · rw [bInt_pos hm] at hle ⊢; rw [ite_eq_left (hiff.mpr (Or.inl hm))]
    have := bInt_nonneg (c = G.ext a b); have := bInt_nonneg (c = G.ext b a); omega
  · by_cases he1 : c = G.ext a b
    · rw [bInt_neg hm, bInt_pos he1] at hle ⊢; rw [ite_eq_left (hiff.mpr (Or.inr (Or.inl he1)))]
      have := bInt_nonneg (c = G.ext b a); omega
    · by_cases he2 : c = G.ext b a
      · rw [bInt_neg hm, bInt_neg he1, bInt_pos he2, ite_eq_left (hiff.mpr (Or.inr (Or.inr he2)))]; omega
      · have hno : ¬ G.is3AP a b c := fun h => by
          rcases hiff.mp h with h1 | h2 | h3
          · exact hm h1
          · exact he1 h2
          · exact he2 h3
        rw [bInt_neg hm, bInt_neg he1, bInt_neg he2, ite_eq_right hno]; omega

/-- Nonnegativity of `shWeight`. -/
theorem shWeight_nonneg (s : Nat) : 0 ≤ shWeight s := by
  unfold shWeight; split <;> decide

/-- Helper: algebraic rewrite of `bInt P * bInt Q = bInt (P ∧ Q)`. -/
theorem bInt_mul_bInt (P Q : Prop) [Decidable P] [Decidable Q] :
    bInt P * bInt Q = bInt (P ∧ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [bInt, hp, hq]

/-- Sharp pointwise dominance majorant `rBoundSharp G a b c d` (whose sum over `(c < d)` is `≤ 2208 < 2288`). -/
def rBoundSharp (a b c d : Nat) : Int :=
  176 * sumRange 6 (fun k => bInt (G.ovAPLine k a b c d)) +
  sumRange 4 (fun o => sumRange 15 (fun s => shWeight s * bInt (ovLine o a b c d ∧ G.shLine s a b c d))) +
  16 * (sumRange 3 (fun i => sumRange 3 (fun j =>
          if i = j then 0 else bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d))) +
        sumRange 3 (fun i => sumRange 3 (fun j =>
          if i = j then 0 else bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d))) +
        sumRange 6 (fun i => sumRange 6 (fun j =>
          bInt ((a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ G.apLine i a b c d ∧ G.apLine (6 + j) a b c d)))) +
  sumRange 12 (fun k => sumRange 15 (fun s => shWeight s * bInt (G.apLine k a b c d ∧ G.shLine s a b c d)))

/-- Direct pointwise dominance inequality `(Int.natAbs (G.rPair a b c d) : Int) ≤ G.rBoundSharp a b c d`
    for all off-diagonal pairs `(a < b) ≠ (c < d)`. -/
theorem natAbs_rPair_le_rBoundSharp {a b c d : Nat}
    (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) (hne : ¬ (c = a ∧ d = b)) :
    (Int.natAbs (G.rPair a b c d) : Int) ≤ G.rBoundSharp a b c d := by
  have ha : a < N := Nat.lt_trans hab hb
  have hc : c < N := Nat.lt_trans hcd hd
  have hne_ab : a ≠ b := Nat.ne_of_lt hab
  have hne_cd : c ≠ d := Nat.ne_of_lt hcd
  let ov : Int := bInt (c = a) + bInt (d = a) + bInt (c = b) + bInt (d = b)
  let I1 : Int := G.bitI1 a b c
  let I2 : Int := G.bitI1 a b d
  let I3 : Int := G.bitI3 a c d
  let I4 : Int := G.bitI3 b c d
  let sh : Int := G.shSum a b c d
  have hq_form : G.qMatGrp (.two a b) (.two c d) = 16 + 192 * ov - 16 * (I1 + I2 + I3 + I4) + sh := by
    rw [G.qMatGrp_two_two ha hb hc hd]
    dsimp only [sh]; rw [G.shSum_eq]
    unfold q1aPair q1bPair
    dsimp only [ov, I1, I2, I3, I4, bitI1, bitI3]
    have s1 : bInt (a = c) = bInt (c = a) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s2 : bInt (a = d) = bInt (d = a) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s3 : bInt (b = c) = bInt (c = b) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s4 : bInt (b = d) = bInt (d = b) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s5 : bInt (G.mid a b = c) = bInt (c = G.mid a b) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s6 : bInt (G.mid a b = d) = bInt (d = G.mid a b) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s7 : bInt (G.ext a b = c) = bInt (c = G.ext a b) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s8 : bInt (G.ext a b = d) = bInt (d = G.ext a b) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s9 : bInt (G.ext b a = c) = bInt (c = G.ext b a) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    have s10 : bInt (G.ext b a = d) = bInt (d = G.ext b a) := bInt_iff ⟨Eq.symm, Eq.symm⟩
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]; omega
  have hOvSh : sumRange 4 (fun o => sumRange 15 (fun s => shWeight s * bInt (ovLine o a b c d ∧ G.shLine s a b c d))) =
      ov * sh := by
    have h1 : ∀ o, o < 4 →
        sumRange 15 (fun s => shWeight s * bInt (ovLine o a b c d ∧ G.shLine s a b c d)) =
        bInt (ovLine o a b c d) * sh := by
      intro o _; unfold sh shSum; rw [← sumRange_mul_left]
      apply sumRange_congr; intro s _; rw [← bInt_mul_bInt]; ac_rfl
    rw [sumRange_congr h1]; simp only [sumRange, Int.zero_add, ovLine]
    dsimp only [ov]; rw [Int.add_mul, Int.add_mul, Int.add_mul]
  have hApSh : sumRange 12 (fun k => sumRange 15 (fun s => shWeight s * bInt (G.apLine k a b c d ∧ G.shLine s a b c d))) =
      (I1 + I2 + I3 + I4) * sh := by
    have h1 : ∀ k, k < 12 →
        sumRange 15 (fun s => shWeight s * bInt (G.apLine k a b c d ∧ G.shLine s a b c d)) =
        bInt (G.apLine k a b c d) * sh := by
      intro k _; unfold sh shSum; rw [← sumRange_mul_left]
      apply sumRange_congr; intro s _; rw [← bInt_mul_bInt]; ac_rfl
    rw [sumRange_congr h1]; simp only [sumRange, Int.zero_add, apLine]
    dsimp only [I1, I2, I3, I4, bitI1, bitI3]
    simp only [Int.add_mul]; omega
  have hsh_nn : 0 ≤ sh := G.shSum_nonneg a b c d
  have hI1_nn : 0 ≤ I1 := G.bitI1_nonneg a b c
  have hI2_nn : 0 ≤ I2 := G.bitI1_nonneg a b d
  have hI3_nn : 0 ≤ I3 := G.bitI1_nonneg c d a
  have hI4_nn : 0 ≤ I4 := G.bitI1_nonneg c d b
  have hI1_le : I1 ≤ 1 := G.bitI1_le_one ha hb hne_ab
  have hI2_le : I2 ≤ 1 := G.bitI1_le_one ha hb hne_ab
  have hI3_le : I3 ≤ 1 := G.bitI1_le_one hc hd hne_cd
  have hI4_le : I4 ≤ 1 := G.bitI1_le_one hc hd hne_cd
  have hovAP_nn : 0 ≤ sumRange 6 (fun k => bInt (G.ovAPLine k a b c d)) :=
    sumRange_nonneg (fun _ _ => bInt_nonneg _)
  have hnn3 : 0 ≤ sumRange 3 (fun i => sumRange 3 (fun j =>
        if i = j then 0 else bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d))) :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split <;> first | omega | exact bInt_nonneg _))
  have hnn4 : 0 ≤ sumRange 3 (fun i => sumRange 3 (fun j =>
        if i = j then 0 else bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d))) :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split <;> first | omega | exact bInt_nonneg _))
  have hnn5 : 0 ≤ sumRange 6 (fun i => sumRange 6 (fun j =>
        bInt ((a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ G.apLine i a b c d ∧ G.apLine (6 + j) a b c d))) :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => bInt_nonneg _))
  have hapsh_nn : 0 ≤ (I1 + I2 + I3 + I4) * sh := Int.mul_nonneg (by omega) hsh_nn
  by_cases hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  · -- Case 1: Disjoint pairs (`ov = 0`)
    have hI12 : sumRange 3 (fun i => sumRange 3 (fun j =>
        if i = j then 0 else bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d))) = I1 * I2 := by
      have hdiag : sumRange 3 (fun i => sumRange 3 (fun j =>
          if i = j then 0 else bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d))) =
          sumRange 3 (fun i => sumRange 3 (fun j => bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d))) := by
        apply sumRange_congr; intro i hi; apply sumRange_congr; intro j hj
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl]; symm; apply bInt_neg; intro ⟨h1, h2⟩
          match i, h1, h2 with
          | 0, h1, h2 | 1, h1, h2 | 2, h1, h2 => exact hne_cd (h1.trans h2.symm)
          | _ + 3, _, _ => omega
        · rw [ite_eq_right hij]
      rw [hdiag]
      simp only [sumRange, Int.zero_add, ← bInt_mul_bInt, apLine]
      dsimp only [I1, I2, bitI1]; simp only [Int.add_mul, Int.mul_add]; omega
    have hI34 : sumRange 3 (fun i => sumRange 3 (fun j =>
        if i = j then 0 else bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d))) = I3 * I4 := by
      have hdiag : sumRange 3 (fun i => sumRange 3 (fun j =>
          if i = j then 0 else bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d))) =
          sumRange 3 (fun i => sumRange 3 (fun j => bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d))) := by
        apply sumRange_congr; intro i hi; apply sumRange_congr; intro j hj
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl]; symm; apply bInt_neg; intro ⟨h1, h2⟩
          match i, h1, h2 with
          | 0, h1, h2 | 1, h1, h2 | 2, h1, h2 => exact hne_ab (h1.trans h2.symm)
          | _ + 3, _, _ => omega
        · rw [ite_eq_right hij]
      rw [hdiag]
      simp only [sumRange, Int.zero_add, ← bInt_mul_bInt, apLine]
      dsimp only [I3, I4, bitI3]; simp only [Int.add_mul, Int.mul_add]; omega
    have hI1234 : sumRange 6 (fun i => sumRange 6 (fun j =>
        bInt ((a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ G.apLine i a b c d ∧ G.apLine (6 + j) a b c d))) =
        (I1 + I2) * (I3 + I4) := by
      have hstrip : sumRange 6 (fun i => sumRange 6 (fun j =>
          bInt ((a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ G.apLine i a b c d ∧ G.apLine (6 + j) a b c d))) =
          sumRange 6 (fun i => sumRange 6 (fun j => bInt (G.apLine i a b c d ∧ G.apLine (6 + j) a b c d))) := by
        apply sumRange_congr; intro i _; apply sumRange_congr; intro j _
        exact bInt_iff ⟨fun h => h.2, fun h => ⟨hdisj, h⟩⟩
      rw [hstrip]
      have h6L : ∀ k, k < 6 →
          sumRange 6 (fun j => bInt (G.apLine k a b c d ∧ G.apLine (6 + j) a b c d)) =
          bInt (G.apLine k a b c d) * (I3 + I4) := by
        intro k _
        simp only [sumRange, Int.zero_add, ← bInt_mul_bInt]
        have heq : (bInt (G.apLine k a b c d) * (I3 + I4)) =
            bInt (G.apLine k a b c d) * bInt (G.apLine 6 a b c d) +
            bInt (G.apLine k a b c d) * bInt (G.apLine 7 a b c d) +
            bInt (G.apLine k a b c d) * bInt (G.apLine 8 a b c d) +
            bInt (G.apLine k a b c d) * bInt (G.apLine 9 a b c d) +
            bInt (G.apLine k a b c d) * bInt (G.apLine 10 a b c d) +
            bInt (G.apLine k a b c d) * bInt (G.apLine 11 a b c d) := by
          change bInt (G.apLine k a b c d) *
            ((bInt (G.apLine 6 a b c d) + bInt (G.apLine 7 a b c d) + bInt (G.apLine 8 a b c d)) +
             (bInt (G.apLine 9 a b c d) + bInt (G.apLine 10 a b c d) + bInt (G.apLine 11 a b c d))) = _
          simp only [Int.mul_add]; omega
        rw [heq]
      rw [sumRange_congr h6L]; simp only [sumRange, Int.zero_add]
      dsimp only [I1, I2, bitI1, apLine]; simp only [Int.add_mul]; omega
    have hov0 : ov = 0 := by
      dsimp only [ov]
      rw [bInt_neg hdisj.1.symm, bInt_neg hdisj.2.1.symm,
          bInt_neg hdisj.2.2.1.symm, bInt_neg hdisj.2.2.2.symm]; omega
    unfold rBoundSharp rPair
    rw [hOvSh, hI12, hI34, hI1234, hApSh, G.muGrp_disjoint_pairs hab hb hcd hd hdisj, hq_form, hov0]
    have hI1e : I1 = if G.is3AP a b c then 1 else 0 := G.bitI1_eq_pos_iff ha hb hc hne_ab
    have hI2e : I2 = if G.is3AP a b d then 1 else 0 := G.bitI1_eq_pos_iff ha hb hd hne_ab
    have hI3e : I3 = if G.is3AP c d a then 1 else 0 := by
      change G.bitI1 c d a = _; exact G.bitI1_eq_pos_iff hc hd ha hne_cd
    have hI4e : I4 = if G.is3AP c d b then 1 else 0 := by
      change G.bitI1 c d b = _; exact G.bitI1_eq_pos_iff hc hd hb hne_cd
    have h3a : G.is3AP c d a ↔ G.is3AP a c d := by
      rw [G.is3AP_symm_ab ha hc, G.is3AP_symm_bc ha hd]
    have h3b : G.is3AP c d b ↔ G.is3AP b c d := by
      rw [G.is3AP_symm_ab hb hc, G.is3AP_symm_bc hb hd]
    by_cases hap4 : G.is3AP a b c ∨ G.is3AP a b d ∨ G.is3AP a c d ∨ G.is3AP b c d
    · rw [ite_eq_left hap4]
      have hsum_ge1 : 1 ≤ I1 + I2 + I3 + I4 := by
        rcases hap4 with h1 | h2 | h3 | h4
        · rw [ite_eq_left h1] at hI1e; omega
        · rw [ite_eq_left h2] at hI2e; omega
        · rw [ite_eq_left (h3a.mpr h3)] at hI3e; omega
        · rw [ite_eq_left (h3b.mpr h4)] at hI4e; omega
      have h4bit : I1 + I2 + I3 + I4 - 1 ≤ I1 * I2 + I3 * I4 + (I1 + I2) * (I3 + I4) := by
        have c1 : I1 = 0 ∨ I1 = 1 := by omega
        have c2 : I2 = 0 ∨ I2 = 1 := by omega
        have c3 : I3 = 0 ∨ I3 = 1 := by omega
        have c4 : I4 = 0 ∨ I4 = 1 := by omega
        rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;>
        rcases c3 with h3 | h3 <;> rcases c4 with h4 | h4 <;> rw [h1, h2, h3, h4] at * <;> omega
      have hsh_le : sh ≤ (I1 + I2 + I3 + I4) * sh := by
        have h1 : 1 * sh ≤ (I1 + I2 + I3 + I4) * sh := Int.mul_le_mul_of_nonneg_right hsum_ge1 hsh_nn
        omega
      have habs := abs_int_def (0 - (16 + 192 * 0 - 16 * (I1 + I2 + I3 + I4) + sh))
      split at habs <;> omega
    · rw [ite_eq_right hap4]
      have h1 : ¬ G.is3AP a b c := fun h => hap4 (Or.inl h)
      have h2 : ¬ G.is3AP a b d := fun h => hap4 (Or.inr (Or.inl h))
      have h3 : ¬ G.is3AP c d a := fun h => hap4 (Or.inr (Or.inr (Or.inl (h3a.mp h))))
      have h4 : ¬ G.is3AP c d b := fun h => hap4 (Or.inr (Or.inr (Or.inr (h3b.mp h))))
      rw [ite_eq_right h1] at hI1e; rw [ite_eq_right h2] at hI2e
      rw [ite_eq_right h3] at hI3e; rw [ite_eq_right h4] at hI4e
      have hzero : 16 + 4 * G.sMM a b c d + 2 * G.sEE a b c d - (16 + 192 * 0 - 16 * (I1 + I2 + I3 + I4) + sh) = 0 := by
        rw [hI1e, hI2e, hI3e, hI4e]
        dsimp only [sh]; rw [G.shSum_eq, ← G.sMM_sEE_identity ha hb hc hd]; omega
      rw [hzero]
      have hprod_nn : 0 ≤ I1 * I2 + I3 * I4 + (I1 + I2) * (I3 + I4) := by
        rw [hI1e, hI2e, hI3e, hI4e]; decide
      simp only [Int.natAbs_zero, Int.ofNat_zero]; omega
  · -- Case 2: Overlap pairs (`ov = 1`)
    have hcase : c = a ∨ d = a ∨ c = b ∨ d = b := by
      by_cases h1 : a = c
      · exact Or.inl h1.symm
      · by_cases h2 : a = d
        · exact Or.inr (Or.inl h2.symm)
        · by_cases h3 : b = c
          · exact Or.inr (Or.inr (Or.inl h3.symm))
          · by_cases h4 : b = d
            · exact Or.inr (Or.inr (Or.inr h4.symm))
            · exact False.elim (hdisj ⟨h1, h2, h3, h4⟩)
    have hov_mu := G.muGrp_overlap_pairs hab hb hcd hd hne
    have hI_self_l : ∀ {u v : Nat}, u < N → v < N → u ≠ v → G.bitI1 u v u = 0 := by
      intro u v hu hv huv; unfold bitI1
      rw [bInt_neg (G.mid_ne_left hu hv huv).symm, bInt_neg (G.ext_ne_left hu hv huv).symm,
          bInt_neg (G.ext_ne_right hv hu huv.symm).symm]; omega
    have hI_self_r : ∀ {u v : Nat}, u < N → v < N → u ≠ v → G.bitI1 u v v = 0 := by
      intro u v hu hv huv; unfold bitI1
      rw [bInt_neg (G.mid_ne_right hu hv huv).symm, bInt_neg (G.ext_ne_right hu hv huv).symm,
          bInt_neg (G.ext_ne_left hv hu huv.symm).symm]; omega
    have hov1_sum : ∀ (u x : Nat), (u = a ∨ u = b) →
        (c = u ∧ d = x ∨ d = u ∧ c = x) → G.is3AP a b x → x < N →
        1 ≤ sumRange 6 (fun k => bInt (G.ovAPLine k a b c d)) := by
      intro u x hu hcdx hapx hx
      have hcomp := (G.is3AP_iff_completion ha hb hx).mp hapx
      have hle_k : ∀ k, k < 6 → bInt (G.ovAPLine k a b c d) ≤ sumRange 6 (fun j => bInt (G.ovAPLine j a b c d)) := by
        intro k hk
        have hs := sumRange_single hk (fun j => bInt (G.ovAPLine j a b c d))
        rw [← hs]; apply sumRange_le; intro j _
        by_cases hjk : j = k
        · subst hjk; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hjk]; exact bInt_nonneg _
      rcases hu with hu | hu <;> rw [hu] at hcdx <;> rcases hcomp with hx' | hx' | hx' <;> rw [hx'] at hcdx
      · have h0 := hle_k 0 (by decide); rw [bInt_pos (show G.ovAPLine 0 a b c d from hcdx)] at h0; exact h0
      · have h1 := hle_k 1 (by decide); rw [bInt_pos (show G.ovAPLine 1 a b c d from hcdx)] at h1; exact h1
      · have h2 := hle_k 2 (by decide); rw [bInt_pos (show G.ovAPLine 2 a b c d from hcdx)] at h2; exact h2
      · have h3 := hle_k 3 (by decide); rw [bInt_pos (show G.ovAPLine 3 a b c d from hcdx)] at h3; exact h3
      · have h4 := hle_k 4 (by decide); rw [bInt_pos (show G.ovAPLine 4 a b c d from hcdx)] at h4; exact h4
      · have h5 := hle_k 5 (by decide); rw [bInt_pos (show G.ovAPLine 5 a b c d from hcdx)] at h5; exact h5
    have hle_ov : (Int.natAbs (G.rPair a b c d) : Int) ≤
        176 * sumRange 6 (fun k => bInt (G.ovAPLine k a b c d)) + ov * sh := by
      rcases hcase with hca | hda | hcb | hdb
      · have hdb' : d ≠ b := fun h => hne ⟨hca, h⟩
        have hov1 : ov = 1 := by
          dsimp only [ov]; rw [bInt_pos hca, bInt_neg (by omega : d ≠ a),
                              bInt_neg (by omega : c ≠ b), bInt_neg hdb']; omega
        have hI1z : I1 = 0 := by dsimp only [I1]; rw [hca]; exact hI_self_l ha hb hne_ab
        have hI3z : I3 = 0 := by dsimp only [I3]; rw [bitI3_eq_bitI1, ← hca]; exact hI_self_l hc hd hne_cd
        have hI2e : I2 = if G.is3AP a b d then 1 else 0 := G.bitI1_eq_pos_iff ha hb hd hne_ab
        have hI4e : I4 = if G.is3AP a b d then 1 else 0 := by
          change G.bitI1 c d b = _; rw [G.bitI1_eq_pos_iff hc hd hb hne_cd, hca]
          have hiff : G.is3AP a d b ↔ G.is3AP a b d := G.is3AP_symm_bc hd hb
          by_cases hp : G.is3AP a b d
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
        unfold rPair; rw [hov_mu.1 hca, hq_form, hov1, hI1z, hI3z]
        by_cases hap : G.is3AP a b d
        · have hge1 := hov1_sum a d (Or.inl rfl) (Or.inl ⟨hca, rfl⟩) hap hd
          rw [ite_eq_left hap] at hI2e hI4e; rw [ite_eq_left hap, hI2e, hI4e]
          have habs := abs_int_def (0 - (16 + 192 * 1 - 16 * (0 + 1 + 0 + 1) + sh))
          split at habs <;> omega
        · rw [ite_eq_right hap] at hI2e hI4e; rw [ite_eq_right hap, hI2e, hI4e]
          have habs := abs_int_def (208 - (16 + 192 * 1 - 16 * (0 + 0 + 0 + 0) + sh))
          split at habs <;> omega
      · have hov1 : ov = 1 := by
          dsimp only [ov]; rw [bInt_neg (by omega : c ≠ a), bInt_pos hda,
                              bInt_neg (by omega : c ≠ b), bInt_neg (by omega : d ≠ b)]; omega
        have hI2z : I2 = 0 := by dsimp only [I2]; rw [hda]; exact hI_self_l ha hb hne_ab
        have hI3z : I3 = 0 := by dsimp only [I3]; rw [bitI3_eq_bitI1, ← hda]; exact hI_self_r hc hd hne_cd
        have hI1e : I1 = if G.is3AP a b c then 1 else 0 := G.bitI1_eq_pos_iff ha hb hc hne_ab
        have hI4e : I4 = if G.is3AP a b c then 1 else 0 := by
          change G.bitI1 c d b = _; rw [G.bitI1_eq_pos_iff hc hd hb hne_cd, hda]
          have hiff : G.is3AP c a b ↔ G.is3AP a b c := by
            rw [G.is3AP_symm_ab hc ha, G.is3AP_symm_bc hc hb]
          by_cases hp : G.is3AP a b c
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
        unfold rPair; rw [hov_mu.2.1 hda, hq_form, hov1, hI2z, hI3z]
        by_cases hap : G.is3AP a b c
        · have hge1 := hov1_sum a c (Or.inl rfl) (Or.inr ⟨hda, rfl⟩) hap hc
          rw [ite_eq_left hap] at hI1e hI4e; rw [ite_eq_left hap, hI1e, hI4e]
          have habs := abs_int_def (0 - (16 + 192 * 1 - 16 * (1 + 0 + 0 + 1) + sh))
          split at habs <;> omega
        · rw [ite_eq_right hap] at hI1e hI4e; rw [ite_eq_right hap, hI1e, hI4e]
          have habs := abs_int_def (208 - (16 + 192 * 1 - 16 * (0 + 0 + 0 + 0) + sh))
          split at habs <;> omega
      · have hov1 : ov = 1 := by
          dsimp only [ov]; rw [bInt_neg (by omega : c ≠ a), bInt_neg (by omega : d ≠ a),
                              bInt_pos hcb, bInt_neg (by omega : d ≠ b)]; omega
        have hI1z : I1 = 0 := by dsimp only [I1]; rw [hcb]; exact hI_self_r ha hb hne_ab
        have hI4z : I4 = 0 := by dsimp only [I4]; rw [bitI3_eq_bitI1, ← hcb]; exact hI_self_l hc hd hne_cd
        have hI2e : I2 = if G.is3AP a b d then 1 else 0 := G.bitI1_eq_pos_iff ha hb hd hne_ab
        have hI3e : I3 = if G.is3AP a b d then 1 else 0 := by
          change G.bitI1 c d a = _; rw [G.bitI1_eq_pos_iff hc hd ha hne_cd, hcb]
          have hiff : G.is3AP b d a ↔ G.is3AP a b d := by
            rw [G.is3AP_symm_bc hd ha, G.is3AP_symm_ab hb ha]
          by_cases hp : G.is3AP a b d
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
        unfold rPair; rw [hov_mu.2.2.1 hcb, hq_form, hov1, hI1z, hI4z]
        by_cases hap : G.is3AP a b d
        · have hge1 := hov1_sum b d (Or.inr rfl) (Or.inl ⟨hcb, rfl⟩) hap hd
          rw [ite_eq_left hap] at hI2e hI3e; rw [ite_eq_left hap, hI2e, hI3e]
          have habs := abs_int_def (0 - (16 + 192 * 1 - 16 * (0 + 1 + 1 + 0) + sh))
          split at habs <;> omega
        · rw [ite_eq_right hap] at hI2e hI3e; rw [ite_eq_right hap, hI2e, hI3e]
          have habs := abs_int_def (208 - (16 + 192 * 1 - 16 * (0 + 0 + 0 + 0) + sh))
          split at habs <;> omega
      · have hca' : c ≠ a := fun h => hne ⟨h, hdb⟩
        have hov1 : ov = 1 := by
          dsimp only [ov]; rw [bInt_neg hca', bInt_neg (by omega : d ≠ a),
                              bInt_neg (by omega : c ≠ b), bInt_pos hdb]; omega
        have hI2z : I2 = 0 := by dsimp only [I2]; rw [hdb]; exact hI_self_r ha hb hne_ab
        have hI4z : I4 = 0 := by dsimp only [I4]; rw [bitI3_eq_bitI1, ← hdb]; exact hI_self_r hc hd hne_cd
        have hI1e : I1 = if G.is3AP a b c then 1 else 0 := G.bitI1_eq_pos_iff ha hb hc hne_ab
        have hI3e : I3 = if G.is3AP a b c then 1 else 0 := by
          change G.bitI1 c d a = _; rw [G.bitI1_eq_pos_iff hc hd ha hne_cd, hdb]
          have hiff : G.is3AP c b a ↔ G.is3AP a b c := by
            rw [G.is3AP_symm_ab hc hb, G.is3AP_symm_bc hc ha, G.is3AP_symm_ab hb ha]
          by_cases hp : G.is3AP a b c
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
        unfold rPair; rw [hov_mu.2.2.2 hdb, hq_form, hov1, hI2z, hI4z]
        by_cases hap : G.is3AP a b c
        · have hge1 := hov1_sum b c (Or.inr rfl) (Or.inr ⟨hdb, rfl⟩) hap hc
          rw [ite_eq_left hap] at hI1e hI3e; rw [ite_eq_left hap, hI1e, hI3e]
          have habs := abs_int_def (0 - (16 + 192 * 1 - 16 * (1 + 0 + 1 + 0) + sh))
          split at habs <;> omega
        · rw [ite_eq_right hap] at hI1e hI3e; rw [ite_eq_right hap, hI1e, hI3e]
          have habs := abs_int_def (208 - (16 + 192 * 1 - 16 * (0 + 0 + 0 + 0) + sh))
          split at habs <;> omega
    unfold rBoundSharp; rw [hOvSh, hApSh]; omega

/-- The 12 `(i ∈ {0..5}, j ∈ {0..5})` cross-AP pairs that force `{c, d} ∩ {a, b} ≠ ∅`,
    hence vanish identically on disjoint pairs! -/
theorem disjoint_ap_cross_impossible {a b c d i j : Nat}
    (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (h1 : G.apLine i a b c d) (h2 : G.apLine (6 + j) a b c d)
    (hpair : (i = 0 ∧ (j = 2 ∨ j = 5)) ∨ (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 0 ∨ j = 4)) ∨
             (i = 3 ∧ (j = 1 ∨ j = 4)) ∨ (i = 4 ∧ (j = 2 ∨ j = 3)) ∨ (i = 5 ∧ (j = 0 ∨ j = 5))) :
    False := by
  have hmid_ext : ∀ {u v x y : Nat}, u < N → v < N → x < N → y < N →
      x = G.mid u v → u = G.ext y x → y = v := by
    intro u v x y hu hv hx hy hx1 hy1
    have h1 := (G.ext_eq_iff hy hx hu).mp hy1.symm
    have h2 := G.mul2_mid hu hv; rw [← hx1] at h2
    rw [h2, G.add_comm y u hy hu] at h1
    exact G.add_left_cancel hu hy hv h1
  have hext_ext : ∀ {u v x y : Nat}, u < N → v < N → x < N → y < N →
      x = G.ext u v → u = G.ext x y → y = v := by
    intro u v x y hu hv hx hy hx1 hy1
    have h1 := (G.ext_eq_iff hu hv hx).mp hx1.symm
    have h2 := (G.ext_eq_iff hx hy hu).mp hy1.symm
    rw [G.add_comm x u hx hu, h1] at h2
    exact G.mul2_inj hy hv h2.symm
  have hext_mid : ∀ {u v x y : Nat}, u < N → v < N → x < N → y < N →
      x = G.ext u v → v = G.mid x y → y = u := by
    intro u v x y hu hv hx hy hx1 hy1
    have h1 := (G.ext_eq_iff hu hv hx).mp hx1.symm
    have h2 := G.mul2_mid hx hy; rw [← hy1] at h2
    rw [h2, G.add_comm u x hu hx] at h1
    exact (G.add_left_cancel hx hu hy h1).symm
  rcases hpair with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
                    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hdisj.2.2.2 (hmid_ext ha hb hc hd h1 h2).symm
  · exact hdisj.2.1 (hmid_ext hb ha hc hd (by rw [G.mid_comm hb ha]; exact h1) h2).symm
  · exact hdisj.2.2.2 (hext_ext ha hb hc hd h1 h2).symm
  · exact hdisj.2.1 (hext_mid ha hb hc hd h1 h2).symm
  · exact hdisj.2.2.2 (hext_mid hb ha hc hd h1 h2).symm
  · exact hdisj.2.1 (hext_ext hb ha hc hd h1 h2).symm
  · exact hdisj.2.2.1 (hmid_ext ha hb hd hc h1 h2).symm
  · exact hdisj.1 (hmid_ext hb ha hd hc (by rw [G.mid_comm hb ha]; exact h1) h2).symm
  · exact hdisj.2.2.1 (hext_ext ha hb hd hc h1 h2).symm
  · exact hdisj.1 (hext_mid ha hb hd hc h1 (by rw [G.mid_comm hd hc]; exact h2)).symm
  · exact hdisj.2.2.1 (hext_mid hb ha hd hc h1 (by rw [G.mid_comm hd hc]; exact h2)).symm
  · exact hdisj.1 (hext_ext hb ha hd hc h1 h2).symm

/-- **Uniform Row-Sum Bound**: `∑_{f ≠ e} |R(e, f)| ≤ 2208 < 2288` for EVERY pair `e = (a, b)`
    in ANY `AbelianGroup6` satisfying `HasUniformFive`! -/
theorem rPair_off_diag_row_sum_le (h5 : G.HasUniformFive) {a b : Nat} (hab : a < b) (hb : b < N) :
    sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (G.rPair a b c d) : Int)) ≤ 2208 := by
  have ha : a < N := Nat.lt_trans hab hb
  have hne_ab : a ≠ b := Nat.ne_of_lt hab
  have hle : sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (G.rPair a b c d) : Int)) ≤
             sumPairs N (fun c d => G.rBoundSharp a b c d) := by
    apply sumPairs_le; intro c d hcd hd
    by_cases heq : c = a ∧ d = b
    · rw [ite_eq_left heq]
      unfold rBoundSharp
      have t1 : 0 ≤ sumRange 6 (fun k => bInt (G.ovAPLine k a b c d)) := sumRange_nonneg (fun _ _ => bInt_nonneg _)
      have t2 : 0 ≤ sumRange 4 (fun o => sumRange 15 (fun s => shWeight s * bInt (ovLine o a b c d ∧ G.shLine s a b c d))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ => Int.mul_nonneg (shWeight_nonneg s) (bInt_nonneg _)))
      have t3 : 0 ≤ sumRange 3 (fun i => sumRange 3 (fun j => if i = j then 0 else bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split <;> first | omega | exact bInt_nonneg _))
      have t4 : 0 ≤ sumRange 3 (fun i => sumRange 3 (fun j => if i = j then 0 else bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split <;> first | omega | exact bInt_nonneg _))
      have t5 : 0 ≤ sumRange 6 (fun i => sumRange 6 (fun j => bInt ((a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ G.apLine i a b c d ∧ G.apLine (6 + j) a b c d))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => bInt_nonneg _))
      have t6 : 0 ≤ sumRange 12 (fun k => sumRange 15 (fun s => shWeight s * bInt (G.apLine k a b c d ∧ G.shLine s a b c d))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ => Int.mul_nonneg (shWeight_nonneg s) (bInt_nonneg _)))
      omega
    · rw [ite_eq_right heq]
      exact G.natAbs_rPair_le_rBoundSharp hab hb hcd hd heq
  have swapPR : ∀ (K : Nat) (f : Nat → Nat → Nat → Int),
      sumPairs N (fun c d => sumRange K (fun k => f k c d)) =
      sumRange K (fun k => sumPairs N (fun c d => f k c d)) := by
    intro K f
    induction K with
    | zero => simp [sumRange]; exact sumPairs_eq_zero (fun _ _ _ _ => rfl)
    | succ m ih =>
      rw [sumRange_succ, ← ih, ← sumPairs_add_fn]
      exact sumPairs_congr (fun c d _ _ => sumRange_succ m (fun k => f k c d))
  unfold rBoundSharp at hle
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
      sumPairs_mul_left, sumPairs_mul_left, sumPairs_add_fn, sumPairs_add_fn] at hle
  -- Term 1: `≤ 6` (`176 * 6 = 1056`)
  have t1 : sumPairs N (fun c d => sumRange 6 (fun k => bInt (G.ovAPLine k a b c d))) ≤ 6 := by
    rw [swapPR]
    have h := sumRange_le (N := 6) (f := fun k => sumPairs N (fun c d => bInt (G.ovAPLine k a b c d)))
      (g := fun _ => 1) (fun k _ => sumPairs_bInt_unique (fun _ _ _ _ h1 _ h2 _ p1 p2 => G.ovAPLine_unique h1 h2 p1 p2))
    rw [sumRange_const] at h; omega
  -- Term 2: `≤ 4 * 36 = 144`
  have t2 : sumPairs N (fun c d => sumRange 4 (fun o => sumRange 15 (fun s =>
      shWeight s * bInt (ovLine o a b c d ∧ G.shLine s a b c d)))) ≤ 144 := by
    rw [swapPR]
    have h := sumRange_le (N := 4)
      (f := fun o => sumPairs N (fun c d => sumRange 15 (fun s => shWeight s * bInt (ovLine o a b c d ∧ G.shLine s a b c d))))
      (g := fun _ => 36) (fun o _ => by
        rw [swapPR]
        have h15 := sumRange_le (N := 15)
          (f := fun s => sumPairs N (fun c d => shWeight s * bInt (ovLine o a b c d ∧ G.shLine s a b c d)))
          (g := fun s => shWeight s) (fun s _ => by
            rw [sumPairs_mul_left]
            have hu : sumPairs N (fun c d => bInt (ovLine o a b c d ∧ G.shLine s a b c d)) ≤ 1 :=
              sumPairs_bInt_unique (fun c1 d1 c2 d2 h1 hd1 h2 hd2 p1 p2 =>
                G.ovLine_shLine_unique (Nat.lt_trans h1 hd1) hd1 (Nat.lt_trans h2 hd2) hd2 p1 p2)
            unfold shWeight; split <;> omega)
        have h36 : sumRange 15 (fun s => shWeight s) = 36 := by decide
        omega)
    rw [sumRange_const] at h; omega
  -- Term 3a: `≤ 6` (off-diagonal `3 × 3`)
  have t3a : sumPairs N (fun c d => sumRange 3 (fun i => sumRange 3 (fun j =>
      if i = j then 0 else bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d)))) ≤ 6 := by
    rw [swapPR]
    have h := sumRange_le (N := 3)
      (f := fun i => sumPairs N (fun c d => sumRange 3 (fun j => if i = j then 0 else bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d))))
      (g := fun i => sumRange 3 (fun j => if i = j then (0 : Int) else 1)) (fun i hi => by
        rw [swapPR]
        apply sumRange_le; intro j hj
        by_cases hij : i = j
        · rw [ite_eq_left hij, sumPairs_eq_zero (fun _ _ _ _ => by rw [ite_eq_left hij])]; omega
        · rw [ite_eq_right hij]
          have h1 : sumPairs N (fun c d => if i = j then 0 else bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d)) =
                    sumPairs N (fun c d => bInt (G.apLine i a b c d ∧ G.apLine (3 + j) a b c d)) :=
            sumPairs_congr (fun _ _ _ _ => ite_eq_right hij)
          rw [h1]
          exact sumPairs_bInt_unique (fun c1 d1 c2 d2 h1 hd1 h2 hd2 p1 p2 =>
            G.apLine_pair_unique (i := i) (j := 3 + j) ha hb hne_ab
              (Nat.lt_trans h1 hd1) hd1 (Nat.lt_trans h2 hd2) hd2
              (by omega) (by omega) (Or.inl ⟨hi, by omega, by omega⟩) p1 p2))
    have h6 : sumRange 3 (fun i => sumRange 3 (fun j => if i = j then (0 : Int) else 1)) = 6 := by decide
    omega
  -- Term 3b: `≤ 6` (off-diagonal `3 × 3`)
  have t3b : sumPairs N (fun c d => sumRange 3 (fun i => sumRange 3 (fun j =>
      if i = j then 0 else bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d)))) ≤ 6 := by
    rw [swapPR]
    have h := sumRange_le (N := 3)
      (f := fun i => sumPairs N (fun c d => sumRange 3 (fun j => if i = j then 0 else bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d))))
      (g := fun i => sumRange 3 (fun j => if i = j then (0 : Int) else 1)) (fun i hi => by
        rw [swapPR]
        apply sumRange_le; intro j hj
        by_cases hij : i = j
        · rw [ite_eq_left hij, sumPairs_eq_zero (fun _ _ _ _ => by rw [ite_eq_left hij])]; omega
        · rw [ite_eq_right hij]
          have h1 : sumPairs N (fun c d => if i = j then 0 else bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d)) =
                    sumPairs N (fun c d => bInt (G.apLine (6 + i) a b c d ∧ G.apLine (9 + j) a b c d)) :=
            sumPairs_congr (fun _ _ _ _ => ite_eq_right hij)
          rw [h1]
          exact sumPairs_bInt_unique (fun c1 d1 c2 d2 h1 hd1 h2 hd2 p1 p2 =>
            G.apLine_pair_unique (i := 6 + i) (j := 9 + j) ha hb hne_ab
              (Nat.lt_trans h1 hd1) hd1 (Nat.lt_trans h2 hd2) hd2
              (by omega) (by omega) (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)) p1 p2))
    have h6 : sumRange 3 (fun i => sumRange 3 (fun j => if i = j then (0 : Int) else 1)) = 6 := by decide
    omega
  -- Term 3c: `≤ 24` (`36 - 12` excluded pairs on disjoint `(a,b), (c,d)`)
  have t3c : sumPairs N (fun c d => sumRange 6 (fun i => sumRange 6 (fun j =>
      bInt ((a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ G.apLine i a b c d ∧ G.apLine (6 + j) a b c d)))) ≤ 24 := by
    let isExcl (i j : Nat) : Bool :=
      (i == 0 && (j == 2 || j == 5)) || (i == 1 && (j == 1 || j == 3)) || (i == 2 && (j == 0 || j == 4)) ||
      (i == 3 && (j == 1 || j == 4)) || (i == 4 && (j == 2 || j == 3)) || (i == 5 && (j == 0 || j == 5))
    rw [swapPR]
    have h := sumRange_le (N := 6)
      (f := fun i => sumPairs N (fun c d => sumRange 6 (fun j =>
        bInt ((a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ G.apLine i a b c d ∧ G.apLine (6 + j) a b c d))))
      (g := fun i => sumRange 6 (fun j => if isExcl i j then (0 : Int) else 1)) (fun i hi => by
        rw [swapPR]
        apply sumRange_le; intro j hj
        by_cases hex : isExcl i j = true
        · rw [ite_eq_left hex]
          have hz : sumPairs N (fun c d => bInt ((a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ G.apLine i a b c d ∧ G.apLine (6 + j) a b c d)) = 0 := by
            apply sumPairs_eq_zero; intro c d hcd hd
            apply bInt_neg; intro ⟨hdisj, hp1, hp2⟩
            have hpair : (i = 0 ∧ (j = 2 ∨ j = 5)) ∨ (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 0 ∨ j = 4)) ∨
                         (i = 3 ∧ (j = 1 ∨ j = 4)) ∨ (i = 4 ∧ (j = 2 ∨ j = 3)) ∨ (i = 5 ∧ (j = 0 ∨ j = 5)) := by
              dsimp only [isExcl] at hex
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
              rcases hex with (((((h | h) | h) | h) | h) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
            exact G.disjoint_ap_cross_impossible ha hb (Nat.lt_trans hcd hd) hd hdisj hp1 hp2 hpair
          omega
        · rw [ite_eq_right hex]
          exact sumPairs_bInt_unique (fun c1 d1 c2 d2 h1 hd1 h2 hd2 p1 p2 =>
            G.apLine_pair_unique ha hb hne_ab (Nat.lt_trans h1 hd1) hd1 (Nat.lt_trans h2 hd2) hd2
              (by omega) (by omega) (Or.inr (Or.inl ⟨hi, by omega⟩)) p1.2 p2.2))
    have h24 : sumRange 6 (fun i => sumRange 6 (fun j => if isExcl i j then (0 : Int) else 1)) = 24 := by decide
    omega
  -- Term 4: `≤ 12 * 36 = 432`
  have t4 : sumPairs N (fun c d => sumRange 12 (fun k => sumRange 15 (fun s =>
      shWeight s * bInt (G.apLine k a b c d ∧ G.shLine s a b c d)))) ≤ 432 := by
    rw [swapPR]
    have h := sumRange_le (N := 12)
      (f := fun k => sumPairs N (fun c d => sumRange 15 (fun s => shWeight s * bInt (G.apLine k a b c d ∧ G.shLine s a b c d))))
      (g := fun _ => 36) (fun k hk => by
        rw [swapPR]
        have h15 := sumRange_le (N := 15)
          (f := fun s => sumPairs N (fun c d => shWeight s * bInt (G.apLine k a b c d ∧ G.shLine s a b c d)))
          (g := fun s => shWeight s) (fun s hs => by
            rw [sumPairs_mul_left]
            have hu : sumPairs N (fun c d => bInt (G.apLine k a b c d ∧ G.shLine s a b c d)) ≤ 1 :=
              sumPairs_bInt_unique (fun c1 d1 c2 d2 h1 hd1 h2 hd2 p1 p2 =>
                G.apLine_shLine_unique h5 ha hb hne_ab (Nat.lt_trans h1 hd1) hd1 (Nat.lt_trans h2 hd2) hd2 hk hs p1 p2)
            unfold shWeight; split <;> omega)
        have h36 : sumRange 15 (fun s => shWeight s) = 36 := by decide
        omega)
    rw [sumRange_const] at h; omega
  -- Total: `176*6 + 144 + 16*(6 + 6 + 24) + 432 = 1056 + 144 + 576 + 432 = 2208`!
  omega

/-! ## Section 7. Diagonal Dominance & Main All-Group Linear Barrier Theorem -/

theorem quadResidualGrp_nonneg (h5 : G.HasUniformFive) (v : Row2 → Int) :
    0 ≤ sumPairs N (fun a b => sumPairs N (fun c d =>
          v (.two a b) * v (.two c d) * G.rPair a b c d)) := by
  have hsplit : ∀ a b, a < b → b < N →
      sumPairs N (fun c d => v (.two a b) * v (.two c d) * G.rPair a b c d) =
      2288 * (v (.two a b) * v (.two a b)) +
      sumPairs N (fun c d => if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * G.rPair a b c d) := by
    intro a b hab hb
    have hfn : ∀ c d, c < d → d < N →
        v (.two a b) * v (.two c d) * G.rPair a b c d =
        (if c = a ∧ d = b then v (.two a b) * v (.two c d) * G.rPair a b c d else 0) +
        (if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * G.rPair a b c d) := by
      intro c d _ _; by_cases h : c = a ∧ d = b <;> simp [h]
    rw [sumPairs_congr hfn, sumPairs_add_fn, sumPairs_single hab hb, G.rPair_diag hab hb]
    have hcomm : v (.two a b) * v (.two a b) * 2288 = 2288 * (v (.two a b) * v (.two a b)) :=
      Int.mul_comm _ 2288
    rw [hcomm]
  rw [sumPairs_congr hsplit, sumPairs_add_fn]
  have h2 : 0 ≤ 2 * (sumPairs N (fun a b => 2288 * (v (.two a b) * v (.two a b))) +
                     sumPairs N (fun a b => sumPairs N (fun c d =>
                       if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * G.rPair a b c d))) := by
    let offAbs (a b c d : Nat) : Int :=
      if c = a ∧ d = b then 0 else (Int.natAbs (G.rPair a b c d) : Int)
    have hcs :
        -(sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))))) ≤
        2 * sumPairs N (fun a b => sumPairs N (fun c d =>
            if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * G.rPair a b c d)) := by
      rw [← sumPairs_mul_left]
      have hl : -(sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))))) =
          sumPairs N (fun a b => sumPairs N (fun c d =>
            -(offAbs a b c d) * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) := by
        have hneg : ∀ (f : Nat → Nat → Int), -(sumPairs N f) = sumPairs N (fun x y => -(f x y)) := by
          intro f
          have h1 := sumPairs_mul_left N (-1) f
          have h2 : ∀ x y, x < y → y < N → -1 * f x y = -(f x y) := fun _ _ _ _ => by omega
          rw [sumPairs_congr h2] at h1; omega
        rw [hneg]; apply sumPairs_congr; intro a b _ _
        rw [hneg]; apply sumPairs_congr; intro c d _ _
        rw [Int.neg_mul]
      rw [hl]
      apply sumPairs_le; intro a b _ _
      rw [← sumPairs_mul_left]
      apply sumPairs_le; intro c d _ _
      dsimp only [offAbs]
      by_cases h : c = a ∧ d = b
      · simp [h]
      · simp only [ite_eq_right h]
        exact neg_abs_mul_le (G.rPair a b c d) (v (.two a b)) (v (.two c d))
    have hsym_abs :
        sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) =
        2 * sumPairs N (fun a b =>
            (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) := by
      have hexp : ∀ a b, a < b → b < N →
          sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))) =
          sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b))) +
          sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d))) := by
        intro a b _ _; rw [← sumPairs_add_fn]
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
            rw [ite_eq_right h, ite_eq_right h', G.rPair_symm hab hb hcd hd]
        rw [hso]
      rw [h1, h2']; omega
    have hdom :
        sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) ≤
        sumPairs N (fun a b => 2288 * (v (.two a b) * v (.two a b))) := by
      apply sumPairs_le; intro a b hab hb
      have hrow : sumPairs N (fun c d => offAbs a b c d) ≤ 2208 := G.rPair_off_diag_row_sum_le h5 hab hb
      exact Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
    omega
  omega

/-- Exact decomposition `quadL2 N (muGrp G) v = quadSOSGrp G v + quadResidualGrp G v`. -/
theorem quadL2_muGrp_eq_sos_plus_res (v : Row2 → Int) :
    quadL2 N G.muGrp v =
    G.quadSOSGrp v + sumPairs N (fun a b => sumPairs N (fun c d =>
      v (.two a b) * v (.two c d) * G.rPair a b c d)) := by
  rw [G.quadSOSGrp_eq_bilinear]
  unfold quadL2
  have hdiff :
      sumRows N (fun I => sumRows N (fun J => v I * v J * G.muGrp (unionRow2 I J))) -
      sumRows N (fun I => sumRows N (fun J => v I * v J * G.qMatGrp I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (G.muGrp (unionRow2 I J) - G.qMatGrp I J))) := by
    have hsub : ∀ f g : Row2 → Int, sumRows N (fun x => f x - g x) = sumRows N f - sumRows N g := by
      intro f g; dsimp only [sumRows]; rw [sumRange_sub_fn, sumPairs_sub_fn]; omega
    rw [← hsub]; apply sumRows_congr; intro I _
    rw [← hsub]; apply sumRows_congr; intro J _
    rw [Int.mul_sub]
  have honly_pp :
      sumRows N (fun I => sumRows N (fun J => v I * v J * (G.muGrp (unionRow2 I J) - G.qMatGrp I J))) =
      sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * G.rPair a b c d)) := by
    have hzero_row : ∀ I J : Row2, I.valid N → J.valid N →
        (match I, J with | .two _ _, .two _ _ => False | _, _ => True) →
        G.muGrp (unionRow2 I J) - G.qMatGrp I J = 0 := by
      intro I J hI hJ hnot
      cases I with
      | empty =>
        rw [G.qMatGrp_symm, G.qMatGrp_empty_right hJ,
            unionRow2_symm (show Row2.valid N .empty from trivial) hJ]; omega
      | one i =>
        cases J with
        | empty => rw [G.qMatGrp_empty_right hI]; omega
        | one j => rw [G.qMatGrp_one_one hI hJ]; omega
        | two a b => rw [G.qMatGrp_one_two hI hJ.1 hJ.2]; omega
      | two a b =>
        cases J with
        | empty => rw [G.qMatGrp_empty_right hI]; omega
        | one j =>
          rw [G.qMatGrp_symm, G.qMatGrp_one_two hJ hI.1 hI.2, unionRow2_symm (N := N) hI hJ]; omega
        | two _ _ => exact False.elim hnot
    dsimp only [sumRows]
    have he : v .empty * v .empty * (G.muGrp (unionRow2 .empty .empty) - G.qMatGrp .empty .empty) +
        sumRange N (fun j => v .empty * v (.one j) * (G.muGrp (unionRow2 .empty (.one j)) - G.qMatGrp .empty (.one j))) +
        sumPairs N (fun c d => v .empty * v (.two c d) * (G.muGrp (unionRow2 .empty (.two c d)) - G.qMatGrp .empty (.two c d))) = 0 := by
      have h0 : v .empty * v .empty * (G.muGrp (unionRow2 .empty .empty) - G.qMatGrp .empty .empty) = 0 := by
        rw [hzero_row .empty .empty trivial trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v .empty * v (.one j) * (G.muGrp (unionRow2 .empty (.one j)) - G.qMatGrp .empty (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row .empty (.one j) trivial hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v .empty * v (.two c d) * (G.muGrp (unionRow2 .empty (.two c d)) - G.qMatGrp .empty (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row .empty (.two c d) trivial ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have ho : sumRange N (fun i =>
        v (.one i) * v .empty * (G.muGrp (unionRow2 (.one i) .empty) - G.qMatGrp (.one i) .empty) +
        sumRange N (fun j => v (.one i) * v (.one j) * (G.muGrp (unionRow2 (.one i) (.one j)) - G.qMatGrp (.one i) (.one j))) +
        sumPairs N (fun c d => v (.one i) * v (.two c d) * (G.muGrp (unionRow2 (.one i) (.two c d)) - G.qMatGrp (.one i) (.two c d)))) = 0 := by
      apply sumRange_eq_zero; intro i hi
      have h0 : v (.one i) * v .empty * (G.muGrp (unionRow2 (.one i) .empty) - G.qMatGrp (.one i) .empty) = 0 := by
        rw [hzero_row (.one i) .empty hi trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.one i) * v (.one j) * (G.muGrp (unionRow2 (.one i) (.one j)) - G.qMatGrp (.one i) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.one i) (.one j) hi hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.one i) * v (.two c d) * (G.muGrp (unionRow2 (.one i) (.two c d)) - G.qMatGrp (.one i) (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row (.one i) (.two c d) hi ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have hp : sumPairs N (fun a b =>
        v (.two a b) * v .empty * (G.muGrp (unionRow2 (.two a b) .empty) - G.qMatGrp (.two a b) .empty) +
        sumRange N (fun j => v (.two a b) * v (.one j) * (G.muGrp (unionRow2 (.two a b) (.one j)) - G.qMatGrp (.two a b) (.one j))) +
        sumPairs N (fun c d => v (.two a b) * v (.two c d) * (G.muGrp (unionRow2 (.two a b) (.two c d)) - G.qMatGrp (.two a b) (.two c d)))) =
        sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * G.rPair a b c d)) := by
      apply sumPairs_congr; intro a b hab hb
      have h0 : v (.two a b) * v .empty * (G.muGrp (unionRow2 (.two a b) .empty) - G.qMatGrp (.two a b) .empty) = 0 := by
        rw [hzero_row (.two a b) .empty ⟨hab, hb⟩ trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.two a b) * v (.one j) * (G.muGrp (unionRow2 (.two a b) (.one j)) - G.qMatGrp (.two a b) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.two a b) (.one j) ⟨hab, hb⟩ hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.two a b) * v (.two c d) * (G.muGrp (unionRow2 (.two a b) (.two c d)) - G.qMatGrp (.two a b) (.two c d))) =
                sumPairs N (fun c d => v (.two a b) * v (.two c d) * G.rPair a b c d) :=
        sumPairs_congr (fun c d _ _ => rfl)
      rw [h0, h1, h2]; omega
    rw [he, ho, hp]; omega
  omega

/-- **Unconditional Order-2 Lasserre Feasibility on ANY `AbelianGroup6` with `HasUniformFive`**! -/
theorem muGrp_feasible (h5 : G.HasUniformFive) : G.FeasibleL2Group 456976 G.muGrp where
  D_pos := by decide
  norm := rfl
  ap_zero := fun S _ h => G.muGrp_ap_zero S h
  psd := fun v => by
    rw [G.quadL2_muGrp_eq_sos_plus_res]
    have h1 := G.quadSOSGrp_nonneg v
    have h2 := G.quadResidualGrp_nonneg h5 v
    omega

/-- **Master Theorem (All-Group Degree-4 SoS Blindness)**:
    For EVERY finite abelian group `G` with `gcd(|G|, 6) = 1` and `HasUniformFive G`,
    there exists a nonnegative Order-2 Lasserre feasible moment vector `μ` at `D = 456,976`
    satisfying `L_2(H_3(G)) ≥ L_2^+(H_3(G)) ≥ |G| / 13`! -/
theorem lasserre2_all_abelian6_uniform5 (h5 : G.HasUniformFive) :
    ∃ μ : Supp4 → Int,
      G.FeasibleL2Group 456976 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      13 * sumObj N μ = (N : Int) * 456976 :=
  ⟨G.muGrp, G.muGrp_feasible h5, G.muGrp_nonneg, G.muGrp_sumObj⟩

end AbelianGroup6

/-! ## Section 8. Concrete Instances: Cyclic `Z/M Z` & Vector Spaces `(Z/pZ)^n` (`p ≥ 5`) -/

/-- Exact inverse of `3` modulo any `p ≥ 1` with `p % 3 ≠ 0`. -/
def inv3Mod (p : Nat) : Nat :=
  if p % 3 = 1 then (2 * p + 1) / 3 else (p + 1) / 3

theorem three_mul_inv3Mod {p : Nat} (hp : p % 3 ≠ 0) : (3 * inv3Mod p) % p = 1 % p := by
  unfold inv3Mod
  have hm : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hm with h1 | h2
  · rw [ite_eq_left h1]
    have hdiv : 3 * ((2 * p + 1) / 3) = 2 * p + 1 := by omega
    rw [hdiv]
    have hmod : (2 * p + 1) % p = (1 + p * 2) % p := by congr 1; omega
    rw [hmod, Nat.add_mul_mod_self_left]
  · have hne : p % 3 ≠ 1 := by omega
    rw [ite_eq_right hne]
    have hdiv : 3 * ((p + 1) / 3) = p + 1 := by omega
    rw [hdiv]
    have hmod : (p + 1) % p = (1 + p * 1) % p := by congr 1; omega
    rw [hmod, Nat.add_mul_mod_self_left]

/-- Exact `AbelianGroup6 M` for any cyclic group `Z / M Z` with `M % 2 = 1` and `M % 3 ≠ 0`. -/
def cyclicAbelian6 (M : Nat) (hodd : M % 2 = 1) (h3 : M % 3 ≠ 0) : AbelianGroup6 M where
  zero := 0
  add := fun x y => (x + y) % M
  neg := fun x => (M - x % M) % M
  half := fun x => (x * ((M + 1) / 2)) % M
  third := fun x => (x * inv3Mod M) % M
  zero_lt := by omega
  add_lt := fun _ _ _ _ => Nat.mod_lt _ (by omega)
  neg_lt := fun _ _ => Nat.mod_lt _ (by omega)
  half_lt := fun _ _ => Nat.mod_lt _ (by omega)
  third_lt := fun _ _ => Nat.mod_lt _ (by omega)
  add_comm := fun x y _ _ => by rw [Nat.add_comm]
  add_assoc := fun x y z _ _ _ => by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_zero := fun x hx => by rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
  add_neg := fun x hx => by
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt hx]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have h1 : x + (M - x) = M := by omega
      rw [h1, Nat.mod_self]
  half_spec := fun x hx => by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have h1 : x * ((M + 1) / 2) + x * ((M + 1) / 2) = x * (2 * ((M + 1) / 2)) := by
      have h2m : 2 * ((M + 1) / 2) = (M + 1) / 2 + (M + 1) / 2 := by omega
      rw [h2m, Nat.mul_add]
    have h2 : 2 * ((M + 1) / 2) = M + 1 := by omega
    rw [h1, h2, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm x M, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hx
  third_spec := fun x hx => by
    have hmod3 : (((x * inv3Mod M % M + x * inv3Mod M % M) % M) + x * inv3Mod M % M) % M =
        (x * inv3Mod M + x * inv3Mod M + x * inv3Mod M) % M := by
      have hA : (x * inv3Mod M % M + x * inv3Mod M % M) % M = (x * inv3Mod M + x * inv3Mod M) % M :=
        (Nat.add_mod (x * inv3Mod M) (x * inv3Mod M) M).symm
      rw [hA, ← Nat.add_mod (x * inv3Mod M + x * inv3Mod M) (x * inv3Mod M) M]
    rw [hmod3]
    have h1 : x * inv3Mod M + x * inv3Mod M + x * inv3Mod M = x * (3 * inv3Mod M) := by
      have : 3 * inv3Mod M = inv3Mod M + inv3Mod M + inv3Mod M := by omega
      rw [this, Nat.mul_add, Nat.mul_add]
    rw [h1, Nat.mul_mod, three_mul_inv3Mod h3]
    by_cases hM1 : M = 1
    · subst hM1; have hx0 : x = 0 := by omega
      subst hx0; decide
    · have h1m : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx]

/-- Exact inverse of `5` modulo any `M ≥ 1` with `M % 5 ≠ 0`. -/
def inv5Mod (M : Nat) : Nat :=
  if M % 5 = 1 then (4 * M + 1) / 5
  else if M % 5 = 2 then (2 * M + 1) / 5
  else if M % 5 = 3 then (3 * M + 1) / 5
  else (M + 1) / 5

theorem five_mul_inv5Mod {M : Nat} (h5 : M % 5 ≠ 0) : (5 * inv5Mod M) % M = 1 % M := by
  unfold inv5Mod
  have hcases : M % 5 = 1 ∨ M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · rw [ite_eq_left h1]
    have hd : 5 * ((4 * M + 1) / 5) = 1 + M * 4 := by omega
    rw [hd, Nat.add_mul_mod_self_left]
  · rw [ite_eq_right (by omega : M % 5 ≠ 1), ite_eq_left h2]
    have hd : 5 * ((2 * M + 1) / 5) = 1 + M * 2 := by omega
    rw [hd, Nat.add_mul_mod_self_left]
  · rw [ite_eq_right (by omega : M % 5 ≠ 1), ite_eq_right (by omega : M % 5 ≠ 2), ite_eq_left h3]
    have hd : 5 * ((3 * M + 1) / 5) = 1 + M * 3 := by omega
    rw [hd, Nat.add_mul_mod_self_left]
  · rw [ite_eq_right (by omega : M % 5 ≠ 1), ite_eq_right (by omega : M % 5 ≠ 2),
        ite_eq_right (by omega : M % 5 ≠ 3)]
    have hd : 5 * ((M + 1) / 5) = 1 + M * 1 := by omega
    rw [hd, Nat.add_mul_mod_self_left]

theorem cyclicAbelian6_mul5 {M : Nat} (hodd : M % 2 = 1) (h3 : M % 3 ≠ 0) (x : Nat) :
    (cyclicAbelian6 M hodd h3).mul5 x = (5 * x) % M := by
  change (((((x + x) % M + (x + x) % M) % M) + x) % M) = (5 * x) % M
  rw [← Nat.add_mod (x + x) (x + x) M, Nat.mod_add_mod]
  congr 1; omega

theorem cyclicAbelian6_uniform5 {M : Nat} (hodd : M % 2 = 1) (h3 : M % 3 ≠ 0)
    (h5 : M = 5 ∨ M % 5 ≠ 0) : (cyclicAbelian6 M hodd h3).HasUniformFive := by
  cases h5 with
  | inl hM5 =>
    subst hM5
    right; intro x _
    rw [cyclicAbelian6_mul5]; exact Nat.mul_mod_right 5 x
  | inr h5ne =>
    left; intro x y hx hy heq
    rw [cyclicAbelian6_mul5, cyclicAbelian6_mul5] at heq
    have hmul : (inv5Mod M * ((5 * x) % M)) % M = (inv5Mod M * ((5 * y) % M)) % M :=
      congrArg (fun t => (inv5Mod M * t) % M) heq
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod (inv5Mod M) ((5 * y) % M),
        Nat.mod_mod, ← Nat.mul_mod] at hmul
    have hassoc : ∀ z, inv5Mod M * (5 * z) = (5 * inv5Mod M) * z := fun z => by
      rw [← Nat.mul_assoc, Nat.mul_comm (inv5Mod M) 5]
    rw [hassoc x, hassoc y, Nat.mul_mod, Nat.mul_mod (5 * inv5Mod M) y, five_mul_inv5Mod h5ne] at hmul
    by_cases hM1 : M = 1
    · omega
    · have h1m : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m, Nat.one_mul, Nat.one_mul, Nat.mod_mod, Nat.mod_mod,
          Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmul
      exact hmul

/-- Coordinate-wise operations on `(Z / p Z)^n` encoded in base `p` on `[0, p^n)`. -/
def vecAdd (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => ((a % p + b % p) % p) + p * vecAdd p n (a / p) (b / p)

def vecNeg (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => ((p - a % p) % p) + p * vecNeg p n (a / p)

def vecScale (p c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => (((a % p) * c) % p) + p * vecScale p c n (a / p)

private theorem div_add_mul_p {p d q : Nat} (hp : 0 < p) (hd : d < p) : (d + p * q) / p = q := by
  rw [Nat.add_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hd, Nat.add_zero]

private theorem mod_add_mul_p {p d q : Nat} (hd : d < p) : (d + p * q) % p = d := by
  rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

theorem pow_pos_of_pos {p : Nat} (hp : 0 < p) (n : Nat) : 0 < p ^ n := Nat.pow_pos hp

theorem vecAdd_lt {p : Nat} (hp : 0 < p) : ∀ n a b, vecAdd p n a b < p ^ n
  | 0, _, _ => by simp [vecAdd]
  | n + 1, a, b => by
    unfold vecAdd
    have h1 : (a % p + b % p) % p < p := Nat.mod_lt _ hp
    have h2 : vecAdd p n (a / p) (b / p) < p ^ n := vecAdd_lt hp n (a / p) (b / p)
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hle : p * (vecAdd p n (a / p) (b / p) + 1) ≤ p * p ^ n := Nat.mul_le_mul_left p h2
    rw [Nat.mul_add, Nat.mul_one] at hle; omega

theorem vecNeg_lt {p : Nat} (hp : 0 < p) : ∀ n a, vecNeg p n a < p ^ n
  | 0, _ => by simp [vecNeg]
  | n + 1, a => by
    unfold vecNeg
    have h1 : (p - a % p) % p < p := Nat.mod_lt _ hp
    have h2 : vecNeg p n (a / p) < p ^ n := vecNeg_lt hp n (a / p)
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hle : p * (vecNeg p n (a / p) + 1) ≤ p * p ^ n := Nat.mul_le_mul_left p h2
    rw [Nat.mul_add, Nat.mul_one] at hle; omega

theorem vecScale_lt {p c : Nat} (hp : 0 < p) : ∀ n a, vecScale p c n a < p ^ n
  | 0, _ => by simp [vecScale]
  | n + 1, a => by
    unfold vecScale
    have h1 : ((a % p) * c) % p < p := Nat.mod_lt _ hp
    have h2 : vecScale p c n (a / p) < p ^ n := vecScale_lt hp n (a / p)
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hle : p * (vecScale p c n (a / p) + 1) ≤ p * p ^ n := Nat.mul_le_mul_left p h2
    rw [Nat.mul_add, Nat.mul_one] at hle; omega

theorem vecAdd_comm (p : Nat) : ∀ n a b, vecAdd p n a b = vecAdd p n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by unfold vecAdd; rw [Nat.add_comm (a % p) (b % p), vecAdd_comm p n]

theorem vecAdd_assoc {p : Nat} (hp : 0 < p) : ∀ n a b c,
    vecAdd p n (vecAdd p n a b) c = vecAdd p n a (vecAdd p n b c)
  | 0, _, _, _ => rfl
  | n + 1, a, b, c => by
    simp only [vecAdd, mod_add_mul_p (Nat.mod_lt _ hp), div_add_mul_p hp (Nat.mod_lt _ hp), vecAdd_assoc hp n]
    congr 1
    rw [← Nat.add_mod a b p, ← Nat.add_mod (a + b) c p, Nat.add_assoc,
        Nat.add_mod a (b + c) p, Nat.add_mod b c p]

theorem vecAdd_zero {p : Nat} (hp : 0 < p) : ∀ n a, a < p ^ n → vecAdd p n a 0 = a
  | 0, a, ha => by simp at ha; simp [vecAdd, ha]
  | n + 1, a, ha => by
    unfold vecAdd
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq : a / p < p ^ n := Nat.div_lt_of_lt_mul (hpow ▸ ha)
    rw [Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.zero_div, vecAdd_zero hp n (a / p) hq,
        Nat.add_comm, Nat.div_add_mod]

theorem vecAdd_neg {p : Nat} (hp : 0 < p) : ∀ n a, vecAdd p n a (vecNeg p n a) = 0
  | 0, _ => rfl
  | n + 1, a => by
    simp only [vecAdd, vecNeg, mod_add_mul_p (Nat.mod_lt _ hp), div_add_mul_p hp (Nat.mod_lt _ hp), vecAdd_neg hp n]
    rw [Nat.add_mod_mod]
    have hm : a % p < p := Nat.mod_lt _ hp
    by_cases h0 : a % p = 0
    · rw [h0]; simp
    · have hsum : a % p + (p - a % p) = p := by omega
      rw [hsum, Nat.mod_self]; simp

theorem vecAdd_scale_scale {p c1 c2 : Nat} (hp : 0 < p) : ∀ n a,
    vecAdd p n (vecScale p c1 n a) (vecScale p c2 n a) = vecScale p (c1 + c2) n a
  | 0, _ => rfl
  | n + 1, a => by
    simp only [vecAdd, vecScale, mod_add_mul_p (Nat.mod_lt _ hp), div_add_mul_p hp (Nat.mod_lt _ hp),
      vecAdd_scale_scale hp n]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.mul_add]

theorem vecScale_one {p : Nat} (hp : 0 < p) : ∀ n a, a < p ^ n → vecScale p 1 n a = a
  | 0, a, ha => by simp at ha; simp [vecScale, ha]
  | n + 1, a, ha => by
    unfold vecScale
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq : a / p < p ^ n := Nat.div_lt_of_lt_mul (hpow ▸ ha)
    rw [Nat.mul_one, Nat.mod_mod, vecScale_one hp n (a / p) hq, Nat.add_comm, Nat.div_add_mod]

theorem vecScale_mod {p c : Nat} : ∀ n a, vecScale p (c % p) n a = vecScale p c n a
  | 0, _ => rfl
  | n + 1, a => by
    unfold vecScale
    rw [Nat.mul_mod (a % p) (c % p), Nat.mod_mod c p, ← Nat.mul_mod (a % p) c, vecScale_mod n]

theorem vecScale_zero (p : Nat) : ∀ n a, vecScale p 0 n a = 0
  | 0, _ => rfl
  | n + 1, a => by unfold vecScale; rw [Nat.mul_zero, Nat.zero_mod, vecScale_zero p n]; simp

theorem vecScale_comp {p c1 c2 : Nat} (hp : 0 < p) : ∀ n a,
    vecScale p c1 n (vecScale p c2 n a) = vecScale p (c2 * c1) n a
  | 0, _ => rfl
  | n + 1, a => by
    simp only [vecScale, mod_add_mul_p (Nat.mod_lt _ hp), div_add_mul_p hp (Nat.mod_lt _ hp),
      vecScale_comp hp n]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

/-- Exact `AbelianGroup6 (p^n)` for `(Z / p Z)^n` (`p` coprime to `6`, ALL `n : Nat`)! -/
def vecModAbelian6 (p n : Nat) (hodd : p % 2 = 1) (h3 : p % 3 ≠ 0) : AbelianGroup6 (p ^ n) where
  zero := 0
  add := vecAdd p n
  neg := vecNeg p n
  half := vecScale p ((p + 1) / 2) n
  third := vecScale p (inv3Mod p) n
  zero_lt := pow_pos_of_pos (by omega) n
  add_lt := fun a b _ _ => vecAdd_lt (by omega) n a b
  neg_lt := fun a _ => vecNeg_lt (by omega) n a
  half_lt := fun a _ => vecScale_lt (by omega) n a
  third_lt := fun a _ => vecScale_lt (by omega) n a
  add_comm := fun a b _ _ => vecAdd_comm p n a b
  add_assoc := fun a b c _ _ _ => vecAdd_assoc (by omega) n a b c
  add_zero := fun a ha => vecAdd_zero (by omega) n a ha
  add_neg := fun a _ => vecAdd_neg (by omega) n a
  half_spec := fun a ha => by
    rw [vecAdd_scale_scale (by omega)]
    have h2 : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by omega
    rw [h2, ← vecScale_mod]
    by_cases hp1 : p = 1
    · subst hp1; simp at ha; rw [ha, vecScale_zero]
    · have hm : (p + 1) % p = 1 := by
        have : p + 1 = 1 + p * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hm, vecScale_one (by omega) n a ha]
  third_spec := fun a ha => by
    rw [vecAdd_scale_scale (by omega), vecAdd_scale_scale (by omega)]
    have h3s : inv3Mod p + inv3Mod p + inv3Mod p = 3 * inv3Mod p := by omega
    rw [h3s, ← vecScale_mod, three_mul_inv3Mod h3]
    by_cases hp1 : p = 1
    · subst hp1; simp at ha; rw [ha, vecScale_zero]
    · rw [Nat.mod_eq_of_lt (by omega : 1 < p), vecScale_one (by omega) n a ha]

theorem vecModAbelian6_mul5 {p n : Nat} (hodd : p % 2 = 1) (h3 : p % 3 ≠ 0) {a : Nat} (ha : a < p ^ n) :
    (vecModAbelian6 p n hodd h3).mul5 a = vecScale p 5 n a := by
  have hp : 0 < p := by omega
  have h1 : vecScale p 1 n a = a := vecScale_one hp n a ha
  calc (vecModAbelian6 p n hodd h3).mul5 a
      = vecAdd p n (vecAdd p n (vecAdd p n a a) (vecAdd p n a a)) a := rfl
    _ = vecAdd p n (vecAdd p n (vecAdd p n (vecScale p 1 n a) (vecScale p 1 n a))
          (vecAdd p n (vecScale p 1 n a) (vecScale p 1 n a))) (vecScale p 1 n a) := by rw [h1]
    _ = vecScale p 5 n a := by
          rw [vecAdd_scale_scale hp, vecAdd_scale_scale hp, vecAdd_scale_scale hp]

theorem vecModAbelian6_uniform5 {p n : Nat} (hodd : p % 2 = 1) (h3 : p % 3 ≠ 0)
    (h5 : p = 5 ∨ p % 5 ≠ 0) : (vecModAbelian6 p n hodd h3).HasUniformFive := by
  have hp : 0 < p := by omega
  cases h5 with
  | inl hp5 =>
    subst hp5
    right; intro x hx
    rw [vecModAbelian6_mul5 hodd h3 hx, ← vecScale_mod, Nat.mod_self, vecScale_zero]; rfl
  | inr h5ne =>
    left; intro x y hx hy heq
    rw [vecModAbelian6_mul5 hodd h3 hx, vecModAbelian6_mul5 hodd h3 hy] at heq
    have hcomp := congrArg (vecScale p (inv5Mod p) n) heq
    rw [vecScale_comp hp, vecScale_comp hp, ← vecScale_mod (c := 5 * inv5Mod p) n x,
        ← vecScale_mod (c := 5 * inv5Mod p) n y, five_mul_inv5Mod h5ne] at hcomp
    by_cases hp1 : p = 1
    · subst hp1; simp at hx hy; omega
    · rw [Nat.mod_eq_of_lt (by omega : 1 < p), vecScale_one hp n x hx, vecScale_one hp n y hy] at hcomp
      exact hcomp

/-! ## Section 9. Headline All-Odd-Prime Cap-Set & Exponential Integrality-Gap Theorems -/

/-- **All-Odd-Prime Cap-Set Degree-4 SoS Linear Barrier (`p ≥ 5`)**:
    For EVERY `p` coprime to `6` with `p = 5 ∨ p % 5 ≠ 0` (in particular EVERY prime `p ≥ 5`)
    and EVERY dimension `n : Nat`, there exists a nonnegative Order-2 Lasserre feasible moment
    vector `μ` on `H_3((Z/pZ)^n)` at `D = 456,976` achieving `L_2^+(H_3((Z/pZ)^n)) ≥ p^n / 13`! -/
theorem lasserre2_capset_all_primes_ge_5 (p n : Nat) (hodd : p % 2 = 1) (h3 : p % 3 ≠ 0)
    (h5 : p = 5 ∨ p % 5 ≠ 0) :
    let G := vecModAbelian6 p n hodd h3
    ∃ μ : Supp4 → Int,
      G.FeasibleL2Group 456976 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      13 * sumObj (p ^ n) μ = ((p ^ n : Nat) : Int) * 456976 :=
  (vecModAbelian6 p n hodd h3).lasserre2_all_abelian6_uniform5 (vecModAbelian6_uniform5 hodd h3 h5)

/-- **All-Cyclic Degree-4 SoS Linear Barrier**: `L_2^+(H_3(Z/M Z)) ≥ M / 13` for `M = 5`
    and EVERY `M` coprime to `30`! -/
theorem lasserre2_cyclic_all_coprime30 (M : Nat) (hodd : M % 2 = 1) (h3 : M % 3 ≠ 0)
    (h5 : M = 5 ∨ M % 5 ≠ 0) :
    let G := cyclicAbelian6 M hodd h3
    ∃ μ : Supp4 → Int,
      G.FeasibleL2Group 456976 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      13 * sumObj M μ = (M : Int) * 456976 :=
  (cyclicAbelian6 M hodd h3).lasserre2_all_abelian6_uniform5 (cyclicAbelian6_uniform5 hodd h3 h5)

/-- Arithmetic exponential growth lemma: `39 * 8924^n < 10000^n` for ALL `n ≥ 33`! -/
theorem exp_separation_39_8924_all_ge_33 (n : Nat) (hn : 33 ≤ n) :
    39 * 8924 ^ n < 10000 ^ n := by
  have hbase : 39 * 8924 ^ 33 < 10000 ^ 33 := by decide
  have hdiff : n = 33 + (n - 33) := by omega
  rw [hdiff, Nat.pow_add, Nat.pow_add]
  have hstep : ∀ k, 8924 ^ k ≤ 10000 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul ih (by decide)
  have hpos : 0 < 10000 ^ (n - 33) := Nat.pow_pos (by decide)
  calc 39 * (8924 ^ 33 * 8924 ^ (n - 33))
      = (39 * 8924 ^ 33) * 8924 ^ (n - 33) := (Nat.mul_assoc ..).symm
    _ ≤ (39 * 8924 ^ 33) * 10000 ^ (n - 33) := Nat.mul_le_mul_left _ (hstep (n - 33))
    _ < 10000 ^ 33 * 10000 ^ (n - 33) := Nat.mul_lt_mul_of_pos_right hbase hpos

/-- **Universal Exponential Degree-4 SoS Integrality Gap Across ALL Primes `p ≥ 5`**:
    For ANY `p ≥ 5` with `p % 2 = 1`, `p % 3 ≠ 0`, `p = 5 ∨ p % 5 ≠ 0`, ANY dimension `n ≥ 33`,
    and ANY cap-set size `cap : Nat` obeying the Ellenberg–Gijswijt bound
    `10000^n * cap ≤ 3 * (8924 * p)^n` (which holds for every prime `p ≥ 5` since `c_p ≤ c_5 < 0.8924`),
    the Degree-4 SoS optimum strictly exceeds `cap` by an exponential factor `≥ (1/39) · (10000/8924)^n > 1`! -/
theorem capset_all_primes_ge_5_exponential_gap
    (p n cap : Nat) (hodd : p % 2 = 1) (h3 : p % 3 ≠ 0) (h5 : p = 5 ∨ p % 5 ≠ 0)
    (hn : 33 ≤ n) (heg : 10000 ^ n * cap ≤ 3 * (8924 * p) ^ n) :
    let G := vecModAbelian6 p n hodd h3
    G.FeasibleL2Group 456976 G.muGrp ∧
    (cap : Int) * 456976 < sumObj (p ^ n) G.muGrp ∧
    (cap : Int) * ((10000 ^ n : Nat) : Int) * 456976 ≤
      39 * ((8924 ^ n : Nat) : Int) * sumObj (p ^ n) G.muGrp := by
  intro G
  have hfeas := G.muGrp_feasible (vecModAbelian6_uniform5 hodd h3 h5)
  have hobj := G.muGrp_sumObj
  have hmul : (8924 * p) ^ n = 8924 ^ n * p ^ n := Nat.mul_pow 8924 p n
  rw [hmul] at heg
  have hexp := exp_separation_39_8924_all_ge_33 n hn
  have hp_pos : 0 < p ^ n := pow_pos_of_pos (by omega) n
  have hnat_strict : 13 * cap < p ^ n := by
    have h1 : 10000 ^ n * (13 * cap) = 13 * (10000 ^ n * cap) := by ac_rfl
    have h2 : 13 * (10000 ^ n * cap) ≤ 39 * 8924 ^ n * p ^ n := by
      have := Nat.mul_le_mul_left 13 heg
      have ha : 13 * (3 * (8924 ^ n * p ^ n)) = 39 * 8924 ^ n * p ^ n := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    have h3' : 39 * 8924 ^ n * p ^ n < 10000 ^ n * p ^ n :=
      Nat.mul_lt_mul_of_pos_right hexp hp_pos
    have h4 : 10000 ^ n * (13 * cap) < 10000 ^ n * p ^ n := Nat.lt_of_le_of_lt (h1 ▸ h2) h3'
    exact Nat.lt_of_mul_lt_mul_left h4
  refine ⟨hfeas, ?_, ?_⟩
  · have hstrict_int : (13 : Int) * (cap : Int) < ((p ^ n : Nat) : Int) := by
      have hcast : ((13 * cap : Nat) : Int) < ((p ^ n : Nat) : Int) := Int.ofNat_lt.mpr hnat_strict
      rw [Int.natCast_mul] at hcast; exact hcast
    have hm1 : 13 * ((cap : Int) * 456976) < 13 * sumObj (p ^ n) G.muGrp := by
      rw [hobj]
      have : 13 * ((cap : Int) * 456976) = (13 * (cap : Int)) * 456976 := by ac_rfl
      rw [this]
      exact Int.mul_lt_mul_of_pos_right hstrict_int (by decide)
    omega
  · have heg_int : ((10000 ^ n : Nat) : Int) * (cap : Int) ≤
        3 * (((8924 ^ n : Nat) : Int) * ((p ^ n : Nat) : Int)) := by
      have hcast := Int.ofNat_le.mpr heg
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hcast; exact hcast
    have hmul_int := Int.mul_le_mul_of_nonneg_right heg_int (show (0 : Int) ≤ 456976 by decide)
    have hL : ((10000 ^ n : Nat) : Int) * (cap : Int) * 456976 =
              (cap : Int) * ((10000 ^ n : Nat) : Int) * 456976 := by ac_rfl
    have hR : 3 * (((8924 ^ n : Nat) : Int) * ((p ^ n : Nat) : Int)) * 456976 =
              39 * ((8924 ^ n : Nat) : Int) * sumObj (p ^ n) G.muGrp := by
      have h1 : 39 * ((8924 ^ n : Nat) : Int) * sumObj (p ^ n) G.muGrp =
                3 * ((8924 ^ n : Nat) : Int) * (13 * sumObj (p ^ n) G.muGrp) := by
        have h39 : (39 : Int) = 3 * 13 := rfl
        rw [h39]; ac_rfl
      rw [h1, hobj]; ac_rfl
    rw [hL, hR] at hmul_int
    exact hmul_int

/-- Non-vacuity witness on `F_5^2` (`N = 25`) and `F_7^2` (`N = 49`):
    both are unconditionally feasible at `D = 456,976` with objectives `25/13` and `49/13`. -/
theorem lasserre2_F5_2_and_F7_2_nonvacuity :
    (vecModAbelian6 5 2 (by decide) (by decide)).FeasibleL2Group 456976
      (vecModAbelian6 5 2 (by decide) (by decide)).muGrp ∧
    sumObj 25 (vecModAbelian6 5 2 (by decide) (by decide)).muGrp = 878800 ∧
    (vecModAbelian6 7 2 (by decide) (by decide)).FeasibleL2Group 456976
      (vecModAbelian6 7 2 (by decide) (by decide)).muGrp ∧
    sumObj 49 (vecModAbelian6 7 2 (by decide) (by decide)).muGrp = 1722448 := by
  refine ⟨(vecModAbelian6 5 2 (by decide) (by decide)).muGrp_feasible
            (vecModAbelian6_uniform5 (by decide) (by decide) (Or.inl rfl)),
          ?_,
          (vecModAbelian6 7 2 (by decide) (by decide)).muGrp_feasible
            (vecModAbelian6_uniform5 (by decide) (by decide) (Or.inr (by decide))),
          ?_⟩
  · have h := (vecModAbelian6 5 2 (by decide) (by decide)).muGrp_sumObj
    change 13 * sumObj 25 _ = (25 : Int) * 456976 at h; omega
  · have h := (vecModAbelian6 7 2 (by decide) (by decide)).muGrp_sumObj
    change 13 * sumObj 49 _ = (49 : Int) * 456976 at h; omega

end Lasserre2AllPrimesCapSet
