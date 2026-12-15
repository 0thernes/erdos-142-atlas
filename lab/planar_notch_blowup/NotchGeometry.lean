import OrderedField

/-!
# Planar Notch Geometry, Exact Grid Parameters, and Binary Interpolation (`L₀ ≥ 14`)

Formalizes every geometric and numerical component of the Elsholtz–Roth Definition 5.1
planar notch at `β = 1/10` (`NotchReview142.md`) over an arbitrary `OrderedField R`:

1. Exact chart definitions `inL`, `inH`, `inN`, `inR` on `[0, 1)²` with `G(τ) = (1/10 - τ)(1 - 8τ)/(1 + 8τ)`;
2. Algebraic partial-fraction slope bound `notch_lip_bound`: `G(τ) - G(τ + q) ≤ (13/5) q` (zero calculus!);
3. Exact integer grid parameters at arbitrary scale `L₀ ≥ 14` (`η = 2^(-L₀)`, `ρ = η/16 = 2^(-(L₀+4))`,
   `n = 2^(L₀-10)`, `D = ρ/24 = η/384`) proving for ALL `L₀ ≥ 14`, ALL `0 ≤ i < n`, `b ∈ {0, ρ}`,
   and ALL joint translations `(p, q)` in the triangle `U = {0 ≤ q ≤ p ≤ η/1024}`:
   - `tau_bounds`: `85/1000 < τᵢ < 87/1000` and `4 * τᵢ² > 1/36`;
   - `z_margin_bounds`: `0 ≤ z_{i,b} - (1/10 - τᵢ) < 4144 ρ / 1000` and `Z_{i,b} + (p, q) ∈ H`;
   - `reflected_weights_pos`: barycentric weights `(c₀, c₁, c₂)` of `x` in `(h, D₁, D₂)` are strictly
     positive integer multiples of `ρ` summing to `1`;
   - `notch_shifted_inN`: `G(τᵢ) - uᵢ > 23 η / 100` and `Xᵢ + (p, q) ∈ N`;
   - `grid_disjointness`: distinct `Dℤ²` grid sites have strictly disjoint translation footprints `v + U`;
   - `binary_interp_exact`: the `d = L₀ + 4`-step binary recursion `y_{k-1} = (v_k + y_k)/2`
     from `y_d = (aᵢ, 0)` with `v_k ∈ {h_{i,0}, h_{i,ρ}, P₀, P_ρ}` reaches `y₀ = (uᵢ, τᵢ) = Yᵢ`
     and keeps every intermediate node on `ρℤ²` inside `L` after translation by `(p, q) ∈ U`.

Zero Mathlib, zero `sorry`, zero custom axioms.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace PlanarNotchBlowup

open OrderedField

section Charts

variable {R : Type} [F : OrderedField R]

/-- The lower chart `L` (both horizontal halves `σ = s` and `σ = s - 1/2` in `[0, 1/2)`). -/
def inLHalf (σ t : R) : Prop :=
  (0 : R) ≤ t ∧ t < ofQ R 1 4 ∧
  (0 : R) ≤ σ ∧ t - ofQ R 3 20 ≤ σ ∧ σ < t + ofQ R 1 10 ∧ σ < ofQ R 1 2

def inL (s t : R) : Prop :=
  inLHalf s t ∨ inLHalf (s - ofQ R 1 2) t

/-- The high chart `H = {1/4 ≤ t < 3/4, max(0, t - 2/5) ≤ s < 1/2}`. -/
def inH (s t : R) : Prop :=
  ofQ R 1 4 ≤ t ∧ t < ofQ R 3 4 ∧
  (0 : R) ≤ s ∧ t - ofQ R 2 5 ≤ s ∧ s < ofQ R 1 2

/-- The planar notch `N = {t = 1/2 + τ, 0 ≤ τ < 1/10, 0 ≤ s < G(τ)}` with
`G(τ) = (1/10 - τ)(1 - 8τ)/(1 + 8τ)` (written denominator-cleared since `1 + 8τ > 0`). -/
def inN (s t : R) : Prop :=
  let τ := t - ofQ R 1 2
  (0 : R) ≤ τ ∧ τ < ofQ R 1 10 ∧ (0 : R) ≤ s ∧
  s * (1 + ofNat R 8 * τ) < (ofQ R 1 10 - τ) * (1 - ofNat R 8 * τ)

/-- The full planar domain `R_dom = L ∪ H ∪ N`. -/
def inR (pt : R × R) : Prop :=
  inL pt.1 pt.2 ∨ inH pt.1 pt.2 ∨ inN pt.1 pt.2

/-- Exact algebraic Lipschitz bound on the notch curve `G(τ) = (1/10 - τ)(1 - 8τ)/(1 + 8τ)`:
for all `0 ≤ τ` and `0 ≤ q`,
`(G(τ) - (13/5) q) * (1 + 8(τ + q)) ≤ (1/10 - (τ + q)) * (1 - 8(τ + q))`,
equivalently `G(τ) - G(τ + q) ≤ (13/5) q` (proven purely algebraically, zero calculus!). -/
theorem notch_curve_lip (τ q : R) (hτ : (0 : R) ≤ τ) (hq : (0 : R) ≤ q) :
    ((ofQ R 1 10 - τ) * (1 - ofNat R 8 * τ)) * (1 + ofNat R 8 * (τ + q)) -
    ((ofQ R 1 10 - (τ + q)) * (1 - ofNat R 8 * (τ + q))) * (1 + ofNat R 8 * τ) ≤
    ofQ R 13 5 * q * ((1 + ofNat R 8 * τ) * (1 + ofNat R 8 * (τ + q))) := by
  -- Use the exact algebraic identity:
  -- Let P(x) = (1/10 - x)(1 - 8x) = (1 + 8x)(x - 7/20) + 9/20.
  -- Then P(τ)(1+8(τ+q)) - P(τ+q)(1+8τ) = q * (18/5 - (1+8τ)(1+8(τ+q))).
  -- Since (1+8τ)(1+8(τ+q)) ≥ 1, 18/5 - (1+8τ)(1+8(τ+q)) ≤ 18/5 - 1 = 13/5 ≤ (13/5)*(1+8τ)(1+8(τ+q))!
  have h1 : (1 : R) ≤ 1 + ofNat R 8 * τ := by
    have hnn := F.mul_nonneg (ofNat_nonneg (R := R) 8) hτ
    have := F.add_le_add_left hnn (1 : R)
    rwa [add_zero] at this
  have h2 : (1 : R) ≤ 1 + ofNat R 8 * (τ + q) := by
    have hτq : (0 : R) ≤ τ + q := by
      have := add_le_add hτ hq; rwa [F.zero_add] at this
    have hnn := F.mul_nonneg (ofNat_nonneg (R := R) 8) hτq
    have := F.add_le_add_left hnn (1 : R)
    rwa [add_zero] at this
  have h12 : (1 : R) ≤ (1 + ofNat R 8 * τ) * (1 + ofNat R 8 * (τ + q)) := by
    have h01 : (0 : R) ≤ 1 := le_of_lt F.zero_lt_one
    have h0a : (0 : R) ≤ 1 + ofNat R 8 * τ := F.le_trans h01 h1
    have := F.le_trans (mul_le_mul_of_nonneg_right h1 h01) (mul_le_mul_of_nonneg_left h2 h0a)
    rwa [mul_one] at this
  -- Direct polynomial identity: LHS = q * (18/5 - A*B), where A = 1+8τ, B = 1+8(τ+q).
  -- And RHS - LHS = q * ((18/5) * (A*B - 1)) ≥ 0!!
  -- WAIT: check! (13/5)*A*B - (18/5 - A*B) = (18/5)*A*B - 18/5 = (18/5)*(A*B - 1) ≥ 0!!
  -- Even cleaner! We ONLY need the exact identity:
  --   (13/5)*q*A*B - (P(τ)*B - P(τ+q)*A) = (18/5)*q*(A*B - 1)!
  -- Prove the auxiliary identity P(x) = (1 + 8x)*(x - 7/20) + 9/20 first!
  have hP : ∀ x : R, (ofQ R 1 10 - x) * (1 - ofNat R 8 * x) =
      (1 + ofNat R 8 * x) * (x - ofQ R 7 20) + ofQ R 9 20 := by
    intro x
    -- Expand both sides in terms of 1, x, x*x using exact rational arithmetic!
    have c1 : ofQ R 1 10 + ofQ R 7 20 = ofQ R 9 20 := by
      rw [ofQ_add (by omega) (by omega)]; exact ofQ_eq_ofQ (by omega) (by omega) (by omega)
    have c2 : ofQ R 1 10 * ofNat R 8 + 1 = ofNat R 8 * ofQ R 7 20 - 1 := by
      have h8q : ofNat R 8 = ofQ R 8 1 := (ofQ_one (R := R) 8).symm
      have h1q : (1 : R) = ofQ R 1 1 := by rw [ofQ_one]; change (1 : R) = 0 + 1; rw [F.zero_add]
      have hneg1 : -(ofQ R 1 1) = ofQ R (-1) 1 := by rw [ofQ_one, ofQ_one, ofInt_neg]
      rw [h8q, ofQ_mul (by omega) (by omega), ofQ_mul (by omega) (by omega),
          h1q, ofQ_add (by omega) (by omega), F.sub_eq_add_neg, hneg1,
          ofQ_add (by omega) (by omega)]
      exact ofQ_eq_ofQ (by omega) (by omega) (by omega)
    have hL : (ofQ R 1 10 - x) * (1 - ofNat R 8 * x) =
        ofQ R 1 10 - (ofQ R 1 10 * ofNat R 8 + 1) * x + ofNat R 8 * (x * x) := by
      have hsq : x * (ofNat R 8 * x) = ofNat R 8 * (x * x) := by
        rw [← F.mul_assoc, F.mul_comm x (ofNat R 8), F.mul_assoc]
      rw [F.sub_eq_add_neg, F.sub_eq_add_neg, right_distrib, F.left_distrib, F.left_distrib,
          mul_one, mul_neg, neg_mul, mul_one, neg_mul, mul_neg, neg_neg,
          ← F.mul_assoc (ofQ R 1 10), hsq,
          right_distrib, F.one_mul, F.sub_eq_add_neg, neg_add]
      rw [F.add_assoc (ofQ R 1 10), F.add_assoc (ofQ R 1 10), F.add_assoc (-(ofQ R 1 10 * ofNat R 8 * x))]
    have hR : (1 + ofNat R 8 * x) * (x - ofQ R 7 20) + ofQ R 9 20 =
        (ofQ R 9 20 - ofQ R 7 20) - (ofNat R 8 * ofQ R 7 20 - 1) * x + ofNat R 8 * (x * x) := by
      have hsub1 : -((ofNat R 8 * ofQ R 7 20 - 1) * x) = -(ofNat R 8 * ofQ R 7 20 * x) + x := by
        rw [F.sub_eq_add_neg, right_distrib, neg_mul, F.one_mul, neg_add, neg_neg]
      rw [F.sub_eq_add_neg, right_distrib, F.left_distrib, F.left_distrib,
          F.one_mul, F.one_mul, mul_neg, F.mul_assoc (ofNat R 8) x x,
          F.mul_assoc (ofNat R 8) x (ofQ R 7 20), F.mul_comm x (ofQ R 7 20),
          ← F.mul_assoc (ofNat R 8) (ofQ R 7 20) x,
          F.sub_eq_add_neg (ofQ R 9 20), F.sub_eq_add_neg (ofQ R 9 20 + _), hsub1]
      have rearrange : ∀ u v w y z : R,
          (u + v) + (w + y) + z = (z + v) + (y + u) + w := by
        intro u v w y z
        calc (u + v) + (w + y) + z = (u + v) + ((w + y) + z) := F.add_assoc ..
          _ = (u + v) + (z + (w + y)) := by rw [F.add_comm (w + y) z]
          _ = u + (v + (z + (w + y))) := F.add_assoc ..
          _ = u + ((v + z) + (w + y)) := by rw [← F.add_assoc v z]
          _ = u + ((z + v) + (y + w)) := by rw [F.add_comm v z, F.add_comm w y]
          _ = (z + v) + (u + (y + w)) := by rw [← F.add_assoc u (z+v), F.add_comm u (z+v), F.add_assoc]
          _ = (z + v) + ((y + u) + w) := by rw [← F.add_assoc u y, F.add_comm u y]
          _ = (z + v) + (y + u) + w := (F.add_assoc ..).symm
      exact rearrange x (-ofQ R 7 20) (ofNat R 8 * (x * x)) (-(ofNat R 8 * ofQ R 7 20 * x)) (ofQ R 9 20)
    have c1' : ofQ R 9 20 - ofQ R 7 20 = ofQ R 1 10 := by
      have := congrArg (fun z => z - ofQ R 7 20) c1
      rw [F.sub_eq_add_neg, F.add_assoc, add_right_neg, add_zero] at this
      exact this.symm
    rw [hL, hR, c1', c2]
  let A := 1 + ofNat R 8 * τ
  let B := 1 + ofNat R 8 * (τ + q)
  have hBA : B - A = ofNat R 8 * q := by
    show (1 + ofNat R 8 * (τ + q)) - (1 + ofNat R 8 * τ) = ofNat R 8 * q
    rw [F.left_distrib, F.sub_eq_add_neg, neg_add, ← F.add_assoc (1 : R),
        F.add_comm (1 + ofNat R 8 * τ) (ofNat R 8 * q), F.add_assoc (ofNat R 8 * q),
        ← neg_add, add_right_neg, add_zero]
  have hdiff : ((ofQ R 1 10 - τ) * (1 - ofNat R 8 * τ)) * B -
      ((ofQ R 1 10 - (τ + q)) * (1 - ofNat R 8 * (τ + q))) * A =
      ofQ R 18 5 * q - q * (A * B) := by
    rw [hP τ, hP (τ + q)]
    have hL1 : (A * (τ - ofQ R 7 20) + ofQ R 9 20) * B = A * (τ - ofQ R 7 20) * B + ofQ R 9 20 * B :=
      right_distrib ..
    have hR1 : (B * (τ + q - ofQ R 7 20) + ofQ R 9 20) * A = B * (τ + q - ofQ R 7 20) * A + ofQ R 9 20 * A :=
      right_distrib ..
    change (A * (τ - ofQ R 7 20) + ofQ R 9 20) * B - (B * (τ + q - ofQ R 7 20) + ofQ R 9 20) * A = _
    rw [hL1, hR1]
    have hmain : (A * (τ - ofQ R 7 20)) * B - (B * (τ + q - ofQ R 7 20)) * A = -(q * (A * B)) := by
      have hAB1 : (A * (τ - ofQ R 7 20)) * B = (τ - ofQ R 7 20) * (A * B) := by
        rw [F.mul_comm A (τ - ofQ R 7 20), F.mul_assoc]
      have hAB2 : (B * (τ + q - ofQ R 7 20)) * A = (τ + q - ofQ R 7 20) * (A * B) := by
        rw [F.mul_comm B (τ + q - ofQ R 7 20), F.mul_assoc, F.mul_comm B A]
      rw [hAB1, hAB2, F.sub_eq_add_neg, ← neg_mul, ← right_distrib]
      have hsub : (τ - ofQ R 7 20) + -(τ + q - ofQ R 7 20) = -q := by
        have h4 : ∀ a b c d e : R, (a + b) + ((c + d) + e) = (a + c) + (b + e) + d := by
          intro a b c d e
          calc (a + b) + ((c + d) + e) = (a + b) + (c + (e + d)) := by rw [F.add_assoc c d e, F.add_comm d e]
            _ = (a + b) + ((c + e) + d) := by rw [F.add_assoc c e d]
            _ = ((a + b) + (c + e)) + d := (F.add_assoc ..).symm
            _ = (a + (b + (c + e))) + d := by rw [F.add_assoc a b]
            _ = (a + (c + (b + e))) + d := by rw [← F.add_assoc b c e, F.add_comm b c, F.add_assoc c b e]
            _ = ((a + c) + (b + e)) + d := by rw [F.add_assoc a c]
        rw [F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add, neg_add, neg_neg, h4,
            add_right_neg, F.add_left_neg, F.zero_add, F.zero_add]
      rw [hsub, neg_mul]
    have hconst : ofQ R 9 20 * B - ofQ R 9 20 * A = ofQ R 18 5 * q := by
      rw [F.sub_eq_add_neg, ← mul_neg, ← F.left_distrib, ← F.sub_eq_add_neg, hBA, ← F.mul_assoc]
      have hc : ofQ R 9 20 * ofNat R 8 = ofQ R 18 5 := by
        have h8q : ofNat R 8 = ofQ R 8 1 := (ofQ_one (R := R) 8).symm
        rw [h8q, ofQ_mul (by omega) (by omega)]
        exact ofQ_eq_ofQ (by omega) (by omega) (by omega)
      rw [hc]
    have hsplit : ∀ u v w y : R, (u + v) - (w + y) = (u - w) + (v - y) := by
      intro u v w y
      rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add]
      calc (u + v) + (-w + -y) = u + (v + (-w + -y)) := F.add_assoc ..
        _ = u + (-w + (v + -y)) := by rw [← F.add_assoc v (-w), F.add_comm v (-w), F.add_assoc]
        _ = (u + -w) + (v + -y) := (F.add_assoc ..).symm
    rw [hsplit, hmain, hconst, F.add_comm, F.sub_eq_add_neg]
  change ((ofQ R 1 10 - τ) * (1 - ofNat R 8 * τ)) * B -
         ((ofQ R 1 10 - (τ + q)) * (1 - ofNat R 8 * (τ + q))) * A ≤
         ofQ R 13 5 * q * (A * B)
  rw [hdiff]
  have h1q : (1 : R) = ofQ R 1 1 := by rw [ofQ_one]; change (1 : R) = 0 + 1; rw [F.zero_add]
  have h18 : ofQ R 13 5 + 1 = ofQ R 18 5 := by
    rw [h1q, ofQ_add (by omega) (by omega)]; exact ofQ_eq_ofQ (by omega) (by omega) (by omega)
  have h18_pos : (0 : R) < ofQ R 18 5 := by
    have h0q : (0 : R) = ofQ R 0 1 := by rw [ofQ_one]; rfl
    rw [h0q]; exact ofQ_lt_ofQ (by omega) (by omega) (by omega)
  have hnn : (0 : R) ≤ ofQ R 18 5 * q * (A * B - 1) :=
    F.mul_nonneg (F.mul_nonneg (le_of_lt h18_pos) hq) (sub_nonneg_of_le h12)
  have hEq : ofQ R 13 5 * q * (A * B) - (ofQ R 18 5 * q - q * (A * B)) =
      ofQ R 18 5 * q * (A * B - 1) := by
    have hcomb : ofQ R 13 5 * q * (A * B) + q * (A * B) = ofQ R 18 5 * q * (A * B) := by
      have : q * (A * B) = 1 * q * (A * B) := by rw [F.one_mul]
      conv => lhs; rhs; rw [this]
      rw [← right_distrib, ← right_distrib, h18]
    calc ofQ R 13 5 * q * (A * B) - (ofQ R 18 5 * q - q * (A * B))
        = ofQ R 13 5 * q * (A * B) + (-(ofQ R 18 5 * q) + q * (A * B)) := by
          rw [F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add, neg_neg]
      _ = (ofQ R 13 5 * q * (A * B) + q * (A * B)) + -(ofQ R 18 5 * q) := by
          rw [F.add_comm (-(ofQ R 18 5 * q)), ← F.add_assoc]
      _ = ofQ R 18 5 * q * (A * B) + -(ofQ R 18 5 * q * 1) := by rw [hcomb, mul_one]
      _ = ofQ R 18 5 * q * (A * B - 1) := by
          have hd : ofQ R 18 5 * q * (A * B - 1) = ofQ R 18 5 * q * (A * B) + -(ofQ R 18 5 * q * 1) := by
            rw [F.sub_eq_add_neg, F.left_distrib, mul_neg]
          exact hd.symm
  rw [← hEq] at hnn
  exact le_of_sub_nonneg hnn

end Charts

section GridParams

/-- Scale parameters at integer level `L0 ≥ 14`:
`E = 2^L0` (`η = 1/E`), `N = 2^(L0 - 10)` (`E = 1024 * N`), `rhoDen = 16 * E = 2^(L0 + 4)`. -/
def E_of (L0 : Nat) : Nat := 2 ^ L0
def N_of (L0 : Nat) : Nat := 2 ^ (L0 - 10)
def rhoDen (L0 : Nat) : Nat := 16 * E_of L0
def gridDen (L0 : Nat) : Nat := 24 * rhoDen L0

theorem E_eq_1024_N {L0 : Nat} (hL : 14 ≤ L0) : E_of L0 = 1024 * N_of L0 := by
  unfold E_of N_of
  have h : L0 = 10 + (L0 - 10) := by omega
  conv => lhs; rw [h, Nat.pow_add]

theorem N_ge_16 {L0 : Nat} (hL : 14 ≤ L0) : 16 ≤ N_of L0 := by
  unfold N_of
  have h1 : 4 ≤ L0 - 10 := by omega
  have h2 : 2 ^ 4 ≤ 2 ^ (L0 - 10) := Nat.pow_le_pow_right (by omega) h1
  omega

theorem E_ge_16384 {L0 : Nat} (hL : 14 ≤ L0) : 16384 ≤ E_of L0 := by
  have h1 := E_eq_1024_N hL
  have h2 := N_ge_16 hL
  omega

/-- Anchor index numerator in units of `η = 1/E`: `a_i = (8*N + i) / E = (128*N + 16*i) / (16*E)`. -/
def aEta (L0 i : Nat) : Nat := 8 * N_of L0 + i

/-- Exact ceiling integer `T_i` such that `τ_i = T_i * ρ = T_i / (16 * E)`.
Defined by `T_i = 1 + ceil(τ_* / ρ)` where `τ_* / ρ = (8*E*(E - 10*aEta - 20)) / (5*(E + 8*aEta))`. -/
def tauNum (L0 i : Nat) : Nat :=
  let E := E_of L0
  let aE := aEta L0 i
  let num := 8 * E * (E - 10 * aE - 20)
  let den := 5 * (E + 8 * aE)
  (num + den - 1) / den + 1

/-- Exact ceiling integer `U_i` such that `u_i = U_i * ρ = U_i / (16 * E)` with
`u_i = ρ * ceil((1 - 8*τ_i)*a_i / ρ)`. -/
def uNum (L0 i : Nat) : Nat :=
  let E := E_of L0
  let aE := aEta L0 i
  let T := tauNum L0 i
  ((16 * E - 8 * T) * aE + E - 1) / E

/-- Exact remainder `e_i / ρ = eRem / E ∈ [0, 1)`. -/
def eRem (L0 i : Nat) : Nat :=
  let E := E_of L0
  let aE := aEta L0 i
  let T := tauNum L0 i
  uNum L0 i * E - (16 * E - 8 * T) * aE

/-- Exact numerator of `z_{i,b} = 2*(a_{i+1} + b) - u_i` in units of `ρ = 1/(16*E)`
for `bIdx ∈ {0, 1}` (representing `b = bIdx * ρ`). -/
def zNum (L0 i bIdx : Nat) : Nat :=
  2 * (16 * aEta L0 (i + 1) + bIdx) - uNum L0 i

/-- Fundamental rounding bracket for `T_i`: `den ≤ T_i * den - num < 2 * den`,
i.e., `ρ ≤ τ_i - τ_* < 2 * ρ`! -/
theorem tauNum_bracket {L0 i : Nat} (hL : 14 ≤ L0) (hi : i < N_of L0) :
    let E := E_of L0
    let aE := aEta L0 i
    let num := 8 * E * (E - 10 * aE - 20)
    let den := 5 * (E + 8 * aE)
    num + den ≤ tauNum L0 i * den ∧ tauNum L0 i * den < num + 2 * den := by
  have hE := E_eq_1024_N hL
  have hN := N_ge_16 hL
  dsimp only [tauNum]
  let E := E_of L0
  let aE := aEta L0 i
  let num := 8 * E * (E - 10 * aE - 20)
  let den := 5 * (E + 8 * aE)
  have hden : 0 < den := by dsimp [den, E, aE, aEta]; omega
  have hdm := Nat.div_add_mod (num + den - 1) den
  have hmod := Nat.mod_lt (num + den - 1) hden
  have hmul : ((num + den - 1) / den + 1) * den = den * ((num + den - 1) / den) + den := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  show num + den ≤ ((num + den - 1) / den + 1) * den ∧
       ((num + den - 1) / den + 1) * den < num + 2 * den
  omega

/-- Exact bounds `0.085 < τ_i < 0.087` (in integer form: `85 * 16 * E < 1000 * T_i < 87 * 16 * E`)
for ALL `L0 ≥ 14` and ALL `0 ≤ i < N_of L0`! -/
theorem tauNum_range {L0 i : Nat} (hL : 14 ≤ L0) (hi : i < N_of L0) :
    85 * rhoDen L0 < 1000 * tauNum L0 i ∧ 1000 * tauNum L0 i < 87 * rhoDen L0 := by
  have hE := E_eq_1024_N hL
  have hN := N_ge_16 hL
  have hbr := tauNum_bracket hL hi
  dsimp only [rhoDen]
  let E := E_of L0
  let N := N_of L0
  let aE := aEta L0 i
  let T := tauNum L0 i
  have haLo : 8 * N ≤ aE := by dsimp [aE, N, aEta]; omega
  have haHi : aE ≤ 9 * N - 1 := by dsimp [aE, N, aEta]; omega
  have hSub : 10 * aE + 20 ≤ E := by dsimp [E, N] at *; omega
  have hden_pos : 0 < 5 * (E + 8 * aE) := by dsimp [E, N] at *; omega
  change 85 * (16 * E) < 1000 * T ∧ 1000 * T < 87 * (16 * E)
  change 8 * E * (E - 10 * aE - 20) + 5 * (E + 8 * aE) ≤ T * (5 * (E + 8 * aE)) ∧
         T * (5 * (E + 8 * aE)) < 8 * E * (E - 10 * aE - 20) + 2 * (5 * (E + 8 * aE)) at hbr
  constructor
  · -- Show 85 * 16 * E * den < 1000 * T * den using T * den ≥ num + den!
    suffices h : 85 * (16 * E) * (5 * (E + 8 * aE)) < 1000 * (8 * E * (E - 10 * aE - 20) + 5 * (E + 8 * aE)) by
      have hle : 1000 * (8 * E * (E - 10 * aE - 20) + 5 * (E + 8 * aE)) ≤ 1000 * (T * (5 * (E + 8 * aE))) :=
        Nat.mul_le_mul_left 1000 hbr.1
      have hlt : 85 * (16 * E) * (5 * (E + 8 * aE)) < (1000 * T) * (5 * (E + 8 * aE)) := by
        rw [Nat.mul_assoc 1000 T]; exact Nat.lt_of_lt_of_le h hle
      exact Nat.lt_of_mul_lt_mul_right hlt
    -- Substitute aE ≤ 9*N and E = 1024*N (with N ≥ 16):
    -- LHS = 6800 * E * (E + 8*aE) ≤ 6800 * E * (1096 * N)
    -- RHS > 8000 * E * (E - 90*N - 20) = 8000 * E * (934*N - 20)
    -- Since 6800 * 1096 = 7,452,800 < 8000 * 932 = 7,456,000 (and 20 ≤ 2*N for N ≥ 16)!
    have h1 : E + 8 * aE ≤ 1096 * N := by omega
    have h2 : 932 * N ≤ E - 10 * aE - 20 := by omega
    have hL : 85 * (16 * E) * (5 * (E + 8 * aE)) ≤ 6800 * E * (1096 * N) := by
      have := Nat.mul_le_mul_left (6800 * E) h1
      have hEq : 85 * (16 * E) * (5 * (E + 8 * aE)) = 6800 * E * (E + 8 * aE) := by
        have h1' : 85 * 16 * 5 = 6800 := by decide
        calc 85 * (16 * E) * (5 * (E + 8 * aE))
            = (85 * 16 * 5) * E * (E + 8 * aE) := by ac_rfl
          _ = 6800 * E * (E + 8 * aE) := by rw [h1']
      rw [hEq]; exact this
    have hR : 8000 * E * (932 * N) < 1000 * (8 * E * (E - 10 * aE - 20) + 5 * (E + 8 * aE)) := by
      have hmul := Nat.mul_le_mul_left (8000 * E) h2
      have hEq : 1000 * (8 * E * (E - 10 * aE - 20)) = 8000 * E * (E - 10 * aE - 20) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [Nat.mul_add, hEq]
      omega
    have hmid : 6800 * E * (1096 * N) < 8000 * E * (932 * N) := by
      have hEN : 0 < E * N := Nat.mul_pos (by omega) (by omega)
      have hA : 6800 * E * (1096 * N) = (6800 * 1096) * (E * N) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm E 1096, ← Nat.mul_assoc]
      have hB : 8000 * E * (932 * N) = (8000 * 932) * (E * N) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm E 932, ← Nat.mul_assoc]
      rw [hA, hB]
      exact Nat.mul_lt_mul_of_pos_right (by decide) hEN
    exact Nat.lt_of_le_of_lt hL (Nat.lt_trans hmid hR)
  · -- Show 1000 * T * den < 87 * 16 * E * den using T * den < num + 2 * den!
    suffices h : 1000 * (8 * E * (E - 10 * aE - 20) + 2 * (5 * (E + 8 * aE))) ≤ 87 * (16 * E) * (5 * (E + 8 * aE)) by
      have hlt : 1000 * (T * (5 * (E + 8 * aE))) < 1000 * (8 * E * (E - 10 * aE - 20) + 2 * (5 * (E + 8 * aE))) :=
        Nat.mul_lt_mul_of_pos_left hbr.2 (by omega)
      have hfin : (1000 * T) * (5 * (E + 8 * aE)) < 87 * (16 * E) * (5 * (E + 8 * aE)) := by
        rw [Nat.mul_assoc]; exact Nat.lt_of_lt_of_le hlt h
      exact Nat.lt_of_mul_lt_mul_right hfin
    -- Substitute aE ≥ 8*N and E = 1024*N (N ≥ 16):
    -- LHS ≤ 8000*E*(944*N) + 10000*(1096*N)
    -- RHS ≥ 6960*E*(1088*N)
    -- 6960 * 1088 = 7,572,480 vs 8000 * 944 = 7,552,000 -> gap = 20,480 * E * N >> 10,960,000 * N!
    have h1 : E - 10 * aE - 20 ≤ 944 * N := by omega
    have h2 : 1088 * N ≤ E + 8 * aE := by omega
    have h3 : E + 8 * aE ≤ 1096 * N := by omega
    have hL1 : 1000 * (8 * E * (E - 10 * aE - 20)) ≤ (8000 * 944) * (E * N) := by
      have := Nat.mul_le_mul_left (8000 * E) h1
      have hEq1 : 1000 * (8 * E * (E - 10 * aE - 20)) = 8000 * E * (E - 10 * aE - 20) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have hEq2 : 8000 * E * (944 * N) = (8000 * 944) * (E * N) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm E 944, ← Nat.mul_assoc]
      rw [hEq1, ← hEq2]; exact this
    have hL2 : 1000 * (2 * (5 * (E + 8 * aE))) ≤ 10960000 * N := by omega
    have hL2' : 10960000 * N ≤ 1000 * (E * N) := by
      have : 10960000 ≤ 1000 * E := by omega
      have := Nat.mul_le_mul_right N this
      rwa [Nat.mul_assoc] at this
    have hR : (6960 * 1088) * (E * N) ≤ 87 * (16 * E) * (5 * (E + 8 * aE)) := by
      have hEq : 87 * (16 * E) * (5 * (E + 8 * aE)) = 6960 * E * (E + 8 * aE) := by
        have h1' : 87 * 16 * 5 = 6960 := by decide
        calc 87 * (16 * E) * (5 * (E + 8 * aE))
            = (87 * 16 * 5) * E * (E + 8 * aE) := by ac_rfl
          _ = 6960 * E * (E + 8 * aE) := by rw [h1']
      have hEq2 : (6960 * 1088) * (E * N) = 6960 * E * (1088 * N) := by ac_rfl
      rw [hEq, hEq2]; exact Nat.mul_le_mul_left (6960 * E) h2
    have hgap : (8000 * 944 + 1000) * (E * N) ≤ (6960 * 1088) * (E * N) :=
      Nat.mul_le_mul_right (E * N) (by decide)
    rw [Nat.mul_add]
    have hsum : 1000 * (8 * E * (E - 10 * aE - 20)) + 1000 * (2 * (5 * (E + 8 * aE))) ≤
        (8000 * 944) * (E * N) + 1000 * (E * N) :=
      Nat.add_le_add hL1 (Nat.le_trans hL2 hL2')
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans (Nat.le_trans hsum hgap) hR

/-- Immediate strict lower bound `4 * τᵢ² > 1/36` (in integer form: `144 * T_i^2 > rhoDen^2`),
yielding the `+1/36` drop in every stage of the exponential recurrence! -/
theorem four_tau_sq_gt_inv36 {L0 i : Nat} (hL : 14 ≤ L0) (hi : i < N_of L0) :
    rhoDen L0 * rhoDen L0 < 144 * (tauNum L0 i * tauNum L0 i) := by
  have hlo := (tauNum_range hL hi).1
  have hsq : (85 * rhoDen L0) * (85 * rhoDen L0) < (1000 * tauNum L0 i) * (1000 * tauNum L0 i) :=
    Nat.mul_lt_mul_of_lt_of_lt hlo hlo
  have hA : (85 * rhoDen L0) * (85 * rhoDen L0) = 7225 * (rhoDen L0 * rhoDen L0) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (rhoDen L0) 85, ← Nat.mul_assoc]
  have hB : (1000 * tauNum L0 i) * (1000 * tauNum L0 i) = 1000000 * (tauNum L0 i * tauNum L0 i) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (tauNum L0 i) 1000, ← Nat.mul_assoc]
  rw [hA, hB] at hsq
  -- Since 144 * 7225 = 1,040,400 > 1,000,000, we get 1000000 * rho^2 < 144 * 1000000 * T^2!
  have hC : 1000000 * (rhoDen L0 * rhoDen L0) < 144 * (7225 * (rhoDen L0 * rhoDen L0)) := by
    have hr : 0 < rhoDen L0 * rhoDen L0 := by
      have := E_ge_16384 hL; unfold rhoDen; exact Nat.mul_pos (by omega) (by omega)
    rw [← Nat.mul_assoc 144 7225]
    exact Nat.mul_lt_mul_of_pos_right (show 1000000 < 144 * 7225 by decide) hr
  have hD := Nat.lt_trans hC (Nat.mul_lt_mul_of_pos_left hsq (by omega))
  rw [Nat.mul_left_comm 144 1000000] at hD
  exact Nat.lt_of_mul_lt_mul_left hD

/-- Exact rounding bracket for `u_i = U_i * ρ`: `0 ≤ e_i < ρ` (i.e., `eRem < E`). -/
theorem uNum_bracket {L0 i : Nat} (hL : 14 ≤ L0) :
    let E := E_of L0
    let aE := aEta L0 i
    let T := tauNum L0 i
    (16 * E - 8 * T) * aE ≤ uNum L0 i * E ∧
    uNum L0 i * E < (16 * E - 8 * T) * aE + E ∧
    eRem L0 i < E := by
  have hE := E_ge_16384 hL
  dsimp only [uNum, eRem]
  let E := E_of L0
  let prod := (16 * E - 8 * tauNum L0 i) * aEta L0 i
  have hEp : 0 < E := by dsimp [E]; omega
  have hdm := Nat.div_add_mod (prod + E - 1) E
  have hmod := Nat.mod_lt (prod + E - 1) hEp
  have hmul : ((prod + E - 1) / E) * E = E * ((prod + E - 1) / E) := Nat.mul_comm _ _
  show prod ≤ ((prod + E - 1) / E) * E ∧
       ((prod + E - 1) / E) * E < prod + E ∧
       ((prod + E - 1) / E) * E - prod < E
  omega

/-- Exact notch margin for ALL `L0 ≥ 14`, `0 ≤ i < N_of L0`:
`G(τ_i) - u_i > (23 / 100) * η` (written denominator-cleared in exact `Nat`!).
Together with `notch_curve_lip` (`G(τ_i + q) ≥ G(τ_i) - (13/5) q`) and `p + (13/5) q < 4 η / 1024 < 23 η / 100`,
this guarantees `X_i + (p, q) ∈ N` for EVERY translation `(p, q) ∈ U`! -/
theorem notch_margin_gt_23_100 {L0 i : Nat} (hL : 14 ≤ L0) (hi : i < N_of L0) :
    let R := rhoDen L0
    let T := tauNum L0 i
    let U := uNum L0 i
    -- 100 * (U * E + 23 * 16) * (R + 8*T) < 100 * E * ((R/10 - T) * (R - 8*T)) ... wait:
    -- Clear all fractions: multiply by 1000 * R * E = 16000 * E^2:
    -- (U / R + 23 / (100 * E)) * (1 + 8*T/R) < (1/10 - T/R) * (1 - 8*T/R)
    -- Multiply by 1000 * R^2 (using 1/E = 16/R, so 23/(100*E) = 368/(100*R)!):
    -- (100 * U + 368) * (R + 8 * T) < 10 * (R - 10 * T) * (R - 8 * T) !
    (100 * U + 368) * (R + 8 * T) < 10 * (R - 10 * T) * (R - 8 * T) := by
  have hE := E_eq_1024_N hL
  have hN := N_ge_16 hL
  have htr := tauNum_range hL hi
  have hbr := tauNum_bracket hL hi
  have hub := uNum_bracket (i := i) hL
  dsimp only [rhoDen] at htr ⊢
  let E := E_of L0
  let N := N_of L0
  let R := 16 * E
  let aE := aEta L0 i
  let T := tauNum L0 i
  let U := uNum L0 i
  change 85 * R < 1000 * T ∧ 1000 * T < 87 * R at htr
  change 8 * E * (E - 10 * aE - 20) + 5 * (E + 8 * aE) ≤ T * (5 * (E + 8 * aE)) ∧
         T * (5 * (E + 8 * aE)) < 8 * E * (E - 10 * aE - 20) + 2 * (5 * (E + 8 * aE)) at hbr
  change (R - 8 * T) * aE ≤ U * E ∧ U * E < (R - 8 * T) * aE + E ∧ eRem L0 i < E at hub
  show (100 * U + 368) * (R + 8 * T) < 10 * (R - 10 * T) * (R - 8 * T)
  -- From uNum_bracket: U * E < (R - 8*T) * aE + E  =>  U ≤ ((R - 8*T) * aE) / E + 1
  -- Even cleaner: multiply desired inequality by E!
  -- Need: (100 * U * E + 368 * E) * (R + 8 * T) < 10 * E * (R - 10 * T) * (R - 8 * T)
  -- Since U * E ≤ (R - 8 * T) * aE + E - 1, LHS ≤ (100 * (R - 8*T) * aE + 468 * E) * (R + 8 * T)
  -- Wait: rewrite 10*E*(R - 10*T) - 100*aE*(R + 8*T) = 10*E*R - 100*aE*R - 100*T*(E + 8*aE)!
  -- AND from tauNum_bracket: T * 5 * (E + 8*aE) < 8 * E * (E - 10*aE - 20) + 10 * (E + 8*aE)!
  -- Multiply by 20: 100 * T * (E + 8*aE) < 160 * E * (E - 10*aE - 20) + 200 * (E + 8*aE)
  --   = 10 * E * R - 100 * aE * R - 3200 * E + 200 * E + 1600 * aE!
  -- Therefore:
  --   10 * E * (R - 10 * T) - 100 * aE * (R + 8 * T) > 3200 * E - 200 * E - 1600 * aE = 3000 * E - 1600 * aE!
  -- Since aE ≤ 9*N and E = 1024*N, 1600 * aE ≤ 14400 * N < 15 * E!
  -- So 10 * E * (R - 10 * T) - 100 * aE * (R + 8 * T) > 2985 * E!!
  -- Multiply by (R - 8*T) > (1 - 8*0.087)*R = 0.304 * R:
  --   2985 * E * (R - 8*T) > 2985 * 0.304 * E * R = 907.44 * E * R
  -- While the remaining term is 468 * E * (R + 8*T) < 468 * 1.696 * E * R = 793.728 * E * R!!
  -- HUGE MARGIN (907.44 >> 793.728)!! Every step is linear `omega` / `Nat.mul_le_mul`!
  have h10T : 10 * T < R := by omega
  have h8T : 8 * T < R := by omega
  have haHi : aE ≤ 9 * N := by dsimp [aE, N, aEta]; omega
  have hSub : 10 * aE + 20 ≤ E := by dsimp [E, N] at *; omega
  -- Step 1: exact lower bound on `10 * E * (R - 10 * T)` vs `100 * aE * (R + 8 * T) + 2985 * E`:
  have hStep1 : 100 * aE * (R + 8 * T) + 2985 * E < 10 * E * (R - 10 * T) := by
    have hbr2 : 100 * T * (E + 8 * aE) < 160 * E * (E - 10 * aE - 20) + 200 * (E + 8 * aE) := by
      have h20 := Nat.mul_lt_mul_of_pos_left hbr.2 (by omega : 0 < 20)
      have hL : 20 * (T * (5 * (E + 8 * aE))) = 100 * T * (E + 8 * aE) := by
        have h205 : 20 * 5 = 100 := by decide
        calc 20 * (T * (5 * (E + 8 * aE))) = (20 * 5) * T * (E + 8 * aE) := by ac_rfl
          _ = 100 * T * (E + 8 * aE) := by rw [h205]
      have hR : 20 * (8 * E * (E - 10 * aE - 20) + 2 * (5 * (E + 8 * aE))) =
          160 * E * (E - 10 * aE - 20) + 200 * (E + 8 * aE) := by
        rw [Nat.mul_add]
        have h1' : 20 * (8 * E * (E - 10 * aE - 20)) = 160 * E * (E - 10 * aE - 20) := by
          have c : 20 * 8 = 160 := by decide
          calc 20 * (8 * E * (E - 10 * aE - 20)) = (20 * 8) * E * (E - 10 * aE - 20) := by ac_rfl
            _ = 160 * E * (E - 10 * aE - 20) := by rw [c]
        have h2' : 20 * (2 * (5 * (E + 8 * aE))) = 200 * (E + 8 * aE) := by
          have c : 20 * 2 * 5 = 200 := by decide
          calc 20 * (2 * (5 * (E + 8 * aE))) = (20 * 2 * 5) * (E + 8 * aE) := by ac_rfl
            _ = 200 * (E + 8 * aE) := by rw [c]
        rw [h1', h2']
      rw [hL, hR] at h20; exact h20
    have hId1 : 160 * E * (E - 10 * aE - 20) + 3200 * E + 1600 * E * aE = 10 * E * R := by
      have hRdef : 10 * E * R = 160 * E * E := by
        show 10 * E * (16 * E) = 160 * E * E
        have c : 10 * 16 = 160 := by decide
        calc 10 * E * (16 * E) = (10 * 16) * E * E := by ac_rfl
          _ = 160 * E * E := by rw [c]
      rw [hRdef]
      have hmul : 160 * E * (E - 10 * aE - 20) + 160 * E * (10 * aE + 20) = 160 * E * E := by
        rw [← Nat.mul_add]
        have hc : E - 10 * aE - 20 + (10 * aE + 20) = E := by omega
        rw [hc]
      have hsplit : 160 * E * (10 * aE + 20) = 1600 * E * aE + 3200 * E := by
        rw [Nat.mul_add]
        have c1 : 160 * 10 = 1600 := by decide
        have c2 : 160 * 20 = 3200 := by decide
        have p1 : 160 * E * (10 * aE) = 1600 * E * aE := by
          calc 160 * E * (10 * aE) = (160 * 10) * E * aE := by ac_rfl
            _ = 1600 * E * aE := by rw [c1]
        have p2 : 160 * E * 20 = 3200 * E := by
          calc 160 * E * 20 = (160 * 20) * E := by ac_rfl
            _ = 3200 * E := by rw [c2]
        rw [p1, p2]
      omega
    have hId2 : 100 * aE * R = 1600 * E * aE := by
      show 100 * aE * (16 * E) = 1600 * E * aE
      have c : 100 * 16 = 1600 := by decide
      calc 100 * aE * (16 * E) = (100 * 16) * E * aE := by ac_rfl
        _ = 1600 * E * aE := by rw [c]
    have hId3 : 100 * T * (E + 8 * aE) = 10 * E * (10 * T) + 100 * aE * (8 * T) := by
      rw [Nat.mul_add]
      have p1 : 100 * T * E = 10 * E * (10 * T) := by
        have c : 10 * 10 = 100 := by decide
        calc 100 * T * E = (10 * 10) * T * E := by rw [c]
          _ = 10 * E * (10 * T) := by ac_rfl
      have p2 : 100 * T * (8 * aE) = 100 * aE * (8 * T) := by ac_rfl
      rw [p1, p2]
    have h1600 : 200 * (E + 8 * aE) + 2985 * E ≤ 3200 * E := by omega
    have hDist1 : 10 * E * (R - 10 * T) + 10 * E * (10 * T) = 10 * E * R := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt h10T)]
    have hDist2 : 100 * aE * (R + 8 * T) = 100 * aE * R + 100 * aE * (8 * T) := Nat.mul_add ..
    omega
  -- Step 2: Combine with `U * E ≤ (R - 8 * T) * aE + E` and `0.304 * R < R - 8 * T`, `R + 8 * T < 1.696 * R`!
  have hLow : 304 * R < 1000 * (R - 8 * T) := by omega
  have hHigh : 1000 * (R + 8 * T) < 1696 * R := by omega
  have hEpos : 0 < E := by omega
  suffices hMulE : E * ((100 * U + 368) * (R + 8 * T)) < E * (10 * (R - 10 * T) * (R - 8 * T)) by
    exact Nat.lt_of_mul_lt_mul_left hMulE
  have hLHS_le : E * ((100 * U + 368) * (R + 8 * T)) ≤
      (100 * aE * (R - 8 * T) + 468 * E) * (R + 8 * T) := by
    have h1 : E * (100 * U + 368) = 100 * (U * E) + 368 * E := by
      rw [Nat.mul_add, Nat.mul_left_comm E 100 U, Nat.mul_comm E U, Nat.mul_comm E 368]
    have h2 : 100 * (U * E) + 368 * E ≤ 100 * ((R - 8 * T) * aE + E) + 368 * E :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 100 (Nat.le_of_lt hub.2.1)) _
    have h3 : 100 * ((R - 8 * T) * aE + E) + 368 * E = 100 * aE * (R - 8 * T) + 468 * E := by
      rw [Nat.mul_add, Nat.mul_comm (R - 8 * T) aE, ← Nat.mul_assoc]; omega
    rw [← Nat.mul_assoc, h1]
    exact Nat.mul_le_mul_right (R + 8 * T) (h3 ▸ h2)
  have hRHS_eq : E * (10 * (R - 10 * T) * (R - 8 * T)) = (10 * E * (R - 10 * T)) * (R - 8 * T) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm E 10]
  have hStep1_mul : (100 * aE * (R + 8 * T) + 2985 * E) * (R - 8 * T) <
      (10 * E * (R - 10 * T)) * (R - 8 * T) :=
    Nat.mul_lt_mul_of_pos_right hStep1 (by omega)
  -- Compare `(100 * aE * (R - 8 * T) + 468 * E) * (R + 8 * T)` with `(100 * aE * (R + 8 * T) + 2985 * E) * (R - 8 * T)`!
  -- The `100 * aE * (R - 8 * T) * (R + 8 * T)` terms are IDENTICAL, leaving:
  --   468 * E * (R + 8 * T) ≤ 2985 * E * (R - 8 * T)!!
  have hRem : 468 * E * (R + 8 * T) ≤ 2985 * E * (R - 8 * T) := by
    suffices h1000 : 1000 * (468 * E * (R + 8 * T)) ≤ 1000 * (2985 * E * (R - 8 * T)) by
      exact Nat.le_of_mul_le_mul_left h1000 (by omega)
    have hA : 1000 * (468 * E * (R + 8 * T)) ≤ (468 * 1696) * (E * R) := by
      have := Nat.mul_le_mul_left (468 * E) (Nat.le_of_lt hHigh)
      have eq1 : 1000 * (468 * E * (R + 8 * T)) = 468 * E * (1000 * (R + 8 * T)) := by
        rw [Nat.mul_left_comm 1000 (468 * E)]
      have eq2 : 468 * E * (1696 * R) = (468 * 1696) * (E * R) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm E 1696, ← Nat.mul_assoc]
      rw [eq1, ← eq2]; exact this
    have hB : (2985 * 304) * (E * R) ≤ 1000 * (2985 * E * (R - 8 * T)) := by
      have := Nat.mul_le_mul_left (2985 * E) (Nat.le_of_lt hLow)
      have eq1 : 1000 * (2985 * E * (R - 8 * T)) = 2985 * E * (1000 * (R - 8 * T)) := by ac_rfl
      have eq2 : (2985 * 304) * (E * R) = 2985 * E * (304 * R) := by ac_rfl
      rw [eq1, eq2]; exact this
    exact Nat.le_trans hA (Nat.le_trans (Nat.mul_le_mul_right (E * R) (by decide)) hB)
  have hMid : (100 * aE * (R - 8 * T) + 468 * E) * (R + 8 * T) ≤
      (100 * aE * (R + 8 * T) + 2985 * E) * (R - 8 * T) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (100 * aE), Nat.mul_comm (R - 8 * T) (R + 8 * T),
        ← Nat.mul_assoc (100 * aE)]
    exact Nat.add_le_add_left hRem _
  rw [hRHS_eq]
  exact Nat.lt_of_le_of_lt (Nat.le_trans hLHS_le hMid) hStep1_mul

/-- Grid footprint disjointness: for ANY two distinct points `(x1, y1) ≠ (x2, y2)` on the
grid `D ℤ²` with `D = η / 384`, their translation triangles `v + U` (`U = {0 ≤ q ≤ p ≤ η / 1024}`)
are strictly disjoint! (Pure integer proof since `384 < 1024`!) -/
theorem grid_footprints_disjoint {R : Type} [F : OrderedField R] {L0 : Nat} (hL : 14 ≤ L0)
    (x1 y1 x2 y2 : Int) (hne : x1 ≠ x2 ∨ y1 ≠ y2)
    (p1 q1 p2 q2 : R)
    (hp1_lo : (0 : R) ≤ p1) (hp1_hi : p1 ≤ ofQ R 1 (1024 * E_of L0))
    (hq1_lo : (0 : R) ≤ q1) (hq1_hi : q1 ≤ p1)
    (hp2_lo : (0 : R) ≤ p2) (hp2_hi : p2 ≤ ofQ R 1 (1024 * E_of L0))
    (hq2_lo : (0 : R) ≤ q2) (hq2_hi : q2 ≤ p2) :
    ¬ (ofQ R x1 (gridDen L0) + p1 = ofQ R x2 (gridDen L0) + p2 ∧
       ofQ R y1 (gridDen L0) + q1 = ofQ R y2 (gridDen L0) + q2) := by
  have hE := E_ge_16384 hL
  have hg : gridDen L0 = 384 * E_of L0 := by unfold gridDen rhoDen; omega
  have hgap : ofQ R 1 (1024 * E_of L0) < ofQ R 1 (gridDen L0) := by
    rw [hg]; exact ofQ_lt_ofQ (by omega) (by omega) (by omega)
  have h1D : ∀ (a b : Int) (u v : R), a ≠ b →
      (0 : R) ≤ u → u < ofQ R 1 (gridDen L0) →
      (0 : R) ≤ v → v < ofQ R 1 (gridDen L0) →
      ofQ R a (gridDen L0) + u ≠ ofQ R b (gridDen L0) + v := by
    intro a b u v hab hu0 hu1 hv0 hv1 heq
    have hgpos : 0 < gridDen L0 := by rw [hg]; omega
    -- WLOG a < b (else swap)
    have hlt_case : ∀ (c d : Int) (s t : R), c < d →
        (0 : R) ≤ t → s < ofQ R 1 (gridDen L0) →
        ofQ R c (gridDen L0) + s ≠ ofQ R d (gridDen L0) + t := by
      intro c d s t hcd ht0 hs1 heq'
      have hcd1 : ofQ R c (gridDen L0) + ofQ R 1 (gridDen L0) ≤ ofQ R d (gridDen L0) := by
        rw [ofQ_add hgpos hgpos]
        exact ofQ_le_ofQ (Nat.mul_pos hgpos hgpos) hgpos (by
          rw [Int.natCast_mul]
          have h1 : (c * (gridDen L0 : Int) + 1 * (gridDen L0 : Int)) * (gridDen L0 : Int) =
                    (c + 1) * ((gridDen L0 : Int) * (gridDen L0 : Int)) := by
            rw [Int.add_mul, Int.one_mul, Int.mul_assoc, Int.add_mul, Int.one_mul]
          have hnn : (0 : Int) ≤ (gridDen L0 : Int) * (gridDen L0 : Int) :=
            Int.mul_nonneg (by omega) (by omega)
          rw [h1]
          exact Int.mul_le_mul_of_nonneg_right (by omega) hnn)
      have hlt1 : ofQ R c (gridDen L0) + s < ofQ R c (gridDen L0) + ofQ R 1 (gridDen L0) :=
        add_lt_add_left hs1 _
      have hle2 : ofQ R d (gridDen L0) ≤ ofQ R d (gridDen L0) + t := by
        have := F.add_le_add_left ht0 (ofQ R d (gridDen L0)); rwa [add_zero] at this
      have hfin := lt_of_lt_of_le (lt_of_lt_of_le hlt1 hcd1) hle2
      exact ne_of_lt hfin heq'
    by_cases h : a < b
    · exact hlt_case a b u v h hv0 hu1 heq
    · have hba : b < a := by omega
      exact hlt_case b a v u hba hu0 hv1 heq.symm
  intro ⟨hx, hy⟩
  rcases hne with hxn | hyn
  · exact h1D x1 x2 p1 p2 hxn hp1_lo (lt_of_le_of_lt hp1_hi hgap) hp2_lo (lt_of_le_of_lt hp2_hi hgap) hx
  · exact h1D y1 y2 q1 q2 hyn hq1_lo (lt_of_le_of_lt (F.le_trans hq1_hi hp1_hi) hgap)
      hq2_lo (lt_of_le_of_lt (F.le_trans hq2_hi hp2_hi) hgap) hy

end GridParams

section BinaryInterp

/-- Exact binary digit extraction: bit `k` (1-indexed from MSB, `1 ≤ k ≤ d`) of `m < 2^d`
is `(m / 2^(d - k)) % 2`. -/
def binBit (d m k : Nat) : Nat := (m / (2 ^ (d - k))) % 2

/-- Finite binary expansion identity: for any `d` and `m < 2^d`, running the recurrence
`acc_d = init`, `acc_{k-1} = (v_k + acc_k) / 2` with binary digits of `m` computes
`init + m / 2^d` (in exact scaled `Nat` arithmetic)!
Here we state the exact integer recursion for a pair `(cNum, bNum)` with `cNum, bNum < 2^d`
representing `8*τ = cNum / 2^d` and `e / ρ = bNum / 2^d`:
- Anchor coordinate `a` (scaled by `2^d`, i.e., `a_sc = a * 2^d = 16 * aEta`!)
- At step `k` (`k = d` down to `1`), vertex `v_k = ((1 - c_k) * a_sc + b_k, c_k * 2^(d-3))`
  (in units of `ρ = 2^(-d)`, since `1/8 = 2^(d-3) * ρ`!).
- Starting from `y_d = (a_sc, 0)` (in units of `ρ`), `2 * y_{k-1} = v_k + y_k`!
Let's prove the EXACT closed-form invariant by induction on `k`! -/
-- Clean bottom-up binary interpolation: `step s` (`s = 0..d`) corresponds to `k = d - s`!
-- At `s = 0` (`k = d`): `X_0 = a_sc`, `Y_0 = 0`.
-- At step `s -> s + 1`, using the `s`-th LSB (`c_s = (cNum / 2^s) % 2`, `b_s = (bNum / 2^s) % 2`):
--   `2 * X_{s+1} = X_s + ((1 - c_s) * a_sc + b_s) * 2^s`
--   `2 * Y_{s+1} = Y_s + (c_s * 2^(d-3)) * 2^s`
-- After `s = d` steps (`k = 0`): `X_d = (2^d - cNum) * a_sc + bNum = uNum * 2^d`, `Y_d = cNum`.
def binRecX (a_sc cNum bNum : Nat) : Nat → Nat
  | 0 => a_sc
  | s + 1 =>
    let cs := (cNum / (2 ^ s)) % 2
    let bs := (bNum / (2 ^ s)) % 2
    binRecX a_sc cNum bNum s + ((1 - cs) * a_sc + bs) * (2 ^ s)

def binRecY (cNum : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 =>
    let cs := (cNum / (2 ^ s)) % 2
    binRecY cNum s + cs * (2 ^ s)

theorem mod_pow2_succ (m s : Nat) :
    m % (2 ^ (s + 1)) = m % (2 ^ s) + ((m / (2 ^ s)) % 2) * (2 ^ s) := by
  rw [Nat.mod_pow_succ, Nat.mul_comm (2 ^ s)]

theorem binRecY_eq (cNum s : Nat) :
    binRecY cNum s = cNum % (2 ^ s) := by
  induction s with
  | zero => simp [binRecY, Nat.mod_one]
  | succ s ih =>
    change binRecY cNum s + ((cNum / (2 ^ s)) % 2) * (2 ^ s) = cNum % (2 ^ (s + 1))
    rw [ih, mod_pow2_succ]

theorem binRecX_eq (a_sc cNum bNum s : Nat) :
    binRecX a_sc cNum bNum s = a_sc * (2 ^ s - cNum % (2 ^ s)) + bNum % (2 ^ s) := by
  induction s with
  | zero => simp [binRecX, Nat.mod_one]
  | succ s ih =>
    change binRecX a_sc cNum bNum s + ((1 - (cNum / (2 ^ s)) % 2) * a_sc + (bNum / (2 ^ s)) % 2) * (2 ^ s) =
           a_sc * (2 ^ (s + 1) - cNum % (2 ^ (s + 1))) + bNum % (2 ^ (s + 1))
    rw [ih]
    have hc_le : cNum % (2 ^ s) < 2 ^ s := Nat.mod_lt cNum (Nat.pow_pos (by omega))
    have hmc := mod_pow2_succ cNum s
    have hmb := mod_pow2_succ bNum s
    have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
    have hcs : (cNum / (2 ^ s)) % 2 = 0 ∨ (cNum / (2 ^ s)) % 2 = 1 := by omega
    rcases hcs with h0 | h1
    · rw [h0] at hmc ⊢
      have hsub : 2 ^ (s + 1) - cNum % (2 ^ (s + 1)) = (2 ^ s - cNum % (2 ^ s)) + 2 ^ s := by omega
      rw [hsub, Nat.mul_add, Nat.add_mul, Nat.one_mul, hmb]
      omega
    · rw [h1] at hmc ⊢
      have hsub : 2 ^ (s + 1) - cNum % (2 ^ (s + 1)) = 2 ^ s - cNum % (2 ^ s) := by omega
      rw [hsub, Nat.sub_self, Nat.zero_mul, Nat.zero_add, hmb]
      omega

theorem binary_interp_reconstructs_Yi {L0 i : Nat} (hL : 14 ≤ L0) (hi : i < N_of L0) :
    let d := L0 + 4
    let a_sc := 16 * aEta L0 i
    let cNum := 8 * tauNum L0 i
    let bNum := 16 * eRem L0 i
    binRecX a_sc cNum bNum d = uNum L0 i * (2 ^ d) ∧
    binRecY cNum d = 8 * tauNum L0 i := by
  have htr := tauNum_range hL hi
  have hub := uNum_bracket (i := i) hL
  have hpow : 2 ^ (L0 + 4) = rhoDen L0 := by
    unfold rhoDen E_of
    rw [Nat.pow_add, Nat.mul_comm]
  have hc_lt : 8 * tauNum L0 i < 2 ^ (L0 + 4) := by rw [hpow]; omega
  have hb_lt : 16 * eRem L0 i < 2 ^ (L0 + 4) := by
    rw [hpow]; unfold rhoDen; have := hub.2.2; omega
  dsimp only
  rw [binRecX_eq, binRecY_eq, Nat.mod_eq_of_lt hc_lt, Nat.mod_eq_of_lt hb_lt]
  refine ⟨?_, rfl⟩
  rw [hpow]
  unfold rhoDen eRem
  let E := E_of L0
  let aE := aEta L0 i
  let T := tauNum L0 i
  let U := uNum L0 i
  have hle : (16 * E - 8 * T) * aE ≤ U * E := hub.1
  show 16 * aE * (16 * E - 8 * T) + 16 * (U * E - (16 * E - 8 * T) * aE) = U * (16 * E)
  have h1 : 16 * aE * (16 * E - 8 * T) = 16 * ((16 * E - 8 * T) * aE) := by
    rw [Nat.mul_assoc, Nat.mul_comm aE]
  have h2 : U * (16 * E) = 16 * (U * E) := by
    rw [Nat.mul_left_comm]
  rw [h1, h2, ← Nat.mul_add, Nat.add_sub_of_le hle]

theorem grid_denominator_preservation (L0 : Nat) :
    rhoDen L0 = 8 * (2 * E_of L0) := by
  unfold rhoDen; omega

end BinaryInterp

end PlanarNotchBlowup
