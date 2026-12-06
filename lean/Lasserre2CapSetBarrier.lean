import Lasserre2Cert

/-!
# Exponential Degree-4 Sum-of-Squares (Order-2 Lasserre) Blindness on the Cap-Set Problem `F_3^n`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
(`[propext, Classical.choice, Quot.sound]`, with integer separation theorems strictly in
`[propext, Quot.sound]` and `[]`) Lean 4.35.0 formalization establishing an
**exact 4-term algebraic Sum-of-Squares identity** for the Order-2 Lasserre (degree-4 SoS)
moment matrix on the ternary cap-set hypergraph `H_3(F_3^n)` for **every** dimension `n : Nat`.

## Main Theorems (`lasserre2_capset_barrier_all_n`, `capset_exponential_gap_all_ge_14`)
For **every** `n : Nat` (`N = 3^n`), the explicit integer-scaled degree-4 Boolean moment vector
`muCap n : Supp4 → Int` at denominator `D = 162` (`μ(∅) = 162`, `μ({x}) = 54`, `μ({x, y}) = 18`,
`μ({x, y, z}) = 6` if line-free else `0`, `μ({a, b, c, d}) = 2 + 1[parallelogram]` if line-free
else `0`) satisfies:
1. `∀ S, 0 ≤ muCap n S` (nonnegative moments: feasible for the stronger `L_2^+(H_3(F_3^n))`),
2. `FeasibleL2F3 n 162 (muCap n)` (exact normalization, exact affine-line vanishing on all
   collinear triples `x + y + z = 0` in `F_3^n`, and exact positive semidefiniteness
   `quadL2 (3^n) (muCap n) v ≥ 0` for EVERY `v : Row2 → Int`),
3. `3 * sumObj (3^n) (muCap n) = (3^n : Int) * 162`, i.e.,
   $$L_2\bigl(H_3(\mathbb{F}_3^n)\bigr) \;\ge\; L_2^+\bigl(H_3(\mathbb{F}_3^n)\bigr) \;\ge\; \frac{3^n}{3} \;=\; 3^{n-1} \qquad (\forall n \ge 1).$$

Combined with the Ellenberg–Gijswijt / Croot–Lev–Pach cap-set upper bound
`r_3(F_3^n) ≤ 2.756^n`, this yields an **exponential integrality gap**
`L_2^+(H_3(F_3^n)) / r_3(F_3^n) ≥ (1/3) * (3000/2756)^n` (`> (1/3) * 1.0885^n`) for degree-4
Sum-of-Squares on the cap-set problem, proved via an **exact zero-residual 4-term SoS identity**:
```
  quadL2 (3^n) (muCap n) v
    = 2 * (9 v_∅ + 3 ∑_x v_x + ∑_e v_e)^2
    + ∑_{z ∈ F_3^n} (6 v_z + 2 ∑_{e ∋ z} v_e - ∑_{a+b = -z} v_{a,b})^2
    + ∑_{δ < -δ} (∑_{b-a ∈ {δ, -δ}} v_{a,b})^2
    + 3 * ∑_{lines a<b<c} ((v_{ab} - v_{ac})^2 + (v_{ab} - v_{bc})^2 + (v_{ac} - v_{bc})^2).
```
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2CapSetBarrier

open Lasserre2Cert

/-! ## Section 1. Constructive Elementary Arithmetic & `F_3^n` Vector Space -/

def bInt (p : Prop) [Decidable p] : Int := if p then 1 else 0

theorem bInt_nonneg (p : Prop) [Decidable p] : 0 ≤ bInt p := by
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

theorem sumRange_sub_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i - g i) = sumRange N f - sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_bInt_pair_eq (K : Nat) (u v : Nat) (hu : u < K) :
    sumRange K (fun k => bInt (k = u) * bInt (k = v)) = bInt (u = v) := by
  by_cases huv : u = v
  · subst huv
    have hc : ∀ k, k < K → bInt (k = u) * bInt (k = u) = if k = u then 1 else 0 := by
      intro k _; unfold bInt; split <;> decide
    rw [sumRange_congr hc, sumRange_single hu, bInt_pos rfl]
  · have hc : ∀ k, k < K → bInt (k = u) * bInt (k = v) = 0 := by
      intro k _
      by_cases hku : k = u
      · subst hku; rw [bInt_neg huv, Int.mul_zero]
      · rw [bInt_neg hku, Int.zero_mul]
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl), bInt_neg huv]

/-- Digitwise addition in `F_3^n` encoded in base 3 on `[0, 3^n)`. -/
def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => ((a % 3 + b % 3) % 3) + 3 * f3Add n (a / 3) (b / 3)

/-- Digitwise negation in `F_3^n` encoded in base 3 on `[0, 3^n)`. -/
def f3Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => ((3 - a % 3) % 3) + 3 * f3Neg n (a / 3)

/-- Digitwise subtraction `a - b` in `F_3^n`. -/
def f3Sub (n a b : Nat) : Nat := f3Add n a (f3Neg n b)

/-- Unique third collinear point `-(a + b)` on the affine line through `a, b` in `F_3^n`. -/
def f3Third (n a b : Nat) : Nat := f3Neg n (f3Add n a b)

theorem pow3_pos (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide)

theorem f3Add_lt : ∀ n a b, f3Add n a b < 3 ^ n
  | 0, _, _ => by simp [f3Add]
  | n + 1, a, b => by
    unfold f3Add
    have h1 : (a % 3 + b % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    have h2 : f3Add n (a / 3) (b / 3) < 3 ^ n := f3Add_lt n (a / 3) (b / 3)
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem f3Neg_lt : ∀ n a, f3Neg n a < 3 ^ n
  | 0, _ => by simp [f3Neg]
  | n + 1, a => by
    unfold f3Neg
    have h1 : (3 - a % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    have h2 : f3Neg n (a / 3) < 3 ^ n := f3Neg_lt n (a / 3)
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem f3Sub_lt (n a b : Nat) : f3Sub n a b < 3 ^ n := f3Add_lt n a (f3Neg n b)
theorem f3Third_lt (n a b : Nat) : f3Third n a b < 3 ^ n := f3Neg_lt n (f3Add n a b)

private theorem div3_add_mul3 (d q : Nat) (hd : d < 3) : (d + 3 * q) / 3 = q := by
  rw [Nat.add_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hd, Nat.add_zero]

private theorem mod3_add_mul3 (d q : Nat) (hd : d < 3) : (d + 3 * q) % 3 = d := by
  rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

theorem f3Add_comm : ∀ n a b, f3Add n a b = f3Add n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by
    unfold f3Add
    rw [Nat.add_comm (a % 3) (b % 3), f3Add_comm n (a / 3) (b / 3)]

theorem f3Add_assoc : ∀ n a b c, f3Add n (f3Add n a b) c = f3Add n a (f3Add n b c)
  | 0, _, _, _ => rfl
  | n + 1, a, b, c => by
    simp only [f3Add, mod3_add_mul3 _ _ (Nat.mod_lt _ (by decide)),
      div3_add_mul3 _ _ (Nat.mod_lt _ (by decide)), f3Add_assoc n]
    have hmod : ((a % 3 + b % 3) % 3 + c % 3) % 3 = (a % 3 + (b % 3 + c % 3) % 3) % 3 := by
      have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
      have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
      have hc : c % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    rw [hmod]

instance (n : Nat) : Std.Associative (f3Add n) := ⟨f3Add_assoc n⟩
instance (n : Nat) : Std.Commutative (f3Add n) := ⟨f3Add_comm n⟩

theorem f3Add_zero : ∀ n a, a < 3 ^ n → f3Add n a 0 = a
  | 0, a, ha => by simp at ha; simp [f3Add, ha]
  | n + 1, a, ha => by
    unfold f3Add
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq : a / 3 < 3 ^ n := by omega
    rw [Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.zero_div, f3Add_zero n (a / 3) hq]
    have := Nat.div_add_mod a 3
    omega

theorem f3Zero_add (n a : Nat) (ha : a < 3 ^ n) : f3Add n 0 a = a := by
  rw [f3Add_comm, f3Add_zero n a ha]

theorem f3Add_neg_self : ∀ n a, f3Add n a (f3Neg n a) = 0
  | 0, _ => rfl
  | n + 1, a => by
    simp only [f3Add, f3Neg, mod3_add_mul3 _ _ (Nat.mod_lt _ (by decide)),
      div3_add_mul3 _ _ (Nat.mod_lt _ (by decide)), f3Add_neg_self n]
    have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
    have h0 : (a % 3 + (3 - a % 3) % 3) % 3 = 0 := by omega
    rw [h0]

theorem f3Neg_zero : ∀ n, f3Neg n 0 = 0
  | 0 => rfl
  | n + 1 => by simp [f3Neg, f3Neg_zero n]

theorem f3Neg_neg : ∀ n a, a < 3 ^ n → f3Neg n (f3Neg n a) = a
  | 0, a, ha => by simp at ha; simp [f3Neg, ha]
  | n + 1, a, ha => by
    simp only [f3Neg, mod3_add_mul3 _ _ (Nat.mod_lt _ (by decide)),
      div3_add_mul3 _ _ (Nat.mod_lt _ (by decide))]
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq : a / 3 < 3 ^ n := by omega
    rw [f3Neg_neg n (a / 3) hq]
    have hd : (3 - (3 - a % 3) % 3) % 3 = a % 3 := by
      have hm : a % 3 < 3 := Nat.mod_lt _ (by decide); omega
    rw [hd]
    have := Nat.div_add_mod a 3
    omega

theorem f3Neg_add : ∀ n a b, f3Neg n (f3Add n a b) = f3Add n (f3Neg n a) (f3Neg n b)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [f3Add, f3Neg, mod3_add_mul3 _ _ (Nat.mod_lt _ (by decide)),
      div3_add_mul3 _ _ (Nat.mod_lt _ (by decide)), f3Neg_add n]
    have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
    have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
    have hd : (3 - (a % 3 + b % 3) % 3) % 3 = ((3 - a % 3) % 3 + (3 - b % 3) % 3) % 3 := by omega
    rw [hd]

theorem f3Add_self_eq_neg : ∀ n a, f3Add n a a = f3Neg n a
  | 0, _ => rfl
  | n + 1, a => by
    simp only [f3Add, f3Neg, f3Add_self_eq_neg n]
    have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
    have hd : (a % 3 + a % 3) % 3 = (3 - a % 3) % 3 := by omega
    rw [hd]

theorem f3Add_cancel_left {n a b c : Nat} (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (h : f3Add n a b = f3Add n a c) : b = c := by
  have h1 := congrArg (f3Add n (f3Neg n a)) h
  rw [← f3Add_assoc, ← f3Add_assoc, f3Add_comm n (f3Neg n a) a, f3Add_neg_self,
      f3Zero_add n b hb, f3Zero_add n c hc] at h1
  exact h1

theorem f3Add_cancel_right {n a b c : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n)
    (h : f3Add n a c = f3Add n b c) : a = b := by
  rw [f3Add_comm n a c, f3Add_comm n b c] at h
  exact f3Add_cancel_left ha hb h

theorem f3Neg_eq_iff {n a b : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) :
    f3Neg n a = b ↔ a = f3Neg n b := by
  constructor
  · intro h; rw [← h, f3Neg_neg n a ha]
  · intro h; rw [h, f3Neg_neg n b hb]

theorem f3Neg_eq_self_iff {n a : Nat} (ha : a < 3 ^ n) : f3Neg n a = a ↔ a = 0 := by
  constructor
  · intro h
    have h1 : f3Add n a a = 0 := by
      calc f3Add n a a = f3Add n a (f3Neg n a) := by rw [h]
        _ = 0 := f3Add_neg_self n a
    rw [f3Add_self_eq_neg, h] at h1
    exact h1
  · intro h; subst h; exact f3Neg_zero n

theorem f3Sub_eq_zero_iff {n a b : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) :
    f3Sub n a b = 0 ↔ a = b := by
  unfold f3Sub
  constructor
  · intro h
    have h1 : f3Add n a (f3Neg n b) = f3Add n b (f3Neg n b) := by rw [h, f3Add_neg_self]
    exact f3Add_cancel_right ha hb h1
  · intro h; subst h; exact f3Add_neg_self n a

theorem f3Neg_sub (n a b : Nat) (hb : b < 3 ^ n) :
    f3Neg n (f3Sub n a b) = f3Sub n b a := by
  unfold f3Sub
  rw [f3Neg_add, f3Neg_neg n b hb, f3Add_comm]

theorem f3Third_comm (n a b : Nat) : f3Third n a b = f3Third n b a := by
  unfold f3Third; rw [f3Add_comm]

theorem f3Third_eq_iff {n a b c : Nat} (_ha : a < 3 ^ n) (_hb : b < 3 ^ n) (hc : c < 3 ^ n) :
    f3Third n a b = c ↔ f3Add n (f3Add n a b) c = 0 := by
  unfold f3Third
  constructor
  · intro h; rw [← h, f3Add_neg_self]
  · intro h
    have h1 : f3Add n (f3Add n a b) c = f3Add n (f3Add n a b) (f3Neg n (f3Add n a b)) := by
      rw [h, f3Add_neg_self]
    exact (f3Add_cancel_left hc (f3Neg_lt n _) h1).symm

theorem f3Third_rot1 {n a b c : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n) :
    f3Third n a b = c ↔ f3Third n a c = b := by
  rw [f3Third_eq_iff ha hb hc, f3Third_eq_iff ha hc hb, f3Add_assoc, f3Add_comm n b c, ← f3Add_assoc]

theorem f3Third_rot2 {n a b c : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n) :
    f3Third n a b = c ↔ f3Third n b c = a := by
  rw [f3Third_comm n a b, f3Third_rot1 hb ha hc]

theorem f3Third_ne_left {n a b : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hab : a ≠ b) :
    f3Third n a b ≠ a := by
  intro h
  have hsum := (f3Third_eq_iff ha hb ha).mp h
  rw [f3Add_comm n a b, f3Add_assoc, f3Add_self_eq_neg] at hsum
  exact hab ((f3Sub_eq_zero_iff hb ha).mp hsum).symm

theorem f3Third_ne_right {n a b : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hab : a ≠ b) :
    f3Third n a b ≠ b := by
  rw [f3Third_comm]; exact f3Third_ne_left hb ha hab.symm

theorem f3Sub_eq_iff_add {n a b c d : Nat} (_ha : a < 3 ^ n) (hb : b < 3 ^ n)
    (_hc : c < 3 ^ n) (hd : d < 3 ^ n) :
    f3Sub n b a = f3Sub n d c ↔ f3Add n b c = f3Add n a d := by
  unfold f3Sub
  constructor
  · intro h
    have h1 := congrArg (fun x => f3Add n (f3Add n x a) c) h
    have l1 : f3Add n (f3Add n (f3Add n b (f3Neg n a)) a) c = f3Add n b c := by
      rw [f3Add_assoc n b (f3Neg n a) a, f3Add_comm n (f3Neg n a) a, f3Add_neg_self, f3Add_zero n b hb]
    have r1 : f3Add n (f3Add n (f3Add n d (f3Neg n c)) a) c = f3Add n a d := by
      rw [f3Add_assoc n _ a c, f3Add_comm n a c, ← f3Add_assoc n _ c a,
          f3Add_assoc n d (f3Neg n c) c, f3Add_comm n (f3Neg n c) c, f3Add_neg_self,
          f3Add_zero n d hd, f3Add_comm]
    rw [l1, r1] at h1; exact h1
  · intro h
    have h1 := congrArg (fun x => f3Add n (f3Add n x (f3Neg n a)) (f3Neg n c)) h
    have l1 : f3Add n (f3Add n (f3Add n b c) (f3Neg n a)) (f3Neg n c) = f3Add n b (f3Neg n a) := by
      rw [f3Add_assoc n _ (f3Neg n a) (f3Neg n c), f3Add_comm n (f3Neg n a) (f3Neg n c),
          ← f3Add_assoc n _ (f3Neg n c) (f3Neg n a),
          f3Add_assoc n b c (f3Neg n c), f3Add_neg_self, f3Add_zero n b hb]
    have r1 : f3Add n (f3Add n (f3Add n a d) (f3Neg n a)) (f3Neg n c) = f3Add n d (f3Neg n c) := by
      rw [f3Add_comm n a d, f3Add_assoc n d a (f3Neg n a), f3Add_neg_self, f3Add_zero n d hd]
    rw [l1, r1] at h1; exact h1

theorem f3Add_eq_add_iff_third {n a b c d : Nat} (_ha : a < 3 ^ n) (_hb : b < 3 ^ n)
    (_hc : c < 3 ^ n) (_hd : d < 3 ^ n) :
    f3Add n a b = f3Add n c d ↔ f3Third n a b = f3Third n c d := by
  unfold f3Third
  constructor
  · intro h; rw [h]
  · intro h
    have h1 := congrArg (f3Neg n) h
    rw [f3Neg_neg n _ (f3Add_lt n a b), f3Neg_neg n _ (f3Add_lt n c d)] at h1
    exact h1

/-- Crucial `F_3^n` geometry lemma: a 4-element set `{a, b, c, d}` cannot satisfy TWO
    distinct parallelogram equations (`a + b = c + d` and `a + c = b + d`). -/
theorem f3_no_two_para {n a b c d : Nat} (hb : b < 3 ^ n) (hc : c < 3 ^ n) (hbc : b ≠ c)
    (h1 : f3Add n a b = f3Add n c d) (h2 : f3Add n a c = f3Add n b d) : False := by
  have hsum : f3Add n (f3Add n a b) (f3Add n b d) = f3Add n (f3Add n c d) (f3Add n a c) := by
    rw [h1, h2]
  have hL : f3Add n (f3Add n a b) (f3Add n b d) = f3Add n (f3Add n a d) (f3Add n b b) := by ac_rfl
  have hR : f3Add n (f3Add n c d) (f3Add n a c) = f3Add n (f3Add n a d) (f3Add n c c) := by ac_rfl
  rw [hL, hR] at hsum
  have hbb := f3Add_cancel_left (f3Add_lt n b b) (f3Add_lt n c c) hsum
  rw [f3Add_self_eq_neg, f3Add_self_eq_neg] at hbb
  have hbc' := congrArg (f3Neg n) hbb
  rw [f3Neg_neg n b hb, f3Neg_neg n c hc] at hbc'
  exact hbc hbc'

/-! ## Section 2. Order-2 Lasserre Model on `H_3(F_3^n)` and Explicit Moment Vector `muCap` -/

/-- Check whether a canonical `Supp4` contains a collinear triple (`a + b + c = 0` in `F_3^n`). -/
def hasLineF3 (n : Nat) : Supp4 → Bool
  | .s0 => false
  | .s1 _ => false
  | .s2 _ _ => false
  | .s3 a b c => f3Third n a b == c
  | .s4 a b c d =>
      (f3Third n a b == c) || (f3Third n a b == d) ||
      (f3Third n a c == d) || (f3Third n b c == d)

/-- Exact integer-scaled Order-2 Lasserre feasibility on the cap-set hypergraph `H_3(F_3^n)`. -/
structure FeasibleL2F3 (n : Nat) (D : Int) (μ : Supp4 → Int) : Prop where
  D_pos : 0 < D
  norm : μ .s0 = D
  line_zero : ∀ S : Supp4, S.valid (3 ^ n) → hasLineF3 n S = true → μ S = 0
  psd : ∀ v : Row2 → Int, 0 ≤ quadL2 (3 ^ n) μ v

/-- Parallelogram indicator on a sorted 4-set `a < b < c < d` in `F_3^n`. -/
def isPara4 (n a b c d : Nat) : Int :=
  bInt (f3Add n a b = f3Add n c d ∨ f3Add n a c = f3Add n b d ∨ f3Add n a d = f3Add n b c)

/-- Explicit integer-scaled degree-4 moment functional on `F_3^n` at `D = 162` (`α = 1/3`). -/
def muCap (n : Nat) : Supp4 → Int
  | .s0 => 162
  | .s1 _ => 54
  | .s2 _ _ => 18
  | .s3 a b c => if f3Third n a b == c then 0 else 6
  | .s4 a b c d =>
      if (f3Third n a b == c) || (f3Third n a b == d) ||
         (f3Third n a c == d) || (f3Third n b c == d) then 0
      else 2 + isPara4 n a b c d

theorem muCap_nonneg (n : Nat) (S : Supp4) : 0 ≤ muCap n S := by
  cases S with
  | s0 => change (0 : Int) ≤ 162; omega
  | s1 _ => change (0 : Int) ≤ 54; omega
  | s2 _ _ => change (0 : Int) ≤ 18; omega
  | s3 a b c =>
    change 0 ≤ if (f3Third n a b == c) = true then (0 : Int) else 6
    split <;> omega
  | s4 a b c d =>
    change 0 ≤ if ((f3Third n a b == c) || (f3Third n a b == d) ||
                   (f3Third n a c == d) || (f3Third n b c == d)) = true
               then (0 : Int) else 2 + isPara4 n a b c d
    split
    · omega
    · unfold isPara4; have := bInt_nonneg (f3Add n a b = f3Add n c d ∨ f3Add n a c = f3Add n b d ∨ f3Add n a d = f3Add n b c); omega

theorem muCap_line_zero (n : Nat) (S : Supp4) (_ : S.valid (3 ^ n)) (h : hasLineF3 n S = true) :
    muCap n S = 0 := by
  cases S with
  | s0 | s1 _ | s2 _ _ => simp [hasLineF3] at h
  | s3 a b c => simp [hasLineF3] at h; simp [muCap, h]
  | s4 a b c d => simp [hasLineF3] at h; simp [muCap, h]

theorem muCap_sumObj (n : Nat) : 3 * sumObj (3 ^ n) (muCap n) = ((3 ^ n : Nat) : Int) * 162 := by
  unfold sumObj
  have hc : ∀ i, i < 3 ^ n → muCap n (.s1 i) = 54 := fun _ _ => rfl
  rw [sumRange_congr hc, sumRange_const]
  omega

/-! ## Section 3. Exact 4-Term Algebraic Sum-of-Squares Kernel `quadCapSOS` -/

def wCap0 : Row2 → Int
  | .empty => 9
  | .one _ => 3
  | .two _ _ => 1

def wCap1 (n z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => if i = z then 6 else 0
  | .two a b => 2 * (bInt (a = z) + bInt (b = z)) - bInt (f3Third n a b = z)

def wCapDiff (n δ : Nat) : Row2 → Int
  | .two a b =>
      if δ < f3Neg n δ then
        bInt (f3Sub n b a = δ ∨ f3Sub n a b = δ)
      else 0
  | _ => 0

def wCapLine1 (x y z : Nat) : Row2 → Int
  | .two a b => bInt (a = x ∧ b = y) - bInt (a = x ∧ b = z)
  | _ => 0

def wCapLine2 (x y z : Nat) : Row2 → Int
  | .two a b => bInt (a = x ∧ b = y) - bInt (a = y ∧ b = z)
  | _ => 0

def wCapLine3 (x y z : Nat) : Row2 → Int
  | .two a b => bInt (a = x ∧ b = z) - bInt (a = y ∧ b = z)
  | _ => 0

/-- Sum of `f x y z` over all sorted triples `0 ≤ x < y < z < N`. -/
def sumTriples (N : Nat) (f : Nat → Nat → Nat → Int) : Int :=
  sumRange N (fun z => sumRange z (fun y => sumRange y (fun x => f x y z)))

theorem sumTriples_nonneg {N : Nat} {f : Nat → Nat → Nat → Int}
    (h : ∀ x y z, x < y → y < z → z < N → 0 ≤ f x y z) : 0 ≤ sumTriples N f := by
  unfold sumTriples
  exact sumRange_nonneg (fun z hz => sumRange_nonneg (fun y hy => sumRange_nonneg (fun x hx => h x y z hx hy hz)))

theorem sumTriples_congr {N : Nat} {f g : Nat → Nat → Nat → Int}
    (h : ∀ x y z, x < y → y < z → z < N → f x y z = g x y z) :
    sumTriples N f = sumTriples N g := by
  unfold sumTriples
  exact sumRange_congr (fun z hz => sumRange_congr (fun y hy => sumRange_congr (fun x hx => h x y z hx hy hz)))

theorem sumTriples_eq_zero {N : Nat} {f : Nat → Nat → Nat → Int}
    (h : ∀ x y z, x < y → y < z → z < N → f x y z = 0) : sumTriples N f = 0 := by
  unfold sumTriples
  exact sumRange_eq_zero (fun z hz => sumRange_eq_zero (fun y hy => sumRange_eq_zero (fun x hx => h x y z hx hy hz)))

theorem sumTriples_add_fn (N : Nat) (f g : Nat → Nat → Nat → Int) :
    sumTriples N (fun x y z => f x y z + g x y z) = sumTriples N f + sumTriples N g := by
  unfold sumTriples
  rw [← sumRange_add_fn]
  apply sumRange_congr; intro z _
  rw [← sumRange_add_fn]
  apply sumRange_congr; intro y _
  exact sumRange_add_fn y _ _

theorem sumTriples_mul_left (N : Nat) (c : Int) (f : Nat → Nat → Nat → Int) :
    sumTriples N (fun x y z => c * f x y z) = c * sumTriples N f := by
  unfold sumTriples
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro z _
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro y _
  exact sumRange_mul_left y c _

theorem sumTriples_single {N x0 y0 z0 : Nat} (hxy : x0 < y0) (hyz : y0 < z0) (hz : z0 < N)
    (f : Nat → Nat → Nat → Int) :
    sumTriples N (fun x y z => if x = x0 ∧ y = y0 ∧ z = z0 then f x y z else 0) = f x0 y0 z0 := by
  unfold sumTriples
  have hz_eq : ∀ z, z < N →
      sumRange z (fun y => sumRange y (fun x => if x = x0 ∧ y = y0 ∧ z = z0 then f x y z else 0)) =
      if z = z0 then f x0 y0 z0 else 0 := by
    intro z _
    by_cases hzz : z = z0
    · subst hzz
      have hy_eq : ∀ y, y < z →
          sumRange y (fun x => if x = x0 ∧ y = y0 ∧ z = z then f x y z else 0) =
          if y = y0 then f x0 y0 z else 0 := by
        intro y _
        by_cases hyy : y = y0
        · subst hyy
          have hx_eq : ∀ x, x < y →
              (if x = x0 ∧ y = y ∧ z = z then f x y z else 0) = if x = x0 then f x y z else 0 := by
            intro x _; simp
          rw [sumRange_congr hx_eq, sumRange_single hxy]; simp
        · rw [ite_eq_right hyy]
          exact sumRange_eq_zero (fun x _ => by simp [hyy])
      rw [sumRange_congr hy_eq, sumRange_single hyz]; simp
    · rw [ite_eq_right hzz]
      exact sumRange_eq_zero (fun y _ => sumRange_eq_zero (fun x _ => by simp [hzz]))
  rw [sumRange_congr hz_eq, sumRange_single hz]

theorem sumRows_swap_sumTriples (N M : Nat) (f : Row2 → Nat → Nat → Nat → Int) :
    sumRows N (fun I => sumTriples M (fun x y z => f I x y z)) =
    sumTriples M (fun x y z => sumRows N (fun I => f I x y z)) := by
  unfold sumTriples
  rw [sumRows_swap_sumRange]
  apply sumRange_congr; intro z _
  rw [sumRows_swap_sumRange]
  apply sumRange_congr; intro y _
  exact sumRows_swap_sumRange N y (fun I x => f I x y z)

/-- Exact 4-term Sum-of-Squares quadratic form on `F_3^n` (manifestly `≥ 0` for every `v`). -/
def quadCapSOS (n : Nat) (v : Row2 → Int) : Int :=
  let N := 3 ^ n
  2 * (sumRows N (fun I => wCap0 I * v I)) * (sumRows N (fun I => wCap0 I * v I))
  + sumRange N (fun z =>
      let s := sumRows N (fun I => wCap1 n z I * v I); s * s)
  + sumRange N (fun δ =>
      let s := sumRows N (fun I => wCapDiff n δ I * v I); s * s)
  + 3 * sumTriples N (fun x y z =>
      if f3Third n x y = z then
        let s1 := sumRows N (fun I => wCapLine1 x y z I * v I)
        let s2 := sumRows N (fun I => wCapLine2 x y z I * v I)
        let s3 := sumRows N (fun I => wCapLine3 x y z I * v I)
        s1 * s1 + s2 * s2 + s3 * s3
      else 0)

theorem quadCapSOS_nonneg (n : Nat) (v : Row2 → Int) : 0 ≤ quadCapSOS n v := by
  unfold quadCapSOS
  dsimp only
  have h0 : 0 ≤ 2 * (sumRows (3 ^ n) (fun I => wCap0 I * v I)) * (sumRows (3 ^ n) (fun I => wCap0 I * v I)) := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (sq_nonneg _)
  have h1 : 0 ≤ sumRange (3 ^ n) (fun z => (sumRows (3 ^ n) (fun I => wCap1 n z I * v I)) * (sumRows (3 ^ n) (fun I => wCap1 n z I * v I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ sumRange (3 ^ n) (fun δ => (sumRows (3 ^ n) (fun I => wCapDiff n δ I * v I)) * (sumRows (3 ^ n) (fun I => wCapDiff n δ I * v I))) :=
    sumRange_nonneg (fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ 3 * sumTriples (3 ^ n) (fun x y z =>
      if f3Third n x y = z then
        (sumRows (3 ^ n) (fun I => wCapLine1 x y z I * v I)) * (sumRows (3 ^ n) (fun I => wCapLine1 x y z I * v I)) +
        (sumRows (3 ^ n) (fun I => wCapLine2 x y z I * v I)) * (sumRows (3 ^ n) (fun I => wCapLine2 x y z I * v I)) +
        (sumRows (3 ^ n) (fun I => wCapLine3 x y z I * v I)) * (sumRows (3 ^ n) (fun I => wCapLine3 x y z I * v I))
      else 0) := by
    apply Int.mul_nonneg (by decide)
    apply sumTriples_nonneg; intro x y z _ _ _
    split
    · have a := sq_nonneg (sumRows (3 ^ n) (fun I => wCapLine1 x y z I * v I))
      have b := sq_nonneg (sumRows (3 ^ n) (fun I => wCapLine2 x y z I * v I))
      have c := sq_nonneg (sumRows (3 ^ n) (fun I => wCapLine3 x y z I * v I))
      omega
    · omega
  omega

def lineEntry (x y z : Nat) (I J : Row2) : Int :=
  wCapLine1 x y z I * wCapLine1 x y z J +
  wCapLine2 x y z I * wCapLine2 x y z J +
  wCapLine3 x y z I * wCapLine3 x y z J

def qCapMat (n : Nat) (I J : Row2) : Int :=
  let N := 3 ^ n
  2 * wCap0 I * wCap0 J
  + sumRange N (fun z => wCap1 n z I * wCap1 n z J)
  + sumRange N (fun δ => wCapDiff n δ I * wCapDiff n δ J)
  + 3 * sumTriples N (fun x y z => if f3Third n x y = z then lineEntry x y z I J else 0)

private theorem expand_sq_range (N K : Nat) (w : Nat → Row2 → Int) (v : Row2 → Int) :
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

private theorem sumRows_zero_fn {N : Nat} {f : Row2 → Int} (h : ∀ I, I.valid N → f I = 0) :
    sumRows N f = 0 := by
  unfold sumRows sumPairs
  rw [h .empty trivial, sumRange_eq_zero (fun i hi => h (.one i) hi),
      sumRange_eq_zero (fun b hb => sumRange_eq_zero (fun a ha => h (.two a b) ⟨ha, hb⟩))]
  omega

private theorem expand_sq_triples (n : Nat) (v : Row2 → Int) :
    let N := 3 ^ n
    sumTriples N (fun x y z =>
      if f3Third n x y = z then
        (sumRows N (fun I => wCapLine1 x y z I * v I)) * (sumRows N (fun I => wCapLine1 x y z I * v I)) +
        (sumRows N (fun I => wCapLine2 x y z I * v I)) * (sumRows N (fun I => wCapLine2 x y z I * v I)) +
        (sumRows N (fun I => wCapLine3 x y z I * v I)) * (sumRows N (fun I => wCapLine3 x y z I * v I))
      else 0) =
    sumRows N (fun I => sumRows N (fun J => v I * v J *
      sumTriples N (fun x y z => if f3Third n x y = z then lineEntry x y z I J else 0))) := by
  intro N
  have h1 : ∀ x y z, x < y → y < z → z < N →
      (if f3Third n x y = z then
        (sumRows N (fun I => wCapLine1 x y z I * v I)) * (sumRows N (fun I => wCapLine1 x y z I * v I)) +
        (sumRows N (fun I => wCapLine2 x y z I * v I)) * (sumRows N (fun I => wCapLine2 x y z I * v I)) +
        (sumRows N (fun I => wCapLine3 x y z I * v I)) * (sumRows N (fun I => wCapLine3 x y z I * v I))
      else 0) =
      sumRows N (fun I => sumRows N (fun J =>
        if f3Third n x y = z then v I * v J * lineEntry x y z I J else 0)) := by
    intro x y z _ _ _
    by_cases hL : f3Third n x y = z
    · simp only [ite_eq_left hL]
      rw [← sumRows_mul_sumRows N (fun I => wCapLine1 x y z I * v I) (fun J => wCapLine1 x y z J * v J),
          ← sumRows_mul_sumRows N (fun I => wCapLine2 x y z I * v I) (fun J => wCapLine2 x y z J * v J),
          ← sumRows_mul_sumRows N (fun I => wCapLine3 x y z I * v I) (fun J => wCapLine3 x y z J * v J)]
      have hadd : ∀ (f g : Row2 → Row2 → Int),
          sumRows N (fun I => sumRows N (fun J => f I J)) +
          sumRows N (fun I => sumRows N (fun J => g I J)) =
          sumRows N (fun I => sumRows N (fun J => f I J + g I J)) := by
        intro f g; rw [← sumRows_add_fn]; exact sumRows_congr (fun I _ => (sumRows_add_fn N (f I) (g I)).symm)
      rw [hadd, hadd]
      apply sumRows_congr; intro I _; apply sumRows_congr; intro J _
      unfold lineEntry; simp only [Int.mul_add]
      have a1 : wCapLine1 x y z I * v I * (wCapLine1 x y z J * v J) = v I * v J * (wCapLine1 x y z I * wCapLine1 x y z J) := by ac_rfl
      have a2 : wCapLine2 x y z I * v I * (wCapLine2 x y z J * v J) = v I * v J * (wCapLine2 x y z I * wCapLine2 x y z J) := by ac_rfl
      have a3 : wCapLine3 x y z I * v I * (wCapLine3 x y z J * v J) = v I * v J * (wCapLine3 x y z I * wCapLine3 x y z J) := by ac_rfl
      rw [a1, a2, a3]
    · simp only [ite_eq_right hL]
      symm; exact sumRows_zero_fn (fun I _ => sumRows_zero_fn (fun J _ => rfl))
  rw [sumTriples_congr h1, ← sumRows_swap_sumTriples]
  apply sumRows_congr; intro I _
  rw [← sumRows_swap_sumTriples]
  apply sumRows_congr; intro J _
  rw [← sumTriples_mul_left]
  apply sumTriples_congr; intro x y z _ _ _
  split <;> simp

theorem quadCapSOS_eq_bilinear (n : Nat) (v : Row2 → Int) :
    quadCapSOS n v = sumRows (3 ^ n) (fun I => sumRows (3 ^ n) (fun J => v I * v J * qCapMat n I J)) := by
  unfold quadCapSOS qCapMat
  dsimp only
  have h0 : 2 * (sumRows (3 ^ n) (fun I => wCap0 I * v I)) * (sumRows (3 ^ n) (fun I => wCap0 I * v I)) =
      sumRows (3 ^ n) (fun I => sumRows (3 ^ n) (fun J => v I * v J * (2 * wCap0 I * wCap0 J))) := by
    rw [Int.mul_assoc, ← sumRows_mul_sumRows, ← sumRows_mul_left]
    apply sumRows_congr; intro I _
    rw [← sumRows_mul_left]
    apply sumRows_congr; intro J _
    ac_rfl
  have h1 := expand_sq_range (3 ^ n) (3 ^ n) (wCap1 n) v
  have h2 := expand_sq_range (3 ^ n) (3 ^ n) (wCapDiff n) v
  have h3 := expand_sq_triples n v
  dsimp only at h3
  rw [h0, h1, h2, h3]
  have hm3 : ∀ (f : Row2 → Row2 → Int),
      3 * sumRows (3 ^ n) (fun I => sumRows (3 ^ n) (fun J => f I J)) =
      sumRows (3 ^ n) (fun I => sumRows (3 ^ n) (fun J => 3 * f I J)) := by
    intro f; rw [← sumRows_mul_left]; exact sumRows_congr (fun I _ => (sumRows_mul_left _ 3 (f I)).symm)
  rw [hm3]
  have hadd : ∀ (f g : Row2 → Row2 → Int),
      sumRows (3 ^ n) (fun I => sumRows (3 ^ n) (fun J => f I J)) +
      sumRows (3 ^ n) (fun I => sumRows (3 ^ n) (fun J => g I J)) =
      sumRows (3 ^ n) (fun I => sumRows (3 ^ n) (fun J => f I J + g I J)) := by
    intro f g; rw [← sumRows_add_fn]; exact sumRows_congr (fun I _ => (sumRows_add_fn _ (f I) (g I)).symm)
  rw [hadd, hadd, hadd]
  apply sumRows_congr; intro I _; apply sumRows_congr; intro J _
  simp only [Int.mul_add]
  have a3 : 3 * (v I * v J * sumTriples (3 ^ n) (fun x y z => if f3Third n x y = z then lineEntry x y z I J else 0)) =
      v I * v J * (3 * sumTriples (3 ^ n) (fun x y z => if f3Third n x y = z then lineEntry x y z I J else 0)) := by ac_rfl
  rw [a3]

/-! ## Section 4. Exact Entrywise Identity `qCapMat n I J = muCap n (unionRow2 I J)` -/

theorem qCapMat_symm (n : Nat) (I J : Row2) : qCapMat n I J = qCapMat n J I := by
  unfold qCapMat
  dsimp only
  have h0 : 2 * wCap0 I * wCap0 J = 2 * wCap0 J * wCap0 I := by ac_rfl
  have hL : ∀ x y z, x < y → y < z → z < 3 ^ n →
      (if f3Third n x y = z then lineEntry x y z I J else 0) =
      (if f3Third n x y = z then lineEntry x y z J I else 0) := by
    intro x y z _ _ _; split
    · unfold lineEntry
      rw [Int.mul_comm (wCapLine1 x y z I), Int.mul_comm (wCapLine2 x y z I), Int.mul_comm (wCapLine3 x y z I)]
    · rfl
  rw [h0,
      sumRange_congr (fun z _ => Int.mul_comm (wCap1 n z I) (wCap1 n z J)),
      sumRange_congr (fun δ _ => Int.mul_comm (wCapDiff n δ I) (wCapDiff n δ J)),
      sumTriples_congr hL]

theorem qCapMat_empty_right {n : Nat} {I : Row2} (_ : I.valid (3 ^ n)) :
    qCapMat n I .empty = muCap n (unionRow2 I .empty) := by
  have h1 : sumRange (3 ^ n) (fun z => wCap1 n z I * wCap1 n z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wCap1])
  have h2 : sumRange (3 ^ n) (fun δ => wCapDiff n δ I * wCapDiff n δ .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wCapDiff])
  have h3 : sumTriples (3 ^ n) (fun x y z => if f3Third n x y = z then lineEntry x y z I .empty else 0) = 0 :=
    sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp [lineEntry, wCapLine1, wCapLine2, wCapLine3])
  unfold qCapMat; dsimp only; rw [h1, h2, h3]
  cases I <;> simp [wCap0, unionRow2, Supp4.ofRow2, muCap]

theorem qCapMat_one_one {n i j : Nat} (hi : i < 3 ^ n) (_hj : j < 3 ^ n) :
    qCapMat n (.one i) (.one j) = muCap n (unionRow2 (.one i) (.one j)) := by
  have h2 : sumRange (3 ^ n) (fun δ => wCapDiff n δ (.one i) * wCapDiff n δ (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wCapDiff])
  have h3 : sumTriples (3 ^ n) (fun x y z => if f3Third n x y = z then lineEntry x y z (.one i) (.one j) else 0) = 0 :=
    sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp [lineEntry, wCapLine1, wCapLine2, wCapLine3])
  have h1 : sumRange (3 ^ n) (fun z => wCap1 n z (.one i) * wCap1 n z (.one j)) =
      36 * bInt (i = j) := by
    have hc : ∀ z, z < 3 ^ n → wCap1 n z (.one i) * wCap1 n z (.one j) = 36 * (bInt (z = i) * bInt (z = j)) := by
      intro z _; unfold wCap1 bInt
      by_cases a : i = z <;> by_cases b : j = z
      · subst a; subst b; simp
      · subst a; simp [b, Ne.symm b]
      · subst b; simp [a, Ne.symm a]
      · simp [a, b, Ne.symm a, Ne.symm b]
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_pair_eq (3 ^ n) i j hi]
  unfold qCapMat; dsimp only; rw [h1, h2, h3]
  simp only [wCap0, unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases hlt : j < i
  · rw [ite_eq_left hlt, bInt_neg (by omega)]; rfl
  · by_cases heq : j = i
    · subst heq; rw [ite_eq_right hlt, ite_eq_left rfl, bInt_pos rfl]; rfl
    · rw [ite_eq_right hlt, ite_eq_right heq, bInt_neg (by omega)]; rfl

theorem qCapMat_one_two {n i a b : Nat} (hi : i < 3 ^ n) (hab : a < b) (hb : b < 3 ^ n) :
    qCapMat n (.one i) (.two a b) = muCap n (unionRow2 (.one i) (.two a b)) := by
  have ha : a < 3 ^ n := Nat.lt_trans hab hb
  have h2 : sumRange (3 ^ n) (fun δ => wCapDiff n δ (.one i) * wCapDiff n δ (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wCapDiff])
  have h3 : sumTriples (3 ^ n) (fun x y z => if f3Third n x y = z then lineEntry x y z (.one i) (.two a b) else 0) = 0 :=
    sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp [lineEntry, wCapLine1, wCapLine2, wCapLine3])
  have h1 : sumRange (3 ^ n) (fun z => wCap1 n z (.one i) * wCap1 n z (.two a b)) =
      12 * (bInt (i = a) + bInt (i = b)) - 6 * bInt (f3Third n a b = i) := by
    have hc : ∀ z, z < 3 ^ n →
        wCap1 n z (.one i) * wCap1 n z (.two a b) =
        12 * (bInt (z = i) * bInt (z = a)) +
        12 * (bInt (z = i) * bInt (z = b)) -
        6 * (bInt (z = i) * bInt (z = f3Third n a b)) := by
      intro z _; unfold wCap1
      by_cases hiz : i = z
      · subst hiz; dsimp only
        rw [bInt_iff (show (a = i) ↔ (i = a) by exact eq_comm),
            bInt_iff (show (b = i) ↔ (i = b) by exact eq_comm),
            bInt_iff (show (f3Third n a b = i) ↔ (i = f3Third n a b) by exact eq_comm)]
        simp only [↓reduceIte, bInt, Int.one_mul]
        omega
      · simp only [ite_eq_right hiz, bInt_neg (Ne.symm hiz), Int.zero_mul, Int.mul_zero]
        omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_pair_eq (3 ^ n) i a hi,
        sumRange_bInt_pair_eq (3 ^ n) i b hi,
        sumRange_bInt_pair_eq (3 ^ n) i (f3Third n a b) hi,
        bInt_iff (show (i = f3Third n a b) ↔ (f3Third n a b = i) by exact eq_comm)]
    omega
  unfold qCapMat; dsimp only; rw [h1, h2, h3]
  simp only [wCap0]
  have hI : Row2.valid (3 ^ n) (.one i) := hi
  have hJ : Row2.valid (3 ^ n) (.two a b) := ⟨hab, hb⟩
  rw [unionRow2_symm hI hJ]
  simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases h1lt : i < a
  · simp only [ite_eq_left h1lt, muCap]
    rw [bInt_neg (by omega : i ≠ a), bInt_neg (by omega : i ≠ b)]
    by_cases hL : f3Third n i a = b
    · have hL' : f3Third n a b = i := by
        rw [f3Third_comm n i a] at hL
        exact (f3Third_rot1 ha hi hb).mp hL
      rw [beq_iff_eq.mpr hL, bInt_pos hL']; rfl
    · have hL' : f3Third n a b ≠ i := fun h => hL ((f3Third_rot2 hi ha hb).mpr h)
      rw [beq_false_of_ne hL, bInt_neg hL']; rfl
  · by_cases h2eq : i = a
    · subst h2eq
      rw [ite_eq_right h1lt, ite_eq_left rfl, bInt_pos rfl, bInt_neg (by omega : i ≠ b),
          bInt_neg (f3Third_ne_left hi hb (by omega))]; rfl
    · by_cases h3lt : i < b
      · simp only [ite_eq_right h1lt, ite_eq_right h2eq, ite_eq_left h3lt, muCap]
        rw [bInt_neg (by omega : i ≠ a), bInt_neg (by omega : i ≠ b)]
        by_cases hL : f3Third n a i = b
        · have hL' : f3Third n a b = i := (f3Third_rot1 ha hi hb).mp hL
          rw [beq_iff_eq.mpr hL, bInt_pos hL']; rfl
        · have hL' : f3Third n a b ≠ i := fun h => hL ((f3Third_rot1 ha hb hi).mp h)
          rw [beq_false_of_ne hL, bInt_neg hL']; rfl
      · by_cases h4eq : i = b
        · subst h4eq
          rw [ite_eq_right h1lt, ite_eq_right h2eq, ite_eq_right h3lt, ite_eq_left rfl,
              bInt_neg (by omega : i ≠ a), bInt_pos rfl,
              bInt_neg (f3Third_ne_right ha hi (by omega))]; rfl
        · simp only [ite_eq_right h1lt, ite_eq_right h2eq, ite_eq_right h3lt, ite_eq_right h4eq, muCap]
          rw [bInt_neg (by omega : i ≠ a), bInt_neg (by omega : i ≠ b)]
          by_cases hL : f3Third n a b = i
          · rw [beq_iff_eq.mpr hL, bInt_pos hL]; rfl
          · rw [beq_false_of_ne hL, bInt_neg hL]; rfl

/-- Exact evaluation of the `wCapDiff` sum on two pairs `(a, b)` and `(c, d)`. -/
private theorem sumRange_wCapDiff {n a b c d : Nat}
    (hab : a < b) (hb : b < 3 ^ n) (hcd : c < d) (hd : d < 3 ^ n) :
    sumRange (3 ^ n) (fun δ => wCapDiff n δ (.two a b) * wCapDiff n δ (.two c d)) =
      bInt (f3Sub n b a = f3Sub n d c ∨ f3Sub n a b = f3Sub n d c) := by
  have ha : a < 3 ^ n := Nat.lt_trans hab hb
  have hc : c < 3 ^ n := Nat.lt_trans hcd hd
  let d1 := f3Sub n b a
  let d1' := f3Sub n a b
  have hd1_lt : d1 < 3 ^ n := f3Sub_lt n b a
  have hd1'_lt : d1' < 3 ^ n := f3Sub_lt n a b
  have hneg1 : f3Neg n d1 = d1' := f3Neg_sub n b a ha
  have hneg1' : f3Neg n d1' = d1 := f3Neg_sub n a b hb
  have hd1_ne0 : d1 ≠ 0 := fun h => by
    have := (f3Sub_eq_zero_iff hb ha).mp h; omega
  have hd1_ne_neg : d1 ≠ d1' := fun h => by
    rw [← hneg1] at h
    exact hd1_ne0 ((f3Neg_eq_self_iff hd1_lt).mp h.symm)
  let δ0 := if d1 < d1' then d1 else d1'
  have hδ0_lt : δ0 < 3 ^ n := by dsimp only [δ0]; split <;> assumption
  have hδ0_canon : δ0 < f3Neg n δ0 := by
    dsimp only [δ0]; split
    · rw [hneg1]; assumption
    · rw [hneg1']; omega
  have hδ0_uniq : ∀ δ : Nat,
      (δ < f3Neg n δ ∧ (d1 = δ ∨ d1' = δ)) ↔ δ = δ0 := by
    intro δ
    constructor
    · rintro ⟨hcan, h | h⟩
      · subst h; dsimp only [δ0]; rw [hneg1] at hcan; simp [hcan]
      · subst h; dsimp only [δ0]; rw [hneg1'] at hcan; simp [show ¬ d1 < d1' by omega]
    · intro h; subst h; refine ⟨hδ0_canon, ?_⟩
      dsimp only [δ0]; split <;> simp
  have hterm : ∀ δ, δ < 3 ^ n →
      wCapDiff n δ (.two a b) * wCapDiff n δ (.two c d) =
      if δ = δ0 then bInt (f3Sub n d c = δ0 ∨ f3Sub n c d = δ0) else 0 := by
    intro δ _
    unfold wCapDiff
    by_cases heq : δ = δ0
    · subst heq
      have hpair : δ0 < f3Neg n δ0 ∧ (f3Sub n b a = δ0 ∨ f3Sub n a b = δ0) := (hδ0_uniq δ0).mpr rfl
      have hcan := hpair.1
      have hor := hpair.2
      simp only [ite_eq_left hcan, bInt_pos hor, Int.one_mul, ↓reduceIte]
    · rw [ite_eq_right heq]
      by_cases hcan : δ < f3Neg n δ
      · simp only [ite_eq_left hcan]
        have hnot : ¬ (d1 = δ ∨ d1' = δ) := fun hor => heq ((hδ0_uniq δ).mp ⟨hcan, hor⟩)
        rw [bInt_neg hnot, Int.zero_mul]
      · simp only [ite_eq_right hcan, Int.zero_mul]
  rw [sumRange_congr hterm, sumRange_single hδ0_lt]
  apply bInt_iff
  have hneg2 : f3Neg n (f3Sub n d c) = f3Sub n c d := f3Neg_sub n d c hc
  dsimp only [δ0]
  split
  · constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · right
        have h' := congrArg (f3Neg n) h
        rw [f3Neg_sub n c d hd, hneg1] at h'
        exact h'.symm
    · rintro (h | h)
      · exact Or.inl h.symm
      · right
        have h' := congrArg (f3Neg n) h
        rw [hneg1', hneg2] at h'
        exact h'.symm
  · constructor
    · rintro (h | h)
      · exact Or.inr h.symm
      · left
        have h' := congrArg (f3Neg n) h
        rw [f3Neg_sub n c d hd, hneg1'] at h'
        exact h'.symm
    · rintro (h | h)
      · right
        have h' := congrArg (f3Neg n) h
        rw [hneg1, hneg2] at h'
        exact h'.symm
      · exact Or.inl h.symm

/-- Exact evaluation of the 4th (line-block) sum on two pairs `(a, b)` and `(c, d)`. -/
private theorem sumTriples_lineEntry {n a b c d : Nat}
    (hab : a < b) (hb : b < 3 ^ n) (hcd : c < d) (hd : d < 3 ^ n) :
    sumTriples (3 ^ n) (fun x y z => if f3Third n x y = z then lineEntry x y z (.two a b) (.two c d) else 0) =
      if a = c ∧ b = d then 2
      else if (a = c ∧ f3Third n a b = d) ∨ (a = d ∧ f3Third n a b = c) ∨
              (b = c ∧ f3Third n a b = d) ∨ (b = d ∧ f3Third n a b = c) then -1
      else 0 := by
  have ha : a < 3 ^ n := Nat.lt_trans hab hb
  have hc : c < 3 ^ n := Nat.lt_trans hcd hd
  let p := f3Third n a b
  have hp_lt : p < 3 ^ n := f3Third_lt n a b
  have hp_nea : p ≠ a := f3Third_ne_left ha hb (by omega)
  have hp_neb : p ≠ b := f3Third_ne_right ha hb (by omega)
  -- Helper: compute the sorted triple `(x0, y0, z0)` of `{a, b, p}` in the 3 ordering cases!
  have hrun : ∀ x0 y0 z0 : Nat, x0 < y0 → y0 < z0 → z0 < 3 ^ n →
      f3Third n x0 y0 = z0 →
      (∀ x y z, x < y → y < z → z < 3 ^ n → f3Third n x y = z →
        ((a = x ∧ b = y) ∨ (a = x ∧ b = z) ∨ (a = y ∧ b = z)) → x = x0 ∧ y = y0 ∧ z = z0) →
      sumTriples (3 ^ n) (fun x y z => if f3Third n x y = z then lineEntry x y z (.two a b) (.two c d) else 0) =
      lineEntry x0 y0 z0 (.two a b) (.two c d) := by
    intro x0 y0 z0 hxy hyz hz hL0 huniq
    have hcongr : ∀ x y z, x < y → y < z → z < 3 ^ n →
        (if f3Third n x y = z then lineEntry x y z (.two a b) (.two c d) else 0) =
        (if x = x0 ∧ y = y0 ∧ z = z0 then lineEntry x y z (.two a b) (.two c d) else 0) := by
      intro x y z h1 h2 h3
      by_cases heq : x = x0 ∧ y = y0 ∧ z = z0
      · rcases heq with ⟨rfl, rfl, rfl⟩; simp [hL0]
      · rw [ite_eq_right heq]
        by_cases hL : f3Third n x y = z
        · rw [ite_eq_left hL]
          have hnot : ¬ ((a = x ∧ b = y) ∨ (a = x ∧ b = z) ∨ (a = y ∧ b = z)) :=
            fun hm => heq (huniq x y z h1 h2 h3 hL hm)
          have h1f : ¬ (a = x ∧ b = y) := fun h => hnot (Or.inl h)
          have h2f : ¬ (a = x ∧ b = z) := fun h => hnot (Or.inr (Or.inl h))
          have h3f : ¬ (a = y ∧ b = z) := fun h => hnot (Or.inr (Or.inr h))
          simp [lineEntry, wCapLine1, wCapLine2, wCapLine3, bInt_neg h1f, bInt_neg h2f, bInt_neg h3f]
        · rw [ite_eq_right hL]
    rw [sumTriples_congr hcongr, sumTriples_single hxy hyz hz]
  -- Case split on where `p` sits relative to `a < b`: `p < a`, `a < p < b`, or `b < p`!
  by_cases hpa : p < a
  · have hL0 : f3Third n p a = b := by
      have hp' : f3Third n a b = p := rfl
      rw [f3Third_comm n p a]; exact (f3Third_rot1 ha hb hp_lt).mp hp'
    have huniq : ∀ x y z, x < y → y < z → z < 3 ^ n → f3Third n x y = z →
        ((a = x ∧ b = y) ∨ (a = x ∧ b = z) ∨ (a = y ∧ b = z)) → x = p ∧ y = a ∧ z = b := by
      intro x y z h1 h2 h3 hL hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : z = p := hL.symm; omega
      · have : y = p := ((f3Third_rot1 ha (Nat.lt_trans h2 h3) hb).mp hL).symm; omega
      · have : x = p := ((f3Third_rot2 (Nat.lt_trans h1 (Nat.lt_trans h2 h3)) ha hb).mp hL).symm
        exact ⟨this, rfl, rfl⟩
    rw [hrun p a b hpa hab hb hL0 huniq]
    unfold lineEntry wCapLine1 wCapLine2 wCapLine3; dsimp only
    rw [bInt_neg (show ¬ (a = p ∧ b = a) by omega),
        bInt_neg (show ¬ (a = p ∧ b = b) by omega),
        bInt_pos (show a = a ∧ b = b by exact ⟨rfl, rfl⟩)]
    have hsimp : ∀ x y z : Int, (0 - 0) * (x - y) + (0 - 1) * (x - z) + (0 - 1) * (y - z) = 2 * z - x - y := by omega
    rw [hsimp]
    by_cases hsame : a = c ∧ b = d
    · rcases hsame with ⟨rfl, rfl⟩
      rw [bInt_pos (show a = a ∧ b = b by exact ⟨rfl, rfl⟩),
          bInt_neg (by omega : ¬ (a = p ∧ b = a)),
          bInt_neg (by omega : ¬ (a = p ∧ b = b)),
          ite_eq_left ⟨rfl, rfl⟩]
      rfl
    · rw [ite_eq_right hsame, bInt_neg (fun h : c = a ∧ d = b => hsame ⟨h.1.symm, h.2.symm⟩)]
      by_cases hda : a = d ∧ p = c
      · rcases hda with ⟨h1, h2⟩
        rw [bInt_pos (show c = p ∧ d = a by exact ⟨h2.symm, h1.symm⟩),
            bInt_neg (by omega : ¬ (c = p ∧ d = b)),
            ite_eq_left (Or.inr (Or.inl ⟨h1, h2⟩))]
        rfl
      · by_cases hdb : b = d ∧ p = c
        · rcases hdb with ⟨h1, h2⟩
          rw [bInt_neg (by omega : ¬ (c = p ∧ d = a)),
              bInt_pos (show c = p ∧ d = b by exact ⟨h2.symm, h1.symm⟩),
              ite_eq_left (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))]
          rfl
        · rw [bInt_neg (fun h : c = p ∧ d = a => hda ⟨h.2.symm, h.1.symm⟩),
              bInt_neg (fun h : c = p ∧ d = b => hdb ⟨h.2.symm, h.1.symm⟩)]
          have hno : ¬ ((a = c ∧ f3Third n a b = d) ∨ (a = d ∧ f3Third n a b = c) ∨
                        (b = c ∧ f3Third n a b = d) ∨ (b = d ∧ f3Third n a b = c)) := by
            intro hor; rcases hor with h | h | h | h
            · omega
            · exact hda h
            · omega
            · exact hdb h
          rw [ite_eq_right hno]; rfl
  · by_cases hpb : p < b
    · have hap : a < p := by omega
      have hL0 : f3Third n a p = b := (f3Third_rot1 ha hb hp_lt).mp rfl
      have huniq : ∀ x y z, x < y → y < z → z < 3 ^ n → f3Third n x y = z →
          ((a = x ∧ b = y) ∨ (a = x ∧ b = z) ∨ (a = y ∧ b = z)) → x = a ∧ y = p ∧ z = b := by
        intro x y z h1 h2 h3 hL hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have : z = p := hL.symm; omega
        · have : y = p := ((f3Third_rot1 ha (Nat.lt_trans h2 h3) hb).mp hL).symm
          exact ⟨rfl, this, rfl⟩
        · have : x = p := ((f3Third_rot2 (Nat.lt_trans h1 (Nat.lt_trans h2 h3)) ha hb).mp hL).symm; omega
      rw [hrun a p b hap hpb hb hL0 huniq]
      unfold lineEntry wCapLine1 wCapLine2 wCapLine3; dsimp only
      rw [bInt_neg (show ¬ (a = a ∧ b = p) by omega),
          bInt_pos (show a = a ∧ b = b by exact ⟨rfl, rfl⟩),
          bInt_neg (show ¬ (a = p ∧ b = b) by omega)]
      have hsimp : ∀ x y z : Int, (0 - 1) * (x - y) + (0 - 0) * (x - z) + (1 - 0) * (y - z) = 2 * y - x - z := by omega
      rw [hsimp]
      by_cases hsame : a = c ∧ b = d
      · rcases hsame with ⟨rfl, rfl⟩
        rw [bInt_pos (show a = a ∧ b = b by exact ⟨rfl, rfl⟩),
            bInt_neg (by omega : ¬ (a = a ∧ b = p)),
            bInt_neg (by omega : ¬ (a = p ∧ b = b)),
            ite_eq_left ⟨rfl, rfl⟩]
        rfl
      · rw [ite_eq_right hsame, bInt_neg (fun h : c = a ∧ d = b => hsame ⟨h.1.symm, h.2.symm⟩)]
        by_cases hac : a = c ∧ p = d
        · rcases hac with ⟨h1, h2⟩
          rw [bInt_pos (show c = a ∧ d = p by exact ⟨h1.symm, h2.symm⟩),
              bInt_neg (by omega : ¬ (c = p ∧ d = b)),
              ite_eq_left (Or.inl ⟨h1, h2⟩)]
          rfl
        · by_cases hdb : b = d ∧ p = c
          · rcases hdb with ⟨h1, h2⟩
            rw [bInt_neg (by omega : ¬ (c = a ∧ d = p)),
                bInt_pos (show c = p ∧ d = b by exact ⟨h2.symm, h1.symm⟩),
                ite_eq_left (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))]
            rfl
          · rw [bInt_neg (fun h : c = a ∧ d = p => hac ⟨h.1.symm, h.2.symm⟩),
                bInt_neg (fun h : c = p ∧ d = b => hdb ⟨h.2.symm, h.1.symm⟩)]
            have hno : ¬ ((a = c ∧ f3Third n a b = d) ∨ (a = d ∧ f3Third n a b = c) ∨
                          (b = c ∧ f3Third n a b = d) ∨ (b = d ∧ f3Third n a b = c)) := by
              intro hor; rcases hor with h | h | h | h
              · exact hac h
              · omega
              · omega
              · exact hdb h
            rw [ite_eq_right hno]; rfl
    · have hbp : b < p := by omega
      have hL0 : f3Third n a b = p := rfl
      have huniq : ∀ x y z, x < y → y < z → z < 3 ^ n → f3Third n x y = z →
          ((a = x ∧ b = y) ∨ (a = x ∧ b = z) ∨ (a = y ∧ b = z)) → x = a ∧ y = b ∧ z = p := by
        intro x y z h1 h2 h3 hL hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl, hL.symm⟩
        · have : y = p := ((f3Third_rot1 ha (Nat.lt_trans h2 h3) hb).mp hL).symm; omega
        · have : x = p := ((f3Third_rot2 (Nat.lt_trans h1 (Nat.lt_trans h2 h3)) ha hb).mp hL).symm; omega
      rw [hrun a b p hab hbp hp_lt hL0 huniq]
      unfold lineEntry wCapLine1 wCapLine2 wCapLine3; dsimp only
      rw [bInt_pos (show a = a ∧ b = b by exact ⟨rfl, rfl⟩),
          bInt_neg (show ¬ (a = a ∧ b = p) by omega),
          bInt_neg (show ¬ (a = b ∧ b = p) by omega)]
      have hsimp : ∀ x y z : Int, (1 - 0) * (x - y) + (1 - 0) * (x - z) + (0 - 0) * (y - z) = 2 * x - y - z := by omega
      rw [hsimp]
      by_cases hsame : a = c ∧ b = d
      · rcases hsame with ⟨rfl, rfl⟩
        rw [bInt_pos (show a = a ∧ b = b by exact ⟨rfl, rfl⟩),
            bInt_neg (by omega : ¬ (a = a ∧ b = p)),
            bInt_neg (by omega : ¬ (a = b ∧ b = p)),
            ite_eq_left ⟨rfl, rfl⟩]
        rfl
      · rw [ite_eq_right hsame, bInt_neg (fun h : c = a ∧ d = b => hsame ⟨h.1.symm, h.2.symm⟩)]
        by_cases hac : a = c ∧ p = d
        · rcases hac with ⟨h1, h2⟩
          rw [bInt_pos (show c = a ∧ d = p by exact ⟨h1.symm, h2.symm⟩),
              bInt_neg (by omega : ¬ (c = b ∧ d = p)),
              ite_eq_left (Or.inl ⟨h1, h2⟩)]
          rfl
        · by_cases hbc : b = c ∧ p = d
          · rcases hbc with ⟨h1, h2⟩
            rw [bInt_neg (by omega : ¬ (c = a ∧ d = p)),
                bInt_pos (show c = b ∧ d = p by exact ⟨h1.symm, h2.symm⟩),
                ite_eq_left (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))]
            rfl
          · rw [bInt_neg (fun h : c = a ∧ d = p => hac ⟨h.1.symm, h.2.symm⟩),
                bInt_neg (fun h : c = b ∧ d = p => hbc ⟨h.1.symm, h.2.symm⟩)]
            have hno : ¬ ((a = c ∧ f3Third n a b = d) ∨ (a = d ∧ f3Third n a b = c) ∨
                          (b = c ∧ f3Third n a b = d) ∨ (b = d ∧ f3Third n a b = c)) := by
              intro hor; rcases hor with h | h | h | h
              · exact hac h
              · omega
              · exact hbc h
              · omega
            rw [ite_eq_right hno]; rfl

/-- Closed-form pair-pair entry of `qCapMat n (.two a b) (.two c d)`. -/
private theorem qCapMat_two_two_eval {n a b c d : Nat}
    (hab : a < b) (hb : b < 3 ^ n) (hcd : c < d) (hd : d < 3 ^ n) :
    qCapMat n (.two a b) (.two c d) =
      2
      + 4 * (bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d))
      - 2 * (bInt (a = f3Third n c d) + bInt (b = f3Third n c d) +
             bInt (f3Third n a b = c) + bInt (f3Third n a b = d))
      + bInt (f3Third n a b = f3Third n c d)
      + bInt (f3Sub n b a = f3Sub n d c ∨ f3Sub n a b = f3Sub n d c)
      + 3 * (if a = c ∧ b = d then 2
             else if (a = c ∧ f3Third n a b = d) ∨ (a = d ∧ f3Third n a b = c) ∨
                     (b = c ∧ f3Third n a b = d) ∨ (b = d ∧ f3Third n a b = c) then -1
             else 0) := by
  have ha : a < 3 ^ n := Nat.lt_trans hab hb
  have hc : c < 3 ^ n := Nat.lt_trans hcd hd
  have h1 : sumRange (3 ^ n) (fun z => wCap1 n z (.two a b) * wCap1 n z (.two c d)) =
      4 * (bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d))
      - 2 * (bInt (a = f3Third n c d) + bInt (b = f3Third n c d) +
             bInt (f3Third n a b = c) + bInt (f3Third n a b = d))
      + bInt (f3Third n a b = f3Third n c d) := by
    have hcongr : ∀ z, z < 3 ^ n →
        wCap1 n z (.two a b) * wCap1 n z (.two c d) =
        4 * (bInt (z = a) * bInt (z = c)) +
        4 * (bInt (z = a) * bInt (z = d)) +
        4 * (bInt (z = b) * bInt (z = c)) +
        4 * (bInt (z = b) * bInt (z = d)) -
        2 * (bInt (z = a) * bInt (z = f3Third n c d)) -
        2 * (bInt (z = b) * bInt (z = f3Third n c d)) -
        2 * (bInt (z = f3Third n a b) * bInt (z = c)) -
        2 * (bInt (z = f3Third n a b) * bInt (z = d)) +
        (bInt (z = f3Third n a b) * bInt (z = f3Third n c d)) := by
      intro z _; unfold wCap1
      simp only [bInt_iff (show (a = z) ↔ (z = a) by exact eq_comm),
                 bInt_iff (show (b = z) ↔ (z = b) by exact eq_comm),
                 bInt_iff (show (c = z) ↔ (z = c) by exact eq_comm),
                 bInt_iff (show (d = z) ↔ (z = d) by exact eq_comm),
                 bInt_iff (show (f3Third n a b = z) ↔ (z = f3Third n a b) by exact eq_comm),
                 bInt_iff (show (f3Third n c d = z) ↔ (z = f3Third n c d) by exact eq_comm)]
      generalize bInt (z = a) = p1; generalize bInt (z = b) = p2; generalize bInt (z = f3Third n a b) = p3
      generalize bInt (z = c) = q1; generalize bInt (z = d) = q2; generalize bInt (z = f3Third n c d) = q3
      have h22 : ∀ x y : Int, (2 * x) * (2 * y) = 4 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (2 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      have h2r : ∀ x y : Int, (2 * x) * y = 2 * (x * y) := fun x y => Int.mul_assoc 2 x y
      have h2l : ∀ x y : Int, x * (2 * y) = 2 * (x * y) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc, Int.mul_comm y x]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 2 p1 p2, Int.mul_add 2 q1 q2]
      repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
      rw [h22, h22, h22, h22, h2r, h2r, h2l, h2l]
      omega
    rw [sumRange_congr hcongr,
        sumRange_add_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_pair_eq (3 ^ n) a c ha,
        sumRange_bInt_pair_eq (3 ^ n) a d ha,
        sumRange_bInt_pair_eq (3 ^ n) b c hb,
        sumRange_bInt_pair_eq (3 ^ n) b d hb,
        sumRange_bInt_pair_eq (3 ^ n) a (f3Third n c d) ha,
        sumRange_bInt_pair_eq (3 ^ n) b (f3Third n c d) hb,
        sumRange_bInt_pair_eq (3 ^ n) (f3Third n a b) c (f3Third_lt n a b),
        sumRange_bInt_pair_eq (3 ^ n) (f3Third n a b) d (f3Third_lt n a b),
        sumRange_bInt_pair_eq (3 ^ n) (f3Third n a b) (f3Third n c d) (f3Third_lt n a b)]
    omega
  unfold qCapMat; dsimp only
  rw [h1, sumRange_wCapDiff hab hb hcd hd, sumTriples_lineEntry hab hb hcd hd]
  simp only [wCap0]
  omega

/-- Helper: for four pairwise distinct elements `a, b, c, d < 3^n` with `a < b` and `c < d`,
    if `{a, b, c, d}` contains NO affine line, then `qCapMat` equals `2 + isPara` (symmetric in `{a,b,c,d}`!). -/
private theorem qCapMat_disjoint_eq {n a b c d : Nat}
    (hab : a < b) (hb : b < 3 ^ n) (hcd : c < d) (hd : d < 3 ^ n)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    qCapMat n (.two a b) (.two c d) =
      if f3Third n a b = c ∨ f3Third n a b = d ∨ f3Third n c d = a ∨ f3Third n c d = b then 0
      else 2 + bInt (f3Add n a b = f3Add n c d ∨ f3Add n a c = f3Add n b d ∨ f3Add n a d = f3Add n b c) := by
  have ha : a < 3 ^ n := Nat.lt_trans hab hb
  have hc : c < 3 ^ n := Nat.lt_trans hcd hd
  rw [qCapMat_two_two_eval hab hb hcd hd]
  rw [bInt_neg hac, bInt_neg had, bInt_neg hbc, bInt_neg hbd]
  have hsameF : ¬ (a = c ∧ b = d) := fun h => hac h.1
  have hlineF : ¬ ((a = c ∧ f3Third n a b = d) ∨ (a = d ∧ f3Third n a b = c) ∨
                   (b = c ∧ f3Third n a b = d) ∨ (b = d ∧ f3Third n a b = c)) := by
    rintro (h | h | h | h)
    · exact hac h.1
    · exact had h.1
    · exact hbc h.1
    · exact hbd h.1
  rw [ite_eq_right hsameF, ite_eq_right hlineF]
  -- Simplify `f3Sub` and `f3Third` equality terms in terms of `f3Add`:
  have hT_eq : bInt (f3Third n a b = f3Third n c d) = bInt (f3Add n a b = f3Add n c d) :=
    bInt_iff (f3Add_eq_add_iff_third ha hb hc hd).symm
  have hD_eq : bInt (f3Sub n b a = f3Sub n d c ∨ f3Sub n a b = f3Sub n d c) =
               bInt (f3Add n b c = f3Add n a d ∨ f3Add n a c = f3Add n b d) := by
    apply bInt_iff
    rw [f3Sub_eq_iff_add ha hb hc hd, f3Sub_eq_iff_add hb ha hc hd, f3Add_comm n b d]
  rw [hT_eq, hD_eq]
  -- Check if ANY of the 4 line conditions holds!
  by_cases hL : f3Third n a b = c ∨ f3Third n a b = d ∨ f3Third n c d = a ∨ f3Third n c d = b
  · rw [ite_eq_left hL]
    -- Key `F_3^n` miracle: if `{a,b,c,d}` has 4 distinct points and contains a line,
    -- it contains EXACTLY ONE line (so `cross = 1`), and ZERO sum/diff matches (`T_eq = 0`, `D_eq = 0`)!
    -- Wait: check ALL 4 line cases!
    -- Case 1: `f3Third n a b = c` (so `a + b + c = 0`, and `d ∉ {a, b, c}`).
    --   * Can `f3Third n a b = d`? No, `c ≠ d`!
    --   * Can `f3Third n c d = a`? Then `a + c + d = 0 = a + b + c => d = b` (contradicts `b ≠ d`)!
    --   * Can `f3Third n c d = b`? Then `b + c + d = 0 = a + b + c => d = a` (contradicts `a ≠ d`)!
    --   * Can `a + b = c + d`? Since `a + b = -c`, `-c = c + d => d = c` (contradicts `c ≠ d`)!
    --   * Can `b + c = a + d`? Since `b + c = -a`, `-a = a + d => d = a` (contradicts `a ≠ d`)!
    --   * Can `a + c = b + d`? Since `a + c = -b`, `-b = b + d => d = b` (contradicts `b ≠ d`)!
    -- IDENTICAL IN ALL 4 CASES!!
    have hcase : ∀ u v w t : Nat, u < 3 ^ n → v < 3 ^ n → w < 3 ^ n → t < 3 ^ n →
        u ≠ t → v ≠ t → w ≠ t → f3Third n u v = w →
        f3Add n u v ≠ f3Add n w t ∧ f3Add n v w ≠ f3Add n u t ∧ f3Add n u w ≠ f3Add n v t := by
      intro u v w t hu hv hw ht hut hvt hwt hLw
      have hsum := (f3Third_eq_iff hu hv hw).mp hLw
      have h1 : f3Add n u v ≠ f3Add n w t := by
        intro heq
        have : f3Add n (f3Add n w t) w = 0 := by rw [← heq]; exact hsum
        rw [f3Add_comm n w t, f3Add_assoc, f3Add_self_eq_neg] at this
        exact hwt ((f3Sub_eq_zero_iff ht hw).mp this).symm
      have h2 : f3Add n v w ≠ f3Add n u t := by
        intro heq
        have hsum2 : f3Add n (f3Add n v w) u = 0 := by
          rw [f3Add_comm n (f3Add n v w) u, ← f3Add_assoc]; exact hsum
        rw [heq, f3Add_comm n u t, f3Add_assoc, f3Add_self_eq_neg] at hsum2
        exact hut ((f3Sub_eq_zero_iff ht hu).mp hsum2).symm
      have h3 : f3Add n u w ≠ f3Add n v t := by
        intro heq
        have hsum3 : f3Add n (f3Add n u w) v = 0 := by
          rw [f3Add_assoc, f3Add_comm n w v, ← f3Add_assoc]; exact hsum
        rw [heq, f3Add_comm n v t, f3Add_assoc, f3Add_self_eq_neg] at hsum3
        exact hvt ((f3Sub_eq_zero_iff ht hv).mp hsum3).symm
      exact ⟨h1, h2, h3⟩
    rcases hL with hLc | hLd | hLa | hLb
    · have ⟨n1, n2, n3⟩ := hcase a b c d ha hb hc hd had hbd (by omega) hLc
      have n_d : f3Third n a b ≠ d := by rw [hLc]; omega
      have n_ca : a ≠ f3Third n c d := fun h => hbd (by
        have s1 := (f3Third_eq_iff ha hb hc).mp hLc
        have s2 := (f3Third_eq_iff hc hd ha).mp h.symm
        have s1' : f3Add n b (f3Add n a c) = 0 := by
          have : f3Add n b (f3Add n a c) = f3Add n (f3Add n a b) c := by ac_rfl
          rw [this]; exact s1
        have s2' : f3Add n d (f3Add n a c) = 0 := by
          have : f3Add n d (f3Add n a c) = f3Add n (f3Add n c d) a := by ac_rfl
          rw [this]; exact s2
        exact f3Add_cancel_right hb hd (s1'.trans s2'.symm))
      have n_cb : b ≠ f3Third n c d := fun h => had (by
        have s1 := (f3Third_eq_iff ha hb hc).mp hLc
        have s2 := (f3Third_eq_iff hc hd hb).mp h.symm
        have s1' : f3Add n a (f3Add n b c) = 0 := by
          have : f3Add n a (f3Add n b c) = f3Add n (f3Add n a b) c := by ac_rfl
          rw [this]; exact s1
        have s2' : f3Add n d (f3Add n b c) = 0 := by
          have : f3Add n d (f3Add n b c) = f3Add n (f3Add n c d) b := by ac_rfl
          rw [this]; exact s2
        exact f3Add_cancel_right ha hd (s1'.trans s2'.symm))
      rw [bInt_pos hLc, bInt_neg n_d, bInt_neg n_ca, bInt_neg n_cb,
          bInt_neg n1, bInt_neg (fun hor => by rcases hor with h | h; exact n2 h; exact n3 h)]
      omega
    · have ⟨n1, n2, n3⟩ := hcase a b d c ha hb hd hc hac hbc (by omega) hLd
      have n_c : f3Third n a b ≠ c := by rw [hLd]; omega
      have n_ca : a ≠ f3Third n c d := fun h => hbc (by
        have s1 := (f3Third_eq_iff ha hb hd).mp hLd
        have s2 := (f3Third_eq_iff hc hd ha).mp h.symm
        have s1' : f3Add n b (f3Add n a d) = 0 := by
          have : f3Add n b (f3Add n a d) = f3Add n (f3Add n a b) d := by ac_rfl
          rw [this]; exact s1
        have s2' : f3Add n c (f3Add n a d) = 0 := by
          have : f3Add n c (f3Add n a d) = f3Add n (f3Add n c d) a := by ac_rfl
          rw [this]; exact s2
        exact f3Add_cancel_right hb hc (s1'.trans s2'.symm))
      have n_cb : b ≠ f3Third n c d := fun h => hac (by
        have s1 := (f3Third_eq_iff ha hb hd).mp hLd
        have s2 := (f3Third_eq_iff hc hd hb).mp h.symm
        have s1' : f3Add n a (f3Add n b d) = 0 := by
          have : f3Add n a (f3Add n b d) = f3Add n (f3Add n a b) d := by ac_rfl
          rw [this]; exact s1
        have s2' : f3Add n c (f3Add n b d) = 0 := by
          have : f3Add n c (f3Add n b d) = f3Add n (f3Add n c d) b := by ac_rfl
          rw [this]; exact s2
        exact f3Add_cancel_right ha hc (s1'.trans s2'.symm))
      have n1' : f3Add n a b ≠ f3Add n c d := fun h => n1 (by rw [f3Add_comm n d c]; exact h)
      have n2' : f3Add n b c ≠ f3Add n a d := fun h => n3 h.symm
      have n3' : f3Add n a c ≠ f3Add n b d := fun h => n2 h.symm
      rw [bInt_neg n_c, bInt_pos hLd, bInt_neg n_ca, bInt_neg n_cb,
          bInt_neg n1', bInt_neg (fun hor => by rcases hor with h | h; exact n2' h; exact n3' h)]
      omega
    · have ⟨n1, n2, n3⟩ := hcase c d a b hc hd ha hb hbc.symm hbd.symm (by omega) hLa
      have n_b : b ≠ f3Third n c d := fun h => by rw [hLa] at h; omega
      have n_ac : f3Third n a b ≠ c := fun h => hbd (by
        have s1 := (f3Third_eq_iff hc hd ha).mp hLa
        have s2 := (f3Third_eq_iff ha hb hc).mp h
        have s1' : f3Add n d (f3Add n a c) = 0 := by
          have : f3Add n d (f3Add n a c) = f3Add n (f3Add n c d) a := by ac_rfl
          rw [this]; exact s1
        have s2' : f3Add n b (f3Add n a c) = 0 := by
          have : f3Add n b (f3Add n a c) = f3Add n (f3Add n a b) c := by ac_rfl
          rw [this]; exact s2
        exact f3Add_cancel_right hb hd (s2'.trans s1'.symm))
      have n_ad : f3Third n a b ≠ d := fun h => hbc (by
        have s1 := (f3Third_eq_iff hc hd ha).mp hLa
        have s2 := (f3Third_eq_iff ha hb hd).mp h
        have s1' : f3Add n c (f3Add n a d) = 0 := by
          have : f3Add n c (f3Add n a d) = f3Add n (f3Add n c d) a := by ac_rfl
          rw [this]; exact s1
        have s2' : f3Add n b (f3Add n a d) = 0 := by
          have : f3Add n b (f3Add n a d) = f3Add n (f3Add n a b) d := by ac_rfl
          rw [this]; exact s2
        exact f3Add_cancel_right hb hc (s2'.trans s1'.symm))
      have n1' : f3Add n a b ≠ f3Add n c d := fun h => n1 h.symm
      have n2' : f3Add n b c ≠ f3Add n a d := fun h => n2 (by rw [f3Add_comm n d a, f3Add_comm n c b]; exact h.symm)
      have n3' : f3Add n a c ≠ f3Add n b d := fun h => n3 (by rw [f3Add_comm n c a, f3Add_comm n d b]; exact h)
      rw [bInt_neg n_ac, bInt_neg n_ad, bInt_pos hLa.symm, bInt_neg n_b,
          bInt_neg n1', bInt_neg (fun hor => by rcases hor with h | h; exact n2' h; exact n3' h)]
      omega
    · have ⟨n1, n2, n3⟩ := hcase c d b a hc hd hb ha hac.symm had.symm (by omega) hLb
      have n_a : a ≠ f3Third n c d := fun h => by rw [hLb] at h; omega
      have n_ac : f3Third n a b ≠ c := fun h => had (by
        have s1 := (f3Third_eq_iff hc hd hb).mp hLb
        have s2 := (f3Third_eq_iff ha hb hc).mp h
        have s1' : f3Add n d (f3Add n b c) = 0 := by
          have : f3Add n d (f3Add n b c) = f3Add n (f3Add n c d) b := by ac_rfl
          rw [this]; exact s1
        have s2' : f3Add n a (f3Add n b c) = 0 := by
          have : f3Add n a (f3Add n b c) = f3Add n (f3Add n a b) c := by ac_rfl
          rw [this]; exact s2
        exact f3Add_cancel_right ha hd (s2'.trans s1'.symm))
      have n_ad : f3Third n a b ≠ d := fun h => hac (by
        have s1 := (f3Third_eq_iff hc hd hb).mp hLb
        have s2 := (f3Third_eq_iff ha hb hd).mp h
        have s1' : f3Add n c (f3Add n b d) = 0 := by
          have : f3Add n c (f3Add n b d) = f3Add n (f3Add n c d) b := by ac_rfl
          rw [this]; exact s1
        have s2' : f3Add n a (f3Add n b d) = 0 := by
          have : f3Add n a (f3Add n b d) = f3Add n (f3Add n a b) d := by ac_rfl
          rw [this]; exact s2
        exact f3Add_cancel_right ha hc (s2'.trans s1'.symm))
      have n1' : f3Add n a b ≠ f3Add n c d := fun h => n1 (by rw [f3Add_comm n b a]; exact h.symm)
      have n2' : f3Add n b c ≠ f3Add n a d := fun h => n3 (by rw [f3Add_comm n c b, f3Add_comm n d a]; exact h)
      have n3' : f3Add n a c ≠ f3Add n b d := fun h => n2 (by rw [f3Add_comm n d b, f3Add_comm n c a]; exact h.symm)
      rw [bInt_neg n_ac, bInt_neg n_ad, bInt_neg n_a, bInt_pos hLb.symm,
          bInt_neg n1', bInt_neg (fun hor => by rcases hor with h | h; exact n2' h; exact n3' h)]
      omega
  · -- NO line in `{a, b, c, d}`! All 4 cross terms vanish, and `T_eq` and `D_eq` cannot BOTH be 1!
    rw [ite_eq_right hL]
    have n_ac : f3Third n a b ≠ c := fun h => hL (Or.inl h)
    have n_ad : f3Third n a b ≠ d := fun h => hL (Or.inr (Or.inl h))
    have n_ca : a ≠ f3Third n c d := fun h => hL (Or.inr (Or.inr (Or.inl h.symm)))
    have n_cb : b ≠ f3Third n c d := fun h => hL (Or.inr (Or.inr (Or.inr h.symm)))
    rw [bInt_neg n_ac, bInt_neg n_ad, bInt_neg n_ca, bInt_neg n_cb]
    -- Show `bInt (a+b=c+d) + bInt (b+c=a+d ∨ a+c=b+d) = bInt (a+b=c+d ∨ a+c=b+d ∨ a+d=b+c)`!
    by_cases hp1 : f3Add n a b = f3Add n c d
    · have np2 : ¬ (f3Add n b c = f3Add n a d ∨ f3Add n a c = f3Add n b d) := by
        rintro (h | h)
        · have hp1' : f3Add n a b = f3Add n d c := by rw [f3Add_comm n d c]; exact hp1
          have h' : f3Add n a d = f3Add n b c := h.symm
          exact f3_no_two_para hb hd hbd hp1' h'
        · exact f3_no_two_para hb hc hbc hp1 h
      rw [bInt_pos hp1, bInt_neg np2, bInt_pos (Or.inl hp1)]; omega
    · rw [bInt_neg hp1]
      have hiff : (f3Add n b c = f3Add n a d ∨ f3Add n a c = f3Add n b d) ↔
                  (f3Add n a b = f3Add n c d ∨ f3Add n a c = f3Add n b d ∨ f3Add n a d = f3Add n b c) := by
        constructor
        · rintro (h | h)
          · exact Or.inr (Or.inr h.symm)
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact absurd h hp1
          · exact Or.inr h
          · exact Or.inl h.symm
      rw [bInt_iff hiff]; omega

/-- Helper: symmetry of line-presence and parallelogram indicator under sorting any 4 distinct elements. -/
private theorem hasLine_perm4 {n a b c d : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n) (hd : d < 3 ^ n) :
    ((f3Third n a b == c) || (f3Third n a b == d) || (f3Third n a c == d) || (f3Third n b c == d)) = true ↔
    (f3Third n a b = c ∨ f3Third n a b = d ∨ f3Third n c d = a ∨ f3Third n c d = b) := by
  simp only [Bool.or_eq_true, beq_iff_eq]
  rw [f3Third_rot2 ha hc hd, f3Third_rot2 hb hc hd]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Exact identity `qCapMat n (.two a b) (.two c d) = muCap n (unionRow2 (.two a b) (.two c d))`
    for ALL valid pairs `(a, b)` and `(c, d)`! -/
theorem qCapMat_two_two {n a b c d : Nat}
    (hab : a < b) (hb : b < 3 ^ n) (hcd : c < d) (hd : d < 3 ^ n) :
    qCapMat n (.two a b) (.two c d) = muCap n (unionRow2 (.two a b) (.two c d)) := by
  have ha : a < 3 ^ n := Nat.lt_trans hab hb
  have hc : c < 3 ^ n := Nat.lt_trans hcd hd
  -- Split by overlaps between `{a, b}` and `{c, d}`!
  by_cases hsame : a = c ∧ b = d
  · rcases hsame with ⟨rfl, rfl⟩
    rw [qCapMat_two_two_eval hab hb hab hb]
    have hd1 : f3Sub n b a = f3Sub n b a := rfl
    rw [bInt_pos rfl, bInt_neg (by omega : a ≠ b), bInt_neg (by omega : b ≠ a), bInt_pos rfl,
        bInt_neg (f3Third_ne_left ha hb (by omega)).symm,
        bInt_neg (f3Third_ne_right ha hb (by omega)).symm,
        bInt_neg (f3Third_ne_left ha hb (by omega)),
        bInt_neg (f3Third_ne_right ha hb (by omega)),
        bInt_pos rfl, bInt_pos (Or.inl hd1), ite_eq_left ⟨rfl, rfl⟩]
    have hu : unionRow2 (.two a b) (.two a b) = .s2 a b := by
      simp [unionRow2, Supp4.ofRow2, Supp4.insert, Nat.lt_irrefl, show ¬ b < a by omega, show b ≠ a by omega]
    rw [hu]; rfl
  · by_cases hac : a = c
    · -- Share `a = c`, `b ≠ d`! Union is 3-set `{a, min b d, max b d}`.
      subst hac
      have hbd : b ≠ d := fun h => hsame ⟨rfl, h⟩
      rw [qCapMat_two_two_eval hab hb hcd hd]
      have h1 : f3Third n a b ≠ f3Third n a d := fun h => hbd (by
        have := (f3Add_eq_add_iff_third ha hb ha hd).mpr h
        exact f3Add_cancel_left hb hd this)
      have h2 : f3Sub n b a ≠ f3Sub n d a := fun h => hbd (by
        have h' := (f3Sub_eq_iff_add ha hb ha hd).mp h
        rw [f3Add_comm n a d] at h'
        exact f3Add_cancel_right hb hd h')
      have h3 : f3Sub n a b = f3Sub n d a ↔ f3Third n a b = d := by
        rw [f3Sub_eq_iff_add hb ha ha hd, f3Add_self_eq_neg, f3Third_eq_iff ha hb hd]
        constructor
        · intro h
          have h' : f3Add n (f3Add n a b) d = f3Add n (f3Neg n a) a := by
            have h1' : f3Add n (f3Add n a b) d = f3Add n (f3Add n b d) a := by ac_rfl
            rw [h1', h]
          rw [f3Add_comm n (f3Neg n a) a, f3Add_neg_self] at h'; exact h'
        · intro h
          have h' : f3Add n (f3Add n b d) a = f3Add n (f3Neg n a) a := by
            rw [f3Add_comm n (f3Neg n a) a, f3Add_neg_self]
            have h1' : f3Add n (f3Add n b d) a = f3Add n (f3Add n a b) d := by ac_rfl
            rw [h1']; exact h
          exact (f3Add_cancel_right (f3Add_lt n b d) (f3Neg_lt n a) h').symm
      rw [bInt_pos rfl, bInt_neg (by omega : a ≠ d), bInt_neg (by omega : b ≠ a), bInt_neg hbd,
          bInt_neg (f3Third_ne_left ha hd (by omega)).symm,
          bInt_neg (f3Third_ne_left ha hb (by omega)),
          bInt_iff (show (b = f3Third n a d) ↔ (f3Third n a b = d) by
            rw [eq_comm]; exact (f3Third_rot1 ha hb hd).symm),
          bInt_neg h1,
          bInt_iff (show (f3Sub n b a = f3Sub n d a ∨ f3Sub n a b = f3Sub n d a) ↔ (f3Third n a b = d) by
            simp [h2, h3]),
          ite_eq_right hsame]
      have hline_iff : ((a = a ∧ f3Third n a b = d) ∨ (a = d ∧ f3Third n a b = a) ∨
                        (b = a ∧ f3Third n a b = d) ∨ (b = d ∧ f3Third n a b = a)) ↔ f3Third n a b = d := by
        constructor
        · rintro (h | h | h | h); exact h.2; omega; omega; omega
        · intro h; exact Or.inl ⟨rfl, h⟩
      rw [ite_congr (propext hline_iff) (fun _ => rfl) (fun _ => rfl)]
      by_cases hbd_lt : b < d
      · have hu : unionRow2 (.two a b) (.two a d) = .s3 a b d := by
          simp [unionRow2, Supp4.ofRow2, Supp4.insert, Nat.lt_irrefl, show ¬ d < a by omega,
                show ¬ d < b by omega, show d ≠ a by omega, show d ≠ b by omega]
        rw [hu]; dsimp only [muCap]
        by_cases hL : f3Third n a b = d
        · rw [bInt_pos hL, ite_eq_left hL, beq_iff_eq.mpr hL]; simp
        · rw [bInt_neg hL, ite_eq_right hL, beq_false_of_ne hL]; simp
      · have hdb_lt : d < b := by omega
        have hu : unionRow2 (.two a b) (.two a d) = .s3 a d b := by
          simp [unionRow2, Supp4.ofRow2, Supp4.insert, Nat.lt_irrefl, hdb_lt,
                show ¬ d < a by omega, show d ≠ a by omega]
        rw [hu]; dsimp only [muCap]
        by_cases hL : f3Third n a b = d
        · have hL' : f3Third n a d = b := (f3Third_rot1 ha hb hd).mp hL
          rw [bInt_pos hL, ite_eq_left hL, beq_iff_eq.mpr hL']; simp
        · have hL' : f3Third n a d ≠ b := fun h => hL ((f3Third_rot1 ha hd hb).mp h)
          rw [bInt_neg hL, ite_eq_right hL, beq_false_of_ne hL']; simp
    · by_cases had : a = d
      · -- Share `a = d`, so `c < a < b`! Union is 3-set `{c, a, b}`.
        subst had
        rw [qCapMat_two_two_eval hab hb hcd ha]
        have h1 : f3Third n a b ≠ f3Third n c a := fun h => by
          rw [f3Third_comm n c a] at h
          have := f3Add_cancel_left hb hc ((f3Add_eq_add_iff_third ha hb ha hc).mpr h); omega
        have h2 : f3Sub n b a = f3Sub n a c ↔ f3Third n a b = c := by
          rw [f3Sub_eq_iff_add ha hb hc ha, f3Add_self_eq_neg, f3Third_eq_iff ha hb hc]
          constructor
          · intro h
            have h' : f3Add n (f3Add n a b) c = f3Add n (f3Neg n a) a := by
              have h1' : f3Add n (f3Add n a b) c = f3Add n (f3Add n b c) a := by ac_rfl
              rw [h1', h]
            rw [f3Add_comm n (f3Neg n a) a, f3Add_neg_self] at h'; exact h'
          · intro h
            have h' : f3Add n (f3Add n b c) a = f3Add n (f3Neg n a) a := by
              rw [f3Add_comm n (f3Neg n a) a, f3Add_neg_self]
              have h1' : f3Add n (f3Add n b c) a = f3Add n (f3Add n a b) c := by ac_rfl
              rw [h1']; exact h
            exact f3Add_cancel_right (f3Add_lt n b c) (f3Neg_lt n a) h'
        have h3 : f3Sub n a b ≠ f3Sub n a c := fun h => by
          have h' := (f3Sub_eq_iff_add hb ha hc ha).mp h
          have h'' : f3Add n a c = f3Add n a b := by
            have l : f3Add n a c = f3Add n a c := rfl
            rw [f3Add_comm n b a] at h'; exact h'
          have := f3Add_cancel_left hc hb h''
          omega
        rw [bInt_neg hac, bInt_pos rfl, bInt_neg (by omega : b ≠ c), bInt_neg (by omega : b ≠ a),
            bInt_neg (f3Third_ne_right hc ha (by omega)).symm,
            bInt_neg (f3Third_ne_left ha hb (by omega)),
            bInt_iff (show (b = f3Third n c a) ↔ (f3Third n a b = c) by
              rw [f3Third_comm n c a, eq_comm]; exact (f3Third_rot1 ha hb hc).symm),
            bInt_neg h1,
            bInt_iff (show (f3Sub n b a = f3Sub n a c ∨ f3Sub n a b = f3Sub n a c) ↔ (f3Third n a b = c) by
              simp [h2, h3]),
            ite_eq_right hsame]
        have hline_iff : ((a = c ∧ f3Third n a b = a) ∨ (a = a ∧ f3Third n a b = c) ∨
                          (b = c ∧ f3Third n a b = a) ∨ (b = a ∧ f3Third n a b = c)) ↔ f3Third n a b = c := by
          constructor
          · rintro (h | h | h | h); omega; exact h.2; omega; omega
          · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
        rw [ite_congr (propext hline_iff) (fun _ => rfl) (fun _ => rfl)]
        have hu : unionRow2 (.two a b) (.two c a) = .s3 c a b := by
          simp [unionRow2, Supp4.ofRow2, Supp4.insert, Nat.lt_irrefl, hcd, show ¬ a < c by omega, show a ≠ c by omega]
        rw [hu]; dsimp only [muCap]
        by_cases hL : f3Third n a b = c
        · have hL' : f3Third n c a = b := by
            rw [f3Third_comm n c a]; exact (f3Third_rot1 ha hb hc).mp hL
          rw [bInt_pos hL, ite_eq_left hL, beq_iff_eq.mpr hL']; simp
        · have hL' : f3Third n c a ≠ b := fun h => hL (by
            rw [f3Third_comm n c a] at h; exact (f3Third_rot1 ha hc hb).mp h)
          rw [bInt_neg hL, ite_eq_right hL, beq_false_of_ne hL']; simp
      · by_cases hbc : b = c
        · -- Share `b = c`, so `a < b < d`! Use symmetry with the `had` case!
          subst hbc
          have hI' : Row2.valid (3 ^ n) (.two a b) := ⟨hab, hb⟩
          have hJ' : Row2.valid (3 ^ n) (.two b d) := ⟨hcd, hd⟩
          rw [qCapMat_symm, unionRow2_symm hI' hJ']
          -- Now first pair is `(b, d)`, second pair is `(a, b)` -> `first.1 = second.2` (`b = b`), same as `had`!
          rw [qCapMat_two_two_eval hcd hd hab hb]
          have h1 : f3Third n b d ≠ f3Third n a b := fun h => by
            rw [f3Third_comm n a b] at h
            have := f3Add_cancel_left hd ha ((f3Add_eq_add_iff_third hb hd hb ha).mpr h); omega
          have h2 : f3Sub n d b = f3Sub n b a ↔ f3Third n b d = a := by
            rw [f3Sub_eq_iff_add hb hd ha hb, f3Add_self_eq_neg, f3Third_eq_iff hb hd ha]
            constructor
            · intro h
              have h' : f3Add n (f3Add n b d) a = f3Add n (f3Neg n b) b := by
                have h1' : f3Add n (f3Add n b d) a = f3Add n (f3Add n d a) b := by ac_rfl
                rw [h1', h]
              rw [f3Add_comm n (f3Neg n b) b, f3Add_neg_self] at h'; exact h'
            · intro h
              have h' : f3Add n (f3Add n d a) b = f3Add n (f3Neg n b) b := by
                rw [f3Add_comm n (f3Neg n b) b, f3Add_neg_self]
                have h1' : f3Add n (f3Add n d a) b = f3Add n (f3Add n b d) a := by ac_rfl
                rw [h1']; exact h
              exact f3Add_cancel_right (f3Add_lt n d a) (f3Neg_lt n b) h'
          have h3 : f3Sub n b d ≠ f3Sub n b a := fun h => by
            have h' := (f3Sub_eq_iff_add hd hb ha hb).mp h
            have h'' : f3Add n b a = f3Add n b d := by rw [f3Add_comm n d b] at h'; exact h'
            have := f3Add_cancel_left ha hd h''
            omega
          have hsame' : ¬ (b = a ∧ d = b) := by omega
          rw [bInt_neg (by omega : b ≠ a), bInt_pos rfl, bInt_neg (by omega : d ≠ a), bInt_neg (by omega : d ≠ b),
              bInt_neg (f3Third_ne_right ha hb (by omega)).symm,
              bInt_neg (f3Third_ne_left hb hd (by omega)),
              bInt_iff (show (d = f3Third n a b) ↔ (f3Third n b d = a) by
                rw [f3Third_comm n a b, eq_comm]; exact (f3Third_rot1 hb hd ha).symm),
              bInt_neg h1,
              bInt_iff (show (f3Sub n d b = f3Sub n b a ∨ f3Sub n b d = f3Sub n b a) ↔ (f3Third n b d = a) by
                simp [h2, h3]),
              ite_eq_right hsame']
          have hline_iff : ((b = a ∧ f3Third n b d = b) ∨ (b = b ∧ f3Third n b d = a) ∨
                            (d = a ∧ f3Third n b d = b) ∨ (d = b ∧ f3Third n b d = a)) ↔ f3Third n b d = a := by
            constructor
            · rintro (h | h | h | h); omega; exact h.2; omega; omega
            · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
          rw [ite_congr (propext hline_iff) (fun _ => rfl) (fun _ => rfl)]
          have hu : unionRow2 (.two b d) (.two a b) = .s3 a b d := by
            simp [unionRow2, Supp4.ofRow2, Supp4.insert, Nat.lt_irrefl, hab, show ¬ b < a by omega, show b ≠ a by omega]
          rw [hu]; dsimp only [muCap]
          by_cases hL : f3Third n b d = a
          · have hL' : f3Third n a b = d := by
              rw [f3Third_comm n a b]; exact (f3Third_rot1 hb hd ha).mp hL
            rw [bInt_pos hL, ite_eq_left hL, beq_iff_eq.mpr hL']; simp
          · have hL' : f3Third n a b ≠ d := fun h => hL (by
              rw [f3Third_comm n a b] at h; exact (f3Third_rot1 hb ha hd).mp h)
            rw [bInt_neg hL, ite_eq_right hL, beq_false_of_ne hL']; simp
        · by_cases hbd : b = d
          · -- Share `b = d`, `a ≠ c`! Union is 3-set `{min a c, max a c, b}`.
            subst hbd
            rw [qCapMat_two_two_eval hab hb hcd hb]
            have h1 : f3Third n a b ≠ f3Third n c b := fun h => hac (by
              have := (f3Add_eq_add_iff_third ha hb hc hb).mpr h
              exact f3Add_cancel_right ha hc this)
            have h2 : f3Sub n b a ≠ f3Sub n b c := fun h => hac (by
              have := (f3Sub_eq_iff_add ha hb hc hb).mp h
              have := f3Add_cancel_left hc ha (by rw [f3Add_comm n a b] at this; exact this)
              exact this.symm)
            have h3 : f3Sub n a b = f3Sub n b c ↔ f3Third n a b = c := by
              rw [f3Sub_eq_iff_add hb ha hc hb, f3Add_self_eq_neg,
                  f3Third_eq_iff ha hb hc]
              constructor
              · intro h
                have h2' : f3Add n (f3Add n a b) c = f3Add n (f3Add n a c) b := by ac_rfl
                rw [h2', h, f3Add_comm, f3Add_neg_self]
              · intro h
                have h' : f3Add n (f3Add n a c) b = f3Add n (f3Neg n b) b := by
                  rw [f3Add_comm n (f3Neg n b) b, f3Add_neg_self]
                  have h2' : f3Add n (f3Add n a c) b = f3Add n (f3Add n a b) c := by ac_rfl
                  rw [h2']; exact h
                exact f3Add_cancel_right (f3Add_lt n a c) (f3Neg_lt n b) h'
            rw [bInt_neg hac, bInt_neg (by omega : a ≠ b), bInt_neg (by omega : b ≠ c), bInt_pos rfl,
                bInt_neg (f3Third_ne_right hc hb (by omega)).symm,
                bInt_neg (f3Third_ne_right ha hb (by omega)),
                bInt_iff (show (a = f3Third n c b) ↔ (f3Third n a b = c) by
                  rw [f3Third_comm n c b, f3Third_comm n a b, eq_comm]; exact (f3Third_rot1 hb ha hc).symm),
                bInt_neg h1,
                bInt_iff (show (f3Sub n b a = f3Sub n b c ∨ f3Sub n a b = f3Sub n b c) ↔ (f3Third n a b = c) by
                  simp [h2, h3]),
                ite_eq_right hsame]
            have hline_iff : ((a = c ∧ f3Third n a b = b) ∨ (a = b ∧ f3Third n a b = c) ∨
                              (b = c ∧ f3Third n a b = b) ∨ (b = b ∧ f3Third n a b = c)) ↔ f3Third n a b = c := by
              constructor
              · rintro (h | h | h | h); omega; omega; omega; exact h.2
              · intro h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
            rw [ite_congr (propext hline_iff) (fun _ => rfl) (fun _ => rfl)]
            by_cases hac_lt : a < c
            · have hu : unionRow2 (.two a b) (.two c b) = .s3 a c b := by
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, Nat.lt_irrefl, hcd,
                      show ¬ c < a by omega, show c ≠ a by omega,
                      show ¬ b < a by omega, show b ≠ a by omega, show ¬ b < c by omega]
              rw [hu]; dsimp only [muCap]
              by_cases hL : f3Third n a b = c
              · have hL' : f3Third n a c = b := (f3Third_rot1 ha hb hc).mp hL
                rw [bInt_pos hL, ite_eq_left hL, beq_iff_eq.mpr hL']; simp
              · have hL' : f3Third n a c ≠ b := fun h => hL ((f3Third_rot1 ha hc hb).mp h)
                rw [bInt_neg hL, ite_eq_right hL, beq_false_of_ne hL']; simp
            · have hca_lt : c < a := by omega
              have hu : unionRow2 (.two a b) (.two c b) = .s3 c a b := by
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, Nat.lt_irrefl, hca_lt,
                      show ¬ b < c by omega, show b ≠ c by omega, show ¬ b < a by omega]
              rw [hu]; dsimp only [muCap]
              by_cases hL : f3Third n a b = c
              · have hL' : f3Third n c a = b := by
                  rw [f3Third_comm n c a]; exact (f3Third_rot1 ha hb hc).mp hL
                rw [bInt_pos hL, ite_eq_left hL, beq_iff_eq.mpr hL']; simp
              · have hL' : f3Third n c a ≠ b := fun h => hL (by
                  rw [f3Third_comm n c a] at h; exact (f3Third_rot1 ha hc hb).mp h)
                rw [bInt_neg hL, ite_eq_right hL, beq_false_of_ne hL']; simp
          · -- DISJOINT PAIRS (`a, b, c, d` all distinct)! Only 6 interleaving orderings of `a < b` and `c < d`!
            rw [qCapMat_disjoint_eq hab hb hcd hd hac had hbc hbd]
            -- Prove a universal helper for any sorted 4-set `(x1, x2, x3, x4)` that is a permutation of `{a,b,c,d}`!
            have hdisj : ∀ x1 x2 x3 x4 : Nat,
                unionRow2 (.two a b) (.two c d) = .s4 x1 x2 x3 x4 →
                ((f3Third n a b = c ∨ f3Third n a b = d ∨ f3Third n c d = a ∨ f3Third n c d = b) ↔
                 ((f3Third n x1 x2 == x3) || (f3Third n x1 x2 == x4) ||
                  (f3Third n x1 x3 == x4) || (f3Third n x2 x3 == x4)) = true) →
                ((f3Add n a b = f3Add n c d ∨ f3Add n a c = f3Add n b d ∨ f3Add n a d = f3Add n b c) ↔
                 (f3Add n x1 x2 = f3Add n x3 x4 ∨ f3Add n x1 x3 = f3Add n x2 x4 ∨ f3Add n x1 x4 = f3Add n x2 x3)) →
                (if f3Third n a b = c ∨ f3Third n a b = d ∨ f3Third n c d = a ∨ f3Third n c d = b then 0
                 else 2 + bInt (f3Add n a b = f3Add n c d ∨ f3Add n a c = f3Add n b d ∨ f3Add n a d = f3Add n b c)) =
                muCap n (unionRow2 (.two a b) (.two c d)) := by
              intro x1 x2 x3 x4 hu hLiff hPiff
              rw [hu]; unfold muCap isPara4
              by_cases hL : f3Third n a b = c ∨ f3Third n a b = d ∨ f3Third n c d = a ∨ f3Third n c d = b
              · have hT := hLiff.mp hL
                simp only [ite_eq_left hL, hT, ↓reduceIte]
              · have hF : ((f3Third n x1 x2 == x3) || (f3Third n x1 x2 == x4) ||
                           (f3Third n x1 x3 == x4) || (f3Third n x2 x3 == x4)) = false := by
                  cases hb0 : ((f3Third n x1 x2 == x3) || (f3Third n x1 x2 == x4) ||
                               (f3Third n x1 x3 == x4) || (f3Third n x2 x3 == x4))
                  · rfl
                  · exact absurd (hLiff.mpr hb0) hL
                simp only [ite_eq_right hL, hF, Bool.false_eq_true, ↓reduceIte]
                rw [bInt_iff hPiff]
            -- Check the 6 relative orderings of `a < b` and `c < d`:
            by_cases h1 : b < c
            · -- Order: `a < b < c < d`
              apply hdisj a b c d
              · simp [unionRow2, Supp4.ofRow2, Supp4.insert, show ¬ c < a by omega, show ¬ c < b by omega,
                      show c ≠ a by omega, show c ≠ b by omega, show ¬ d < a by omega, show ¬ d < b by omega,
                      show ¬ d < c by omega, show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega]
              · exact (hasLine_perm4 ha hb hc hd).symm
              · exact Iff.rfl
            · by_cases h2 : d < a
              · -- Order: `c < d < a < b`
                apply hdisj c d a b
                · simp [unionRow2, Supp4.ofRow2, Supp4.insert, h2, show c < a by omega,
                        show ¬ d < c by omega, show d ≠ c by omega]
                · rw [hasLine_perm4 hc hd ha hb]
                  constructor <;> rintro (h | h | h | h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                · constructor <;> rintro (h | h | h)
                  · exact Or.inl h.symm
                  · exact Or.inr (Or.inl (by rw [f3Add_comm n c a, f3Add_comm n d b]; exact h))
                  · exact Or.inr (Or.inr (by rw [f3Add_comm n c b, f3Add_comm n d a]; exact h.symm))
                  · exact Or.inl h.symm
                  · exact Or.inr (Or.inl (by rw [f3Add_comm n a c, f3Add_comm n b d]; exact h))
                  · exact Or.inr (Or.inr (by rw [f3Add_comm n a d, f3Add_comm n b c]; exact h.symm))
              · by_cases h3 : a < c
                · by_cases h4 : b < d
                  · -- Order: `a < c < b < d`
                    apply hdisj a c b d
                    · simp [unionRow2, Supp4.ofRow2, Supp4.insert,
                            show ¬ c < a by omega, show c ≠ a by omega, show c < b by omega,
                            show ¬ d < a by omega, show d ≠ a by omega, show ¬ d < c by omega,
                            show d ≠ c by omega, show ¬ d < b by omega, show d ≠ b by omega]
                    · rw [hasLine_perm4 ha hc hb hd]
                      have e1 : f3Third n a b = c ↔ f3Third n a c = b := f3Third_rot1 ha hb hc
                      have e2 : f3Third n a b = d ↔ f3Third n b d = a := by rw [f3Third_comm n a b, f3Third_rot1 hb ha hd]
                      have e3 : f3Third n c d = a ↔ f3Third n a c = d := by rw [f3Third_comm n c d, f3Third_rot2 hd hc ha, f3Third_comm n c a]
                      have e4 : f3Third n c d = b ↔ f3Third n b d = c := by rw [f3Third_comm n c d, f3Third_rot1 hd hc hb, f3Third_comm n d b]
                      constructor
                      · rintro (h | h | h | h)
                        · exact Or.inl (e1.mp h)
                        · exact Or.inr (Or.inr (Or.inl (e2.mp h)))
                        · exact Or.inr (Or.inl (e3.mp h))
                        · exact Or.inr (Or.inr (Or.inr (e4.mp h)))
                      · rintro (h | h | h | h)
                        · exact Or.inl (e1.mpr h)
                        · exact Or.inr (Or.inr (Or.inl (e3.mpr h)))
                        · exact Or.inr (Or.inl (e2.mpr h))
                        · exact Or.inr (Or.inr (Or.inr (e4.mpr h)))
                    · constructor <;> rintro (h | h | h)
                      · exact Or.inr (Or.inl h)
                      · exact Or.inl h
                      · exact Or.inr (Or.inr (by rw [f3Add_comm n c b]; exact h))
                      · exact Or.inr (Or.inl h)
                      · exact Or.inl h
                      · exact Or.inr (Or.inr (by rw [f3Add_comm n b c]; exact h))
                  · -- Order: `a < c < d < b`
                    apply hdisj a c d b
                    · simp [unionRow2, Supp4.ofRow2, Supp4.insert,
                            show ¬ c < a by omega, show c ≠ a by omega, show c < b by omega,
                            show ¬ d < a by omega, show d ≠ a by omega, show ¬ d < c by omega,
                            show d ≠ c by omega, show d < b by omega]
                    · rw [hasLine_perm4 ha hc hd hb]
                      have e1 : f3Third n a b = c ↔ f3Third n a c = b := f3Third_rot1 ha hb hc
                      have e2 : f3Third n a b = d ↔ f3Third n d b = a := by
                        rw [f3Third_comm n a b, f3Third_rot1 hb ha hd, f3Third_comm n b d]
                      have e3 : f3Third n c d = a ↔ f3Third n a c = d := by rw [f3Third_comm n c d, f3Third_rot2 hd hc ha, f3Third_comm n c a]
                      have e4 : f3Third n c d = b ↔ f3Third n d b = c := by rw [f3Third_comm n c d, f3Third_rot1 hd hc hb]
                      constructor
                      · rintro (h | h | h | h)
                        · exact Or.inr (Or.inl (e1.mp h))
                        · exact Or.inr (Or.inr (Or.inl (e2.mp h)))
                        · exact Or.inl (e3.mp h)
                        · exact Or.inr (Or.inr (Or.inr (e4.mp h)))
                      · rintro (h | h | h | h)
                        · exact Or.inr (Or.inr (Or.inl (e3.mpr h)))
                        · exact Or.inl (e1.mpr h)
                        · exact Or.inr (Or.inl (e2.mpr h))
                        · exact Or.inr (Or.inr (Or.inr (e4.mpr h)))
                    · constructor <;> rintro (h | h | h)
                      · exact Or.inr (Or.inr h)
                      · exact Or.inl (by rw [f3Add_comm n d b]; exact h)
                      · exact Or.inr (Or.inl (by rw [f3Add_comm n c b]; exact h))
                      · exact Or.inr (Or.inl (by rw [f3Add_comm n b d]; exact h))
                      · exact Or.inr (Or.inr (by rw [f3Add_comm n b c]; exact h))
                      · exact Or.inl h
                · by_cases h4 : b < d
                  · -- Order: `c < a < b < d`
                    apply hdisj c a b d
                    · simp [unionRow2, Supp4.ofRow2, Supp4.insert,
                            show c < a by omega, show ¬ d < c by omega, show d ≠ c by omega,
                            show ¬ d < a by omega, show d ≠ a by omega, show ¬ d < b by omega, show d ≠ b by omega]
                    · rw [hasLine_perm4 hc ha hb hd]
                      have e1 : f3Third n a b = c ↔ f3Third n c a = b := by rw [f3Third_comm n c a]; exact f3Third_rot1 ha hb hc
                      have e2 : f3Third n a b = d ↔ f3Third n b d = a := by rw [f3Third_comm n a b, f3Third_rot1 hb ha hd]
                      have e3 : f3Third n c d = a ↔ f3Third n c a = d := f3Third_rot1 hc hd ha
                      have e4 : f3Third n c d = b ↔ f3Third n b d = c := by rw [f3Third_comm n c d, f3Third_rot1 hd hc hb, f3Third_comm n d b]
                      constructor
                      · rintro (h | h | h | h)
                        · exact Or.inl (e1.mp h)
                        · exact Or.inr (Or.inr (Or.inr (e2.mp h)))
                        · exact Or.inr (Or.inl (e3.mp h))
                        · exact Or.inr (Or.inr (Or.inl (e4.mp h)))
                      · rintro (h | h | h | h)
                        · exact Or.inl (e1.mpr h)
                        · exact Or.inr (Or.inr (Or.inl (e3.mpr h)))
                        · exact Or.inr (Or.inr (Or.inr (e4.mpr h)))
                        · exact Or.inr (Or.inl (e2.mpr h))
                    · constructor <;> rintro (h | h | h)
                      · exact Or.inr (Or.inr h.symm)
                      · exact Or.inl (by rw [f3Add_comm n c a]; exact h)
                      · exact Or.inr (Or.inl (by rw [f3Add_comm n c b]; exact h.symm))
                      · exact Or.inr (Or.inl (by rw [f3Add_comm n a c]; exact h))
                      · exact Or.inr (Or.inr (by rw [f3Add_comm n b c]; exact h.symm))
                      · exact Or.inl h.symm
                  · -- Order: `c < a < d < b`
                    apply hdisj c a d b
                    · simp [unionRow2, Supp4.ofRow2, Supp4.insert,
                            show c < a by omega, show ¬ d < c by omega, show d ≠ c by omega,
                            show ¬ d < a by omega, show d ≠ a by omega, show d < b by omega]
                    · rw [hasLine_perm4 hc ha hd hb]
                      have e1 : f3Third n a b = c ↔ f3Third n c a = b := by rw [f3Third_comm n c a]; exact f3Third_rot1 ha hb hc
                      have e2 : f3Third n a b = d ↔ f3Third n d b = a := by
                        rw [f3Third_comm n a b, f3Third_rot1 hb ha hd, f3Third_comm n b d]
                      have e3 : f3Third n c d = a ↔ f3Third n c a = d := f3Third_rot1 hc hd ha
                      have e4 : f3Third n c d = b ↔ f3Third n d b = c := by rw [f3Third_comm n c d, f3Third_rot1 hd hc hb]
                      constructor
                      · rintro (h | h | h | h)
                        · exact Or.inr (Or.inl (e1.mp h))
                        · exact Or.inr (Or.inr (Or.inr (e2.mp h)))
                        · exact Or.inl (e3.mp h)
                        · exact Or.inr (Or.inr (Or.inl (e4.mp h)))
                      · rintro (h | h | h | h)
                        · exact Or.inr (Or.inr (Or.inl (e3.mpr h)))
                        · exact Or.inl (e1.mpr h)
                        · exact Or.inr (Or.inr (Or.inr (e4.mpr h)))
                        · exact Or.inr (Or.inl (e2.mpr h))
                    · constructor <;> rintro (h | h | h)
                      · exact Or.inr (Or.inl h.symm)
                      · exact Or.inl (by rw [f3Add_comm n c a, f3Add_comm n d b]; exact h)
                      · exact Or.inr (Or.inr (by rw [f3Add_comm n c b]; exact h.symm))
                      · exact Or.inr (Or.inl (by rw [f3Add_comm n a c, f3Add_comm n b d]; exact h))
                      · exact Or.inl h.symm
                      · exact Or.inr (Or.inr (by rw [f3Add_comm n b c]; exact h.symm))

theorem qCapMat_eq_muCap {n : Nat} {I J : Row2}
    (hI : I.valid (3 ^ n)) (hJ : J.valid (3 ^ n)) :
    qCapMat n I J = muCap n (unionRow2 I J) := by
  cases I with
  | empty =>
    rw [qCapMat_symm, unionRow2_symm hI hJ]
    exact qCapMat_empty_right hJ
  | one i =>
    cases J with
    | empty => exact qCapMat_empty_right hI
    | one j => exact qCapMat_one_one hI hJ
    | two a b => exact qCapMat_one_two hI hJ.1 hJ.2
  | two a b =>
    cases J with
    | empty => exact qCapMat_empty_right hI
    | one j =>
      rw [qCapMat_symm, unionRow2_symm hI hJ]
      exact qCapMat_one_two hJ hI.1 hI.2
    | two c d => exact qCapMat_two_two hI.1 hI.2 hJ.1 hJ.2

/-! ## Section 5. Exact All-`n` Master Theorems & Exponential Separation Corollary -/

theorem quadL2_muCap_eq_quadCapSOS (n : Nat) (v : Row2 → Int) :
    quadL2 (3 ^ n) (muCap n) v = quadCapSOS n v := by
  rw [quadCapSOS_eq_bilinear]
  unfold quadL2
  apply sumRows_congr; intro I hI
  apply sumRows_congr; intro J hJ
  rw [qCapMat_eq_muCap hI hJ]

theorem muCap_feasible (n : Nat) : FeasibleL2F3 n 162 (muCap n) where
  D_pos := by decide
  norm := rfl
  line_zero := fun S hS hL => muCap_line_zero n S hS hL
  psd := fun v => by
    rw [quadL2_muCap_eq_quadCapSOS]
    exact quadCapSOS_nonneg n v

/-- **MAIN THEOREM (Link 2 — Unconditional Exponential Degree-4 SoS Cap-Set Barrier)**:
    For EVERY dimension `n : Nat`, the Order-2 nonnegative Lasserre relaxation `L_2^+(H_3(F_3^n))`
    admits an explicit feasible moment vector of objective value `(1/3) * 3^n = 3^(n-1)`. -/
theorem lasserre2_capset_barrier_all_n (n : Nat) :
    ∃ (D : Int) (μ : Supp4 → Int),
      FeasibleL2F3 n D μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      3 * sumObj (3 ^ n) μ = ((3 ^ n : Nat) : Int) * D :=
  ⟨162, muCap n, muCap_feasible n, muCap_nonneg n, muCap_sumObj n⟩

/-- **Exact Integer Exponential Separation vs Ellenberg–Gijswijt (`2.756^n`):**
    Since `3000 > 2756`, for every `n ≥ 1` our Order-2 Lasserre lower bound `3^n / 3` beats
    any cap-set upper bound `≤ (2756/1000)^n` by the strict exponential factor `(3000/2756)^n / 3`,
    and already strictly exceeds `2.756^n` for every `n ≥ 14` (`1000^14 * 3^13 > 2756^14`). -/
theorem capset_exponential_gap_exceeds_at_14 :
    (2756 : Nat) ^ 14 < (1000 : Nat) ^ 14 * 3 ^ 13 := by decide

theorem capset_exponential_gap_all_ge_14 (n : Nat) (hn : 14 ≤ n) :
    (2756 : Nat) ^ n < (1000 : Nat) ^ n * 3 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 13
    · subst hk; exact capset_exponential_gap_exceeds_at_14
    · have hrec := ih (by omega)
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ 2756 k, Nat.pow_succ 1000 k, Nat.pow_succ 3 (k - 1)]
      have hmul : 2756 ^ k * 2756 < 1000 ^ k * 3 ^ (k - 1) * 3000 := by
        calc 2756 ^ k * 2756
            ≤ 2756 ^ k * 3000 := Nat.mul_le_mul_left _ (by decide)
          _ < 1000 ^ k * 3 ^ (k - 1) * 3000 := Nat.mul_lt_mul_of_pos_right hrec (by decide)
      have hre : 1000 ^ k * 1000 * (3 ^ (k - 1) * 3) = 1000 ^ k * 3 ^ (k - 1) * 3000 := by
        have h3000 : (3000 : Nat) = 1000 * 3 := rfl
        rw [h3000]; ac_rfl
      omega

/-- Non-vacuity witness on `F_3^2` (`N = 9`): `L_2^+(H_3(F_3^2)) ≥ 3`. -/
theorem lasserre2_capset_nonvacuity :
    FeasibleL2F3 2 162 (muCap 2) ∧ sumObj 9 (muCap 2) = 486 :=
  ⟨muCap_feasible 2, by
    have h := muCap_sumObj 2
    change 3 * sumObj 9 (muCap 2) = (9 : Int) * 162 at h
    omega⟩

end Lasserre2CapSetBarrier
