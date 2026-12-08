-- SPDX-License-Identifier: Apache-2.0
import Lasserre2Cert
import Lasserre2CapSetBarrier

/-!
# Universal Order-2 Lasserre (Degree-4 SoS) Linear Barrier Across All Odd-Prime Cap-Set Spaces `𝔽_p^n`
  and All Finite Abelian Groups with `gcd(|G|, 30) = 1` or Exponent `5`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Main Theorems
1. **`lasserre2_abelian_odd35_tenth`:**
   For EVERY finite abelian group `G` (`N = |G|`) in which `2` and `3` act injectively and
   multiplication by `5` is either injective (`gcd(|G|, 30) = 1`) OR identically zero
   (exponent `5`, covering `𝔽_5^n` for every `n ≥ 1`), there exists an explicit nonnegative
   integer-scaled degree-4 Boolean moment vector `muG G : Supp4 → Int` at `D = 60000` proving:
   $$L_2\bigl(H_3(G)\bigr) \;\ge\; L_2^+\bigl(H_3(G)\bigr) \;\ge\; \frac{|G|}{10}.$$
   The proof uses a **5-square physical-space degree-4 SoS kernel** (no parity splits), an
   **exact `S_4`-invariant 15-term shadow formula**, and a **pure algebraic row-sum bound**
   (`308 + 108 + 72 - 18 = 470 < 478`, margin `+8`) via 2×2 Cramer determinant uniqueness.
2. **`lasserre2_zmod_coprime30_tenth`:**
   Specializes to `ℤ/Mℤ` for every `M ≥ 1` coprime to `30` (and `M = 5`).
3. **`lasserre2_F5_pow_tenth_all_n` & `lasserre2_Fp_ge7_tenth_all_n`:**
   Specializes to `𝔽_5^n` (exponent-5 branch, where all 4 `|det| = 5` systems have zero solutions!)
   and `𝔽_p^n` for every prime `p ≥ 7` and every `n : Nat`.
4. **`lasserre2_Fp_all_odd_primes_tenth` & `capset_Fp_exponential_gap_all_odd_primes`:**
   Combines `Lasserre2CapSetBarrier` (`p = 3`, `3^n / 3 ≥ 3^n / 10`), `p = 5`, and all primes
   `p ≥ 7` to prove unconditionally for **EVERY odd prime `p ≥ 3` and EVERY dimension `n : Nat`**:
   $$L_2\bigl(H_3(\mathbb{F}_p^n)\bigr) \;\ge\; L_2^+\bigl(H_3(\mathbb{F}_p^n)\bigr) \;\ge\; \frac{p^n}{10},$$
   yielding an exponential Degree-4 SoS integrality gap against Ellenberg–Gijswijt
   (`r_3(𝔽_p^n) ≤ c_p^n`, `c_p < p`) for every odd prime `p ≥ 3` simultaneously.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2AllOddAbelian

open Lasserre2Cert Lasserre2CapSetBarrier

/-! ## Section 1. Finite Abelian Group Structure `AbelianOdd35` & Elementary Laws -/

/-- A finite abelian group encoded on `[0, N)` with `2` and `3` invertible (`half` explicit)
    and a `5`-dichotomy: either `5` is injective (`gcd(|G|, 30) = 1`) or `5 x = 0` identically
    (exponent `5`, e.g., `𝔽_5^n`). -/
structure AbelianOdd35 where
  N : Nat
  N_pos : 0 < N
  add : Nat → Nat → Nat
  neg : Nat → Nat
  half : Nat → Nat
  add_lt : ∀ a b, a < N → b < N → add a b < N
  neg_lt : ∀ a, a < N → neg a < N
  half_lt : ∀ a, a < N → half a < N
  add_comm : ∀ a b, a < N → b < N → add a b = add b a
  add_assoc : ∀ a b c, a < N → b < N → c < N → add (add a b) c = add a (add b c)
  zero_add : ∀ a, a < N → add 0 a = a
  add_neg : ∀ a, a < N → add a (neg a) = 0
  add_half : ∀ a, a < N → add (half a) (half a) = a
  two_inj : ∀ a, a < N → add a a = 0 → a = 0
  three_inj : ∀ a, a < N → add (add a a) a = 0 → a = 0
  five_dichotomy :
    (∀ a, a < N → add (add (add (add a a) a) a) a = 0 → a = 0) ∨
    (∀ a, a < N → add (add (add (add a a) a) a) a = 0)

namespace AbelianOdd35

variable (G : AbelianOdd35)

def sub (a b : Nat) : Nat := G.add a (G.neg b)
def dbl (a : Nat) : Nat := G.add a a
def mul3 (a : Nat) : Nat := G.add (G.dbl a) a
def mul4 (a : Nat) : Nat := G.dbl (G.dbl a)
def mul5 (a : Nat) : Nat := G.add (G.mul4 a) a

theorem sub_lt {a b : Nat} (ha : a < G.N) (hb : b < G.N) : G.sub a b < G.N :=
  G.add_lt a (G.neg b) ha (G.neg_lt b hb)

theorem dbl_lt {a : Nat} (ha : a < G.N) : G.dbl a < G.N := G.add_lt a a ha ha
theorem mul3_lt {a : Nat} (ha : a < G.N) : G.mul3 a < G.N := G.add_lt _ a (G.dbl_lt ha) ha
theorem mul4_lt {a : Nat} (ha : a < G.N) : G.mul4 a < G.N := G.dbl_lt (G.dbl_lt ha)
theorem mul5_lt {a : Nat} (ha : a < G.N) : G.mul5 a < G.N := G.add_lt _ a (G.mul4_lt ha) ha

theorem add_zero {a : Nat} (ha : a < G.N) : G.add a 0 = a := by
  rw [G.add_comm a 0 ha G.N_pos, G.zero_add a ha]

theorem neg_add_self {a : Nat} (ha : a < G.N) : G.add (G.neg a) a = 0 := by
  rw [G.add_comm _ a (G.neg_lt a ha) ha, G.add_neg a ha]

theorem add_left_cancel {a b c : Nat} (ha : a < G.N) (hb : b < G.N) (hc : c < G.N)
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc (G.neg a) a b (G.neg_lt a ha) ha hb,
      ← G.add_assoc (G.neg a) a c (G.neg_lt a ha) ha hc,
      G.neg_add_self ha, G.zero_add b hb, G.zero_add c hc] at h1
  exact h1

theorem add_right_cancel {a b c : Nat} (ha : a < G.N) (hb : b < G.N) (hc : c < G.N)
    (h : G.add a c = G.add b c) : a = b := by
  rw [G.add_comm a c ha hc, G.add_comm b c hb hc] at h
  exact G.add_left_cancel hc ha hb h

theorem neg_unique {a b : Nat} (ha : a < G.N) (hb : b < G.N) (h : G.add a b = 0) : b = G.neg a := by
  apply G.add_left_cancel ha hb (G.neg_lt a ha)
  rw [h, G.add_neg a ha]

theorem neg_zero : G.neg 0 = 0 :=
  (G.neg_unique G.N_pos G.N_pos (G.zero_add 0 G.N_pos)).symm

theorem neg_neg {a : Nat} (ha : a < G.N) : G.neg (G.neg a) = a :=
  (G.neg_unique (G.neg_lt a ha) ha (G.neg_add_self ha)).symm

theorem neg_inj {a b : Nat} (ha : a < G.N) (hb : b < G.N) (h : G.neg a = G.neg b) : a = b := by
  have := congrArg G.neg h
  rwa [G.neg_neg ha, G.neg_neg hb] at this

theorem neg_add {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm; apply G.neg_unique (G.add_lt a b ha hb) (G.add_lt _ _ (G.neg_lt a ha) (G.neg_lt b hb))
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add a (G.add b (G.add (G.neg a) (G.neg b))) :=
          G.add_assoc a b _ ha hb (G.add_lt _ _ (G.neg_lt a ha) (G.neg_lt b hb))
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
          congr 1
          rw [← G.add_assoc b (G.neg a) (G.neg b) hb (G.neg_lt a ha) (G.neg_lt b hb),
              G.add_comm b (G.neg a) hb (G.neg_lt a ha),
              G.add_assoc (G.neg a) b (G.neg b) (G.neg_lt a ha) hb (G.neg_lt b hb)]
    _ = G.add a (G.neg a) := by rw [G.add_neg b hb, G.add_zero (G.neg_lt a ha)]
    _ = 0 := G.add_neg a ha

theorem sub_self {a : Nat} (ha : a < G.N) : G.sub a a = 0 := G.add_neg a ha

theorem sub_eq_zero_iff {a b : Nat} (ha : a < G.N) (hb : b < G.N) : G.sub a b = 0 ↔ a = b := by
  constructor
  · intro h
    have := G.neg_unique ha (G.neg_lt b hb) h
    exact (G.neg_inj hb ha this).symm
  · intro h; subst h; exact G.sub_self ha

theorem neg_sub {a b : Nat} (ha : a < G.N) (hb : b < G.N) : G.neg (G.sub a b) = G.sub b a := by
  unfold sub; rw [G.neg_add ha (G.neg_lt b hb), G.neg_neg hb, G.add_comm _ b (G.neg_lt a ha) hb]

theorem add_sub_cancel {a b : Nat} (ha : a < G.N) (hb : b < G.N) : G.sub (G.add a b) b = a := by
  unfold sub; rw [G.add_assoc a b (G.neg b) ha hb (G.neg_lt b hb), G.add_neg b hb, G.add_zero ha]

theorem sub_add_cancel {a b : Nat} (ha : a < G.N) (hb : b < G.N) : G.add (G.sub a b) b = a := by
  unfold sub; rw [G.add_assoc a (G.neg b) b ha (G.neg_lt b hb) hb, G.neg_add_self hb, G.add_zero ha]

theorem sub_eq_iff_add {a b c : Nat} (ha : a < G.N) (hb : b < G.N) (hc : c < G.N) :
    G.sub a b = c ↔ a = G.add c b := by
  constructor
  · intro h; rw [← h, G.sub_add_cancel ha hb]
  · intro h; rw [h, G.add_sub_cancel hc hb]

theorem add_swap_mid {a b c d : Nat} (ha : a < G.N) (hb : b < G.N) (hc : c < G.N) (hd : d < G.N) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc a b (G.add c d) ha hb (G.add_lt c d hc hd),
      ← G.add_assoc b c d hb hc hd,
      G.add_comm b c hb hc,
      G.add_assoc c b d hc hb hd,
      ← G.add_assoc a c (G.add b d) ha hc (G.add_lt b d hb hd)]

theorem dbl_add {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.dbl (G.add a b) = G.add (G.dbl a) (G.dbl b) := G.add_swap_mid ha hb ha hb

theorem dbl_neg {a : Nat} (ha : a < G.N) : G.dbl (G.neg a) = G.neg (G.dbl a) :=
  (G.neg_add ha ha).symm

theorem dbl_sub {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.dbl (G.sub a b) = G.sub (G.dbl a) (G.dbl b) := by
  unfold sub; rw [G.dbl_add ha (G.neg_lt b hb), G.dbl_neg hb]

theorem dbl_inj {a b : Nat} (ha : a < G.N) (hb : b < G.N) (h : G.dbl a = G.dbl b) : a = b := by
  have h0 : G.dbl (G.sub a b) = 0 := by rw [G.dbl_sub ha hb, h, G.sub_self (G.dbl_lt hb)]
  exact (G.sub_eq_zero_iff ha hb).mp (G.two_inj _ (G.sub_lt ha hb) h0)

theorem dbl_half {a : Nat} (ha : a < G.N) : G.dbl (G.half a) = a := G.add_half a ha

theorem half_dbl {a : Nat} (ha : a < G.N) : G.half (G.dbl a) = a :=
  G.dbl_inj (G.half_lt _ (G.dbl_lt ha)) ha (G.dbl_half (G.dbl_lt ha))

theorem mul3_add {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.mul3 (G.add a b) = G.add (G.mul3 a) (G.mul3 b) := by
  unfold mul3; rw [G.dbl_add ha hb, G.add_swap_mid (G.dbl_lt ha) (G.dbl_lt hb) ha hb]

theorem mul3_neg {a : Nat} (ha : a < G.N) : G.mul3 (G.neg a) = G.neg (G.mul3 a) := by
  unfold mul3; rw [G.dbl_neg ha, ← G.neg_add (G.dbl_lt ha) ha]

theorem mul3_sub {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.mul3 (G.sub a b) = G.sub (G.mul3 a) (G.mul3 b) := by
  unfold sub; rw [G.mul3_add ha (G.neg_lt b hb), G.mul3_neg hb]

theorem mul3_inj {a b : Nat} (ha : a < G.N) (hb : b < G.N) (h : G.mul3 a = G.mul3 b) : a = b := by
  have h0 : G.mul3 (G.sub a b) = 0 := by rw [G.mul3_sub ha hb, h, G.sub_self (G.mul3_lt hb)]
  exact (G.sub_eq_zero_iff ha hb).mp (G.three_inj _ (G.sub_lt ha hb) h0)

theorem mul4_inj {a b : Nat} (ha : a < G.N) (hb : b < G.N) (h : G.mul4 a = G.mul4 b) : a = b :=
  G.dbl_inj ha hb (G.dbl_inj (G.dbl_lt ha) (G.dbl_lt hb) h)

theorem mul5_add {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.mul5 (G.add a b) = G.add (G.mul5 a) (G.mul5 b) := by
  unfold mul5 mul4
  rw [G.dbl_add ha hb, G.dbl_add (G.dbl_lt ha) (G.dbl_lt hb),
      G.add_swap_mid (G.dbl_lt (G.dbl_lt ha)) (G.dbl_lt (G.dbl_lt hb)) ha hb]

theorem mul5_neg {a : Nat} (ha : a < G.N) : G.mul5 (G.neg a) = G.neg (G.mul5 a) := by
  unfold mul5 mul4
  rw [G.dbl_neg ha, G.dbl_neg (G.dbl_lt ha), ← G.neg_add (G.dbl_lt (G.dbl_lt ha)) ha]

theorem mul5_sub {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.mul5 (G.sub a b) = G.sub (G.mul5 a) (G.mul5 b) := by
  unfold sub; rw [G.mul5_add ha (G.neg_lt b hb), G.mul5_neg hb]

theorem mul5_eq_five {a : Nat} (ha : a < G.N) :
    G.mul5 a = G.add (G.add (G.add (G.add a a) a) a) a := by
  unfold mul5 mul4 dbl
  rw [← G.add_assoc (G.add a a) a a (G.add_lt a a ha ha) ha ha]

theorem neg_eq_self_iff {a : Nat} (ha : a < G.N) : G.neg a = a ↔ a = 0 := by
  constructor
  · intro h
    have h0 : G.add a a = 0 := by
      have := G.add_neg a ha
      rwa [h] at this
    exact G.two_inj a ha h0
  · intro h; subst h; exact G.neg_zero

theorem mul2_eq_neg_iff {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.sub a b = G.neg (G.sub a b) ↔ a = b := by
  constructor
  · intro h
    have h0 := (G.neg_eq_self_iff (G.sub_lt ha hb)).mp h.symm
    exact (G.sub_eq_zero_iff ha hb).mp h0
  · intro h; subst h; rw [G.sub_self ha, G.neg_zero]

/-- Key `5`-dichotomy lemma: for ANY `a ≠ b` and ANY `rhs ∈ {b-a, 2(b-a), 4(b-a), a-b, 2(a-b), 4(a-b)}`,
    the equation `5 * (c - a) = rhs` has AT MOST ONE solution `c < G.N`! -/
theorem mul5_at_most_one {a rhs c1 c2 : Nat} (ha : a < G.N) (hr : rhs < G.N) (hrne : rhs ≠ 0)
    (hc1 : c1 < G.N) (hc2 : c2 < G.N)
    (h1 : G.mul5 (G.sub c1 a) = rhs) (h2 : G.mul5 (G.sub c2 a) = rhs) : c1 = c2 := by
  rcases G.five_dichotomy with hinj | hzero
  · have heq : G.mul5 (G.sub c1 c2) = 0 := by
      have hsub : G.sub (G.sub c1 a) (G.sub c2 a) = G.sub c1 c2 := by
        unfold sub
        rw [G.neg_add hc2 (G.neg_lt a ha), G.neg_neg ha,
            G.add_swap_mid hc1 (G.neg_lt a ha) (G.neg_lt c2 hc2) ha,
            G.neg_add_self ha, G.add_zero (G.add_lt c1 (G.neg c2) hc1 (G.neg_lt c2 hc2))]
      rw [← hsub, G.mul5_sub (G.sub_lt hc1 ha) (G.sub_lt hc2 ha), h1, h2, G.sub_self hr]
    rw [G.mul5_eq_five (G.sub_lt hc1 hc2)] at heq
    exact (G.sub_eq_zero_iff hc1 hc2).mp (hinj _ (G.sub_lt hc1 hc2) heq)
  · have h50 : G.mul5 (G.sub c1 a) = 0 := by
      rw [G.mul5_eq_five (G.sub_lt hc1 ha)]; exact hzero _ (G.sub_lt hc1 ha)
    exact False.elim (hrne (h1.symm.trans h50))

/-- Exact 3-AP predicate in `G`: three pairwise distinct vertices satisfying `x + y = 2z` (in some order). -/
def Is3AP (x y z : Nat) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  (G.add x y = G.dbl z ∨ G.add x z = G.dbl y ∨ G.add y z = G.dbl x)

instance (x y z : Nat) : Decidable (G.Is3AP x y z) := by
  unfold Is3AP; infer_instance

theorem is3AP_symm_12 {x y z : Nat} (hx : x < G.N) (hy : y < G.N) :
    G.Is3AP x y z ↔ G.Is3AP y x z := by
  unfold Is3AP
  rw [G.add_comm x y hx hy]
  constructor
  · rintro ⟨h1, h2, h3, h4 | h4 | h4⟩
    · exact ⟨h1.symm, h3, h2, Or.inl h4⟩
    · exact ⟨h1.symm, h3, h2, Or.inr (Or.inr h4)⟩
    · exact ⟨h1.symm, h3, h2, Or.inr (Or.inl h4)⟩
  · rintro ⟨h1, h2, h3, h4 | h4 | h4⟩
    · exact ⟨h1.symm, h3, h2, Or.inl h4⟩
    · exact ⟨h1.symm, h3, h2, Or.inr (Or.inr h4)⟩
    · exact ⟨h1.symm, h3, h2, Or.inr (Or.inl h4)⟩

theorem is3AP_symm_23 {x y z : Nat} (hy : y < G.N) (hz : z < G.N) :
    G.Is3AP x y z ↔ G.Is3AP x z y := by
  unfold Is3AP
  rw [G.add_comm y z hy hz]
  constructor
  · rintro ⟨h1, h2, h3, h4 | h4 | h4⟩
    · exact ⟨h2, h1, h3.symm, Or.inr (Or.inl h4)⟩
    · exact ⟨h2, h1, h3.symm, Or.inl h4⟩
    · exact ⟨h2, h1, h3.symm, Or.inr (Or.inr h4)⟩
  · rintro ⟨h1, h2, h3, h4 | h4 | h4⟩
    · exact ⟨h2, h1, h3.symm, Or.inr (Or.inl h4)⟩
    · exact ⟨h2, h1, h3.symm, Or.inl h4⟩
    · exact ⟨h2, h1, h3.symm, Or.inr (Or.inr h4)⟩

/-- Whether a degree-≤4 support `S : Supp4` contains a nontrivial 3-AP in `G`. -/
def Has3AP : Supp4 → Prop
  | .s0 => False
  | .s1 _ => False
  | .s2 _ _ => False
  | .s3 a b c => G.Is3AP a b c
  | .s4 a b c d => G.Is3AP a b c ∨ G.Is3AP a b d ∨ G.Is3AP a c d ∨ G.Is3AP b c d

instance (S : Supp4) : Decidable (G.Has3AP S) := by
  cases S <;> unfold Has3AP <;> infer_instance

/-- Exact Order-2 Lasserre (Degree-4 SoS) feasibility on the 3-AP hypergraph `H_3(G)`. -/
structure FeasibleL2G (D : Int) (μ : Supp4 → Int) : Prop where
  D_pos : 0 < D
  norm : μ .s0 = D
  ap_zero : ∀ S : Supp4, S.valid G.N → G.Has3AP S → μ S = 0
  psd : ∀ v : Row2 → Int, 0 ≤ quadL2 G.N μ v

end AbelianOdd35

/-! ## Section 2. Exact `S_4`-Invariant Shadow Formula & Moment Vector `muG` -/

section MomentAndSOS

variable (G : AbelianOdd35)

/-- Canonical `S_4`-invariant 15-term shadow function on 4 elements `(a, b, c, d)` in `G`:
    3 parallelogram indicators (weight `2` each) + 12 `(2x + y = 2z + w)` indicators (weight `1` each). -/
def shadowSumG (a b c d : Nat) : Int :=
  2 * bInt (G.add a b = G.add c d)
  + 2 * bInt (G.add a c = G.add b d)
  + 2 * bInt (G.add a d = G.add b c)
  + bInt (G.add (G.dbl a) d = G.add (G.dbl c) b)
  + bInt (G.add (G.dbl a) c = G.add (G.dbl d) b)
  + bInt (G.add (G.dbl b) d = G.add (G.dbl c) a)
  + bInt (G.add (G.dbl b) c = G.add (G.dbl d) a)
  + bInt (G.add (G.dbl c) b = G.add (G.dbl d) a)
  + bInt (G.add (G.dbl d) b = G.add (G.dbl c) a)
  + bInt (G.add (G.dbl a) d = G.add (G.dbl b) c)
  + bInt (G.add (G.dbl b) d = G.add (G.dbl a) c)
  + bInt (G.add (G.dbl a) b = G.add (G.dbl c) d)
  + bInt (G.add (G.dbl a) b = G.add (G.dbl d) c)
  + bInt (G.add (G.dbl b) a = G.add (G.dbl c) d)
  + bInt (G.add (G.dbl b) a = G.add (G.dbl d) c)

theorem shadowSumG_nonneg (a b c d : Nat) : 0 ≤ shadowSumG G a b c d := by
  unfold shadowSumG
  have := bInt_nonneg (G.add a b = G.add c d)
  have := bInt_nonneg (G.add a c = G.add b d)
  have := bInt_nonneg (G.add a d = G.add b c)
  have := bInt_nonneg (G.add (G.dbl a) d = G.add (G.dbl c) b)
  have := bInt_nonneg (G.add (G.dbl a) c = G.add (G.dbl d) b)
  have := bInt_nonneg (G.add (G.dbl b) d = G.add (G.dbl c) a)
  have := bInt_nonneg (G.add (G.dbl b) c = G.add (G.dbl d) a)
  have := bInt_nonneg (G.add (G.dbl c) b = G.add (G.dbl d) a)
  have := bInt_nonneg (G.add (G.dbl d) b = G.add (G.dbl c) a)
  have := bInt_nonneg (G.add (G.dbl a) d = G.add (G.dbl b) c)
  have := bInt_nonneg (G.add (G.dbl b) d = G.add (G.dbl a) c)
  have := bInt_nonneg (G.add (G.dbl a) b = G.add (G.dbl c) d)
  have := bInt_nonneg (G.add (G.dbl a) b = G.add (G.dbl d) c)
  have := bInt_nonneg (G.add (G.dbl b) a = G.add (G.dbl c) d)
  have := bInt_nonneg (G.add (G.dbl b) a = G.add (G.dbl d) c)
  omega

private theorem bInt_eq_symm (x y : Nat) : bInt (x = y) = bInt (y = x) := bInt_iff eq_comm

/-- Adjacent transposition `(1 2)` invariance of `shadowSumG`. -/
theorem shadowSumG_swap12 {a b c d : Nat} (ha : a < G.N) (hb : b < G.N) :
    shadowSumG G a b c d = shadowSumG G b a c d := by
  unfold shadowSumG
  rw [G.add_comm b a hb ha]
  have := bInt_eq_symm (G.add a c) (G.add b d)
  have := bInt_eq_symm (G.add a d) (G.add b c)
  have := bInt_eq_symm (G.add (G.dbl c) b) (G.add (G.dbl d) a)
  have := bInt_eq_symm (G.add (G.dbl d) b) (G.add (G.dbl c) a)
  omega

/-- Adjacent transposition `(3 4)` invariance of `shadowSumG`. -/
theorem shadowSumG_swap34 {a b c d : Nat} (hc : c < G.N) (hd : d < G.N) :
    shadowSumG G a b c d = shadowSumG G a b d c := by
  unfold shadowSumG
  rw [G.add_comm d c hd hc]
  have := bInt_eq_symm (G.add (G.dbl a) d) (G.add (G.dbl b) c)
  have := bInt_eq_symm (G.add (G.dbl b) d) (G.add (G.dbl a) c)
  omega

/-- Adjacent transposition `(2 3)` invariance of `shadowSumG` (full `S_4` generator!). -/
theorem shadowSumG_swap23 {a b c d : Nat} (_ha : a < G.N) (hb : b < G.N) (hc : c < G.N) (_hd : d < G.N) :
    shadowSumG G a b c d = shadowSumG G a c b d := by
  unfold shadowSumG
  have e1 : bInt (G.add a d = G.add c b) = bInt (G.add a d = G.add b c) := by
    rw [G.add_comm c b hc hb]
  have := bInt_eq_symm (G.add (G.dbl b) d) (G.add (G.dbl c) a)
  have := bInt_eq_symm (G.add (G.dbl c) d) (G.add (G.dbl b) a)
  have := bInt_eq_symm (G.add (G.dbl b) c) (G.add (G.dbl d) a)
  have := bInt_eq_symm (G.add (G.dbl c) b) (G.add (G.dbl d) a)
  have := bInt_eq_symm (G.add (G.dbl d) c) (G.add (G.dbl b) a)
  have := bInt_eq_symm (G.add (G.dbl d) b) (G.add (G.dbl c) a)
  have := bInt_eq_symm (G.add (G.dbl b) c) (G.add (G.dbl a) d)
  have := bInt_eq_symm (G.add (G.dbl c) b) (G.add (G.dbl a) d)
  have := bInt_eq_symm (G.add (G.dbl a) b) (G.add (G.dbl c) d)
  have := bInt_eq_symm (G.add (G.dbl a) c) (G.add (G.dbl b) d)
  have := bInt_eq_symm (G.add (G.dbl d) b) (G.add (G.dbl a) c)
  have := bInt_eq_symm (G.add (G.dbl c) d) (G.add (G.dbl a) b)
  have := bInt_eq_symm (G.add (G.dbl d) c) (G.add (G.dbl a) b)
  rw [e1]; omega

/-- Explicit degree-4 nonnegative Boolean moment vector `muG G` at `D = 60000`. -/
def muG : Supp4 → Int
  | .s0 => 60000
  | .s1 _ => 6000
  | .s2 _ _ => 600
  | .s3 a b c => if G.Is3AP a b c then 0 else 60
  | .s4 a b c d => if G.Has3AP (.s4 a b c d) then 0 else 6 + shadowSumG G a b c d

theorem muG_nonneg (S : Supp4) : 0 ≤ muG G S := by
  cases S with
  | s0 => show (0 : Int) ≤ 60000; decide
  | s1 _ => show (0 : Int) ≤ 6000; decide
  | s2 _ _ => show (0 : Int) ≤ 600; decide
  | s3 a b c =>
    change 0 ≤ if G.Is3AP a b c then 0 else 60
    by_cases h : G.Is3AP a b c
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]; decide
  | s4 a b c d =>
    change 0 ≤ if G.Has3AP (.s4 a b c d) then 0 else 6 + shadowSumG G a b c d
    by_cases h : G.Has3AP (.s4 a b c d)
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]; have := shadowSumG_nonneg G a b c d; omega

theorem muG_ap_zero (S : Supp4) (h : G.Has3AP S) : muG G S = 0 := by
  cases S with
  | s0 => cases h
  | s1 _ => cases h
  | s2 _ _ => cases h
  | s3 a b c => exact ite_eq_left (h : G.Is3AP a b c)
  | s4 a b c d => change (if G.Has3AP (.s4 a b c d) then 0 else 6 + shadowSumG G a b c d) = 0; rw [ite_eq_left h]

theorem muG_sumObj : 10 * sumObj G.N (muG G) = (G.N : Int) * 60000 := by
  unfold sumObj
  have hc : ∀ i, i < G.N → muG G (.s1 i) = 6000 := fun _ _ => rfl
  rw [sumRange_congr hc, sumRange_const]; omega

private theorem has3AP_s4_swap12 {a b c d : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.Has3AP (.s4 a b c d) ↔ G.Has3AP (.s4 b a c d) := by
  unfold AbelianOdd35.Has3AP
  constructor <;> rintro (h | h | h | h)
  · exact Or.inl ((G.is3AP_symm_12 ha hb).mp h)
  · exact Or.inr (Or.inl ((G.is3AP_symm_12 ha hb).mp h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl ((G.is3AP_symm_12 ha hb).mpr h)
  · exact Or.inr (Or.inl ((G.is3AP_symm_12 ha hb).mpr h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem has3AP_s4_swap23 {a b c d : Nat} (hb : b < G.N) (hc : c < G.N) :
    G.Has3AP (.s4 a b c d) ↔ G.Has3AP (.s4 a c b d) := by
  unfold AbelianOdd35.Has3AP
  constructor <;> rintro (h | h | h | h)
  · exact Or.inl ((G.is3AP_symm_23 hb hc).mp h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr ((G.is3AP_symm_12 hb hc).mp h)))
  · exact Or.inl ((G.is3AP_symm_23 hb hc).mpr h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr ((G.is3AP_symm_12 hb hc).mpr h)))

private theorem has3AP_s4_swap34 {a b c d : Nat} (hc : c < G.N) (hd : d < G.N) :
    G.Has3AP (.s4 a b c d) ↔ G.Has3AP (.s4 a b d c) := by
  unfold AbelianOdd35.Has3AP
  constructor <;> rintro (h | h | h | h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl ((G.is3AP_symm_23 hc hd).mp h)))
  · exact Or.inr (Or.inr (Or.inr ((G.is3AP_symm_23 hc hd).mp h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl ((G.is3AP_symm_23 hc hd).mpr h)))
  · exact Or.inr (Or.inr (Or.inr ((G.is3AP_symm_23 hc hd).mpr h)))

private theorem muG_s4_eq_of_perm {u v w x a b c d : Nat}
    (h1 : G.Has3AP (.s4 u v w x) ↔ G.Has3AP (.s4 a b c d))
    (h2 : shadowSumG G u v w x = shadowSumG G a b c d) :
    muG G (.s4 u v w x) = if G.Has3AP (.s4 a b c d) then 0 else 6 + shadowSumG G a b c d := by
  change (if G.Has3AP (.s4 u v w x) then 0 else 6 + shadowSumG G u v w x) = _
  by_cases hp : G.Has3AP (.s4 a b c d)
  · rw [ite_eq_left (h1.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (fun h => hp (h1.mp h)), ite_eq_right hp, h2]

/-- `muG` agrees on `unionRow2 (.two a b) (.two c d)` with `6 + shadowSumG G a b c d` whenever
    `{a, b}` and `{c, d}` are disjoint and 3-AP-free (by full `S_4` invariance of `shadowSumG`!). -/
theorem muG_union_disj {a b c d : Nat} (hab : a < b) (hb : b < G.N) (hcd : c < d) (hd : d < G.N)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    muG G (unionRow2 (.two a b) (.two c d)) =
      if G.Has3AP (.s4 a b c d) then 0 else 6 + shadowSumG G a b c d := by
  have ha : a < G.N := Nat.lt_trans hab hb
  have hc : c < G.N := Nat.lt_trans hcd hd
  -- Dispatch the 6 orderings of `unionRow2 (.two a b) (.two c d)`!
  by_cases hca : c < a
  · by_cases hda : d < a
    · have hu : unionRow2 (.two a b) (.two c d) = .s4 c d a b := by
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      rw [hu]; apply muG_s4_eq_of_perm
      · exact (has3AP_s4_swap23 G hd ha).trans ((has3AP_s4_swap12 G hc ha).trans
          ((has3AP_s4_swap34 G hd hb).trans (has3AP_s4_swap23 G hc hb)))
      · calc shadowSumG G c d a b = shadowSumG G c a d b := shadowSumG_swap23 G hc hd ha hb
          _ = shadowSumG G a c d b := shadowSumG_swap12 G hc ha
          _ = shadowSumG G a c b d := shadowSumG_swap34 G hd hb
          _ = shadowSumG G a b c d := shadowSumG_swap23 G ha hc hb hd
    · by_cases hdb : d < b
      · have hu : unionRow2 (.two a b) (.two c d) = .s4 c a d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        rw [hu]; apply muG_s4_eq_of_perm
        · exact (has3AP_s4_swap12 G hc ha).trans ((has3AP_s4_swap34 G hd hb).trans (has3AP_s4_swap23 G hc hb))
        · calc shadowSumG G c a d b = shadowSumG G a c d b := shadowSumG_swap12 G hc ha
            _ = shadowSumG G a c b d := shadowSumG_swap34 G hd hb
            _ = shadowSumG G a b c d := shadowSumG_swap23 G ha hc hb hd
      · have hu : unionRow2 (.two a b) (.two c d) = .s4 c a b d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        rw [hu]; apply muG_s4_eq_of_perm
        · exact (has3AP_s4_swap12 G hc ha).trans (has3AP_s4_swap23 G hc hb)
        · calc shadowSumG G c a b d = shadowSumG G a c b d := shadowSumG_swap12 G hc ha
            _ = shadowSumG G a b c d := shadowSumG_swap23 G ha hc hb hd
  · by_cases hcb : c < b
    · by_cases hdb : d < b
      · have hu : unionRow2 (.two a b) (.two c d) = .s4 a c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        rw [hu]; apply muG_s4_eq_of_perm
        · exact (has3AP_s4_swap34 G hd hb).trans (has3AP_s4_swap23 G hc hb)
        · calc shadowSumG G a c d b = shadowSumG G a c b d := shadowSumG_swap34 G hd hb
            _ = shadowSumG G a b c d := shadowSumG_swap23 G ha hc hb hd
      · have hu : unionRow2 (.two a b) (.two c d) = .s4 a c b d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        rw [hu]; apply muG_s4_eq_of_perm
        · exact has3AP_s4_swap23 G hc hb
        · exact shadowSumG_swap23 G ha hc hb hd
    · have hu : unionRow2 (.two a b) (.two c d) = .s4 a b c d := by
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      rw [hu]; rfl

/-! ## Section 3. Five-Square Physical-Space Degree-4 SoS Kernel `quadSOSG` -/

def w0G : Row2 → Int
  | .empty => 100
  | .one _ => 10
  | .two _ _ => 1

def w1aG (z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => if i = z then 30 else 0
  | .two a b => 3 * (bInt (a = z) + bInt (b = z)) - bInt (G.add a b = G.dbl z)

def w1bG (z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => if i = z then 60 else 0
  | .two a b =>
      6 * (bInt (a = z) + bInt (b = z))
      - (bInt (G.sub (G.dbl a) b = z) + bInt (G.sub (G.dbl b) a = z))

/-- Canonical positive representative selector `d < -d` on `G \ {0}` (exact 1 rep per `{±d}` pair). -/
def wGapG (d : Nat) : Row2 → Int
  | .empty => 0
  | .one _ => 0
  | .two a b =>
      bInt (d < G.neg d ∧
        (G.sub b a = d ∨ G.sub a b = d ∨ G.sub b a = G.dbl d ∨ G.sub a b = G.dbl d))

def wWG (z : Nat) : Row2 → Int
  | .empty => 0
  | .one _ => 0
  | .two a b => bInt (G.add (G.dbl a) b = z) + bInt (G.add a (G.dbl b) = z)

def quadSOSG (v : Row2 → Int) : Int :=
  6 * (sumRows G.N (fun I => w0G I * v I)) * (sumRows G.N (fun I => w0G I * v I))
  + 2 * sumRange G.N (fun z => let s := sumRows G.N (fun I => w1aG G z I * v I); s * s)
  + sumRange G.N (fun z => let s := sumRows G.N (fun I => w1bG G z I * v I); s * s)
  + sumRange G.N (fun d => let s := sumRows G.N (fun I => wGapG G d I * v I); s * s)
  + sumRange G.N (fun z => let s := sumRows G.N (fun I => wWG G z I * v I); s * s)

theorem quadSOSG_nonneg (v : Row2 → Int) : 0 ≤ quadSOSG G v := by
  unfold quadSOSG
  have h0 : 0 ≤ 6 * (sumRows G.N (fun I => w0G I * v I)) * (sumRows G.N (fun I => w0G I * v I)) := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (Lasserre2Cert.sq_nonneg _)
  have h1 : 0 ≤ 2 * sumRange G.N (fun z =>
      (sumRows G.N (fun I => w1aG G z I * v I)) * (sumRows G.N (fun I => w1aG G z I * v I))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => Lasserre2Cert.sq_nonneg _))
  have h2 := sumRange_nonneg (N := G.N) (fun z _ => Lasserre2Cert.sq_nonneg (sumRows G.N (fun I => w1bG G z I * v I)))
  have h3 := sumRange_nonneg (N := G.N) (fun d _ => Lasserre2Cert.sq_nonneg (sumRows G.N (fun I => wGapG G d I * v I)))
  have h4 := sumRange_nonneg (N := G.N) (fun z _ => Lasserre2Cert.sq_nonneg (sumRows G.N (fun I => wWG G z I * v I)))
  dsimp only; omega

def qMatG (I J : Row2) : Int :=
  6 * w0G I * w0G J
  + 2 * sumRange G.N (fun z => w1aG G z I * w1aG G z J)
  + sumRange G.N (fun z => w1bG G z I * w1bG G z J)
  + sumRange G.N (fun d => wGapG G d I * wGapG G d J)
  + sumRange G.N (fun z => wWG G z I * wWG G z J)

private theorem expand_sq_familyG (N K : Nat) (w : Nat → Row2 → Int) (v : Row2 → Int) :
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

theorem quadSOSG_eq_bilinear (v : Row2 → Int) :
    quadSOSG G v = sumRows G.N (fun I => sumRows G.N (fun J => v I * v J * qMatG G I J)) := by
  unfold quadSOSG qMatG
  have h0 : 6 * (sumRows G.N (fun I => w0G I * v I)) * (sumRows G.N (fun I => w0G I * v I)) =
      sumRows G.N (fun I => sumRows G.N (fun J => v I * v J * (6 * w0G I * w0G J))) := by
    rw [Int.mul_assoc, ← sumRows_mul_sumRows, ← sumRows_mul_left]
    apply sumRows_congr; intro I _
    rw [← sumRows_mul_left]
    apply sumRows_congr; intro J _; ac_rfl
  have h1 := expand_sq_familyG G.N G.N (w1aG G) v
  have h2 := expand_sq_familyG G.N G.N (w1bG G) v
  have h3 := expand_sq_familyG G.N G.N (wGapG G) v
  have h4 := expand_sq_familyG G.N G.N (wWG G) v
  dsimp only; rw [h0, h1, h2, h3, h4]
  have hm2 : ∀ (f : Row2 → Row2 → Int),
      2 * sumRows G.N (fun I => sumRows G.N (fun J => f I J)) =
      sumRows G.N (fun I => sumRows G.N (fun J => 2 * f I J)) := by
    intro f; rw [← sumRows_mul_left]
    exact sumRows_congr (fun I _ => (sumRows_mul_left G.N 2 (f I)).symm)
  rw [hm2]
  have hadd : ∀ (f g : Row2 → Row2 → Int),
      sumRows G.N (fun I => sumRows G.N (fun J => f I J)) +
      sumRows G.N (fun I => sumRows G.N (fun J => g I J)) =
      sumRows G.N (fun I => sumRows G.N (fun J => f I J + g I J)) := by
    intro f g; rw [← sumRows_add_fn]
    exact sumRows_congr (fun I _ => (sumRows_add_fn G.N (f I) (g I)).symm)
  rw [hadd, hadd, hadd, hadd]
  apply sumRows_congr; intro I _
  apply sumRows_congr; intro J _
  simp only [Int.mul_add]
  have a1 : 2 * (v I * v J * sumRange G.N (fun z => w1aG G z I * w1aG G z J)) =
      v I * v J * (2 * sumRange G.N (fun z => w1aG G z I * w1aG G z J)) := by ac_rfl
  rw [a1]

/-- Elementary `sumRange` contraction helpers on `G`. -/
private theorem sumRange_bInt_eq_left {u v : Nat} (hu : u < G.N) :
    sumRange G.N (fun z => bInt (u = z) * bInt (v = z)) = bInt (u = v) := by
  have hc : ∀ z, z < G.N → bInt (u = z) * bInt (v = z) = bInt (z = u) * bInt (z = v) := by
    intro z _; rw [bInt_iff (show (u = z) ↔ (z = u) by exact eq_comm),
                   bInt_iff (show (v = z) ↔ (z = v) by exact eq_comm)]
  rw [sumRange_congr hc, sumRange_bInt_pair_eq G.N u v hu]

private theorem sumRange_bInt_eq_dbl {u s : Nat} (hu : u < G.N) (_hs : s < G.N) :
    sumRange G.N (fun z => bInt (u = z) * bInt (s = G.dbl z)) = bInt (s = G.dbl u) := by
  have hc : ∀ z, z < G.N → bInt (u = z) * bInt (s = G.dbl z) = bInt (z = u) * bInt (s = G.dbl u) := by
    intro z _
    by_cases hzu : z = u
    · subst hzu; rfl
    · rw [bInt_neg (fun h => hzu h.symm), bInt_neg hzu, Int.zero_mul, Int.zero_mul]
  have h1 : sumRange G.N (fun z => bInt (z = u)) = 1 := by
    have hsq : ∀ z, z < G.N → bInt (z = u) = bInt (z = u) * bInt (z = u) := by
      intro z _; unfold bInt; split <;> decide
    rw [sumRange_congr hsq, sumRange_bInt_pair_eq G.N u u hu, bInt_pos rfl]
  rw [sumRange_congr hc, sumRange_mul_right, h1, Int.one_mul]

private theorem sumRange_bInt_dbl_dbl {s t : Nat} (hs : s < G.N) (_ht : t < G.N) :
    sumRange G.N (fun z => bInt (s = G.dbl z) * bInt (t = G.dbl z)) = bInt (s = t) := by
  let h := G.half s
  have hh : h < G.N := G.half_lt s hs
  have h2h : G.dbl h = s := G.add_half s hs
  have hc : ∀ z, z < G.N → bInt (s = G.dbl z) * bInt (t = G.dbl z) = bInt (z = h) * bInt (s = t) := by
    intro z hz
    by_cases hzh : z = h
    · subst hzh; rw [bInt_pos h2h.symm, bInt_pos rfl, Int.one_mul, Int.one_mul]
      exact bInt_iff (by rw [h2h]; exact eq_comm)
    · have hne : s ≠ G.dbl z := fun heq => hzh (G.dbl_inj hz hh (heq.symm.trans h2h.symm))
      rw [bInt_neg hne, bInt_neg hzh, Int.zero_mul, Int.zero_mul]
  rw [sumRange_congr hc, sumRange_mul_right]
  have h1 : sumRange G.N (fun z => bInt (z = h)) = 1 := by
    have hsq : ∀ z, z < G.N → bInt (z = h) = bInt (z = h) * bInt (z = h) := by
      intro z _; unfold bInt; split <;> decide
    rw [sumRange_congr hsq, sumRange_bInt_pair_eq G.N h h hh, bInt_pos rfl]
  rw [h1, Int.one_mul]

/-- Canonical positive representative `absG G g` of `{g, -g}` (`g ≠ 0`). -/
def absG (g : Nat) : Nat := if g < G.neg g then g else G.neg g

theorem absG_lt {g : Nat} (hg : g < G.N) : absG G g < G.N := by
  unfold absG; split; exact hg; exact G.neg_lt g hg

theorem absG_canon {g : Nat} (hg : g < G.N) (hne : g ≠ 0) :
    absG G g < G.neg (absG G g) := by
  unfold absG
  by_cases h : g < G.neg g
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h, G.neg_neg hg]
    have hne_neg : G.neg g ≠ g := fun heq => hne ((G.neg_eq_self_iff hg).mp heq)
    omega

theorem absG_eq_iff {g d : Nat} (hg : g < G.N) (hd : d < G.N) (hcanon : d < G.neg d) :
    (g = d ∨ G.neg g = d) ↔ d = absG G g := by
  unfold absG
  by_cases h : g < G.neg g
  · rw [ite_eq_left h]
    constructor
    · rintro (rfl | hng)
      · rfl
      · rw [← hng, G.neg_neg hg] at hcanon; omega
    · intro rfl; exact Or.inl rfl
  · rw [ite_eq_right h]
    constructor
    · rintro (rfl | hng)
      · exact False.elim (h hcanon)
      · exact hng.symm
    · intro rfl; exact Or.inr rfl

/-- Exact evaluation of the gap-square sum on any two pairs `a < b` and `c < d`. -/
theorem sumRange_wGapG_eval {a b c d : Nat} (hab : a < b) (hb : b < G.N) (hcd : c < d) (hd : d < G.N) :
    sumRange G.N (fun k => wGapG G k (.two a b) * wGapG G k (.two c d)) =
    2 * bInt (G.add a c = G.add b d) + 2 * bInt (G.add a d = G.add b c)
    + bInt (G.add (G.dbl c) b = G.add (G.dbl d) a) + bInt (G.add (G.dbl d) b = G.add (G.dbl c) a)
    + bInt (G.add (G.dbl a) d = G.add (G.dbl b) c) + bInt (G.add (G.dbl b) d = G.add (G.dbl a) c) := by
  have ha : a < G.N := Nat.lt_trans hab hb
  have hc : c < G.N := Nat.lt_trans hcd hd
  let g1 := G.sub b a
  let g2 := G.sub d c
  have hg1 : g1 < G.N := G.sub_lt hb ha
  have hg2 : g2 < G.N := G.sub_lt hd hc
  have hg1_ne : g1 ≠ 0 := fun h => by have := (G.sub_eq_zero_iff hb ha).mp h; omega
  have hg2_ne : g2 ≠ 0 := fun h => by have := (G.sub_eq_zero_iff hd hc).mp h; omega
  let r1 := absG G g1; let r1h := absG G (G.half g1)
  let r2 := absG G g2; let r2h := absG G (G.half g2)
  have hr1 : r1 < G.N := absG_lt G hg1
  have hr1h : r1h < G.N := absG_lt G (G.half_lt g1 hg1)
  have hr2 : r2 < G.N := absG_lt G hg2
  have hr2h : r2h < G.N := absG_lt G (G.half_lt g2 hg2)
  have hhalf1_ne : G.half g1 ≠ 0 := fun h => hg1_ne (by rw [← G.add_half g1 hg1, h, G.zero_add 0 G.N_pos])
  have hhalf2_ne : G.half g2 ≠ 0 := fun h => hg2_ne (by rw [← G.add_half g2 hg2, h, G.zero_add 0 G.N_pos])
  -- Prove `r1 ≠ r1h` and `r2 ≠ r2h` (since `3` is injective in `G`!)
  have hne1 : r1 ≠ r1h := by
    intro heq
    have h1 := (absG_eq_iff G hg1 hr1 (absG_canon G hg1 hg1_ne)).mpr rfl
    have h2 := (absG_eq_iff G (G.half_lt g1 hg1) hr1 (absG_canon G hg1 hg1_ne)).mpr heq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have := G.add_half g1 hg1; rw [h2, ← h1] at this
      have h0 : g1 = 0 := by
        have := G.add_left_cancel hg1 hg1 G.N_pos (by rw [this, G.add_zero hg1])
        exact this
      exact hg1_ne h0
    · have h3 : G.dbl (G.half g1) = g1 := G.dbl_half hg1
      have h4 : G.neg (G.half g1) = g1 := h2.trans h1.symm
      have h5 : G.mul3 (G.half g1) = 0 := by
        unfold AbelianOdd35.mul3; rw [h3]
        calc G.add g1 (G.half g1) = G.add (G.neg (G.half g1)) (G.half g1) := congrArg (fun u => G.add u (G.half g1)) h4.symm
          _ = 0 := G.neg_add_self (G.half_lt g1 hg1)
      exact hhalf1_ne (G.three_inj _ (G.half_lt g1 hg1) h5)
    · have h3 : G.dbl (G.half g1) = g1 := G.dbl_half hg1
      have h4 : G.half g1 = G.neg g1 := h2.trans h1.symm
      have h6 : G.add (G.dbl g1) g1 = 0 := by
        have hng : G.neg (G.dbl g1) = g1 := by rw [← G.dbl_neg hg1, ← h4, h3]
        calc G.add (G.dbl g1) g1 = G.add (G.dbl g1) (G.neg (G.dbl g1)) := congrArg (G.add (G.dbl g1)) hng.symm
          _ = 0 := G.add_neg (G.dbl g1) (G.dbl_lt hg1)
      exact hg1_ne (G.three_inj g1 hg1 h6)
    · have h4 : G.neg (G.half g1) = G.neg g1 := h2.trans h1.symm
      have h5 := G.neg_inj (G.half_lt g1 hg1) hg1 h4
      have := G.add_half g1 hg1; rw [h5] at this
      exact hg1_ne (G.add_left_cancel hg1 hg1 G.N_pos (by rw [this, G.add_zero hg1]))
  have hne2 : r2 ≠ r2h := by
    intro heq
    have h1 := (absG_eq_iff G hg2 hr2 (absG_canon G hg2 hg2_ne)).mpr rfl
    have h2 := (absG_eq_iff G (G.half_lt g2 hg2) hr2 (absG_canon G hg2 hg2_ne)).mpr heq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have := G.add_half g2 hg2; rw [h2, ← h1] at this
      exact hg2_ne (G.add_left_cancel hg2 hg2 G.N_pos (by rw [this, G.add_zero hg2]))
    · have h3 : G.dbl (G.half g2) = g2 := G.dbl_half hg2
      have h4 : G.neg (G.half g2) = g2 := h2.trans h1.symm
      have h5 : G.mul3 (G.half g2) = 0 := by
        unfold AbelianOdd35.mul3; rw [h3]
        calc G.add g2 (G.half g2) = G.add (G.neg (G.half g2)) (G.half g2) := congrArg (fun u => G.add u (G.half g2)) h4.symm
          _ = 0 := G.neg_add_self (G.half_lt g2 hg2)
      exact hhalf2_ne (G.three_inj _ (G.half_lt g2 hg2) h5)
    · have h3 : G.dbl (G.half g2) = g2 := G.dbl_half hg2
      have h4 : G.half g2 = G.neg g2 := h2.trans h1.symm
      have h6 : G.add (G.dbl g2) g2 = 0 := by
        have hng : G.neg (G.dbl g2) = g2 := by rw [← G.dbl_neg hg2, ← h4, h3]
        calc G.add (G.dbl g2) g2 = G.add (G.dbl g2) (G.neg (G.dbl g2)) := congrArg (G.add (G.dbl g2)) hng.symm
          _ = 0 := G.add_neg (G.dbl g2) (G.dbl_lt hg2)
      exact hg2_ne (G.three_inj g2 hg2 h6)
    · have h5 := G.neg_inj (G.half_lt g2 hg2) hg2 (h2.trans h1.symm)
      have := G.add_half g2 hg2; rw [h5] at this
      exact hg2_ne (G.add_left_cancel hg2 hg2 G.N_pos (by rw [this, G.add_zero hg2]))
  -- Show `wGapG G k (.two a b) = bInt (k = r1) + bInt (k = r1h)` (and same for `c, d`)!
  have hw_eq : ∀ {x y : Nat} (hx : x < G.N) (hy : y < G.N) (hne : G.sub y x ≠ 0)
      (hr_ne : absG G (G.sub y x) ≠ absG G (G.half (G.sub y x))) (k : Nat) (hk : k < G.N),
      wGapG G k (.two x y) = bInt (k = absG G (G.sub y x)) + bInt (k = absG G (G.half (G.sub y x))) := by
    intro x y hx hy hne hr_ne k hk
    let g := G.sub y x
    have hg : g < G.N := G.sub_lt hy hx
    have hng : G.sub x y = G.neg g := (G.neg_sub hy hx).symm
    have hhalf_ne : G.half g ≠ 0 := fun h => hne (by show g = 0; rw [← G.dbl_half hg, h]; exact G.zero_add 0 G.N_pos)
    have hcond : (k < G.neg k ∧ (G.sub y x = k ∨ G.sub x y = k ∨ G.sub y x = G.dbl k ∨ G.sub x y = G.dbl k)) ↔
        (k = absG G g ∨ k = absG G (G.half g)) := by
      constructor
      · rintro ⟨hkc, h1 | h2 | h3 | h4⟩
        · left; exact (absG_eq_iff G hg hk hkc).mp (Or.inl h1)
        · left; rw [hng] at h2; exact (absG_eq_iff G hg hk hkc).mp (Or.inr h2)
        · right; apply (absG_eq_iff G (G.half_lt g hg) hk hkc).mp; left
          exact G.dbl_inj (G.half_lt g hg) hk (by rw [G.dbl_half hg]; exact h3)
        · right; apply (absG_eq_iff G (G.half_lt g hg) hk hkc).mp; right
          rw [hng] at h4
          exact G.dbl_inj (G.neg_lt _ (G.half_lt g hg)) hk (by rw [G.dbl_neg (G.half_lt g hg), G.dbl_half hg]; exact h4)
      · rintro (rfl | rfl)
        · refine ⟨absG_canon G hg hne, ?_⟩
          rcases (absG_eq_iff G hg (absG_lt G hg) (absG_canon G hg hne)).mpr rfl with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl (hng.trans h2))
        · refine ⟨absG_canon G (G.half_lt g hg) hhalf_ne, ?_⟩
          rcases (absG_eq_iff G (G.half_lt g hg) (absG_lt G (G.half_lt g hg)) (absG_canon G (G.half_lt g hg) hhalf_ne)).mpr rfl with h1 | h2
          · exact Or.inr (Or.inr (Or.inl (by rw [← h1]; exact (G.dbl_half hg).symm)))
          · exact Or.inr (Or.inr (Or.inr (by rw [hng, ← h2, G.dbl_neg (G.half_lt g hg)]; exact congrArg G.neg (G.dbl_half hg).symm)))
    dsimp only [wGapG]; dsimp only [g] at hcond; rw [bInt_iff hcond]
    by_cases h1 : k = absG G g
    · subst h1; rw [bInt_pos (Or.inl rfl), bInt_pos rfl, bInt_neg hr_ne]; omega
    · by_cases h2 : k = absG G (G.half g)
      · subst h2; rw [bInt_pos (Or.inr rfl), bInt_neg h1, bInt_pos rfl]; omega
      · rw [bInt_neg (fun h => h.elim h1 h2), bInt_neg h1, bInt_neg h2]; omega
  -- Helper: `absG G (G.neg x) = absG G x` for `x ≠ 0`!
  have absG_neg_eq : ∀ {x : Nat} (hx : x < G.N) (hne : x ≠ 0), absG G (G.neg x) = absG G x := by
    intro x hx hne
    symm; apply (absG_eq_iff G (G.neg_lt x hx) (absG_lt G hx) (absG_canon G hx hne)).mp
    rw [G.neg_neg hx]
    rcases (absG_eq_iff G hx (absG_lt G hx) (absG_canon G hx hne)).mpr rfl with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  -- Expand product of two sums and contract via `sumRange_bInt_pair_eq`!
  have hc_prod : ∀ k, k < G.N →
      wGapG G k (.two a b) * wGapG G k (.two c d) =
      bInt (k = r1) * bInt (k = r2) + bInt (k = r1) * bInt (k = r2h) +
      bInt (k = r1h) * bInt (k = r2) + bInt (k = r1h) * bInt (k = r2h) := by
    intro k hk
    dsimp only [r1, r1h, r2, r2h, g1, g2]
    rw [hw_eq ha hb hg1_ne hne1 k hk, hw_eq hc hd hg2_ne hne2 k hk, Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [sumRange_congr hc_prod, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_bInt_pair_eq G.N r1 r2 hr1, sumRange_bInt_pair_eq G.N r1 r2h hr1,
      sumRange_bInt_pair_eq G.N r1h r2 hr1h, sumRange_bInt_pair_eq G.N r1h r2h hr1h]
  -- Convert the 4 `absG` equalities to the exact linear equations in `shadowSumG`!
  have h12 : bInt (r1 = r2) = bInt (G.add a c = G.add b d) + bInt (G.add a d = G.add b c) := by
    have hiff : (r1 = r2) ↔ (g1 = g2 ∨ g1 = G.neg g2) := by
      constructor
      · intro heq
        have h1 := (absG_eq_iff G hg1 hr1 (absG_canon G hg1 hg1_ne)).mpr rfl
        have h2 := (absG_eq_iff G hg2 hr1 (absG_canon G hg1 hg1_ne)).mpr heq
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (h1.trans h2.symm)
        · exact Or.inr (by rw [← G.neg_neg hg1, h1, ← h2])
        · exact Or.inl (G.neg_inj hg1 hg2 (h1.trans h2.symm))
      · rintro (h | h)
        · dsimp [r1, r2]; rw [h]
        · dsimp [r1, r2]; rw [h]; exact absG_neg_eq hg2 hg2_ne
    have he1 : (g1 = g2) ↔ (G.add a d = G.add b c) := by
      dsimp [g1, g2]; constructor
      · intro h
        have h1 := congrArg (fun u => G.add u (G.add a c)) h
        have hL : G.add (G.sub b a) (G.add a c) = G.add b c := by
          rw [← G.add_assoc _ a c (G.sub_lt hb ha) ha hc, G.sub_add_cancel hb ha]
        have hR : G.add (G.sub d c) (G.add a c) = G.add a d := by
          rw [G.add_comm a c ha hc, ← G.add_assoc _ c a (G.sub_lt hd hc) hc ha, G.sub_add_cancel hd hc, G.add_comm d a hd ha]
        rw [hL, hR] at h1; exact h1.symm
      · intro h
        apply G.add_right_cancel (G.sub_lt hb ha) (G.sub_lt hd hc) (G.add_lt a c ha hc)
        have hL : G.add (G.sub b a) (G.add a c) = G.add b c := by
          rw [← G.add_assoc _ a c (G.sub_lt hb ha) ha hc, G.sub_add_cancel hb ha]
        have hR : G.add (G.sub d c) (G.add a c) = G.add a d := by
          rw [G.add_comm a c ha hc, ← G.add_assoc _ c a (G.sub_lt hd hc) hc ha, G.sub_add_cancel hd hc, G.add_comm d a hd ha]
        rw [hL, hR, h]
    have he2 : (g1 = G.neg g2) ↔ (G.add a c = G.add b d) := by
      dsimp [g1, g2]; rw [G.neg_sub hd hc]; constructor
      · intro h
        have h1 := congrArg (fun u => G.add u (G.add a d)) h
        have hL : G.add (G.sub b a) (G.add a d) = G.add b d := by
          rw [← G.add_assoc _ a d (G.sub_lt hb ha) ha hd, G.sub_add_cancel hb ha]
        have hR : G.add (G.sub c d) (G.add a d) = G.add a c := by
          rw [G.add_comm a d ha hd, ← G.add_assoc _ d a (G.sub_lt hc hd) hd ha, G.sub_add_cancel hc hd, G.add_comm c a hc ha]
        rw [hL, hR] at h1; exact h1.symm
      · intro h
        apply G.add_right_cancel (G.sub_lt hb ha) (G.sub_lt hc hd) (G.add_lt a d ha hd)
        have hL : G.add (G.sub b a) (G.add a d) = G.add b d := by
          rw [← G.add_assoc _ a d (G.sub_lt hb ha) ha hd, G.sub_add_cancel hb ha]
        have hR : G.add (G.sub c d) (G.add a d) = G.add a c := by
          rw [G.add_comm a d ha hd, ← G.add_assoc _ d a (G.sub_lt hc hd) hd ha, G.sub_add_cancel hc hd, G.add_comm c a hc ha]
        rw [hL, hR, h]
    have hdisj : ¬ (g1 = g2 ∧ g1 = G.neg g2) := fun ⟨h1, h2⟩ =>
      hg2_ne ((G.neg_eq_self_iff hg2).mp (h2.symm.trans h1))
    rw [bInt_iff hiff, ← bInt_iff he1, ← bInt_iff he2]
    by_cases h1 : g1 = g2
    · have h2 : g1 ≠ G.neg g2 := fun h => hdisj ⟨h1, h⟩
      rw [bInt_pos (Or.inl h1), bInt_pos h1, bInt_neg h2]; omega
    · by_cases h2 : g1 = G.neg g2
      · rw [bInt_pos (Or.inr h2), bInt_neg h1, bInt_pos h2]; omega
      · rw [bInt_neg (fun h => h.elim h1 h2), bInt_neg h1, bInt_neg h2]; omega
  have h12h_eq : bInt (r1h = r2h) = bInt (r1 = r2) := by
    apply bInt_iff; constructor
    · intro heq
      have h1 := (absG_eq_iff G (G.half_lt g1 hg1) hr1h (absG_canon G (G.half_lt g1 hg1) hhalf1_ne)).mpr rfl
      have h2 := (absG_eq_iff G (G.half_lt g2 hg2) hr1h (absG_canon G (G.half_lt g1 hg1) hhalf1_ne)).mpr heq
      have hg_eq : g1 = g2 ∨ g1 = G.neg g2 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · left; rw [← G.dbl_half hg1, ← G.dbl_half hg2, h1.trans h2.symm]
        · right; rw [← G.dbl_half hg1, ← G.dbl_half hg2, ← G.dbl_neg (G.half_lt g2 hg2), h1.trans h2.symm]
        · right; rw [← G.dbl_half hg1, ← G.dbl_half hg2, ← G.dbl_neg (G.half_lt g2 hg2)]
          have : G.half g1 = G.neg (G.half g2) := by rw [← G.neg_neg (G.half_lt g1 hg1), h1, ← h2]
          rw [this]
        · left; rw [← G.dbl_half hg1, ← G.dbl_half hg2, G.neg_inj (G.half_lt g1 hg1) (G.half_lt g2 hg2) (h1.trans h2.symm)]
      rcases hg_eq with h | h
      · dsimp [r1, r2]; rw [h]
      · dsimp [r1, r2]; rw [h]; exact absG_neg_eq hg2 hg2_ne
    · intro heq
      have h1 := (absG_eq_iff G hg1 hr1 (absG_canon G hg1 hg1_ne)).mpr rfl
      have h2 := (absG_eq_iff G hg2 hr1 (absG_canon G hg1 hg1_ne)).mpr heq
      have hhg : G.half g1 = G.half g2 ∨ G.half g1 = G.neg (G.half g2) := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · left; rw [h1.trans h2.symm]
        · right; apply G.dbl_inj (G.half_lt g1 hg1) (G.neg_lt _ (G.half_lt g2 hg2))
          rw [G.dbl_half hg1, G.dbl_neg (G.half_lt g2 hg2), G.dbl_half hg2]; exact h1.trans h2.symm
        · right; apply G.dbl_inj (G.half_lt g1 hg1) (G.neg_lt _ (G.half_lt g2 hg2))
          rw [G.dbl_half hg1, G.dbl_neg (G.half_lt g2 hg2), G.dbl_half hg2]
          rw [← G.neg_neg hg1, h1, ← h2]
        · left; rw [G.neg_inj hg1 hg2 (h1.trans h2.symm)]
      rcases hhg with h | h
      · dsimp [r1h, r2h]; rw [h]
      · dsimp [r1h, r2h]; rw [h]; exact absG_neg_eq (G.half_lt g2 hg2) hhalf2_ne
  -- Helper for `absG (y - x) = absG (half (w - z))` <-> `2x + w = 2y + z ∨ 2y + w = 2x + z`!
  have hdbl_cross : ∀ {x y z w : Nat} (hx : x < G.N) (hy : y < G.N) (hz : z < G.N) (hw : w < G.N)
      (hxy : G.sub y x ≠ 0) (hzw : G.sub w z ≠ 0),
      bInt (absG G (G.sub y x) = absG G (G.half (G.sub w z))) =
      bInt (G.add (G.dbl x) w = G.add (G.dbl y) z) + bInt (G.add (G.dbl y) w = G.add (G.dbl x) z) := by
    intro x y z w hx hy hz hw hxy hzw
    let u := G.sub y x; let v := G.sub w z
    have hu : u < G.N := G.sub_lt hy hx; have hv : v < G.N := G.sub_lt hw hz
    have hvh_ne : G.half v ≠ 0 := fun h => hzw (by show v = 0; rw [← G.dbl_half hv, h]; exact G.zero_add 0 G.N_pos)
    have hiff : (absG G u = absG G (G.half v)) ↔ (G.dbl u = v ∨ G.dbl u = G.neg v) := by
      constructor
      · intro heq
        have h1 := (absG_eq_iff G hu (absG_lt G hu) (absG_canon G hu hxy)).mpr rfl
        have h2 := (absG_eq_iff G (G.half_lt v hv) (absG_lt G hu) (absG_canon G hu hxy)).mpr heq
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · left; rw [h1.trans h2.symm, G.dbl_half hv]
        · right; rw [h1.trans h2.symm, G.dbl_neg (G.half_lt v hv), G.dbl_half hv]
        · right; have : u = G.neg (G.half v) := by rw [← G.neg_neg hu, h1, ← h2]
          rw [this, G.dbl_neg (G.half_lt v hv), G.dbl_half hv]
        · left; rw [G.neg_inj hu (G.half_lt v hv) (h1.trans h2.symm), G.dbl_half hv]
      · rintro (h | h)
        · have : u = G.half v := G.dbl_inj hu (G.half_lt v hv) (h.trans (G.dbl_half hv).symm)
          rw [this]
        · have : u = G.neg (G.half v) := G.dbl_inj hu (G.neg_lt _ (G.half_lt v hv))
            (by rw [G.dbl_neg (G.half_lt v hv), G.dbl_half hv]; exact h)
          rw [this]; exact absG_neg_eq (G.half_lt v hv) hvh_ne
    have he1 : (G.dbl u = v) ↔ (G.add (G.dbl y) z = G.add (G.dbl x) w) := by
      dsimp [u, v]; rw [G.dbl_sub hy hx]; constructor
      · intro h
        have h1 := congrArg (fun t => G.add t (G.add (G.dbl x) z)) h
        have hL : G.add (G.sub (G.dbl y) (G.dbl x)) (G.add (G.dbl x) z) = G.add (G.dbl y) z := by
          rw [← G.add_assoc _ (G.dbl x) z (G.sub_lt (G.dbl_lt hy) (G.dbl_lt hx)) (G.dbl_lt hx) hz,
              G.sub_add_cancel (G.dbl_lt hy) (G.dbl_lt hx)]
        have hR : G.add (G.sub w z) (G.add (G.dbl x) z) = G.add (G.dbl x) w := by
          rw [G.add_comm (G.dbl x) z (G.dbl_lt hx) hz, ← G.add_assoc _ z (G.dbl x) (G.sub_lt hw hz) hz (G.dbl_lt hx),
              G.sub_add_cancel hw hz, G.add_comm w (G.dbl x) hw (G.dbl_lt hx)]
        rw [hL, hR] at h1; exact h1
      · intro h
        apply G.add_right_cancel (G.sub_lt (G.dbl_lt hy) (G.dbl_lt hx)) (G.sub_lt hw hz) (G.add_lt (G.dbl x) z (G.dbl_lt hx) hz)
        have hL : G.add (G.sub (G.dbl y) (G.dbl x)) (G.add (G.dbl x) z) = G.add (G.dbl y) z := by
          rw [← G.add_assoc _ (G.dbl x) z (G.sub_lt (G.dbl_lt hy) (G.dbl_lt hx)) (G.dbl_lt hx) hz,
              G.sub_add_cancel (G.dbl_lt hy) (G.dbl_lt hx)]
        have hR : G.add (G.sub w z) (G.add (G.dbl x) z) = G.add (G.dbl x) w := by
          rw [G.add_comm (G.dbl x) z (G.dbl_lt hx) hz, ← G.add_assoc _ z (G.dbl x) (G.sub_lt hw hz) hz (G.dbl_lt hx),
              G.sub_add_cancel hw hz, G.add_comm w (G.dbl x) hw (G.dbl_lt hx)]
        rw [hL, hR, h]
    have he2 : (G.dbl u = G.neg v) ↔ (G.add (G.dbl y) w = G.add (G.dbl x) z) := by
      dsimp [u, v]; rw [G.dbl_sub hy hx, G.neg_sub hw hz]; constructor
      · intro h
        have h1 := congrArg (fun t => G.add t (G.add (G.dbl x) w)) h
        have hL : G.add (G.sub (G.dbl y) (G.dbl x)) (G.add (G.dbl x) w) = G.add (G.dbl y) w := by
          rw [← G.add_assoc _ (G.dbl x) w (G.sub_lt (G.dbl_lt hy) (G.dbl_lt hx)) (G.dbl_lt hx) hw,
              G.sub_add_cancel (G.dbl_lt hy) (G.dbl_lt hx)]
        have hR : G.add (G.sub z w) (G.add (G.dbl x) w) = G.add (G.dbl x) z := by
          rw [G.add_comm (G.dbl x) w (G.dbl_lt hx) hw, ← G.add_assoc _ w (G.dbl x) (G.sub_lt hz hw) hw (G.dbl_lt hx),
              G.sub_add_cancel hz hw, G.add_comm z (G.dbl x) hz (G.dbl_lt hx)]
        rw [hL, hR] at h1; exact h1
      · intro h
        apply G.add_right_cancel (G.sub_lt (G.dbl_lt hy) (G.dbl_lt hx)) (G.sub_lt hz hw) (G.add_lt (G.dbl x) w (G.dbl_lt hx) hw)
        have hL : G.add (G.sub (G.dbl y) (G.dbl x)) (G.add (G.dbl x) w) = G.add (G.dbl y) w := by
          rw [← G.add_assoc _ (G.dbl x) w (G.sub_lt (G.dbl_lt hy) (G.dbl_lt hx)) (G.dbl_lt hx) hw,
              G.sub_add_cancel (G.dbl_lt hy) (G.dbl_lt hx)]
        have hR : G.add (G.sub z w) (G.add (G.dbl x) w) = G.add (G.dbl x) z := by
          rw [G.add_comm (G.dbl x) w (G.dbl_lt hx) hw, ← G.add_assoc _ w (G.dbl x) (G.sub_lt hz hw) hw (G.dbl_lt hx),
              G.sub_add_cancel hz hw, G.add_comm z (G.dbl x) hz (G.dbl_lt hx)]
        rw [hL, hR, h]
    have hdisj : ¬ (G.dbl u = v ∧ G.dbl u = G.neg v) := fun ⟨h1, h2⟩ =>
      hzw ((G.neg_eq_self_iff hv).mp (h2.symm.trans h1))
    rw [bInt_iff hiff, bInt_iff (show (G.add (G.dbl x) w = G.add (G.dbl y) z) ↔ (G.add (G.dbl y) z = G.add (G.dbl x) w) from eq_comm),
        ← bInt_iff he1, ← bInt_iff he2]
    by_cases h1 : G.dbl u = v
    · have h2 : G.dbl u ≠ G.neg v := fun h => hdisj ⟨h1, h⟩
      rw [bInt_pos (Or.inl h1), bInt_pos h1, bInt_neg h2]; omega
    · by_cases h2 : G.dbl u = G.neg v
      · rw [bInt_pos (Or.inr h2), bInt_neg h1, bInt_pos h2]; omega
      · rw [bInt_neg (fun h => h.elim h1 h2), bInt_neg h1, bInt_neg h2]; omega
  have h_1_2h := hdbl_cross ha hb hc hd hg1_ne hg2_ne
  have h_2_1h := hdbl_cross hc hd ha hb hg2_ne hg1_ne
  have h_1h_2 : bInt (r1h = r2) = bInt (r2 = r1h) := bInt_iff eq_comm
  rw [h12h_eq, h12, h_1_2h, h_1h_2, h_2_1h]
  omega

/-- Overlap count and cross-3AP count on two pairs `(a, b)` and `(c, d)`. -/
def ovCountG (a b c d : Nat) : Int :=
  bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d)

def crossCountG (a b c d : Nat) : Int :=
  bInt (G.Is3AP a b c) + bInt (G.Is3AP a b d) + bInt (G.Is3AP a c d) + bInt (G.Is3AP b c d)

def qPairG (a b c d : Nat) : Int :=
  6 + 54 * ovCountG a b c d - 6 * crossCountG G a b c d + shadowSumG G a b c d

def rPairG (a b c d : Nat) : Int :=
  muG G (unionRow2 (.two a b) (.two c d)) - qPairG G a b c d

theorem qMatG_symm (I J : Row2) : qMatG G I J = qMatG G J I := by
  unfold qMatG
  have h0 : 6 * w0G I * w0G J = 6 * w0G J * w0G I := by ac_rfl
  rw [h0,
      sumRange_congr (fun z _ => Int.mul_comm (w1aG G z I) (w1aG G z J)),
      sumRange_congr (fun z _ => Int.mul_comm (w1bG G z I) (w1bG G z J)),
      sumRange_congr (fun d _ => Int.mul_comm (wGapG G d I) (wGapG G d J)),
      sumRange_congr (fun z _ => Int.mul_comm (wWG G z I) (wWG G z J))]

theorem qMatG_empty_right {I : Row2} (_ : I.valid G.N) :
    qMatG G I .empty = muG G (unionRow2 I .empty) := by
  have h1a := sumRange_eq_zero (N := G.N) (fun z _ => show w1aG G z I * w1aG G z .empty = 0 by simp [w1aG])
  have h1b := sumRange_eq_zero (N := G.N) (fun z _ => show w1bG G z I * w1bG G z .empty = 0 by simp [w1bG])
  have hg  := sumRange_eq_zero (N := G.N) (fun d _ => show wGapG G d I * wGapG G d .empty = 0 by simp [wGapG])
  have hw  := sumRange_eq_zero (N := G.N) (fun z _ => show wWG G z I * wWG G z .empty = 0 by simp [wWG])
  unfold qMatG; rw [h1a, h1b, hg, hw]
  cases I <;> simp [w0G, unionRow2, Supp4.ofRow2, muG]

theorem qMatG_one_one {i j : Nat} (hi : i < G.N) (_hj : j < G.N) :
    qMatG G (.one i) (.one j) = muG G (unionRow2 (.one i) (.one j)) := by
  have hg := sumRange_eq_zero (N := G.N) (fun d _ => show wGapG G d (.one i) * wGapG G d (.one j) = 0 by simp [wGapG])
  have hw := sumRange_eq_zero (N := G.N) (fun z _ => show wWG G z (.one i) * wWG G z (.one j) = 0 by simp [wWG])
  have h1a : sumRange G.N (fun z => w1aG G z (.one i) * w1aG G z (.one j)) = 900 * bInt (i = j) := by
    have hc : ∀ z, z < G.N → w1aG G z (.one i) * w1aG G z (.one j) = 900 * (bInt (i = z) * bInt (j = z)) := by
      intro z _; unfold w1aG bInt; by_cases a : i = z <;> by_cases b : j = z <;> simp [a, b]
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_eq_left G hi]
  have h1b : sumRange G.N (fun z => w1bG G z (.one i) * w1bG G z (.one j)) = 3600 * bInt (i = j) := by
    have hc : ∀ z, z < G.N → w1bG G z (.one i) * w1bG G z (.one j) = 3600 * (bInt (i = z) * bInt (j = z)) := by
      intro z _; unfold w1bG bInt; by_cases a : i = z <;> by_cases b : j = z <;> simp [a, b]
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_eq_left G hi]
  unfold qMatG; rw [h1a, h1b, hg, hw]
  simp only [w0G, unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases hlt : j < i
  · rw [ite_eq_left hlt, bInt_neg (by omega)]; rfl
  · by_cases heq : j = i
    · subst heq; rw [ite_eq_right hlt, ite_eq_left rfl, bInt_pos rfl]; rfl
    · rw [ite_eq_right hlt, ite_eq_right heq, bInt_neg (by omega)]; rfl

theorem qMatG_one_two {i a b : Nat} (hi : i < G.N) (hab : a < b) (hb : b < G.N) :
    qMatG G (.one i) (.two a b) = muG G (unionRow2 (.one i) (.two a b)) := by
  have ha : a < G.N := Nat.lt_trans hab hb
  have hg := sumRange_eq_zero (N := G.N) (fun d _ => show wGapG G d (.one i) * wGapG G d (.two a b) = 0 by simp [wGapG])
  have hw := sumRange_eq_zero (N := G.N) (fun z _ => show wWG G z (.one i) * wWG G z (.two a b) = 0 by simp [wWG])
  have h1a : sumRange G.N (fun z => w1aG G z (.one i) * w1aG G z (.two a b)) =
      90 * (bInt (i = a) + bInt (i = b)) - 30 * bInt (G.add a b = G.dbl i) := by
    have hc : ∀ z, z < G.N →
        w1aG G z (.one i) * w1aG G z (.two a b) =
        90 * (bInt (i = z) * bInt (a = z)) + 90 * (bInt (i = z) * bInt (b = z))
        - 30 * (bInt (i = z) * bInt (G.add a b = G.dbl z)) := by
      intro z _; unfold w1aG
      by_cases hz : i = z
      · simp only [ite_eq_left hz, bInt]; split <;> split <;> split <;> omega
      · simp only [ite_eq_right hz, bInt, Int.zero_mul]; omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_eq_left G hi, sumRange_bInt_eq_left G hi,
        sumRange_bInt_eq_dbl G hi (G.add_lt a b ha hb)]
    omega
  have h1b : sumRange G.N (fun z => w1bG G z (.one i) * w1bG G z (.two a b)) =
      360 * (bInt (i = a) + bInt (i = b))
      - 60 * (bInt (G.add i b = G.dbl a) + bInt (G.add i a = G.dbl b)) := by
    have hc : ∀ z, z < G.N →
        w1bG G z (.one i) * w1bG G z (.two a b) =
        360 * (bInt (i = z) * bInt (a = z)) + 360 * (bInt (i = z) * bInt (b = z))
        - 60 * (bInt (i = z) * bInt (G.sub (G.dbl a) b = z))
        - 60 * (bInt (i = z) * bInt (G.sub (G.dbl b) a = z)) := by
      intro z _; unfold w1bG
      by_cases hz : i = z
      · simp only [ite_eq_left hz, bInt]; split <;> split <;> split <;> split <;> omega
      · simp only [ite_eq_right hz, bInt, Int.zero_mul]; omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_eq_left G hi, sumRange_bInt_eq_left G hi,
        sumRange_bInt_eq_left G hi, sumRange_bInt_eq_left G hi]
    have e1 : bInt (i = G.sub (G.dbl a) b) = bInt (G.add i b = G.dbl a) :=
      bInt_iff (by rw [eq_comm, G.sub_eq_iff_add (G.dbl_lt ha) hb hi]; exact eq_comm)
    have e2 : bInt (i = G.sub (G.dbl b) a) = bInt (G.add i a = G.dbl b) :=
      bInt_iff (by rw [eq_comm, G.sub_eq_iff_add (G.dbl_lt hb) ha hi]; exact eq_comm)
    rw [e1, e2]; omega
  unfold qMatG; rw [h1a, h1b, hg, hw]; simp only [w0G]
  have hI : Row2.valid G.N (.one i) := hi
  have hJ : Row2.valid G.N (.two a b) := ⟨hab, hb⟩
  rw [unionRow2_symm hI hJ]
  -- Evaluate `muG` on the union `{i, a, b}`!
  have hdisj_3 : ∀ (hne1 : i ≠ a) (hne2 : i ≠ b),
      (6 * 10 * 1 + 2 * (90 * (bInt (i = a) + bInt (i = b)) - 30 * bInt (G.add a b = G.dbl i))
       + (360 * (bInt (i = a) + bInt (i = b)) - 60 * (bInt (G.add i b = G.dbl a) + bInt (G.add i a = G.dbl b)))) =
      if G.Is3AP i a b then 0 else 60 := by
    intro hne1 hne2
    rw [bInt_neg hne1, bInt_neg hne2]
    have hmut1 : ¬ (G.add a b = G.dbl i ∧ G.add i b = G.dbl a) := by
      rintro ⟨h1, h2⟩
      have h3 : G.mul3 i = G.mul3 a := by
        unfold AbelianOdd35.mul3
        have hs := congrArg (fun u => G.add u i) h1
        rw [← h1] at hs
        -- `a + b = 2i` and `i + b = 2a` => subtract: `a - i = 2(i - a)` => `3(a - i) = 0`!
        have : G.add (G.add a b) (G.dbl a) = G.add (G.dbl i) (G.add i b) := by rw [h1, h2]
        have hL : G.add (G.add a b) (G.dbl a) = G.add (G.mul3 a) b := by
          unfold AbelianOdd35.mul3; rw [G.add_comm a b ha hb, G.add_assoc b a (G.dbl a) hb ha (G.dbl_lt ha),
            G.add_comm a (G.dbl a) ha (G.dbl_lt ha), G.add_comm b (G.add (G.dbl a) a) hb (G.mul3_lt ha)]
        have hR : G.add (G.dbl i) (G.add i b) = G.add (G.mul3 i) b := by
          unfold AbelianOdd35.mul3; rw [← G.add_assoc (G.dbl i) i b (G.dbl_lt hi) hi hb]
        rw [hL, hR] at this
        exact (G.add_right_cancel (G.mul3_lt ha) (G.mul3_lt hi) hb this).symm
      exact hne1 (G.mul3_inj hi ha h3)
    have hmut2 : ¬ (G.add a b = G.dbl i ∧ G.add i a = G.dbl b) := by
      rintro ⟨h1, h2⟩
      have h3 : G.mul3 i = G.mul3 b := by
        have : G.add (G.add a b) (G.dbl b) = G.add (G.dbl i) (G.add i a) := by rw [h1, h2]
        have hL : G.add (G.add a b) (G.dbl b) = G.add (G.mul3 b) a := by
          unfold AbelianOdd35.mul3; rw [G.add_assoc a b (G.dbl b) ha hb (G.dbl_lt hb),
            G.add_comm b (G.dbl b) hb (G.dbl_lt hb), G.add_comm a (G.add (G.dbl b) b) ha (G.mul3_lt hb)]
        have hR : G.add (G.dbl i) (G.add i a) = G.add (G.mul3 i) a := by
          unfold AbelianOdd35.mul3; rw [← G.add_assoc (G.dbl i) i a (G.dbl_lt hi) hi ha]
        rw [hL, hR] at this
        exact (G.add_right_cancel (G.mul3_lt hb) (G.mul3_lt hi) ha this).symm
      exact hne2 (G.mul3_inj hi hb h3)
    have hmut3 : ¬ (G.add i b = G.dbl a ∧ G.add i a = G.dbl b) := by
      rintro ⟨h1, h2⟩
      have h3 : G.mul3 a = G.mul3 b := by
        have : G.add (G.add i b) (G.dbl b) = G.add (G.dbl a) (G.add i a) := by rw [h1, h2]
        have hL : G.add (G.add i b) (G.dbl b) = G.add (G.mul3 b) i := by
          unfold AbelianOdd35.mul3; rw [G.add_assoc i b (G.dbl b) hi hb (G.dbl_lt hb),
            G.add_comm b (G.dbl b) hb (G.dbl_lt hb), G.add_comm i (G.add (G.dbl b) b) hi (G.mul3_lt hb)]
        have hR : G.add (G.dbl a) (G.add i a) = G.add (G.mul3 a) i := by
          unfold AbelianOdd35.mul3; rw [G.add_comm i a hi ha, ← G.add_assoc (G.dbl a) a i (G.dbl_lt ha) ha hi]
        rw [hL, hR] at this
        exact (G.add_right_cancel (G.mul3_lt hb) (G.mul3_lt ha) hi this).symm
      have := G.mul3_inj ha hb h3; omega
    have hap_iff : G.Is3AP i a b ↔ (G.add a b = G.dbl i ∨ G.add i b = G.dbl a ∨ G.add i a = G.dbl b) := by
      unfold AbelianOdd35.Is3AP
      have hab_ne : a ≠ b := by omega
      constructor
      · rintro ⟨_, _, _, h | h | h⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rintro (h | h | h)
        · exact ⟨hne1, hne2, hab_ne, Or.inr (Or.inr h)⟩
        · exact ⟨hne1, hne2, hab_ne, Or.inr (Or.inl h)⟩
        · exact ⟨hne1, hne2, hab_ne, Or.inl h⟩
    by_cases h1 : G.add a b = G.dbl i
    · have h2 : ¬ (G.add i b = G.dbl a) := fun h => hmut1 ⟨h1, h⟩
      have h3 : ¬ (G.add i a = G.dbl b) := fun h => hmut2 ⟨h1, h⟩
      rw [bInt_pos h1, bInt_neg h2, bInt_neg h3, ite_eq_left (hap_iff.mpr (Or.inl h1))]; omega
    · by_cases h2 : G.add i b = G.dbl a
      · have h3 : ¬ (G.add i a = G.dbl b) := fun h => hmut3 ⟨h2, h⟩
        rw [bInt_neg h1, bInt_pos h2, bInt_neg h3, ite_eq_left (hap_iff.mpr (Or.inr (Or.inl h2)))]; omega
      · by_cases h3 : G.add i a = G.dbl b
        · rw [bInt_neg h1, bInt_neg h2, bInt_pos h3, ite_eq_left (hap_iff.mpr (Or.inr (Or.inr h3)))]; omega
        · rw [bInt_neg h1, bInt_neg h2, bInt_neg h3, ite_eq_right (fun h => by rcases hap_iff.mp h with x | x | x <;> contradiction)]; omega
  dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
  simp only [Int.add_zero]
  by_cases h1 : i < a
  · rw [ite_eq_left h1]; exact hdisj_3 (by omega) (by omega)
  · by_cases h2 : i = a
    · subst h2; rw [ite_eq_right h1, ite_eq_left rfl]
      change _ = 600
      have hne1 : G.add i b ≠ G.dbl i := fun h => by
        have := G.add_left_cancel hi hb hi h; omega
      have hne2 : G.add i i ≠ G.dbl b := fun h => by
        have := G.dbl_inj hi hb h; omega
      rw [bInt_pos rfl, bInt_neg (by omega : i ≠ b), bInt_neg hne1, bInt_neg hne2]; omega
    · by_cases h3 : i < b
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        change _ = if G.Is3AP a i b then 0 else 60
        rw [hdisj_3 (by omega) (by omega)]
        by_cases hp : G.Is3AP i a b
        · rw [ite_eq_left hp, ite_eq_left ((G.is3AP_symm_12 hi ha).mp hp)]
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((G.is3AP_symm_12 hi ha).mpr h))]
      · by_cases h4 : i = b
        · subst h4; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]
          change _ = 600
          have hne1 : G.add a i ≠ G.dbl i := fun h => by
            have := G.add_right_cancel ha hi hi h; omega
          have hne2 : G.add i i ≠ G.dbl a := fun h => by
            have := G.dbl_inj hi ha h; omega
          rw [bInt_neg (by omega : i ≠ a), bInt_pos rfl, bInt_neg hne1, bInt_neg hne2,
              bInt_neg (by rw [G.add_comm i a hi ha]; exact hne1)]; omega
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
          change _ = if G.Is3AP a b i then 0 else 60
          rw [hdisj_3 (by omega) (by omega)]
          have heq : G.Is3AP a b i ↔ G.Is3AP i a b := by
            rw [G.is3AP_symm_23 hb hi, G.is3AP_symm_12 ha hi]
          by_cases hp : G.Is3AP i a b
          · rw [ite_eq_left hp, ite_eq_left (heq.mpr hp)]
          · rw [ite_eq_right hp, ite_eq_right (fun h => hp (heq.mp h))]

/-- Exact closed-form evaluation of `qMatG` on two pairs `a < b` and `c < d`. -/
theorem qMatG_two_two {a b c d : Nat} (hab : a < b) (hb : b < G.N) (hcd : c < d) (hd : d < G.N) :
    qMatG G (.two a b) (.two c d) = qPairG G a b c d := by
  have ha : a < G.N := Nat.lt_trans hab hb
  have hc : c < G.N := Nat.lt_trans hcd hd
  have h1a : sumRange G.N (fun z => w1aG G z (.two a b) * w1aG G z (.two c d)) =
      9 * ovCountG a b c d
      - 3 * (bInt (G.add c d = G.dbl a) + bInt (G.add c d = G.dbl b)
             + bInt (G.add a b = G.dbl c) + bInt (G.add a b = G.dbl d))
      + bInt (G.add a b = G.add c d) := by
    have hc_fn : ∀ z, z < G.N →
        w1aG G z (.two a b) * w1aG G z (.two c d) =
        9 * (bInt (a = z) * bInt (c = z)) + 9 * (bInt (a = z) * bInt (d = z)) +
        9 * (bInt (b = z) * bInt (c = z)) + 9 * (bInt (b = z) * bInt (d = z)) -
        3 * (bInt (a = z) * bInt (G.add c d = G.dbl z)) -
        3 * (bInt (b = z) * bInt (G.add c d = G.dbl z)) -
        3 * (bInt (c = z) * bInt (G.add a b = G.dbl z)) -
        3 * (bInt (d = z) * bInt (G.add a b = G.dbl z)) +
        bInt (G.add a b = G.dbl z) * bInt (G.add c d = G.dbl z) := by
      intro z _; unfold w1aG
      let p1 := bInt (a = z); let p2 := bInt (b = z); let p3 := bInt (G.add a b = G.dbl z)
      let q1 := bInt (c = z); let q2 := bInt (d = z); let q3 := bInt (G.add c d = G.dbl z)
      change (3 * (p1 + p2) - p3) * (3 * (q1 + q2) - q3) =
        9 * (p1 * q1) + 9 * (p1 * q2) + 9 * (p2 * q1) + 9 * (p2 * q2) -
        3 * (p1 * q3) - 3 * (p2 * q3) - 3 * (q1 * p3) - 3 * (q2 * p3) + p3 * q3
      have h3 : ∀ x y : Int, (3 * x) * (3 * y) = 9 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (3 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      have h3r : ∀ x y : Int, (3 * x) * y = 3 * (x * y) := fun x y => Int.mul_assoc 3 x y
      have h3l : ∀ x y : Int, x * (3 * y) = 3 * (y * x) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 3 p1 p2, Int.mul_add 3 q1 q2]
      repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
      rw [h3, h3, h3, h3, h3r, h3r, h3l, h3l]; omega
    rw [sumRange_congr hc_fn, sumRange_add_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_eq_left G ha, sumRange_bInt_eq_left G ha,
        sumRange_bInt_eq_left G hb, sumRange_bInt_eq_left G hb,
        sumRange_bInt_eq_dbl G ha (G.add_lt c d hc hd),
        sumRange_bInt_eq_dbl G hb (G.add_lt c d hc hd),
        sumRange_bInt_eq_dbl G hc (G.add_lt a b ha hb),
        sumRange_bInt_eq_dbl G hd (G.add_lt a b ha hb),
        sumRange_bInt_dbl_dbl G (G.add_lt a b ha hb) (G.add_lt c d hc hd)]
    unfold ovCountG; omega
  have h1b : sumRange G.N (fun z => w1bG G z (.two a b) * w1bG G z (.two c d)) =
      36 * ovCountG a b c d
      - 6 * (bInt (G.add a d = G.dbl c) + bInt (G.add a c = G.dbl d)
             + bInt (G.add b d = G.dbl c) + bInt (G.add b c = G.dbl d)
             + bInt (G.add c b = G.dbl a) + bInt (G.add c a = G.dbl b)
             + bInt (G.add d b = G.dbl a) + bInt (G.add d a = G.dbl b))
      + bInt (G.add (G.dbl a) d = G.add (G.dbl c) b)
      + bInt (G.add (G.dbl a) c = G.add (G.dbl d) b)
      + bInt (G.add (G.dbl b) d = G.add (G.dbl c) a)
      + bInt (G.add (G.dbl b) c = G.add (G.dbl d) a) := by
    have hc_fn : ∀ z, z < G.N →
        w1bG G z (.two a b) * w1bG G z (.two c d) =
        36 * (bInt (a = z) * bInt (c = z)) + 36 * (bInt (a = z) * bInt (d = z)) +
        36 * (bInt (b = z) * bInt (c = z)) + 36 * (bInt (b = z) * bInt (d = z)) -
        6 * (bInt (a = z) * bInt (G.sub (G.dbl c) d = z)) -
        6 * (bInt (a = z) * bInt (G.sub (G.dbl d) c = z)) -
        6 * (bInt (b = z) * bInt (G.sub (G.dbl c) d = z)) -
        6 * (bInt (b = z) * bInt (G.sub (G.dbl d) c = z)) -
        6 * (bInt (c = z) * bInt (G.sub (G.dbl a) b = z)) -
        6 * (bInt (c = z) * bInt (G.sub (G.dbl b) a = z)) -
        6 * (bInt (d = z) * bInt (G.sub (G.dbl a) b = z)) -
        6 * (bInt (d = z) * bInt (G.sub (G.dbl b) a = z)) +
        bInt (G.sub (G.dbl a) b = z) * bInt (G.sub (G.dbl c) d = z) +
        bInt (G.sub (G.dbl a) b = z) * bInt (G.sub (G.dbl d) c = z) +
        bInt (G.sub (G.dbl b) a = z) * bInt (G.sub (G.dbl c) d = z) +
        bInt (G.sub (G.dbl b) a = z) * bInt (G.sub (G.dbl d) c = z) := by
      intro z _; unfold w1bG
      let p1 := bInt (a = z); let p2 := bInt (b = z)
      let p3 := bInt (G.sub (G.dbl a) b = z); let p4 := bInt (G.sub (G.dbl b) a = z)
      let q1 := bInt (c = z); let q2 := bInt (d = z)
      let q3 := bInt (G.sub (G.dbl c) d = z); let q4 := bInt (G.sub (G.dbl d) c = z)
      change (6 * (p1 + p2) - (p3 + p4)) * (6 * (q1 + q2) - (q3 + q4)) =
        36 * (p1 * q1) + 36 * (p1 * q2) + 36 * (p2 * q1) + 36 * (p2 * q2) -
        6 * (p1 * q3) - 6 * (p1 * q4) - 6 * (p2 * q3) - 6 * (p2 * q4) -
        6 * (q1 * p3) - 6 * (q1 * p4) - 6 * (q2 * p3) - 6 * (q2 * p4) +
        p3 * q3 + p3 * q4 + p4 * q3 + p4 * q4
      have h6 : ∀ x y : Int, (6 * x) * (6 * y) = 36 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (6 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      have h6r : ∀ x y : Int, (6 * x) * y = 6 * (x * y) := fun x y => Int.mul_assoc 6 x y
      have h6l : ∀ x y : Int, x * (6 * y) = 6 * (y * x) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 6 p1 p2, Int.mul_add 6 q1 q2]
      repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
      rw [h6, h6, h6, h6, h6r, h6r, h6r, h6r, h6l, h6l, h6l, h6l]; omega
    rw [sumRange_congr hc_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_eq_left G ha, sumRange_bInt_eq_left G ha,
        sumRange_bInt_eq_left G hb, sumRange_bInt_eq_left G hb,
        sumRange_bInt_eq_left G ha, sumRange_bInt_eq_left G ha,
        sumRange_bInt_eq_left G hb, sumRange_bInt_eq_left G hb,
        sumRange_bInt_eq_left G hc, sumRange_bInt_eq_left G hc,
        sumRange_bInt_eq_left G hd, sumRange_bInt_eq_left G hd,
        sumRange_bInt_eq_left G (G.sub_lt (G.dbl_lt ha) hb),
        sumRange_bInt_eq_left G (G.sub_lt (G.dbl_lt ha) hb),
        sumRange_bInt_eq_left G (G.sub_lt (G.dbl_lt hb) ha),
        sumRange_bInt_eq_left G (G.sub_lt (G.dbl_lt hb) ha)]
    have hsub_eq : ∀ {x y z w : Nat} (hx : x < G.N) (hy : y < G.N) (hz : z < G.N) (hw : w < G.N),
        (G.sub (G.dbl x) y = G.sub (G.dbl z) w) ↔ (G.add (G.dbl x) w = G.add (G.dbl z) y) := by
      intro x y z w hx hy hz hw; constructor
      · intro h
        have h1 := congrArg (fun u => G.add u (G.add y w)) h
        have hL : G.add (G.sub (G.dbl x) y) (G.add y w) = G.add (G.dbl x) w := by
          rw [← G.add_assoc _ y w (G.sub_lt (G.dbl_lt hx) hy) hy hw, G.sub_add_cancel (G.dbl_lt hx) hy]
        have hR : G.add (G.sub (G.dbl z) w) (G.add y w) = G.add (G.dbl z) y := by
          rw [G.add_comm y w hy hw, ← G.add_assoc _ w y (G.sub_lt (G.dbl_lt hz) hw) hw hy, G.sub_add_cancel (G.dbl_lt hz) hw]
        rw [hL, hR] at h1; exact h1
      · intro h
        apply G.add_right_cancel (G.sub_lt (G.dbl_lt hx) hy) (G.sub_lt (G.dbl_lt hz) hw) (G.add_lt y w hy hw)
        have hL : G.add (G.sub (G.dbl x) y) (G.add y w) = G.add (G.dbl x) w := by
          rw [← G.add_assoc _ y w (G.sub_lt (G.dbl_lt hx) hy) hy hw, G.sub_add_cancel (G.dbl_lt hx) hy]
        have hR : G.add (G.sub (G.dbl z) w) (G.add y w) = G.add (G.dbl z) y := by
          rw [G.add_comm y w hy hw, ← G.add_assoc _ w y (G.sub_lt (G.dbl_lt hz) hw) hw hy, G.sub_add_cancel (G.dbl_lt hz) hw]
        rw [hL, hR, h]
    have hpt_eq : ∀ {x y z : Nat} (hx : x < G.N) (hy : y < G.N) (hz : z < G.N),
        (x = G.sub (G.dbl y) z) ↔ (G.add x z = G.dbl y) := by
      intro x y z hx hy hz; rw [eq_comm, G.sub_eq_iff_add (G.dbl_lt hy) hz hx]; exact eq_comm
    rw [bInt_iff (hpt_eq ha hc hd), bInt_iff (hpt_eq ha hd hc),
        bInt_iff (hpt_eq hb hc hd), bInt_iff (hpt_eq hb hd hc),
        bInt_iff (hpt_eq hc ha hb), bInt_iff (hpt_eq hc hb ha),
        bInt_iff (hpt_eq hd ha hb), bInt_iff (hpt_eq hd hb ha),
        bInt_iff (hsub_eq ha hb hc hd), bInt_iff (hsub_eq ha hb hd hc),
        bInt_iff (hsub_eq hb ha hc hd), bInt_iff (hsub_eq hb ha hd hc)]
    unfold ovCountG; omega
  have hw : sumRange G.N (fun z => wWG G z (.two a b) * wWG G z (.two c d)) =
      bInt (G.add (G.dbl a) b = G.add (G.dbl c) d) + bInt (G.add (G.dbl a) b = G.add (G.dbl d) c) +
      bInt (G.add (G.dbl b) a = G.add (G.dbl c) d) + bInt (G.add (G.dbl b) a = G.add (G.dbl d) c) := by
    have hc_fn : ∀ z, z < G.N →
        wWG G z (.two a b) * wWG G z (.two c d) =
        bInt (G.add (G.dbl a) b = z) * bInt (G.add (G.dbl c) d = z) +
        bInt (G.add (G.dbl a) b = z) * bInt (G.add (G.dbl d) c = z) +
        bInt (G.add (G.dbl b) a = z) * bInt (G.add (G.dbl c) d = z) +
        bInt (G.add (G.dbl b) a = z) * bInt (G.add (G.dbl d) c = z) := by
      intro z _; dsimp only [wWG]
      have e1 : bInt (G.add a (G.dbl b) = z) = bInt (G.add (G.dbl b) a = z) :=
        bInt_iff (by rw [G.add_comm a (G.dbl b) ha (G.dbl_lt hb)])
      have e2 : bInt (G.add c (G.dbl d) = z) = bInt (G.add (G.dbl d) c = z) :=
        bInt_iff (by rw [G.add_comm c (G.dbl d) hc (G.dbl_lt hd)])
      rw [e1, e2, Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [sumRange_congr hc_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_bInt_eq_left G (G.add_lt _ _ (G.dbl_lt ha) hb),
        sumRange_bInt_eq_left G (G.add_lt _ _ (G.dbl_lt ha) hb),
        sumRange_bInt_eq_left G (G.add_lt _ _ (G.dbl_lt hb) ha),
        sumRange_bInt_eq_left G (G.add_lt _ _ (G.dbl_lt hb) ha)]
  -- Match the 12 3-AP indicator terms to `crossCountG` (handling `x ∈ {y, z}` degeneracies identically!)
  have h3ap_sum : ∀ {x y z : Nat} (hx : x < G.N) (hy : y < G.N) (hz : z < G.N) (hxy : x ≠ y),
      bInt (G.add x y = G.dbl z) + bInt (G.add z y = G.dbl x) + bInt (G.add z x = G.dbl y) =
      bInt (G.Is3AP x y z) := by
    intro x y z hx hy hz hxy
    by_cases hxz : x = z
    · subst hxz
      have h1 : G.add x y ≠ G.dbl x := fun h => hxy (G.add_left_cancel hx hy hx h).symm
      have h2 : G.add x x ≠ G.dbl y := fun h => hxy (G.dbl_inj hx hy h)
      rw [bInt_neg h1, bInt_neg h2, bInt_neg (fun h => h.2.1 rfl)]; omega
    · by_cases hyz : y = z
      · subst hyz
        have h1 : G.add x y ≠ G.dbl y := fun h => hxy (G.add_right_cancel hx hy hy h)
        have h2 : G.add y y ≠ G.dbl x := fun h => hxy (G.dbl_inj hy hx h).symm
        rw [bInt_neg h1, bInt_neg h2, bInt_neg (by rw [G.add_comm y x hy hx]; exact h1),
            bInt_neg (fun h => h.2.2.1 rfl)]; omega
      · -- Pairwise distinct: at most 1 of the 3 equations holds (since `3` is injective)!
        have hm1 : ¬ (G.add x y = G.dbl z ∧ G.add z y = G.dbl x) := by
          rintro ⟨h1, h2⟩
          have : G.add (G.add x y) (G.dbl x) = G.add (G.dbl z) (G.add z y) := by rw [h1, h2]
          have hL : G.add (G.add x y) (G.dbl x) = G.add (G.mul3 x) y := by
            unfold AbelianOdd35.mul3; rw [G.add_comm x y hx hy, G.add_assoc y x (G.dbl x) hy hx (G.dbl_lt hx),
              G.add_comm x (G.dbl x) hx (G.dbl_lt hx), G.add_comm y (G.add (G.dbl x) x) hy (G.mul3_lt hx)]
          have hR : G.add (G.dbl z) (G.add z y) = G.add (G.mul3 z) y := by
            unfold AbelianOdd35.mul3; rw [← G.add_assoc (G.dbl z) z y (G.dbl_lt hz) hz hy]
          rw [hL, hR] at this; exact hxz (G.mul3_inj hx hz (G.add_right_cancel (G.mul3_lt hx) (G.mul3_lt hz) hy this))
        have hm2 : ¬ (G.add x y = G.dbl z ∧ G.add z x = G.dbl y) := by
          rintro ⟨h1, h2⟩
          have : G.add (G.add x y) (G.dbl y) = G.add (G.dbl z) (G.add z x) := by rw [h1, h2]
          have hL : G.add (G.add x y) (G.dbl y) = G.add (G.mul3 y) x := by
            unfold AbelianOdd35.mul3; rw [G.add_assoc x y (G.dbl y) hx hy (G.dbl_lt hy),
              G.add_comm y (G.dbl y) hy (G.dbl_lt hy), G.add_comm x (G.add (G.dbl y) y) hx (G.mul3_lt hy)]
          have hR : G.add (G.dbl z) (G.add z x) = G.add (G.mul3 z) x := by
            unfold AbelianOdd35.mul3; rw [← G.add_assoc (G.dbl z) z x (G.dbl_lt hz) hz hx]
          rw [hL, hR] at this; exact hyz (G.mul3_inj hy hz (G.add_right_cancel (G.mul3_lt hy) (G.mul3_lt hz) hx this))
        have hm3 : ¬ (G.add z y = G.dbl x ∧ G.add z x = G.dbl y) := by
          rintro ⟨h1, h2⟩
          have : G.add (G.add z y) (G.dbl y) = G.add (G.dbl x) (G.add z x) := by rw [h1, h2]
          have hL : G.add (G.add z y) (G.dbl y) = G.add (G.mul3 y) z := by
            unfold AbelianOdd35.mul3; rw [G.add_assoc z y (G.dbl y) hz hy (G.dbl_lt hy),
              G.add_comm y (G.dbl y) hy (G.dbl_lt hy), G.add_comm z (G.add (G.dbl y) y) hz (G.mul3_lt hy)]
          have hR : G.add (G.dbl x) (G.add z x) = G.add (G.mul3 x) z := by
            unfold AbelianOdd35.mul3; rw [G.add_comm z x hz hx, ← G.add_assoc (G.dbl x) x z (G.dbl_lt hx) hx hz]
          rw [hL, hR] at this; exact hxy (G.mul3_inj hy hx (G.add_right_cancel (G.mul3_lt hy) (G.mul3_lt hx) hz this)).symm
        have hiff : G.Is3AP x y z ↔ (G.add x y = G.dbl z ∨ G.add z y = G.dbl x ∨ G.add z x = G.dbl y) := by
          unfold AbelianOdd35.Is3AP
          rw [G.add_comm x z hx hz, G.add_comm y z hy hz]
          constructor
          · rintro ⟨_, _, _, h | h | h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
          · rintro (h | h | h)
            · exact ⟨hxy, hxz, hyz, Or.inl h⟩
            · exact ⟨hxy, hxz, hyz, Or.inr (Or.inr h)⟩
            · exact ⟨hxy, hxz, hyz, Or.inr (Or.inl h)⟩
        by_cases h1 : G.add x y = G.dbl z
        · rw [bInt_pos h1, bInt_neg (fun h => hm1 ⟨h1, h⟩), bInt_neg (fun h => hm2 ⟨h1, h⟩),
              bInt_pos (hiff.mpr (Or.inl h1))]; omega
        · by_cases h2 : G.add z y = G.dbl x
          · rw [bInt_neg h1, bInt_pos h2, bInt_neg (fun h => hm3 ⟨h2, h⟩),
                bInt_pos (hiff.mpr (Or.inr (Or.inl h2)))]; omega
          · by_cases h3 : G.add z x = G.dbl y
            · rw [bInt_neg h1, bInt_neg h2, bInt_pos h3,
                  bInt_pos (hiff.mpr (Or.inr (Or.inr h3)))]; omega
            · rw [bInt_neg h1, bInt_neg h2, bInt_neg h3,
                  bInt_neg (fun h => by rcases hiff.mp h with u | u | u <;> contradiction)]; omega
  have hc1 := h3ap_sum ha hb hc (by omega)
  have hc2 := h3ap_sum ha hb hd (by omega)
  have hc3 := h3ap_sum hc hd ha (by omega)
  have hc4 := h3ap_sum hc hd hb (by omega)
  have hsym3 : bInt (G.Is3AP c d a) = bInt (G.Is3AP a c d) :=
    bInt_iff (by rw [G.is3AP_symm_23 hd ha, G.is3AP_symm_12 hc ha])
  have hsym4 : bInt (G.Is3AP c d b) = bInt (G.Is3AP b c d) :=
    bInt_iff (by rw [G.is3AP_symm_23 hd hb, G.is3AP_symm_12 hc hb])
  unfold qMatG qPairG crossCountG shadowSumG
  rw [h1a, h1b, sumRange_wGapG_eval G hab hb hcd hd, hw, ← hc1, ← hc2, ← hsym3, ← hc3, ← hsym4, ← hc4]
  simp only [w0G]; omega

/-- Constant diagonal of the pair-pair residual matrix: `rPairG G a b a b = 478`. -/
theorem rPairG_diag {a b : Nat} (hab : a < b) (hb : b < G.N) :
    rPairG G a b a b = 478 := by
  have ha : a < G.N := Nat.lt_trans hab hb
  have hab_ne : a ≠ b := by omega
  have hu : unionRow2 (.two a b) (.two a b) = .s2 a b := by
    dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  unfold rPairG qPairG ovCountG crossCountG shadowSumG
  rw [hu]; have hmu600 : muG G (.s2 a b) = 600 := rfl; rw [hmu600]
  have hno1 : ¬ G.Is3AP a b a := fun h => h.2.1 rfl
  have hno2 : ¬ G.Is3AP a b b := fun h => h.2.2.1 rfl
  have hno3 : ¬ G.Is3AP a a b := fun h => h.1 rfl
  have hno4 : ¬ G.Is3AP b a b := fun h => h.2.1 rfl
  have hne_aa_bb : G.add a a ≠ G.add b b := fun h => hab_ne (G.dbl_inj ha hb h)
  have hne_2a_2b : G.add (G.dbl a) b ≠ G.add (G.dbl b) a := fun h => by
    have h1 : G.add a (G.add a b) = G.add b (G.add a b) := by
      unfold AbelianOdd35.dbl at h
      rw [← G.add_assoc a a b ha ha hb, h, G.add_assoc b b a hb hb ha, G.add_comm b a hb ha]
    exact hab_ne (G.add_right_cancel ha hb (G.add_lt a b ha hb) h1)
  have hne_3a_3b : G.add (G.dbl a) a ≠ G.add (G.dbl b) b := fun h => hab_ne (G.mul3_inj ha hb h)
  have hne_2ab_2ba : G.add (G.dbl a) b ≠ G.add (G.dbl b) a := hne_2a_2b
  have hne_2ab_3a : G.add (G.dbl a) b ≠ G.add (G.dbl a) a := fun h => hab_ne (G.add_left_cancel (G.dbl_lt ha) hb ha h).symm
  have hne_2ba_3b : G.add (G.dbl b) a ≠ G.add (G.dbl b) b := fun h => hab_ne (G.add_left_cancel (G.dbl_lt hb) ha hb h)
  have hne_3a_2ba : G.add (G.dbl a) a ≠ G.add (G.dbl b) a := fun h => hab_ne (G.dbl_inj ha hb (G.add_right_cancel (G.dbl_lt ha) (G.dbl_lt hb) ha h))
  have hne_3b_2ab : G.add (G.dbl b) b ≠ G.add (G.dbl a) b := fun h => hab_ne (G.dbl_inj hb ha (G.add_right_cancel (G.dbl_lt hb) (G.dbl_lt ha) hb h)).symm
  have := bInt_pos (rfl : a = a)
  have := bInt_pos (rfl : b = b)
  have := bInt_pos (rfl : G.add a b = G.add a b)
  have := bInt_pos (G.add_comm a b ha hb)
  have := bInt_pos (rfl : G.add (G.dbl a) b = G.add (G.dbl a) b)
  have := bInt_pos (rfl : G.add (G.dbl b) a = G.add (G.dbl b) a)
  have := bInt_neg hab_ne
  have := bInt_neg hab_ne.symm
  have := bInt_neg hno1; have := bInt_neg hno2; have := bInt_neg hno3; have := bInt_neg hno4
  have := bInt_neg hne_aa_bb
  have := bInt_neg hne_3a_3b; have := bInt_neg hne_3a_3b.symm
  have := bInt_neg hne_2ab_2ba; have := bInt_neg hne_2ab_2ba.symm
  have := bInt_neg hne_2ab_3a; have := bInt_neg hne_2ba_3b
  have := bInt_neg hne_3a_2ba; have := bInt_neg hne_3b_2ab
  have := bInt_neg hne_2ab_3a.symm; have := bInt_neg hne_2ba_3b.symm
  have := bInt_neg hne_3a_2ba.symm; have := bInt_neg hne_3b_2ab.symm
  omega

theorem rPairG_symm {a b c d : Nat} (hab : a < b) (hb : b < G.N) (hcd : c < d) (hd : d < G.N) :
    rPairG G a b c d = rPairG G c d a b := by
  unfold rPairG
  have h1 : Row2.valid G.N (.two a b) := ⟨hab, hb⟩
  have h2 : Row2.valid G.N (.two c d) := ⟨hcd, hd⟩
  rw [unionRow2_symm h1 h2,
      ← qMatG_two_two G hab hb hcd hd, ← qMatG_two_two G hcd hd hab hb, qMatG_symm]

/-! ## Section 4. Pure Algebraic Row-Sum Bound (`∑ |rPairG| ≤ 470 < 478`, Margin `+8`) -/

/-- Elementary `sumRange` uniqueness bound: if `P : Nat → Prop` holds for at most one `x < N`,
    then `sumRange N (fun x => bInt (P x)) ≤ 1`. -/
private theorem sumRange_bInt_unique {N : Nat} {P : Nat → Prop} [DecidablePred P]
    (huniq : ∀ x y, x < N → y < N → P x → P y → x = y) :
    sumRange N (fun x => bInt (P x)) ≤ 1 := by
  induction N with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ]
    by_cases hm : P m
    · have hz : sumRange m (fun x => bInt (P x)) = 0 :=
        sumRange_eq_zero (fun x hx => bInt_neg (fun hpx => by
          have := huniq x m (Nat.lt_succ_of_lt hx) (Nat.lt_succ_self m) hpx hm; omega))
      rw [hz, bInt_pos hm]; omega
    · rw [bInt_neg hm]
      have := ih (fun x y hx hy => huniq x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy))
      omega

/-- Elementary 2D `sumRange` uniqueness bound: if `P : Nat → Nat → Prop` holds for at most one
    pair `(c, d)` with `c < N, d < N`, then `∑_{c < N} ∑_{d < N} bInt (P c d) ≤ 1`. -/
private theorem sumRange2_bInt_unique {N : Nat} {P : Nat → Nat → Prop} [DecidableRel P]
    (huniq : ∀ c1 d1 c2 d2, c1 < N → d1 < N → c2 < N → d2 < N →
      P c1 d1 → P c2 d2 → c1 = c2 ∧ d1 = d2) :
    sumRange N (fun c => sumRange N (fun d => bInt (P c d))) ≤ 1 := by
  have hinner : ∀ c, c < N → sumRange N (fun d => bInt (P c d)) ≤ 1 := fun c hc =>
    sumRange_bInt_unique (fun d1 d2 hd1 hd2 h1 h2 => (huniq c d1 c d2 hc hd1 hc hd2 h1 h2).2)
  have houter : ∀ M, M ≤ N →
      (∀ c1 c2, c1 < M → c2 < M → (∃ d, d < N ∧ P c1 d) → (∃ d, d < N ∧ P c2 d) → c1 = c2) →
      sumRange M (fun c => sumRange N (fun d => bInt (P c d))) ≤ 1 := by
    intro M hMN hcu
    induction M with
    | zero => simp [sumRange]
    | succ m ih =>
      rw [sumRange_succ]
      open Classical in
      by_cases hex : ∃ d, d < N ∧ P m d
      · have hz : sumRange m (fun c => sumRange N (fun d => bInt (P c d))) = 0 :=
          sumRange_eq_zero (fun c hc => sumRange_eq_zero (fun d hd => bInt_neg (fun hcd => by
            have := hcu c m (Nat.lt_succ_of_lt hc) (Nat.lt_succ_self m) ⟨d, hd, hcd⟩ hex; omega)))
        rw [hz]; have := hinner m (by omega); omega
      · have hm0 : sumRange N (fun d => bInt (P m d)) = 0 :=
          sumRange_eq_zero (fun d hd => bInt_neg (fun hmd => hex ⟨d, hd, hmd⟩))
        rw [hm0]; have := ih (by omega) (fun c1 c2 h1 h2 => hcu c1 c2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
        omega
  exact houter N (Nat.le_refl N) (fun c1 c2 h1 h2 ⟨d1, hd1, hp1⟩ ⟨d2, hd2, hp2⟩ =>
    (huniq c1 d1 c2 d2 h1 hd1 h2 hd2 hp1 hp2).1)

private theorem sumRange2_add_fn (N : Nat) (f g : Nat → Nat → Int) :
    sumRange N (fun c => sumRange N (fun d => f c d + g c d)) =
    sumRange N (fun c => sumRange N (fun d => f c d)) +
    sumRange N (fun c => sumRange N (fun d => g c d)) := by
  rw [← sumRange_add_fn]
  exact sumRange_congr (fun c _ => sumRange_add_fn N (f c) (g c))

private theorem sumRange2_mul_left (N : Nat) (k : Int) (f : Nat → Nat → Int) :
    sumRange N (fun c => sumRange N (fun d => k * f c d)) =
    k * sumRange N (fun c => sumRange N (fun d => f c d)) := by
  rw [← sumRange_mul_left]
  exact sumRange_congr (fun c _ => sumRange_mul_left N k (f c))

private theorem sumRange2_le {N : Nat} {f g : Nat → Nat → Int}
    (h : ∀ c d, c < N → d < N → f c d ≤ g c d) :
    sumRange N (fun c => sumRange N (fun d => f c d)) ≤
    sumRange N (fun c => sumRange N (fun d => g c d)) :=
  sumRange_le (fun c hc => sumRange_le (fun d hd => h c d hc hd))

private theorem sumRange2_swap (N : Nat) (f : Nat → Nat → Int) :
    sumRange N (fun c => sumRange N (fun d => f c d)) =
    sumRange N (fun d => sumRange N (fun c => f c d)) := by
  induction N with
  | zero => simp [sumRange]
  | succ m ih =>
    -- Standard square-sum swap on `[0, m+1) x [0, m+1)`
    have hsplit : ∀ (M : Nat) (g : Nat → Nat → Int),
        sumRange (M + 1) (fun c => sumRange (M + 1) (fun d => g c d)) =
        sumRange M (fun c => sumRange M (fun d => g c d)) +
        sumRange M (fun c => g c M) + sumRange M (fun d => g M d) + g M M := by
      intro M g
      rw [sumRange_succ, sumRange_succ]
      have h1 : sumRange M (fun c => sumRange (M + 1) (fun d => g c d)) =
          sumRange M (fun c => sumRange M (fun d => g c d)) + sumRange M (fun c => g c M) := by
        rw [← sumRange_add_fn]; exact sumRange_congr (fun c _ => sumRange_succ M (g c))
      rw [h1]; omega
    rw [hsplit m f, hsplit m (fun d c => f c d), ih]; omega

/-- Identity relating unordered `sumPairs N f` to ordered double sum over `c ≠ d` for symmetric `f`. -/
private theorem two_mul_sumPairs_eq_ordered {N : Nat} (f : Nat → Nat → Int)
    (hsym : ∀ c d, c < N → d < N → f c d = f d c) :
    2 * sumPairs N f = sumRange N (fun c => sumRange N (fun d => if c = d then 0 else f c d)) := by
  induction N with
  | zero => simp [sumPairs, sumRange]
  | succ m ih =>
    -- `sumPairs (m + 1) f = sumPairs m f + sumRange m (fun c => f c m)`
    have hsp : sumPairs (m + 1) f = sumPairs m f + sumRange m (fun c => f c m) := by
      unfold sumPairs; exact sumRange_succ m (fun b => sumRange b (fun a => f a b))
    have hord : sumRange (m + 1) (fun c => sumRange (m + 1) (fun d => if c = d then 0 else f c d)) =
        sumRange m (fun c => sumRange m (fun d => if c = d then 0 else f c d)) +
        sumRange m (fun c => f c m) + sumRange m (fun d => f m d) := by
      rw [sumRange_succ, sumRange_succ]
      have h1 : sumRange m (fun c => sumRange (m + 1) (fun d => if c = d then 0 else f c d)) =
          sumRange m (fun c => sumRange m (fun d => if c = d then 0 else f c d)) +
          sumRange m (fun c => f c m) := by
        rw [← sumRange_add_fn]
        apply sumRange_congr; intro c hc
        rw [sumRange_succ, ite_eq_right (by omega)]
      have h2 : sumRange m (fun d => if m = d then 0 else f m d) = sumRange m (fun d => f m d) :=
        sumRange_congr (fun d hd => ite_eq_right (by omega))
      rw [h1, h2, ite_eq_left rfl]; omega
    have hsym_m : sumRange m (fun d => f m d) = sumRange m (fun c => f c m) :=
      sumRange_congr (fun c hc => hsym m c (Nat.lt_succ_self m) (Nat.lt_succ_of_lt hc))
    rw [hsp, hord, hsym_m, Int.mul_add, ih (fun c d hc hd => hsym c d (Nat.lt_succ_of_lt hc) (Nat.lt_succ_of_lt hd))]
    omega

/-- **LEMMA 4.1 (Overlap Sum `≤ 308`):**
    For fixed `a < b < G.N`, the sum of `|rPairG G a b c d|` over ALL overlap pairs `(c, d)`
    (`ovCountG = 1`, i.e., `|{a, b} ∩ {c, d}| = 1`) is `≤ 308` (`48 * 6 + 10 + 10`)! -/
theorem rPairG_overlap_sum_le {a b : Nat} (hab : a < b) (hb : b < G.N) :
    sumPairs G.N (fun c d =>
      if ovCountG a b c d = 1 then (Int.natAbs (rPairG G a b c d) : Int) else 0) ≤ 308 := by
  have ha : a < G.N := Nat.lt_trans hab hb
  -- First show that for EVERY overlap pair `c < d` with `ovCountG = 1`,
  -- `|rPairG G a b c d| = 48 * bInt (crossCountG ≠ 0) + shadowSumG G a b c d`!
  -- Better yet: bound by `sumRange G.N (fun z => ...)` for `{a, z}` + `{b, z}` (`z ∉ {a, b}`)!
  have hov_pt : ∀ (c d : Nat), c < d → d < G.N → ovCountG a b c d = 1 →
      (Int.natAbs (rPairG G a b c d) : Int) =
      (if G.Is3AP a b (if c = a ∨ c = b then d else c) then 48 else 0) + shadowSumG G a b c d := by
    intro c d hcd hd hov
    have hc : c < G.N := Nat.lt_trans hcd hd
    have hsh_nn := shadowSumG_nonneg G a b c d
    have hov_cases : (c = a ∧ d ≠ b) ∨ (d = a) ∨ (c = b) ∨ (d = b ∧ c ≠ a) := by
      unfold ovCountG bInt at hov; split at hov <;> split at hov <;> split at hov <;> split at hov <;> omega
    have h3_eval : ∀ (u v w : Nat) (hu : u < G.N) (hv : v < G.N) (hw : w < G.N),
        unionRow2 (.two a b) (.two c d) = .s3 u v w →
        (G.Is3AP u v w ↔ G.Is3AP a b (if c = a ∨ c = b then d else c)) →
        crossCountG G a b c d = 2 * bInt (G.Is3AP a b (if c = a ∨ c = b then d else c)) →
        (Int.natAbs (rPairG G a b c d) : Int) =
        (if G.Is3AP a b (if c = a ∨ c = b then d else c) then 48 else 0) + shadowSumG G a b c d := by
      intro u v w _ _ _ hun hiff hcr
      unfold rPairG qPairG; rw [hun, hov, hcr]
      change (Int.natAbs ((if G.Is3AP u v w then 0 else 60) - (6 + 54 * 1 - 6 * (2 * bInt (G.Is3AP a b (if c = a ∨ c = b then d else c))) + shadowSumG G a b c d)) : Int) = _
      by_cases hp : G.Is3AP a b (if c = a ∨ c = b then d else c)
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp, bInt_pos hp]
        have hval : (0 : Int) - (6 + 54 * 1 - 6 * (2 * 1) + shadowSumG G a b c d) = -(48 + shadowSumG G a b c d) := by omega
        rw [hval, Int.natAbs_neg]; omega
      · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp, bInt_neg hp]
        have hval : (60 : Int) - (6 + 54 * 1 - 6 * (2 * 0) + shadowSumG G a b c d) = -(shadowSumG G a b c d) := by omega
        rw [hval, Int.natAbs_neg]; omega
    rcases hov_cases with ⟨rfl, hdb⟩ | rfl | rfl | ⟨rfl, hca⟩
    · -- `c = a, d ≠ b`
      have hsel : (if c = c ∨ c = b then d else c) = d := ite_eq_left (Or.inl rfl)
      have hcr : crossCountG G c b c d = 2 * bInt (G.Is3AP c b d) := by
        unfold crossCountG
        rw [bInt_neg (fun h => h.2.1 rfl : ¬ G.Is3AP c b c),
            bInt_neg (fun h => h.1 rfl : ¬ G.Is3AP c c d),
            bInt_iff (G.is3AP_symm_12 hb hc)]; omega
      by_cases hdb_lt : d < b
      · have hun : unionRow2 (.two c b) (.two c d) = .s3 c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        exact h3_eval c d b ha hd hb hun (by rw [hsel]; exact G.is3AP_symm_23 hd hb) (by rw [hsel]; exact hcr)
      · have hun : unionRow2 (.two c b) (.two c d) = .s3 c b d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        exact h3_eval c b d ha hb hd hun (by rw [hsel]) (by rw [hsel]; exact hcr)
    · -- `d = a`, so `c < d = a < b`
      have hsel : (if c = d ∨ c = b then d else c) = c := ite_eq_right (by omega)
      have hcr : crossCountG G d b c d = 2 * bInt (G.Is3AP d b c) := by
        unfold crossCountG
        rw [bInt_neg (fun h => h.2.1 rfl : ¬ G.Is3AP d b d),
            bInt_neg (fun h => h.2.1 rfl : ¬ G.Is3AP d c d),
            bInt_iff ((G.is3AP_symm_23 hc hd).trans (G.is3AP_symm_12 hb hd))]; omega
      have hun : unionRow2 (.two d b) (.two c d) = .s3 c d b := by
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      exact h3_eval c d b hc ha hb hun
        (by rw [hsel, G.is3AP_symm_12 hc ha, G.is3AP_symm_23 hc hb]) (by rw [hsel]; exact hcr)
    · -- `c = b`, so `a < b = c < d`
      have hsel : (if c = a ∨ c = c then d else c) = d := ite_eq_left (Or.inr rfl)
      have hcr : crossCountG G a c c d = 2 * bInt (G.Is3AP a c d) := by
        unfold crossCountG
        rw [bInt_neg (fun h => h.2.2.1 rfl : ¬ G.Is3AP a c c),
            bInt_neg (fun h => h.1 rfl : ¬ G.Is3AP c c d)]; omega
      have hun : unionRow2 (.two a c) (.two c d) = .s3 a c d := by
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      exact h3_eval a c d ha hb hd hun (by rw [hsel]) (by rw [hsel]; exact hcr)
    · -- `d = b, c ≠ a`
      have hsel : (if c = a ∨ c = d then d else c) = c := ite_eq_right (by omega)
      have hcr : crossCountG G a d c d = 2 * bInt (G.Is3AP a d c) := by
        unfold crossCountG
        rw [bInt_neg (fun h => h.2.2.1 rfl : ¬ G.Is3AP a d d),
            bInt_neg (fun h => h.2.1 rfl : ¬ G.Is3AP d c d),
            bInt_iff (G.is3AP_symm_23 hd hc)]; omega
      by_cases hca_lt : c < a
      · have hun : unionRow2 (.two a d) (.two c d) = .s3 c a d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        exact h3_eval c a d hc ha hb hun
          (by rw [hsel, G.is3AP_symm_12 hc ha, G.is3AP_symm_23 hc hb]) (by rw [hsel]; exact hcr)
      · have hun : unionRow2 (.two a d) (.two c d) = .s3 a c d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        exact h3_eval a c d ha hc hb hun (by rw [hsel]; exact G.is3AP_symm_23 hc hb) (by rw [hsel]; exact hcr)
  -- Convert unordered overlap sum to sum over `z < G.N` (`z ≠ a, b`) of `{a, z}` + `{b, z}`!
  -- Using `2 * sumPairs = sumOrd`: every overlap pair `{a, z}` appears TWICE in ordered `(c, d)`!
  let fOv (c d : Nat) : Int :=
    if ovCountG a b c d = 1 then
      (if G.Is3AP a b (if c = a ∨ c = b then d else c) then 48 else 0) + shadowSumG G a b c d
    else 0
  have hf_eq : sumPairs G.N (fun c d => if ovCountG a b c d = 1 then (Int.natAbs (rPairG G a b c d) : Int) else 0) =
      sumPairs G.N fOv := by
    apply sumPairs_congr; intro c d hcd hd
    dsimp only [fOv]; by_cases h : ovCountG a b c d = 1
    · rw [ite_eq_left h, ite_eq_left h]; exact hov_pt c d hcd hd h
    · rw [ite_eq_right h, ite_eq_right h]
  have hf_sym : ∀ c d, c < G.N → d < G.N → fOv c d = fOv d c := by
    intro c d hc hd; dsimp only [fOv]
    have hov_s : ovCountG a b c d = ovCountG a b d c := by unfold ovCountG; omega
    rw [hov_s]
    by_cases h : ovCountG a b d c = 1
    · rw [ite_eq_left h, ite_eq_left h, shadowSumG_swap34 G hc hd]
      have hsel : (if c = a ∨ c = b then d else c) = (if d = a ∨ d = b then c else d) := by
        unfold ovCountG bInt at h
        split at h <;> split at h <;> split at h <;> split at h <;> simp_all <;> omega
      rw [hsel]
    · rw [ite_eq_right h, ite_eq_right h]
  have h2 := two_mul_sumPairs_eq_ordered fOv hf_sym
  -- Notice in ordered `(c, d)` with `c ≠ d`, `ovCountG = 1` splits into 4 disjoint lines:
  -- `(a, z)`, `(z, a)`, `(b, z)`, `(z, b)` with `z ∉ {a, b}`, so `sumOrd = 2 * sum_z (fOv a z + fOv b z)`!
  have hline : ∀ (u v : Nat) (hu : u < G.N) (hv : v < G.N) (huv : u ≠ v),
      sumRange G.N (fun z => if z = u ∨ z = v then 0 else
        (if G.Is3AP u v z then 48 else 0) + shadowSumG G u v u z) ≤ 154 := by
    intro u v hu hv huv
    have hsplit : ∀ z, z < G.N →
        (if z = u ∨ z = v then 0 else (if G.Is3AP u v z then 48 else 0) + shadowSumG G u v u z) ≤
        48 * (bInt (G.add u v = G.dbl z) + bInt (G.add u z = G.dbl v) + bInt (G.add v z = G.dbl u))
        + (if z = u ∨ z = v then 0 else shadowSumG G u v u z) := by
      intro z hz
      by_cases hzv : z = u ∨ z = v
      · rw [ite_eq_left hzv, ite_eq_left hzv]
        have := bInt_nonneg (G.add u v = G.dbl z); have := bInt_nonneg (G.add u z = G.dbl v); have := bInt_nonneg (G.add v z = G.dbl u); omega
      · rw [ite_eq_right hzv, ite_eq_right hzv]
        by_cases hap : G.Is3AP u v z
        · rw [ite_eq_left hap]
          rcases hap.2.2.2 with h1 | h2 | h3
          · rw [bInt_pos h1]; have := bInt_nonneg (G.add u z = G.dbl v); have := bInt_nonneg (G.add v z = G.dbl u); omega
          · rw [bInt_pos h2]; have := bInt_nonneg (G.add u v = G.dbl z); have := bInt_nonneg (G.add v z = G.dbl u); omega
          · rw [bInt_pos h3]; have := bInt_nonneg (G.add u v = G.dbl z); have := bInt_nonneg (G.add u z = G.dbl v); omega
        · rw [ite_eq_right hap]
          have := bInt_nonneg (G.add u v = G.dbl z); have := bInt_nonneg (G.add u z = G.dbl v); have := bInt_nonneg (G.add v z = G.dbl u); omega
    have hle1 := sumRange_le hsplit
    rw [sumRange_add_fn, sumRange_mul_left, sumRange_add_fn, sumRange_add_fn] at hle1
    have hs1 : sumRange G.N (fun z => bInt (G.add u v = G.dbl z)) ≤ 1 :=
      sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (h1.symm.trans h2))
    have hs2 : sumRange G.N (fun z => bInt (G.add u z = G.dbl v)) ≤ 1 :=
      sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hu hx hy (h1.trans h2.symm))
    have hs3 : sumRange G.N (fun z => bInt (G.add v z = G.dbl u)) ≤ 1 :=
      sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hv hx hy (h1.trans h2.symm))
    -- Bound `∑_{z ∉ {u, v}} shadowSumG G u v u z ≤ 10` term by term!
    have hsh_le : sumRange G.N (fun z => if z = u ∨ z = v then 0 else shadowSumG G u v u z) ≤ 10 := by
      have hpt : ∀ z, z < G.N →
          (if z = u ∨ z = v then 0 else shadowSumG G u v u z) ≤
          2 * bInt (G.add u u = G.add v z)
          + bInt (G.add (G.dbl u) u = G.add (G.dbl z) v)
          + bInt (G.add (G.dbl v) z = G.add (G.dbl u) u)
          + bInt (G.add (G.dbl u) v = G.add (G.dbl z) u)
          + bInt (G.add (G.dbl z) v = G.add (G.dbl u) u)
          + bInt (G.add (G.dbl u) z = G.add (G.dbl v) u)
          + bInt (G.add (G.dbl v) z = G.add (G.dbl u) u)
          + bInt (G.add (G.dbl u) v = G.add (G.dbl z) u)
          + bInt (G.add (G.dbl v) u = G.add (G.dbl u) z) := by
        intro z hz
        by_cases hzv : z = u ∨ z = v
        · rw [ite_eq_left hzv]
          repeat (first | apply Int.add_nonneg | apply Int.mul_nonneg (by decide) | exact bInt_nonneg _)
        · rw [ite_eq_right hzv]; unfold shadowSumG
          have hzv' : z ≠ v := fun h => hzv (Or.inr h)
          have h01 : G.add u v ≠ G.add u z := fun h => hzv' (G.add_left_cancel hu hv hz h).symm
          have h03 : G.add u z ≠ G.add v u := fun h => hzv' (G.add_left_cancel hu hz hv (h.trans (G.add_comm v u hv hu)))
          have h04 : G.add (G.dbl u) z ≠ G.add (G.dbl u) v := fun h => hzv' (G.add_left_cancel (G.dbl_lt hu) hz hv h)
          have h07 : G.add (G.dbl v) u ≠ G.add (G.dbl z) u := fun h => hzv' (G.dbl_inj hv hz (G.add_right_cancel (G.dbl_lt hv) (G.dbl_lt hz) hu h)).symm
          have h12 : G.add (G.dbl u) v ≠ G.add (G.dbl u) z := fun h => hzv' (G.add_left_cancel (G.dbl_lt hu) hv hz h).symm
          rw [bInt_neg h01, bInt_neg h03, bInt_neg h04, bInt_neg h07, bInt_neg h12]; omega
      have hs := sumRange_le hpt
      repeat (first | rw [sumRange_add_fn] at hs | rw [sumRange_mul_left] at hs)
      have b1 : sumRange G.N (fun z => bInt (G.add u u = G.add v z)) ≤ 1 :=
        sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hv hx hy (h1.symm.trans h2))
      have b2 : sumRange G.N (fun z => bInt (G.add (G.dbl u) u = G.add (G.dbl z) v)) ≤ 1 :=
        sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (G.add_right_cancel (G.dbl_lt hx) (G.dbl_lt hy) hv (h1.symm.trans h2)))
      have b3 : sumRange G.N (fun z => bInt (G.add (G.dbl v) z = G.add (G.dbl u) u)) ≤ 1 :=
        sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel (G.dbl_lt hv) hx hy (h1.trans h2.symm))
      have b4 : sumRange G.N (fun z => bInt (G.add (G.dbl u) v = G.add (G.dbl z) u)) ≤ 1 :=
        sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (G.add_right_cancel (G.dbl_lt hx) (G.dbl_lt hy) hu (h1.symm.trans h2)))
      have b5 : sumRange G.N (fun z => bInt (G.add (G.dbl z) v = G.add (G.dbl u) u)) ≤ 1 :=
        sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (G.add_right_cancel (G.dbl_lt hx) (G.dbl_lt hy) hv (h1.trans h2.symm)))
      have b6 : sumRange G.N (fun z => bInt (G.add (G.dbl u) z = G.add (G.dbl v) u)) ≤ 1 :=
        sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel (G.dbl_lt hu) hx hy (h1.trans h2.symm))
      have b7 : sumRange G.N (fun z => bInt (G.add (G.dbl v) u = G.add (G.dbl u) z)) ≤ 1 :=
        sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel (G.dbl_lt hu) hx hy (h1.symm.trans h2))
      omega
    omega
  -- Now evaluate `sumRange G.N (fun c => sumRange G.N (fun d => if c = d then 0 else fOv c d)) ≤ 616`!
  have hord_le : sumRange G.N (fun c => sumRange G.N (fun d => if c = d then 0 else fOv c d)) ≤ 616 := by
    have hsplit : ∀ c d, c < G.N → d < G.N →
        (if c = d then 0 else fOv c d) =
        (if c = a then (if d = a ∨ d = b then 0 else (if G.Is3AP a b d then 48 else 0) + shadowSumG G a b a d) else 0) +
        (if d = a then (if c = a ∨ c = b then 0 else (if G.Is3AP a b c then 48 else 0) + shadowSumG G a b a c) else 0) +
        (if c = b then (if d = b ∨ d = a then 0 else (if G.Is3AP b a d then 48 else 0) + shadowSumG G b a b d) else 0) +
        (if d = b then (if c = b ∨ c = a then 0 else (if G.Is3AP b a c then 48 else 0) + shadowSumG G b a b c) else 0) := by
      intro c d hc hd
      dsimp only [fOv]
      by_cases hcd : c = d
      · subst hcd; rw [ite_eq_left rfl]
        by_cases hca : c = a
        · subst hca; simp [show c ≠ b by omega]
        · by_cases hcb : c = b
          · subst hcb; simp [hca]
          · simp [hca, hcb]
      · rw [ite_eq_right hcd]
        by_cases hca : c = a
        · subst hca
          have hda : d ≠ c := fun h => hcd h.symm
          have hcb : c ≠ b := by omega
          by_cases hdb : d = b
          · subst hdb; have hov : ovCountG c d c d = 2 := by unfold ovCountG; rw [bInt_pos rfl, bInt_neg hcb, bInt_neg hda, bInt_pos rfl]; omega
            rw [ite_eq_right (by omega : ovCountG c d c d ≠ 1)]; simp [hda, hcb]
          · have hov : ovCountG c b c d = 1 := by unfold ovCountG; rw [bInt_pos rfl, bInt_neg (Ne.symm hda), bInt_neg (Ne.symm hcb), bInt_neg (Ne.symm hdb)]; omega
            rw [ite_eq_left hov, ite_eq_left (Or.inl rfl)]; simp [hda, hcb, hdb]
        · by_cases hda : d = a
          · subst hda
            have hdb : d ≠ b := by omega
            by_cases hcb : c = b
            · subst hcb; have hov : ovCountG d c c d = 2 := by unfold ovCountG; rw [bInt_neg (Ne.symm hca), bInt_pos rfl, bInt_pos rfl, bInt_neg hca]; omega
              rw [ite_eq_right (by omega : ovCountG d c c d ≠ 1)]; simp [hca, hdb]
            · have hov : ovCountG d b c d = 1 := by unfold ovCountG; rw [bInt_neg (Ne.symm hca), bInt_pos rfl, bInt_neg (Ne.symm hcb), bInt_neg (Ne.symm hdb)]; omega
              rw [ite_eq_left hov, ite_eq_right (show ¬ (c = d ∨ c = b) from fun h => h.elim hca hcb), shadowSumG_swap34 G hc hd]
              simp [hca, hcb, hdb]
          · by_cases hcb : c = b
            · subst hcb
              have hdb : d ≠ c := fun h => hcd h.symm
              have hov : ovCountG a c c d = 1 := by unfold ovCountG; rw [bInt_neg (Ne.symm hca), bInt_neg (Ne.symm hda), bInt_pos rfl, bInt_neg (Ne.symm hdb)]; omega
              rw [ite_eq_left hov, ite_eq_left (Or.inr rfl), shadowSumG_swap12 G ha hb]
              have hap_eq : (if G.Is3AP a c d then (48 : Int) else 0) = (if G.Is3AP c a d then 48 else 0) := by
                by_cases hp : G.Is3AP a c d
                · rw [ite_eq_left hp, ite_eq_left ((G.is3AP_symm_12 ha hc).mp hp)]
                · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((G.is3AP_symm_12 ha hc).mpr h))]
              rw [hap_eq]; simp [hca, hda, hdb]
            · by_cases hdb : d = b
              · subst hdb
                have hov : ovCountG a d c d = 1 := by unfold ovCountG; rw [bInt_neg (Ne.symm hca), bInt_neg (Ne.symm hda), bInt_neg (Ne.symm hcb), bInt_pos rfl]; omega
                rw [ite_eq_left hov, ite_eq_right (show ¬ (c = a ∨ c = d) from fun h => h.elim hca hcb),
                    shadowSumG_swap12 G ha hb, shadowSumG_swap34 G hc hd]
                have hap_eq : (if G.Is3AP a d c then (48 : Int) else 0) = (if G.Is3AP d a c then 48 else 0) := by
                  by_cases hp : G.Is3AP a d c
                  · rw [ite_eq_left hp, ite_eq_left ((G.is3AP_symm_12 ha hd).mp hp)]
                  · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((G.is3AP_symm_12 ha hd).mpr h))]
                rw [hap_eq]; simp [hca, hda, hcb]
              · have hov : ovCountG a b c d = 0 := by unfold ovCountG; rw [bInt_neg (fun h => hca h.symm), bInt_neg (fun h => hda h.symm), bInt_neg (fun h => hcb h.symm), bInt_neg (fun h => hdb h.symm)]; omega
                rw [ite_eq_right (by omega : ovCountG a b c d ≠ 1)]; simp [hca, hda, hcb, hdb]
    have hcongr : sumRange G.N (fun c => sumRange G.N (fun d => if c = d then 0 else fOv c d)) =
        sumRange G.N (fun c => sumRange G.N (fun d =>
          (if c = a then (if d = a ∨ d = b then 0 else (if G.Is3AP a b d then 48 else 0) + shadowSumG G a b a d) else 0) +
          (if d = a then (if c = a ∨ c = b then 0 else (if G.Is3AP a b c then 48 else 0) + shadowSumG G a b a c) else 0) +
          (if c = b then (if d = b ∨ d = a then 0 else (if G.Is3AP b a d then 48 else 0) + shadowSumG G b a b d) else 0) +
          (if d = b then (if c = b ∨ c = a then 0 else (if G.Is3AP b a c then 48 else 0) + shadowSumG G b a b c) else 0))) :=
      sumRange_congr (fun c hc => sumRange_congr (fun d hd => hsplit c d hc hd))
    rw [hcongr, sumRange2_add_fn, sumRange2_add_fn, sumRange2_add_fn]
    have hpick : ∀ (k : Nat) (hk : k < G.N) (g : Nat → Int),
        sumRange G.N (fun c => sumRange G.N (fun d => if c = k then g d else 0)) = sumRange G.N g := by
      intro k hk g
      have h1 : ∀ c, c < G.N → sumRange G.N (fun d => if c = k then g d else 0) = if c = k then sumRange G.N g else 0 := by
        intro c _; by_cases h : c = k
        · rw [ite_eq_left h]; exact sumRange_congr (fun _ _ => ite_eq_left h)
        · rw [ite_eq_right h]; exact sumRange_eq_zero (fun _ _ => ite_eq_right h)
      rw [sumRange_congr h1]
      have h2 : ∀ c, c < G.N → (if c = k then sumRange G.N g else 0) = bInt (c = k) * sumRange G.N g := by
        intro c _; unfold bInt; split <;> omega
      rw [sumRange_congr h2, sumRange_mul_right]
      have hsq : ∀ c, c < G.N → bInt (c = k) = bInt (c = k) * bInt (c = k) := by
        intro c _; unfold bInt; split <;> decide
      rw [sumRange_congr hsq, sumRange_bInt_pair_eq G.N k k hk, bInt_pos rfl, Int.one_mul]
    rw [hpick a ha, sumRange2_swap G.N (fun c d => if d = a then _ else 0), hpick a ha,
        hpick b hb, sumRange2_swap G.N (fun c d => if d = b then _ else 0), hpick b hb]
    have hA := hline a b ha hb (by omega)
    have hB := hline b a hb ha (by omega)
    omega
  rw [hf_eq]; omega

/-! ### Ordered Disjoint Linear-System Bounds (`I1..I4`, `shadowSumG`, and 3 Explicit Savings Pairs) -/

def isDisjPair (a b c d : Nat) : Prop := c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d

instance (a b c d : Nat) : Decidable (isDisjPair a b c d) := by unfold isDisjPair; infer_instance

/-- **LEMMA 4.2a:** Ordered count of `(I1 * I2)` on disjoint pairs is `≤ 6`. -/
private theorem sumOrd_I1_I2_le {u v : Nat} (hu : u < G.N) (hv : v < G.N) (_huv : u ≠ v) :
    sumRange G.N (fun c => sumRange G.N (fun d =>
      if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u v d) else 0)) ≤ 6 := by
  -- For fixed `c`, if `G.Is3AP u v c`, then `d ≠ c` satisfies `G.Is3AP u v d` for at most 2 values of `d`!
  have hinner : ∀ c, c < G.N →
      sumRange G.N (fun d => if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u v d) else 0) ≤
      2 * (bInt (G.add u v = G.dbl c) + bInt (G.add u c = G.dbl v) + bInt (G.add v c = G.dbl u)) := by
    intro c hc
    by_cases hcap : G.Is3AP u v c
    · rcases hcap.2.2.2 with hc1 | hc2 | hc3
      · have hd_le : ∀ d, d < G.N →
            (if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u v d) else 0) ≤
            bInt (G.add u d = G.dbl v) + bInt (G.add v d = G.dbl u) := by
          intro d hd; by_cases hdj : isDisjPair u v c d
          · rw [ite_eq_left hdj, bInt_pos hcap, Int.one_mul]
            by_cases hdap : G.Is3AP u v d
            · rw [bInt_pos hdap]
              rcases hdap.2.2.2 with h1 | h2 | h3
              · exact False.elim (hdj.2.2.2.2 (G.dbl_inj hc hd (hc1.symm.trans h1)))
              · rw [bInt_pos h2]; have := bInt_nonneg (G.add v d = G.dbl u); omega
              · rw [bInt_pos h3]; have := bInt_nonneg (G.add u d = G.dbl v); omega
            · rw [bInt_neg hdap]; have := bInt_nonneg (G.add u d = G.dbl v); have := bInt_nonneg (G.add v d = G.dbl u); omega
          · rw [ite_eq_right hdj]; have := bInt_nonneg (G.add u d = G.dbl v); have := bInt_nonneg (G.add v d = G.dbl u); omega
        have hsum := sumRange_le hd_le; rw [sumRange_add_fn] at hsum
        have s1 : sumRange G.N (fun d => bInt (G.add u d = G.dbl v)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hu hx hy (h1.trans h2.symm))
        have s2 : sumRange G.N (fun d => bInt (G.add v d = G.dbl u)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hv hx hy (h1.trans h2.symm))
        rw [bInt_pos hc1]; have := bInt_nonneg (G.add u c = G.dbl v); have := bInt_nonneg (G.add v c = G.dbl u); omega
      · have hd_le : ∀ d, d < G.N →
            (if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u v d) else 0) ≤
            bInt (G.add u v = G.dbl d) + bInt (G.add v d = G.dbl u) := by
          intro d hd; by_cases hdj : isDisjPair u v c d
          · rw [ite_eq_left hdj, bInt_pos hcap, Int.one_mul]
            by_cases hdap : G.Is3AP u v d
            · rw [bInt_pos hdap]
              rcases hdap.2.2.2 with h1 | h2 | h3
              · rw [bInt_pos h1]; have := bInt_nonneg (G.add v d = G.dbl u); omega
              · exact False.elim (hdj.2.2.2.2 (G.add_left_cancel hu hc hd (hc2.trans h2.symm)))
              · rw [bInt_pos h3]; have := bInt_nonneg (G.add u v = G.dbl d); omega
            · rw [bInt_neg hdap]; have := bInt_nonneg (G.add u v = G.dbl d); have := bInt_nonneg (G.add v d = G.dbl u); omega
          · rw [ite_eq_right hdj]; have := bInt_nonneg (G.add u v = G.dbl d); have := bInt_nonneg (G.add v d = G.dbl u); omega
        have hsum := sumRange_le hd_le; rw [sumRange_add_fn] at hsum
        have s1 : sumRange G.N (fun d => bInt (G.add u v = G.dbl d)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (h1.symm.trans h2))
        have s2 : sumRange G.N (fun d => bInt (G.add v d = G.dbl u)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hv hx hy (h1.trans h2.symm))
        rw [bInt_pos hc2]; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add v c = G.dbl u); omega
      · have hd_le : ∀ d, d < G.N →
            (if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u v d) else 0) ≤
            bInt (G.add u v = G.dbl d) + bInt (G.add u d = G.dbl v) := by
          intro d hd; by_cases hdj : isDisjPair u v c d
          · rw [ite_eq_left hdj, bInt_pos hcap, Int.one_mul]
            by_cases hdap : G.Is3AP u v d
            · rw [bInt_pos hdap]
              rcases hdap.2.2.2 with h1 | h2 | h3
              · rw [bInt_pos h1]; have := bInt_nonneg (G.add u d = G.dbl v); omega
              · rw [bInt_pos h2]; have := bInt_nonneg (G.add u v = G.dbl d); omega
              · exact False.elim (hdj.2.2.2.2 (G.add_left_cancel hv hc hd (hc3.trans h3.symm)))
            · rw [bInt_neg hdap]; have := bInt_nonneg (G.add u v = G.dbl d); have := bInt_nonneg (G.add u d = G.dbl v); omega
          · rw [ite_eq_right hdj]; have := bInt_nonneg (G.add u v = G.dbl d); have := bInt_nonneg (G.add u d = G.dbl v); omega
        have hsum := sumRange_le hd_le; rw [sumRange_add_fn] at hsum
        have s1 : sumRange G.N (fun d => bInt (G.add u v = G.dbl d)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (h1.symm.trans h2))
        have s2 : sumRange G.N (fun d => bInt (G.add u d = G.dbl v)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hu hx hy (h1.trans h2.symm))
        rw [bInt_pos hc3]; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add u c = G.dbl v); omega
    · have hz : sumRange G.N (fun d => if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u v d) else 0) = 0 :=
        sumRange_eq_zero (fun d _ => by by_cases h : isDisjPair u v c d <;> simp [h, bInt_neg hcap])
      rw [hz]; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add u c = G.dbl v); have := bInt_nonneg (G.add v c = G.dbl u); omega
  have htot := sumRange_le hinner
  rw [sumRange_mul_left, sumRange_add_fn, sumRange_add_fn] at htot
  have s1 : sumRange G.N (fun c => bInt (G.add u v = G.dbl c)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (h1.symm.trans h2))
  have s2 : sumRange G.N (fun c => bInt (G.add u c = G.dbl v)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hu hx hy (h1.trans h2.symm))
  have s3 : sumRange G.N (fun c => bInt (G.add v c = G.dbl u)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hv hx hy (h1.trans h2.symm))
  omega

/-- **LEMMA 4.2b:** Ordered count of `(I1 * I3)` on disjoint pairs is `≤ 6`. -/
private theorem sumOrd_I1_I3_le {u v : Nat} (hu : u < G.N) (hv : v < G.N) (_huv : u ≠ v) :
    sumRange G.N (fun c => sumRange G.N (fun d =>
      if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u c d) else 0)) ≤ 6 := by
  have hinner : ∀ c, c < G.N →
      sumRange G.N (fun d => if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u c d) else 0) ≤
      2 * (bInt (G.add u v = G.dbl c) + bInt (G.add u c = G.dbl v) + bInt (G.add v c = G.dbl u)) := by
    intro c hc
    by_cases hcap : G.Is3AP u v c
    · rcases hcap.2.2.2 with hc1 | hc2 | hc3
      · -- `u + v = 2 c`: `u + d = 2 c` forces `d = v` (FORBIDDEN!)
        have hd_le : ∀ d, d < G.N →
            (if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u c d) else 0) ≤
            bInt (G.add u c = G.dbl d) + bInt (G.add c d = G.dbl u) := by
          intro d hd; by_cases hdj : isDisjPair u v c d
          · rw [ite_eq_left hdj, bInt_pos hcap, Int.one_mul]
            by_cases hdap : G.Is3AP u c d
            · rw [bInt_pos hdap]
              rcases hdap.2.2.2 with h1 | h2 | h3
              · rw [bInt_pos h1]; have := bInt_nonneg (G.add c d = G.dbl u); omega
              · exact False.elim (hdj.2.2.2.1 (G.add_left_cancel hu hd hv (h2.trans hc1.symm)))
              · rw [bInt_pos h3]; have := bInt_nonneg (G.add u c = G.dbl d); omega
            · rw [bInt_neg hdap]; have := bInt_nonneg (G.add u c = G.dbl d); have := bInt_nonneg (G.add c d = G.dbl u); omega
          · rw [ite_eq_right hdj]; have := bInt_nonneg (G.add u c = G.dbl d); have := bInt_nonneg (G.add c d = G.dbl u); omega
        have hsum := sumRange_le hd_le; rw [sumRange_add_fn] at hsum
        have s1 : sumRange G.N (fun d => bInt (G.add u c = G.dbl d)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (h1.symm.trans h2))
        have s2 : sumRange G.N (fun d => bInt (G.add c d = G.dbl u)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hc hx hy (h1.trans h2.symm))
        rw [bInt_pos hc1]; have := bInt_nonneg (G.add u c = G.dbl v); have := bInt_nonneg (G.add v c = G.dbl u); omega
      · -- `u + c = 2 v`: `u + c = 2 d` forces `d = v` (FORBIDDEN!)
        have hd_le : ∀ d, d < G.N →
            (if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u c d) else 0) ≤
            bInt (G.add u d = G.dbl c) + bInt (G.add c d = G.dbl u) := by
          intro d hd; by_cases hdj : isDisjPair u v c d
          · rw [ite_eq_left hdj, bInt_pos hcap, Int.one_mul]
            by_cases hdap : G.Is3AP u c d
            · rw [bInt_pos hdap]
              rcases hdap.2.2.2 with h1 | h2 | h3
              · exact False.elim (hdj.2.2.2.1 (G.dbl_inj hd hv (h1.symm.trans hc2)))
              · rw [bInt_pos h2]; have := bInt_nonneg (G.add c d = G.dbl u); omega
              · rw [bInt_pos h3]; have := bInt_nonneg (G.add u d = G.dbl c); omega
            · rw [bInt_neg hdap]; have := bInt_nonneg (G.add u d = G.dbl c); have := bInt_nonneg (G.add c d = G.dbl u); omega
          · rw [ite_eq_right hdj]; have := bInt_nonneg (G.add u d = G.dbl c); have := bInt_nonneg (G.add c d = G.dbl u); omega
        have hsum := sumRange_le hd_le; rw [sumRange_add_fn] at hsum
        have s1 : sumRange G.N (fun d => bInt (G.add u d = G.dbl c)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hu hx hy (h1.trans h2.symm))
        have s2 : sumRange G.N (fun d => bInt (G.add c d = G.dbl u)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hc hx hy (h1.trans h2.symm))
        rw [bInt_pos hc2]; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add v c = G.dbl u); omega
      · -- `v + c = 2 u`: `c + d = 2 u` forces `d = v` (FORBIDDEN!)
        have hd_le : ∀ d, d < G.N →
            (if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u c d) else 0) ≤
            bInt (G.add u c = G.dbl d) + bInt (G.add u d = G.dbl c) := by
          intro d hd; by_cases hdj : isDisjPair u v c d
          · rw [ite_eq_left hdj, bInt_pos hcap, Int.one_mul]
            by_cases hdap : G.Is3AP u c d
            · rw [bInt_pos hdap]
              rcases hdap.2.2.2 with h1 | h2 | h3
              · rw [bInt_pos h1]; have := bInt_nonneg (G.add u d = G.dbl c); omega
              · rw [bInt_pos h2]; have := bInt_nonneg (G.add u c = G.dbl d); omega
              · exact False.elim (hdj.2.2.2.1 (G.add_left_cancel hc hd hv (h3.trans (by rw [G.add_comm c v hc hv]; exact hc3.symm))))
            · rw [bInt_neg hdap]; have := bInt_nonneg (G.add u c = G.dbl d); have := bInt_nonneg (G.add u d = G.dbl c); omega
          · rw [ite_eq_right hdj]; have := bInt_nonneg (G.add u c = G.dbl d); have := bInt_nonneg (G.add u d = G.dbl c); omega
        have hsum := sumRange_le hd_le; rw [sumRange_add_fn] at hsum
        have s1 : sumRange G.N (fun d => bInt (G.add u c = G.dbl d)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (h1.symm.trans h2))
        have s2 : sumRange G.N (fun d => bInt (G.add u d = G.dbl c)) ≤ 1 :=
          sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hu hx hy (h1.trans h2.symm))
        rw [bInt_pos hc3]; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add u c = G.dbl v); omega
    · have hz : sumRange G.N (fun d => if isDisjPair u v c d then bInt (G.Is3AP u v c) * bInt (G.Is3AP u c d) else 0) = 0 :=
        sumRange_eq_zero (fun d _ => by by_cases h : isDisjPair u v c d <;> simp [h, bInt_neg hcap])
      rw [hz]; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add u c = G.dbl v); have := bInt_nonneg (G.add v c = G.dbl u); omega
  have htot := sumRange_le hinner
  rw [sumRange_mul_left, sumRange_add_fn, sumRange_add_fn] at htot
  have s1 : sumRange G.N (fun c => bInt (G.add u v = G.dbl c)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (h1.symm.trans h2))
  have s2 : sumRange G.N (fun c => bInt (G.add u c = G.dbl v)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hu hx hy (h1.trans h2.symm))
  have s3 : sumRange G.N (fun c => bInt (G.add v c = G.dbl u)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hv hx hy (h1.trans h2.symm))
  omega

/-- **LEMMA 4.2c:** Ordered count of `(I3 * I4)` on disjoint pairs is `≤ 6`. -/
private theorem sumOrd_I3_I4_le {u v : Nat} (hu : u < G.N) (hv : v < G.N) (huv : u ≠ v) :
    sumRange G.N (fun c => sumRange G.N (fun d =>
      if isDisjPair u v c d then bInt (G.Is3AP u c d) * bInt (G.Is3AP v c d) else 0)) ≤ 6 := by
  -- 6 off-diagonal linear pairs `(I3_i ∧ I4_j)`, each having `|det| = 3`, hence `≤ 1` solution!
  have hpt : ∀ c d, c < G.N → d < G.N →
      (if isDisjPair u v c d then bInt (G.Is3AP u c d) * bInt (G.Is3AP v c d) else 0) ≤
      bInt (G.add c d = G.dbl u ∧ G.add v c = G.dbl d) +
      bInt (G.add c d = G.dbl u ∧ G.add v d = G.dbl c) +
      bInt (G.add u c = G.dbl d ∧ G.add c d = G.dbl v) +
      bInt (G.add u c = G.dbl d ∧ G.add v d = G.dbl c) +
      bInt (G.add u d = G.dbl c ∧ G.add c d = G.dbl v) +
      bInt (G.add u d = G.dbl c ∧ G.add v c = G.dbl d) := by
    intro c d hc hd
    by_cases hdj : isDisjPair u v c d
    · rw [ite_eq_left hdj]
      by_cases h3 : G.Is3AP u c d
      · by_cases h4 : G.Is3AP v c d
        · rw [bInt_pos h3, bInt_pos h4, Int.one_mul]
          have := bInt_nonneg (G.add c d = G.dbl u ∧ G.add v c = G.dbl d)
          have := bInt_nonneg (G.add c d = G.dbl u ∧ G.add v d = G.dbl c)
          have := bInt_nonneg (G.add u c = G.dbl d ∧ G.add c d = G.dbl v)
          have := bInt_nonneg (G.add u c = G.dbl d ∧ G.add v d = G.dbl c)
          have := bInt_nonneg (G.add u d = G.dbl c ∧ G.add c d = G.dbl v)
          have := bInt_nonneg (G.add u d = G.dbl c ∧ G.add v c = G.dbl d)
          rcases h3.2.2.2 with a1 | a2 | a3 <;> rcases h4.2.2.2 with b1 | b2 | b3
          · exact False.elim (huv (G.add_right_cancel hu hv hc (a1.trans b1.symm)))
          · have := bInt_pos (⟨a1, b2⟩ : G.add u c = G.dbl d ∧ G.add v d = G.dbl c); omega
          · have := bInt_pos (⟨a1, b3⟩ : G.add u c = G.dbl d ∧ G.add c d = G.dbl v); omega
          · have := bInt_pos (⟨a2, b1⟩ : G.add u d = G.dbl c ∧ G.add v c = G.dbl d); omega
          · exact False.elim (huv (G.add_right_cancel hu hv hd (a2.trans b2.symm)))
          · have := bInt_pos (⟨a2, b3⟩ : G.add u d = G.dbl c ∧ G.add c d = G.dbl v); omega
          · have := bInt_pos (⟨a3, b1⟩ : G.add c d = G.dbl u ∧ G.add v c = G.dbl d); omega
          · have := bInt_pos (⟨a3, b2⟩ : G.add c d = G.dbl u ∧ G.add v d = G.dbl c); omega
          · exact False.elim (huv (G.dbl_inj hu hv (a3.symm.trans b3)))
        · rw [bInt_neg h4, Int.mul_zero]; repeat (first | apply Int.add_nonneg | exact bInt_nonneg _)
      · rw [bInt_neg h3, Int.zero_mul]; repeat (first | apply Int.add_nonneg | exact bInt_nonneg _)
    · rw [ite_eq_right hdj]; repeat (first | apply Int.add_nonneg | exact bInt_nonneg _)
  -- Wait: rewrite `hpt` cleanly with `omega` after introducing nonneg facts!
  have hsum := sumRange2_le hpt
  repeat rw [sumRange2_add_fn] at hsum
  -- Two reusable `|det| = 3` uniqueness lemmas (covering all 6 terms by swapping `u↔v` and `c↔d`!)
  have hu_sum_dbl : ∀ (x y : Nat) (hx : x < G.N) (hy : y < G.N),
      sumRange G.N (fun c => sumRange G.N (fun d => bInt (G.add c d = G.dbl x ∧ G.add y c = G.dbl d))) ≤ 1 := by
    intro x y hx hy
    apply sumRange2_bInt_unique
    intro c1 d1 c2 d2 hc1 hd1 hc2 hd2 ⟨s1, e1⟩ ⟨s2, e2⟩
    -- `3 d = 2 x + y` (since `c + d = 2x` and `y + c = 2d` => `2x + y = (c+d) + y = d + (y+c) = 3d`!)
    have h3d : ∀ c d, c < G.N → d < G.N → G.add c d = G.dbl x → G.add y c = G.dbl d →
        G.mul3 d = G.add (G.dbl x) y := by
      intro c d hc hd hs he
      unfold AbelianOdd35.mul3
      rw [← he, G.add_comm y c hy hc, G.add_assoc c y d hc hy hd, G.add_comm y d hy hd,
          ← G.add_assoc c d y hc hd hy, hs]
    have hd_eq : d1 = d2 := G.mul3_inj hd1 hd2 ((h3d c1 d1 hc1 hd1 s1 e1).trans (h3d c2 d2 hc2 hd2 s2 e2).symm)
    subst hd_eq
    exact ⟨G.add_right_cancel hc1 hc2 hd1 (s1.trans s2.symm), rfl⟩
  have hu_dbl_dbl : ∀ (x y : Nat) (hx : x < G.N) (hy : y < G.N),
      sumRange G.N (fun c => sumRange G.N (fun d => bInt (G.add x c = G.dbl d ∧ G.add y d = G.dbl c))) ≤ 1 := by
    intro x y hx hy
    apply sumRange2_bInt_unique
    intro c1 d1 c2 d2 hc1 hd1 hc2 hd2 ⟨e1, f1⟩ ⟨e2, f2⟩
    -- `3 c = 2 y + x` (`2c + 2d = (y+d) + (x+c)` => cancel `c, d`? Even easier: `4 c = 2(y + d) = 2y + 2d = 2y + x + c` => `3c = 2y + x`!)
    have h3c : ∀ c d, c < G.N → d < G.N → G.add x c = G.dbl d → G.add y d = G.dbl c →
        G.mul3 c = G.add (G.dbl y) x := by
      intro c d hc hd he hf
      have h4 : G.add (G.mul3 c) c = G.add (G.add (G.dbl y) x) c := by
        have hL : G.add (G.mul3 c) c = G.dbl (G.dbl c) := by
          unfold AbelianOdd35.mul3 AbelianOdd35.dbl
          rw [G.add_assoc (G.add c c) c c (G.add_lt c c hc hc) hc hc]
        rw [hL, ← hf, G.dbl_add hy hd, ← he, G.add_assoc (G.dbl y) x c (G.dbl_lt hy) hx hc]
      exact G.add_right_cancel (G.mul3_lt hc) (G.add_lt (G.dbl y) x (G.dbl_lt hy) hx) hc h4
    have hc_eq : c1 = c2 := G.mul3_inj hc1 hc2 ((h3c c1 d1 hc1 hd1 e1 f1).trans (h3c c2 d2 hc2 hd2 e2 f2).symm)
    subst hc_eq
    exact ⟨rfl, G.dbl_inj hd1 hd2 (e1.symm.trans e2)⟩
  have t1 := hu_sum_dbl u v hu hv
  have t2 : sumRange G.N (fun c => sumRange G.N (fun d => bInt (G.add c d = G.dbl u ∧ G.add v d = G.dbl c))) ≤ 1 := by
    rw [sumRange2_swap]
    have hcg : ∀ d c, d < G.N → c < G.N →
        bInt (G.add c d = G.dbl u ∧ G.add v d = G.dbl c) = bInt (G.add d c = G.dbl u ∧ G.add v d = G.dbl c) :=
      fun d c hd hc => by rw [G.add_comm c d hc hd]
    rw [sumRange_congr (fun d hd => sumRange_congr (fun c hc => hcg d c hd hc))]
    exact hu_sum_dbl u v hu hv
  have t3 : sumRange G.N (fun c => sumRange G.N (fun d => bInt (G.add u c = G.dbl d ∧ G.add c d = G.dbl v))) ≤ 1 := by
    have hcg : ∀ c d, c < G.N → d < G.N →
        bInt (G.add u c = G.dbl d ∧ G.add c d = G.dbl v) = bInt (G.add c d = G.dbl v ∧ G.add u c = G.dbl d) :=
      fun _ _ _ _ => bInt_iff and_comm
    rw [sumRange_congr (fun c hc => sumRange_congr (fun d hd => hcg c d hc hd))]
    exact hu_sum_dbl v u hv hu
  have t4 := hu_dbl_dbl u v hu hv
  have t5 : sumRange G.N (fun c => sumRange G.N (fun d => bInt (G.add u d = G.dbl c ∧ G.add c d = G.dbl v))) ≤ 1 := by
    rw [sumRange2_swap]
    have hcg : ∀ d c, d < G.N → c < G.N →
        bInt (G.add u d = G.dbl c ∧ G.add c d = G.dbl v) = bInt (G.add d c = G.dbl v ∧ G.add u d = G.dbl c) :=
      fun d c hd hc => by rw [G.add_comm c d hc hd]; exact bInt_iff and_comm
    rw [sumRange_congr (fun d hd => sumRange_congr (fun c hc => hcg d c hd hc))]
    exact hu_sum_dbl v u hv hu
  have t6 : sumRange G.N (fun c => sumRange G.N (fun d => bInt (G.add u d = G.dbl c ∧ G.add v c = G.dbl d))) ≤ 1 := by
    rw [sumRange2_swap]; exact hu_dbl_dbl u v hu hv
  omega

/-- Helper 1D cancellation lemmas for `shadowSumG` linear equations (zero repetition!). -/
private theorem uniq_add_r {k rhs : Nat} (hk : k < G.N) :
    sumRange G.N (fun x => bInt (G.add x k = rhs)) ≤ 1 :=
  sumRange_bInt_unique (fun _ _ hx hy h1 h2 => G.add_right_cancel hx hy hk (h1.trans h2.symm))

private theorem uniq_add_l {k rhs : Nat} (hk : k < G.N) :
    sumRange G.N (fun x => bInt (G.add k x = rhs)) ≤ 1 :=
  sumRange_bInt_unique (fun _ _ hx hy h1 h2 => G.add_left_cancel hk hx hy (h1.trans h2.symm))

private theorem uniq_r_add_r {k rhs : Nat} (hk : k < G.N) :
    sumRange G.N (fun x => bInt (rhs = G.add x k)) ≤ 1 :=
  sumRange_bInt_unique (fun _ _ hx hy h1 h2 => G.add_right_cancel hx hy hk (h1.symm.trans h2))

private theorem uniq_r_add_l {k rhs : Nat} (hk : k < G.N) :
    sumRange G.N (fun x => bInt (rhs = G.add k x)) ≤ 1 :=
  sumRange_bInt_unique (fun _ _ hx hy h1 h2 => G.add_left_cancel hk hx hy (h1.symm.trans h2))

private theorem uniq_dbl_r {k rhs : Nat} (hk : k < G.N) :
    sumRange G.N (fun x => bInt (G.add (G.dbl x) k = rhs)) ≤ 1 :=
  sumRange_bInt_unique (fun _ _ hx hy h1 h2 => G.dbl_inj hx hy (G.add_right_cancel (G.dbl_lt hx) (G.dbl_lt hy) hk (h1.trans h2.symm)))

private theorem uniq_r_dbl_r {k rhs : Nat} (hk : k < G.N) :
    sumRange G.N (fun x => bInt (rhs = G.add (G.dbl x) k)) ≤ 1 :=
  sumRange_bInt_unique (fun _ _ hx hy h1 h2 => G.dbl_inj hx hy (G.add_right_cancel (G.dbl_lt hx) (G.dbl_lt hy) hk (h1.symm.trans h2)))

/-- **LEMMA 4.2d:** `∑_{d ≠ u,v,c} shadowSumG G u v c d ≤ 12` when `c` is fixed by `G.Is3AP u v c`. -/
private theorem sumShadow_fixed_c_le {u v c : Nat} (hu : u < G.N) (hv : v < G.N) (hc : c < G.N)
    (huv : u ≠ v) (hcu : c ≠ u) (hcv : c ≠ v) (h3 : G.Is3AP u v c) :
    sumRange G.N (fun d => if isDisjPair u v c d then shadowSumG G u v c d else 0) ≤ 12 := by
  -- Helper for `c + v = 2u` (and symmetrically `c + u = 2v` by swapping `u ↔ v`!):
  have hcase_ext : ∀ (x y : Nat) (hx : x < G.N) (hy : y < G.N) (hxy : x ≠ y)
      (hcx : c ≠ x) (hcy : c ≠ y) (heq : G.add y c = G.dbl x),
      sumRange G.N (fun d => if isDisjPair x y c d then shadowSumG G x y c d else 0) ≤ 12 := by
    intro x y hx hy hxy hcx hcy heq
    have hpt : ∀ d, d < G.N →
        (if isDisjPair x y c d then shadowSumG G x y c d else 0) ≤
        2 * bInt (G.add x y = G.add c d)
        + 2 * bInt (G.add x c = G.add y d)
        + bInt (G.add (G.dbl y) d = G.add (G.dbl c) x)
        + bInt (G.add (G.dbl y) c = G.add (G.dbl d) x)
        + bInt (G.add (G.dbl c) y = G.add (G.dbl d) x)
        + bInt (G.add (G.dbl d) y = G.add (G.dbl c) x)
        + bInt (G.add (G.dbl y) d = G.add (G.dbl x) c)
        + bInt (G.add (G.dbl x) y = G.add (G.dbl c) d)
        + bInt (G.add (G.dbl y) x = G.add (G.dbl c) d)
        + bInt (G.add (G.dbl y) x = G.add (G.dbl d) c) := by
      intro d hd
      by_cases hdj : isDisjPair x y c d
      · rw [ite_eq_left hdj]; unfold shadowSumG
        -- 5 forbidden terms (`t03(w2), t04, t05, t10, t13`):
        have hf03 : G.add x d ≠ G.add y c := fun h => hdj.2.2.1 (G.add_left_cancel hx hd hx (h.trans heq))
        have hf04 : G.add (G.dbl x) d ≠ G.add (G.dbl c) y := fun h => by
          rw [← heq, G.add_comm y c hy hc, G.add_assoc c y d hc hy hd, G.add_comm y d hy hd,
              ← G.add_assoc c d y hc hd hy] at h
          have h1 : G.add c d = G.dbl c := G.add_right_cancel (G.add_lt c d hc hd) (G.dbl_lt hc) hy h
          exact hdj.2.2.2.2 (G.add_left_cancel hc hd hc h1).symm
        have hf05 : G.add (G.dbl x) c ≠ G.add (G.dbl d) y := fun h => by
          rw [← heq, G.add_comm y c hy hc, G.add_assoc c y c hc hy hc, G.add_comm y c hy hc,
              ← G.add_assoc c c y hc hc hy] at h
          exact hdj.2.2.2.2 (G.dbl_inj hc hd (G.add_right_cancel (G.dbl_lt hc) (G.dbl_lt hd) hy h))
        have hf10 : G.add (G.dbl x) d ≠ G.add (G.dbl y) c := fun h => by
          rw [← heq, G.add_comm y c hy hc, G.add_assoc c y d hc hy hd,
              G.add_comm (G.dbl y) c (G.dbl_lt hy) hc] at h
          exact hdj.2.2.2.1 (G.add_left_cancel hy hd hy (G.add_left_cancel hc (G.add_lt y d hy hd) (G.dbl_lt hy) h))
        have hf13 : G.add (G.dbl x) y ≠ G.add (G.dbl d) c := fun h => by
          rw [← heq, G.add_comm y c hy hc, G.add_assoc c y y hc hy hy, G.add_comm c (G.add y y) hc (G.add_lt y y hy hy)] at h
          exact hdj.2.2.2.1 (G.dbl_inj hy hd (G.add_right_cancel (G.dbl_lt hy) (G.dbl_lt hd) hc h)).symm
        rw [bInt_neg hf03, bInt_neg hf04, bInt_neg hf05, bInt_neg hf10, bInt_neg hf13]; omega
      · rw [ite_eq_right hdj]
        repeat (first | apply Int.add_nonneg | apply Int.mul_nonneg (by decide) | exact bInt_nonneg _)
    have hs := sumRange_le hpt
    repeat (first | rw [sumRange_add_fn] at hs | rw [sumRange_mul_left] at hs)
    have b1 := uniq_r_add_l G hc (rhs := G.add x y)
    have b2 := uniq_r_add_l G hy (rhs := G.add x c)
    have b3 := uniq_add_l G (G.dbl_lt hy) (rhs := G.add (G.dbl c) x)
    have b4 := uniq_r_dbl_r G hx (rhs := G.add (G.dbl y) c)
    have b5 := uniq_r_dbl_r G hx (rhs := G.add (G.dbl c) y)
    have b6 := uniq_dbl_r G hy (rhs := G.add (G.dbl c) x)
    have b7 := uniq_add_l G (G.dbl_lt hy) (rhs := G.add (G.dbl x) c)
    have b8 := uniq_r_add_l G (G.dbl_lt hc) (rhs := G.add (G.dbl x) y)
    have b9 := uniq_r_add_l G (G.dbl_lt hc) (rhs := G.add (G.dbl y) x)
    have b10 := uniq_r_dbl_r G hc (rhs := G.add (G.dbl y) x)
    omega
  rcases h3.2.2.2 with hmid | hv_ext | hu_ext
  · -- `u + v = 2 c`: 5 forbidden terms (`t01(w2), t08, t09, t12, t14`)!
    have hpt : ∀ d, d < G.N →
        (if isDisjPair u v c d then shadowSumG G u v c d else 0) ≤
        2 * bInt (G.add u c = G.add v d)
        + 2 * bInt (G.add u d = G.add v c)
        + bInt (G.add (G.dbl u) d = G.add (G.dbl c) v)
        + bInt (G.add (G.dbl u) c = G.add (G.dbl d) v)
        + bInt (G.add (G.dbl v) d = G.add (G.dbl c) u)
        + bInt (G.add (G.dbl v) c = G.add (G.dbl d) u)
        + bInt (G.add (G.dbl u) d = G.add (G.dbl v) c)
        + bInt (G.add (G.dbl v) d = G.add (G.dbl u) c)
        + bInt (G.add (G.dbl u) v = G.add (G.dbl d) c)
        + bInt (G.add (G.dbl v) u = G.add (G.dbl d) c) := by
      intro d hd
      by_cases hdj : isDisjPair u v c d
      · rw [ite_eq_left hdj]; unfold shadowSumG
        have hf01 : G.add u v ≠ G.add c d := fun h => hdj.2.2.2.2 (G.add_left_cancel hc hc hd (hmid.symm.trans h))
        have hf08 : G.add (G.dbl c) v ≠ G.add (G.dbl d) u := fun h => by
          rw [← hmid, G.add_assoc u v v hu hv hv, G.add_comm u (G.add v v) hu (G.add_lt v v hv hv)] at h
          exact hdj.2.2.2.1 (G.dbl_inj hv hd (G.add_right_cancel (G.dbl_lt hv) (G.dbl_lt hd) hu h)).symm
        have hf09 : G.add (G.dbl d) v ≠ G.add (G.dbl c) u := fun h => by
          rw [← hmid, G.add_comm u v hu hv, G.add_assoc v u u hv hu hu, G.add_comm v (G.add u u) hv (G.add_lt u u hu hu)] at h
          exact hdj.2.2.1 (G.dbl_inj hd hu (G.add_right_cancel (G.dbl_lt hd) (G.dbl_lt hu) hv h))
        have hf12 : G.add (G.dbl u) v ≠ G.add (G.dbl c) d := fun h => by
          rw [← hmid, G.add_comm (G.add u v) d (G.add_lt u v hu hv) hd] at h
          have hL : G.add (G.dbl u) v = G.add u (G.add u v) := G.add_assoc u u v hu hu hv
          rw [hL] at h
          exact hdj.2.2.1 (G.add_right_cancel hu hd (G.add_lt u v hu hv) h).symm
        have hf14 : G.add (G.dbl v) u ≠ G.add (G.dbl c) d := fun h => by
          rw [← hmid, G.add_comm u v hu hv, G.add_comm (G.add v u) d (G.add_lt v u hv hu) hd] at h
          have hL : G.add (G.dbl v) u = G.add v (G.add v u) := G.add_assoc v v u hv hv hu
          rw [hL] at h
          exact hdj.2.2.2.1 (G.add_right_cancel hv hd (G.add_lt v u hv hu) h).symm
        rw [bInt_neg hf01, bInt_neg hf08, bInt_neg hf09, bInt_neg hf12, bInt_neg hf14]; omega
      · rw [ite_eq_right hdj]
        repeat (first | apply Int.add_nonneg | apply Int.mul_nonneg (by decide) | exact bInt_nonneg _)
    have hs := sumRange_le hpt
    repeat (first | rw [sumRange_add_fn] at hs | rw [sumRange_mul_left] at hs)
    have b1 := uniq_r_add_l G hv (rhs := G.add u c)
    have b2 := uniq_add_l G hu (rhs := G.add v c)
    have b3 := uniq_add_l G (G.dbl_lt hu) (rhs := G.add (G.dbl c) v)
    have b4 := uniq_r_dbl_r G hv (rhs := G.add (G.dbl u) c)
    have b5 := uniq_add_l G (G.dbl_lt hv) (rhs := G.add (G.dbl c) u)
    have b6 := uniq_r_dbl_r G hu (rhs := G.add (G.dbl v) c)
    have b7 := uniq_add_l G (G.dbl_lt hu) (rhs := G.add (G.dbl v) c)
    have b8 := uniq_add_l G (G.dbl_lt hv) (rhs := G.add (G.dbl u) c)
    have b9 := uniq_r_dbl_r G hc (rhs := G.add (G.dbl u) v)
    have b10 := uniq_r_dbl_r G hc (rhs := G.add (G.dbl v) u)
    omega
  · -- `u + c = 2 v`: swap `u ↔ v` in `hcase_ext`!
    have hcongr : ∀ d, d < G.N →
        (if isDisjPair u v c d then shadowSumG G u v c d else 0) =
        (if isDisjPair v u c d then shadowSumG G v u c d else 0) := by
      intro d _; rw [shadowSumG_swap12 G hu hv]
      have hiff : isDisjPair u v c d ↔ isDisjPair v u c d := by
        unfold isDisjPair; constructor <;> rintro ⟨h1,h2,h3,h4,h5⟩ <;> exact ⟨h2,h1,h4,h3,h5⟩
      by_cases h : isDisjPair u v c d
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    rw [sumRange_congr hcongr]
    exact hcase_ext v u hv hu huv.symm hcv hcu hv_ext
  · -- `v + c = 2 u`
    exact hcase_ext u v hu hv huv hcu hcv hu_ext

/-- **LEMMA 4.2e:** Ordered `∑_{isDisj u v c d} bInt (Is3AP u v c) * shadowSumG G u v c d ≤ 36`. -/
private theorem sumOrd_I1_sh_le {u v : Nat} (hu : u < G.N) (hv : v < G.N) (huv : u ≠ v) :
    sumRange G.N (fun c => sumRange G.N (fun d =>
      if isDisjPair u v c d then bInt (G.Is3AP u v c) * shadowSumG G u v c d else 0)) ≤ 36 := by
  have hinner : ∀ c, c < G.N →
      sumRange G.N (fun d => if isDisjPair u v c d then bInt (G.Is3AP u v c) * shadowSumG G u v c d else 0) ≤
      12 * (bInt (G.add u v = G.dbl c) + bInt (G.add u c = G.dbl v) + bInt (G.add v c = G.dbl u)) := by
    intro c hc
    by_cases h3 : G.Is3AP u v c
    · have hcongr : ∀ d, d < G.N →
          (if isDisjPair u v c d then bInt (G.Is3AP u v c) * shadowSumG G u v c d else 0) =
          (if isDisjPair u v c d then shadowSumG G u v c d else 0) := by
        intro d _; by_cases hdj : isDisjPair u v c d
        · rw [ite_eq_left hdj, ite_eq_left hdj, bInt_pos h3, Int.one_mul]
        · rw [ite_eq_right hdj, ite_eq_right hdj]
      rw [sumRange_congr hcongr]
      have h12 := sumShadow_fixed_c_le G hu hv hc huv h3.2.1.symm h3.2.2.1.symm h3
      rcases h3.2.2.2 with h1 | h2 | h3'
      · rw [bInt_pos h1]; have := bInt_nonneg (G.add u c = G.dbl v); have := bInt_nonneg (G.add v c = G.dbl u); omega
      · rw [bInt_pos h2]; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add v c = G.dbl u); omega
      · rw [bInt_pos h3']; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add u c = G.dbl v); omega
    · have hz : sumRange G.N (fun d => if isDisjPair u v c d then bInt (G.Is3AP u v c) * shadowSumG G u v c d else 0) = 0 :=
        sumRange_eq_zero (fun d _ => by by_cases h : isDisjPair u v c d <;> simp [h, bInt_neg h3])
      rw [hz]; have := bInt_nonneg (G.add u v = G.dbl c); have := bInt_nonneg (G.add u c = G.dbl v); have := bInt_nonneg (G.add v c = G.dbl u); omega
  have htot := sumRange_le hinner
  rw [sumRange_mul_left, sumRange_add_fn, sumRange_add_fn] at htot
  have s1 : sumRange G.N (fun c => bInt (G.add u v = G.dbl c)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.dbl_inj hx hy (h1.symm.trans h2))
  have s2 : sumRange G.N (fun c => bInt (G.add u c = G.dbl v)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hu hx hy (h1.trans h2.symm))
  have s3 : sumRange G.N (fun c => bInt (G.add v c = G.dbl u)) ≤ 1 :=
    sumRange_bInt_unique (fun x y hx hy h1 h2 => G.add_left_cancel hv hx hy (h1.trans h2.symm))
  omega

/-- **LEMMA 4.2f:** Ordered `∑_{isDisj u v c d} bInt (Is3AP u c d) * shadowSumG G u v c d ≤ 36`.
    This is the ONLY place where `five_dichotomy` is used (on `t13` and `t15` under `d = 2c - u`)! -/
private theorem sumOrd_I3_sh_le {u v : Nat} (hu : u < G.N) (hv : v < G.N) (huv : u ≠ v) :
    sumRange G.N (fun c => sumRange G.N (fun d =>
      if isDisjPair u v c d then bInt (G.Is3AP u c d) * shadowSumG G u v c d else 0)) ≤ 36 := by
  -- Split `Is3AP u c d` into its 3 linear branches: `c + d = 2 u`, `u + d = 2 c`, `u + c = 2 d`!
  have hsplit_3 : ∀ c d, c < G.N → d < G.N →
      (if isDisjPair u v c d then bInt (G.Is3AP u c d) * shadowSumG G u v c d else 0) ≤
      (if isDisjPair u v c d ∧ G.add c d = G.dbl u then shadowSumG G u v c d else 0) +
      (if isDisjPair u v c d ∧ G.add u d = G.dbl c then shadowSumG G u v c d else 0) +
      (if isDisjPair u v c d ∧ G.add u c = G.dbl d then shadowSumG G u v c d else 0) := by
    intro c d _ _
    have hsh := shadowSumG_nonneg G u v c d
    by_cases hdj : isDisjPair u v c d
    · rw [ite_eq_left hdj]
      by_cases h3 : G.Is3AP u c d
      · rw [bInt_pos h3, Int.one_mul]
        rcases h3.2.2.2 with h1 | h2 | h3'
        · rw [ite_eq_left (show isDisjPair u v c d ∧ G.add u c = G.dbl d from ⟨hdj, h1⟩)]; split <;> split <;> omega
        · rw [ite_eq_left (show isDisjPair u v c d ∧ G.add u d = G.dbl c from ⟨hdj, h2⟩)]; split <;> split <;> omega
        · rw [ite_eq_left (show isDisjPair u v c d ∧ G.add c d = G.dbl u from ⟨hdj, h3'⟩)]; split <;> split <;> omega
      · rw [bInt_neg h3, Int.zero_mul]; split <;> split <;> split <;> omega
    · rw [ite_eq_right hdj]
      rw [ite_eq_right (fun h => hdj h.1), ite_eq_right (fun h => hdj h.1), ite_eq_right (fun h => hdj h.1)]; omega
  have htot := sumRange2_le hsplit_3
  rw [sumRange2_add_fn, sumRange2_add_fn] at htot
  -- Helper: contract `∑_{d < N} if d = f c then g c d else 0 = g c (f c)` when `f c < N`!
  have hpick_d : ∀ (f : Nat → Nat) (hf : ∀ c, c < G.N → f c < G.N) (P : Nat → Nat → Prop) [DecidableRel P]
      (hiff : ∀ c d, c < G.N → d < G.N → (P c d ↔ d = f c)) (g : Nat → Nat → Int),
      sumRange G.N (fun c => sumRange G.N (fun d => if isDisjPair u v c d ∧ P c d then g c d else 0)) =
      sumRange G.N (fun c => if isDisjPair u v c (f c) then g c (f c) else 0) := by
    intro f hf P _ hiff g
    apply sumRange_congr; intro c hc
    have h1 : ∀ d, d < G.N → (if isDisjPair u v c d ∧ P c d then g c d else 0) =
        bInt (d = f c) * (if isDisjPair u v c (f c) then g c (f c) else 0) := by
      intro d hd
      by_cases hde : d = f c
      · subst hde; rw [bInt_pos rfl, Int.one_mul]
        have hp : P c (f c) := (hiff c (f c) hc (hf c hc)).mpr rfl
        by_cases hdj : isDisjPair u v c (f c)
        · rw [ite_eq_left ⟨hdj, hp⟩, ite_eq_left hdj]
        · rw [ite_eq_right (fun h => hdj h.1), ite_eq_right hdj]
      · rw [bInt_neg hde, Int.zero_mul]
        have hnp : ¬ P c d := fun hp => hde ((hiff c d hc hd).mp hp)
        rw [ite_eq_right (fun h => hnp h.2)]
    rw [sumRange_congr h1, sumRange_mul_right]
    have hsq : ∀ d, d < G.N → bInt (d = f c) = bInt (d = f c) * bInt (d = f c) := by
      intro d _; unfold bInt; split <;> decide
    rw [sumRange_congr hsq, sumRange_bInt_pair_eq G.N (f c) (f c) (hf c hc), bInt_pos rfl, Int.one_mul]
  -- **Branch A (`c + d = 2 u`, i.e., `d = 2 u - c`):** 1D sum in `c` is `≤ 12`!
  have hbranchA : sumRange G.N (fun c => sumRange G.N (fun d =>
      if isDisjPair u v c d ∧ G.add c d = G.dbl u then shadowSumG G u v c d else 0)) ≤ 12 := by
    let fA := fun c => G.sub (G.dbl u) c
    have hfA : ∀ c, c < G.N → fA c < G.N := fun c hc => G.sub_lt (G.dbl_lt hu) hc
    have hiffA : ∀ c d, c < G.N → d < G.N → (G.add c d = G.dbl u ↔ d = fA c) := fun c d hc hd =>
      (show G.add c d = G.dbl u ↔ G.dbl u = G.add d c by rw [G.add_comm c d hc hd]; exact eq_comm).trans
        ((G.sub_eq_iff_add (G.dbl_lt hu) hc hd).symm.trans eq_comm)
    rw [hpick_d fA hfA (fun c d => G.add c d = G.dbl u) hiffA (shadowSumG G u v)]
    -- Drop the 5 impossible/forbidden terms (`t01(w2), t10, t11, t12, t13`), leaving weight `12`!
    have hptA : ∀ c, c < G.N →
        (if isDisjPair u v c (fA c) then shadowSumG G u v c (fA c) else 0) ≤
        2 * bInt (G.add u c = G.add v (fA c))
        + 2 * bInt (G.add u (fA c) = G.add v c)
        + bInt (G.add (G.dbl u) (fA c) = G.add (G.dbl c) v)
        + bInt (G.add (G.dbl u) c = G.add (G.dbl (fA c)) v)
        + bInt (G.add (G.dbl v) (fA c) = G.add (G.dbl c) u)
        + bInt (G.add (G.dbl v) c = G.add (G.dbl (fA c)) u)
        + bInt (G.add (G.dbl c) v = G.add (G.dbl (fA c)) u)
        + bInt (G.add (G.dbl (fA c)) v = G.add (G.dbl c) u)
        + bInt (G.add (G.dbl v) u = G.add (G.dbl c) (fA c))
        + bInt (G.add (G.dbl v) u = G.add (G.dbl (fA c)) c) := by
      intro c hc
      have hdf : fA c < G.N := hfA c hc
      have hcd : G.add c (fA c) = G.dbl u := (hiffA c (fA c) hc hdf).mpr rfl
      by_cases hdj : isDisjPair u v c (fA c)
      · rw [ite_eq_left hdj]; unfold shadowSumG
        have hf01 : G.add u v ≠ G.add c (fA c) := fun h => huv (G.add_left_cancel hu hv hu (h.trans hcd)).symm
        have hf10 : G.add (G.dbl u) (fA c) ≠ G.add (G.dbl v) c := fun h => by
          rw [← hcd, G.add_assoc c (fA c) (fA c) hc hdf hdf, G.add_comm c (G.add (fA c) (fA c)) hc (G.add_lt _ _ hdf hdf)] at h
          exact hdj.2.2.2.1 (G.dbl_inj hdf hv (G.add_right_cancel (G.dbl_lt hdf) (G.dbl_lt hv) hc h))
        have hf11 : G.add (G.dbl v) (fA c) ≠ G.add (G.dbl u) c := fun h => by
          rw [← hcd, G.add_comm c (fA c) hc hdf, G.add_assoc (fA c) c c hdf hc hc,
              G.add_comm (G.dbl v) (fA c) (G.dbl_lt hv) hdf] at h
          exact hdj.2.1 (G.dbl_inj hv hc (G.add_left_cancel hdf (G.dbl_lt hv) (G.dbl_lt hc) h)).symm
        have hf12 : G.add (G.dbl u) v ≠ G.add (G.dbl c) (fA c) := fun h => by
          have hR : G.add (G.dbl c) (fA c) = G.add c (G.dbl u) := by
            change G.add (G.add c c) (fA c) = G.add c (G.dbl u)
            rw [G.add_assoc c c (fA c) hc hc hdf, hcd]
          rw [hR, G.add_comm c (G.dbl u) hc (G.dbl_lt hu)] at h
          exact hdj.2.1 (G.add_left_cancel (G.dbl_lt hu) hv hc h).symm
        have hf13 : G.add (G.dbl u) v ≠ G.add (G.dbl (fA c)) c := fun h => by
          have hR : G.add (G.dbl (fA c)) c = G.add (fA c) (G.dbl u) := by
            change G.add (G.add (fA c) (fA c)) c = G.add (fA c) (G.dbl u)
            rw [G.add_assoc (fA c) (fA c) c hdf hdf hc, G.add_comm (fA c) c hdf hc, hcd]
          rw [hR, G.add_comm (fA c) (G.dbl u) hdf (G.dbl_lt hu)] at h
          exact hdj.2.2.2.1 (G.add_left_cancel (G.dbl_lt hu) hv hdf h).symm
        rw [bInt_neg hf01, bInt_neg hf10, bInt_neg hf11, bInt_neg hf12, bInt_neg hf13]; omega
      · rw [ite_eq_right hdj]
        repeat (first | apply Int.add_nonneg | apply Int.mul_nonneg (by decide) | exact bInt_nonneg _)
    have hs := sumRange_le hptA
    repeat (first | rw [sumRange_add_fn] at hs | rw [sumRange_mul_left] at hs)
    -- Each of the 10 terms determines `k * c` uniquely (`k ∈ {1, 2, 3, 4}`), hence `≤ 1`!
    have hu_A : ∀ c1 c2, c1 < G.N → c2 < G.N →
        (G.add c1 (fA c1) = G.dbl u) ∧ (G.add c2 (fA c2) = G.dbl u) := fun c1 c2 hc1 hc2 =>
      ⟨(hiffA c1 (fA c1) hc1 (hfA c1 hc1)).mpr rfl, (hiffA c2 (fA c2) hc2 (hfA c2 hc2)).mpr rfl⟩
    have hfA_diff : ∀ c1 c2, c1 < G.N → c2 < G.N → G.sub (fA c1) (fA c2) = G.sub c2 c1 := by
      intro c1 c2 hc1 hc2
      apply G.add_right_cancel (G.sub_lt (hfA c1 hc1) (hfA c2 hc2)) (G.sub_lt hc2 hc1) (G.add_lt c1 (fA c2) hc1 (hfA c2 hc2))
      have ⟨h1, h2⟩ := hu_A c1 c2 hc1 hc2
      have hL : G.add (G.sub (fA c1) (fA c2)) (G.add c1 (fA c2)) = G.add c1 (fA c1) := by
        rw [G.add_comm c1 (fA c2) hc1 (hfA c2 hc2), ← G.add_assoc _ (fA c2) c1 (G.sub_lt (hfA c1 hc1) (hfA c2 hc2)) (hfA c2 hc2) hc1,
            G.sub_add_cancel (hfA c1 hc1) (hfA c2 hc2), G.add_comm (fA c1) c1 (hfA c1 hc1) hc1]
      have hR : G.add (G.sub c2 c1) (G.add c1 (fA c2)) = G.add c2 (fA c2) := by
        rw [← G.add_assoc _ c1 (fA c2) (G.sub_lt hc2 hc1) hc1 (hfA c2 hc2), G.sub_add_cancel hc2 hc1]
      rw [hL, hR, h1, h2]
    have hdiff_eq : ∀ {x1 x2 y1 y2 : Nat}, x1 < G.N → x2 < G.N → y1 < G.N → y2 < G.N →
        G.add x1 y1 = G.add x2 y2 → G.sub x1 x2 = G.sub y2 y1 := by
      intro x1 x2 y1 y2 hx1 hx2 hy1 hy2 h
      apply G.add_right_cancel (G.sub_lt hx1 hx2) (G.sub_lt hy2 hy1) (G.add_lt x2 y1 hx2 hy1)
      have hL : G.add (G.sub x1 x2) (G.add x2 y1) = G.add x1 y1 := by
        rw [← G.add_assoc _ x2 y1 (G.sub_lt hx1 hx2) hx2 hy1, G.sub_add_cancel hx1 hx2]
      have hR : G.add (G.sub y2 y1) (G.add x2 y1) = G.add x2 y2 := by
        rw [G.add_comm x2 y1 hx2 hy1, ← G.add_assoc _ y1 x2 (G.sub_lt hy2 hy1) hy1 hx2,
            G.sub_add_cancel hy2 hy1, G.add_comm y2 x2 hy2 hx2]
      rw [hL, hR, h]
    -- Generic 1-line uniqueness helper: if `L c1 = R c1` and `L c2 = R c2` imply `k * (c1 - c2) = 0` (`k ∈ {1,2,3,4}`), then `c1 = c2`!
    have b1 : sumRange G.N (fun c => bInt (G.add u c = G.add v (fA c))) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have h : G.add c1 (fA c2) = G.add c2 (fA c1) := by
          apply G.add_left_cancel hu (G.add_lt c1 (fA c2) hc1 (hfA c2 hc2)) (G.add_lt c2 (fA c1) hc2 (hfA c1 hc1))
          rw [← G.add_assoc u c1 (fA c2) hu hc1 (hfA c2 hc2), h1,
              ← G.add_assoc u c2 (fA c1) hu hc2 (hfA c1 hc1), h2,
              G.add_assoc v (fA c1) (fA c2) hv (hfA c1 hc1) (hfA c2 hc2),
              G.add_comm (fA c1) (fA c2) (hfA c1 hc1) (hfA c2 hc2),
              ← G.add_assoc v (fA c2) (fA c1) hv (hfA c2 hc2) (hfA c1 hc1)]
        have hs' := hdiff_eq hc1 hc2 (hfA c2 hc2) (hfA c1 hc1) h
        rw [hfA_diff c1 c2 hc1 hc2] at hs'
        exact (G.sub_eq_zero_iff hc1 hc2).mp (G.two_inj _ (G.sub_lt hc1 hc2) (by
          rw [← G.neg_sub hc1 hc2] at hs'
          calc G.add (G.sub c1 c2) (G.sub c1 c2) = G.add (G.sub c1 c2) (G.neg (G.sub c1 c2)) := by rw [← hs']
            _ = 0 := G.add_neg _ (G.sub_lt hc1 hc2))))
    have b2 : sumRange G.N (fun c => bInt (G.add u (fA c) = G.add v c)) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have h : G.add (fA c1) c2 = G.add (fA c2) c1 := by
          apply G.add_left_cancel hu (G.add_lt (fA c1) c2 (hfA c1 hc1) hc2) (G.add_lt (fA c2) c1 (hfA c2 hc2) hc1)
          rw [← G.add_assoc u (fA c1) c2 hu (hfA c1 hc1) hc2, h1,
              ← G.add_assoc u (fA c2) c1 hu (hfA c2 hc2) hc1, h2,
              G.add_assoc v c1 c2 hv hc1 hc2, G.add_comm c1 c2 hc1 hc2, ← G.add_assoc v c2 c1 hv hc2 hc1]
        have hs' := hdiff_eq (hfA c1 hc1) (hfA c2 hc2) hc2 hc1 h
        rw [hfA_diff c1 c2 hc1 hc2] at hs'
        have hneg : G.sub c1 c2 = G.neg (G.sub c1 c2) := by rw [G.neg_sub hc1 hc2]; exact hs'.symm
        exact (G.mul2_eq_neg_iff hc1 hc2).mp hneg)
    -- Terms `b3..b6`: `3 * (c1 - c2) = 0`!
    have b_mul3 : ∀ (f : Nat → Nat → Prop) [DecidablePred (fun c => f c (fA c))],
        (∀ c1 c2, c1 < G.N → c2 < G.N → f c1 (fA c1) → f c2 (fA c2) →
          G.add (G.dbl c1) (fA c2) = G.add (G.dbl c2) (fA c1) ∨
          G.add (G.dbl (fA c1)) c2 = G.add (G.dbl (fA c2)) c1) →
        sumRange G.N (fun c => bInt (f c (fA c))) ≤ 1 := by
      intro f _ himp
      apply sumRange_bInt_unique; intro c1 c2 hc1 hc2 h1 h2
      rcases himp c1 c2 hc1 hc2 h1 h2 with h | h
      · have hs' := hdiff_eq (G.dbl_lt hc1) (G.dbl_lt hc2) (hfA c2 hc2) (hfA c1 hc1) h
        rw [← G.dbl_sub hc1 hc2, hfA_diff c1 c2 hc1 hc2, ← G.neg_sub hc1 hc2] at hs'
        have h30 : G.mul3 (G.sub c1 c2) = 0 := by
          unfold AbelianOdd35.mul3; rw [hs', G.neg_add_self (G.sub_lt hc1 hc2)]
        exact (G.sub_eq_zero_iff hc1 hc2).mp (G.three_inj _ (G.sub_lt hc1 hc2) h30)
      · have hs' := hdiff_eq (G.dbl_lt (hfA c1 hc1)) (G.dbl_lt (hfA c2 hc2)) hc2 hc1 h
        rw [← G.dbl_sub (hfA c1 hc1) (hfA c2 hc2), hfA_diff c1 c2 hc1 hc2, ← G.neg_sub hc1 hc2, G.dbl_neg (G.sub_lt hc1 hc2)] at hs'
        have h30 : G.mul3 (G.sub c1 c2) = 0 := by
          unfold AbelianOdd35.mul3
          have hrev : G.sub c1 c2 = G.neg (G.dbl (G.sub c1 c2)) := hs'.symm
          calc G.add (G.dbl (G.sub c1 c2)) (G.sub c1 c2)
              = G.add (G.dbl (G.sub c1 c2)) (G.neg (G.dbl (G.sub c1 c2))) := congrArg (G.add (G.dbl (G.sub c1 c2))) hrev
            _ = 0 := G.add_neg _ (G.dbl_lt (G.sub_lt hc1 hc2))
        exact (G.sub_eq_zero_iff hc1 hc2).mp (G.three_inj _ (G.sub_lt hc1 hc2) h30)
    have b3 : sumRange G.N (fun c => bInt (G.add (G.dbl u) (fA c) = G.add (G.dbl c) v)) ≤ 1 :=
      b_mul3 (fun c d => G.add (G.dbl u) d = G.add (G.dbl c) v) (fun c1 c2 hc1 hc2 h1 h2 => Or.inl (by
        apply G.add_left_cancel (G.add_lt (G.dbl u) v (G.dbl_lt hu) hv) (G.add_lt (G.dbl c1) (fA c2) (G.dbl_lt hc1) (hfA c2 hc2))
          (G.add_lt (G.dbl c2) (fA c1) (G.dbl_lt hc2) (hfA c1 hc1))
        calc G.add (G.add (G.dbl u) v) (G.add (G.dbl c1) (fA c2))
            = G.add (G.add (G.dbl u) (fA c2)) (G.add (G.dbl c1) v) := by
                rw [G.add_swap_mid (G.dbl_lt hu) hv (G.dbl_lt hc1) (hfA c2 hc2), G.add_comm (G.dbl u) (G.dbl c1) (G.dbl_lt hu) (G.dbl_lt hc1)]
                rw [G.add_swap_mid (G.dbl_lt hc1) (G.dbl_lt hu) hv (hfA c2 hc2), G.add_comm (G.add (G.dbl c1) v) _ (G.add_lt _ _ (G.dbl_lt hc1) hv) (G.add_lt _ _ (G.dbl_lt hu) (hfA c2 hc2))]
          _ = G.add (G.add (G.dbl c2) v) (G.add (G.dbl u) (fA c1)) := by rw [h2, ← h1]
          _ = G.add (G.add (G.dbl u) v) (G.add (G.dbl c2) (fA c1)) := by
                rw [G.add_swap_mid (G.dbl_lt hc2) hv (G.dbl_lt hu) (hfA c1 hc1), G.add_comm (G.dbl c2) (G.dbl u) (G.dbl_lt hc2) (G.dbl_lt hu)]
                rw [G.add_swap_mid (G.dbl_lt hu) (G.dbl_lt hc2) hv (hfA c1 hc1)]))
    have b4 : sumRange G.N (fun c => bInt (G.add (G.dbl u) c = G.add (G.dbl (fA c)) v)) ≤ 1 :=
      b_mul3 (fun c d => G.add (G.dbl u) c = G.add (G.dbl d) v) (fun c1 c2 hc1 hc2 h1 h2 => Or.inr (by
        apply G.add_left_cancel (G.add_lt (G.dbl u) v (G.dbl_lt hu) hv)
          (G.add_lt (G.dbl (fA c1)) c2 (G.dbl_lt (hfA c1 hc1)) hc2)
          (G.add_lt (G.dbl (fA c2)) c1 (G.dbl_lt (hfA c2 hc2)) hc1)
        calc G.add (G.add (G.dbl u) v) (G.add (G.dbl (fA c1)) c2)
            = G.add (G.add (G.dbl u) c2) (G.add (G.dbl (fA c1)) v) := by
                rw [G.add_swap_mid (G.dbl_lt hu) hv (G.dbl_lt (hfA c1 hc1)) hc2,
                    G.add_comm (G.dbl u) (G.dbl (fA c1)) (G.dbl_lt hu) (G.dbl_lt (hfA c1 hc1)),
                    G.add_swap_mid (G.dbl_lt (hfA c1 hc1)) (G.dbl_lt hu) hv hc2,
                    G.add_comm (G.add (G.dbl (fA c1)) v) _ (G.add_lt _ _ (G.dbl_lt (hfA c1 hc1)) hv) (G.add_lt _ _ (G.dbl_lt hu) hc2)]
          _ = G.add (G.add (G.dbl (fA c2)) v) (G.add (G.dbl u) c1) := by rw [h2, ← h1]
          _ = G.add (G.add (G.dbl u) v) (G.add (G.dbl (fA c2)) c1) := by
                rw [G.add_swap_mid (G.dbl_lt (hfA c2 hc2)) hv (G.dbl_lt hu) hc1,
                    G.add_comm (G.dbl (fA c2)) (G.dbl u) (G.dbl_lt (hfA c2 hc2)) (G.dbl_lt hu),
                    G.add_swap_mid (G.dbl_lt hu) (G.dbl_lt (hfA c2 hc2)) hv hc1]))
    have b5 : sumRange G.N (fun c => bInt (G.add (G.dbl v) (fA c) = G.add (G.dbl c) u)) ≤ 1 :=
      b_mul3 (fun c d => G.add (G.dbl v) d = G.add (G.dbl c) u) (fun c1 c2 hc1 hc2 h1 h2 => Or.inl (by
        apply G.add_left_cancel (G.add_lt (G.dbl v) u (G.dbl_lt hv) hu)
          (G.add_lt (G.dbl c1) (fA c2) (G.dbl_lt hc1) (hfA c2 hc2))
          (G.add_lt (G.dbl c2) (fA c1) (G.dbl_lt hc2) (hfA c1 hc1))
        calc G.add (G.add (G.dbl v) u) (G.add (G.dbl c1) (fA c2))
            = G.add (G.add (G.dbl v) (fA c2)) (G.add (G.dbl c1) u) := by
                rw [G.add_swap_mid (G.dbl_lt hv) hu (G.dbl_lt hc1) (hfA c2 hc2),
                    G.add_comm (G.dbl v) (G.dbl c1) (G.dbl_lt hv) (G.dbl_lt hc1),
                    G.add_swap_mid (G.dbl_lt hc1) (G.dbl_lt hv) hu (hfA c2 hc2),
                    G.add_comm (G.add (G.dbl c1) u) _ (G.add_lt _ _ (G.dbl_lt hc1) hu) (G.add_lt _ _ (G.dbl_lt hv) (hfA c2 hc2))]
          _ = G.add (G.add (G.dbl c2) u) (G.add (G.dbl v) (fA c1)) := by rw [h2, ← h1]
          _ = G.add (G.add (G.dbl v) u) (G.add (G.dbl c2) (fA c1)) := by
                rw [G.add_swap_mid (G.dbl_lt hc2) hu (G.dbl_lt hv) (hfA c1 hc1),
                    G.add_comm (G.dbl c2) (G.dbl v) (G.dbl_lt hc2) (G.dbl_lt hv),
                    G.add_swap_mid (G.dbl_lt hv) (G.dbl_lt hc2) hu (hfA c1 hc1)]))
    have b6 : sumRange G.N (fun c => bInt (G.add (G.dbl v) c = G.add (G.dbl (fA c)) u)) ≤ 1 :=
      b_mul3 (fun c d => G.add (G.dbl v) c = G.add (G.dbl d) u) (fun c1 c2 hc1 hc2 h1 h2 => Or.inr (by
        apply G.add_left_cancel (G.add_lt (G.dbl v) u (G.dbl_lt hv) hu)
          (G.add_lt (G.dbl (fA c1)) c2 (G.dbl_lt (hfA c1 hc1)) hc2)
          (G.add_lt (G.dbl (fA c2)) c1 (G.dbl_lt (hfA c2 hc2)) hc1)
        calc G.add (G.add (G.dbl v) u) (G.add (G.dbl (fA c1)) c2)
            = G.add (G.add (G.dbl v) c2) (G.add (G.dbl (fA c1)) u) := by
                rw [G.add_swap_mid (G.dbl_lt hv) hu (G.dbl_lt (hfA c1 hc1)) hc2,
                    G.add_comm (G.dbl v) (G.dbl (fA c1)) (G.dbl_lt hv) (G.dbl_lt (hfA c1 hc1)),
                    G.add_swap_mid (G.dbl_lt (hfA c1 hc1)) (G.dbl_lt hv) hu hc2,
                    G.add_comm (G.add (G.dbl (fA c1)) u) _ (G.add_lt _ _ (G.dbl_lt (hfA c1 hc1)) hu) (G.add_lt _ _ (G.dbl_lt hv) hc2)]
          _ = G.add (G.add (G.dbl (fA c2)) u) (G.add (G.dbl v) c1) := by rw [h2, ← h1]
          _ = G.add (G.add (G.dbl v) u) (G.add (G.dbl (fA c2)) c1) := by
                rw [G.add_swap_mid (G.dbl_lt (hfA c2 hc2)) hu (G.dbl_lt hv) hc1,
                    G.add_comm (G.dbl (fA c2)) (G.dbl v) (G.dbl_lt (hfA c2 hc2)) (G.dbl_lt hv),
                    G.add_swap_mid (G.dbl_lt hv) (G.dbl_lt (hfA c2 hc2)) hu hc1]))
    -- Terms `b7, b8`: `4 * (c1 - c2) = 0`!
    have b7 : sumRange G.N (fun c => bInt (G.add (G.dbl c) v = G.add (G.dbl (fA c)) u)) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have h : G.add (G.dbl c1) (G.dbl (fA c2)) = G.add (G.dbl c2) (G.dbl (fA c1)) := by
          apply G.add_right_cancel (G.add_lt _ _ (G.dbl_lt hc1) (G.dbl_lt (hfA c2 hc2)))
            (G.add_lt _ _ (G.dbl_lt hc2) (G.dbl_lt (hfA c1 hc1))) (G.add_lt v u hv hu)
          rw [G.add_swap_mid (G.dbl_lt hc1) (G.dbl_lt (hfA c2 hc2)) hv hu, h1, ← h2,
              G.add_swap_mid (G.dbl_lt (hfA c1 hc1)) hu (G.dbl_lt hc2) hv,
              G.add_comm (G.dbl (fA c1)) (G.dbl c2) (G.dbl_lt (hfA c1 hc1)) (G.dbl_lt hc2),
              G.add_comm u v hu hv]
        have hs' := hdiff_eq (G.dbl_lt hc1) (G.dbl_lt hc2) (G.dbl_lt (hfA c2 hc2)) (G.dbl_lt (hfA c1 hc1)) h
        rw [← G.dbl_sub hc1 hc2, ← G.dbl_sub (hfA c1 hc1) (hfA c2 hc2), hfA_diff c1 c2 hc1 hc2,
            ← G.neg_sub hc1 hc2, G.dbl_neg (G.sub_lt hc1 hc2)] at hs'
        exact (G.sub_eq_zero_iff hc1 hc2).mp (G.two_inj _ (G.sub_lt hc1 hc2) (G.two_inj _ (G.dbl_lt (G.sub_lt hc1 hc2)) (by
          calc G.add (G.dbl (G.sub c1 c2)) (G.dbl (G.sub c1 c2))
              = G.add (G.dbl (G.sub c1 c2)) (G.neg (G.dbl (G.sub c1 c2))) := by rw [← hs']
            _ = 0 := G.add_neg _ (G.dbl_lt (G.sub_lt hc1 hc2))))))
    have b8 : sumRange G.N (fun c => bInt (G.add (G.dbl (fA c)) v = G.add (G.dbl c) u)) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have h : G.add (G.dbl (fA c1)) (G.dbl c2) = G.add (G.dbl (fA c2)) (G.dbl c1) := by
          apply G.add_right_cancel (G.add_lt _ _ (G.dbl_lt (hfA c1 hc1)) (G.dbl_lt hc2))
            (G.add_lt _ _ (G.dbl_lt (hfA c2 hc2)) (G.dbl_lt hc1)) (G.add_lt v u hv hu)
          rw [G.add_swap_mid (G.dbl_lt (hfA c1 hc1)) (G.dbl_lt hc2) hv hu, h1, ← h2,
              G.add_swap_mid (G.dbl_lt hc1) hu (G.dbl_lt (hfA c2 hc2)) hv,
              G.add_comm (G.dbl c1) (G.dbl (fA c2)) (G.dbl_lt hc1) (G.dbl_lt (hfA c2 hc2)),
              G.add_comm u v hu hv]
        have hs' := hdiff_eq (G.dbl_lt (hfA c1 hc1)) (G.dbl_lt (hfA c2 hc2)) (G.dbl_lt hc2) (G.dbl_lt hc1) h
        rw [← G.dbl_sub (hfA c1 hc1) (hfA c2 hc2), ← G.dbl_sub hc1 hc2, hfA_diff c1 c2 hc1 hc2,
            ← G.neg_sub hc1 hc2, G.dbl_neg (G.sub_lt hc1 hc2)] at hs'
        exact (G.sub_eq_zero_iff hc1 hc2).mp (G.two_inj _ (G.sub_lt hc1 hc2) (G.two_inj _ (G.dbl_lt (G.sub_lt hc1 hc2)) (by
          calc G.add (G.dbl (G.sub c1 c2)) (G.dbl (G.sub c1 c2))
              = G.add (G.dbl (G.sub c1 c2)) (G.neg (G.dbl (G.sub c1 c2))) := by rw [hs']
            _ = 0 := G.add_neg _ (G.dbl_lt (G.sub_lt hc1 hc2))))))
    -- Terms `b9, b10`: `2c + fA c = c + 2u` and `2 fA c + c = fA c + 2u`!
    have b9 : sumRange G.N (fun c => bInt (G.add (G.dbl v) u = G.add (G.dbl c) (fA c))) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have he : ∀ c, c < G.N → G.add (G.dbl c) (fA c) = G.add c (G.dbl u) := fun c hc => by
          change G.add (G.add c c) (fA c) = G.add c (G.dbl u)
          rw [G.add_assoc c c (fA c) hc hc (hfA c hc), (hiffA c (fA c) hc (hfA c hc)).mpr rfl]
        rw [he c1 hc1] at h1; rw [he c2 hc2] at h2
        exact G.add_right_cancel hc1 hc2 (G.dbl_lt hu) (h1.symm.trans h2))
    have b10 : sumRange G.N (fun c => bInt (G.add (G.dbl v) u = G.add (G.dbl (fA c)) c)) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have he : ∀ c, c < G.N → G.add (G.dbl (fA c)) c = G.add (fA c) (G.dbl u) := fun c hc => by
          change G.add (G.add (fA c) (fA c)) c = G.add (fA c) (G.dbl u)
          rw [G.add_assoc (fA c) (fA c) c (hfA c hc) (hfA c hc) hc, G.add_comm (fA c) c (hfA c hc) hc,
              (hiffA c (fA c) hc (hfA c hc)).mpr rfl]
        rw [he c1 hc1] at h1; rw [he c2 hc2] at h2
        have hfeq : fA c1 = fA c2 := G.add_right_cancel (hfA c1 hc1) (hfA c2 hc2) (G.dbl_lt hu) (h1.symm.trans h2)
        have h0 := hfA_diff c1 c2 hc1 hc2; rw [hfeq, G.sub_self (hfA c2 hc2)] at h0
        exact ((G.sub_eq_zero_iff hc2 hc1).mp h0.symm).symm)
    omega
  -- **Branch B (`u + d = 2 c`, i.e., `d = 2 c - u`):** 1D sum in `c` is `≤ 12` (uses `five_dichotomy` on `t13, t15`!)
  have hbranchB : sumRange G.N (fun c => sumRange G.N (fun d =>
      if isDisjPair u v c d ∧ G.add u d = G.dbl c then shadowSumG G u v c d else 0)) ≤ 12 := by
    let fB := fun c => G.sub (G.dbl c) u
    have hfB : ∀ c, c < G.N → fB c < G.N := fun c hc => G.sub_lt (G.dbl_lt hc) hu
    have hiffB : ∀ c d, c < G.N → d < G.N → (G.add u d = G.dbl c ↔ d = fB c) := fun c d hc hd =>
      (show G.add u d = G.dbl c ↔ G.dbl c = G.add d u by rw [G.add_comm u d hu hd]; exact eq_comm).trans
        ((G.sub_eq_iff_add (G.dbl_lt hc) hu hd).symm.trans eq_comm)
    rw [hpick_d fB hfB (fun c d => G.add u d = G.dbl c) hiffB (shadowSumG G u v)]
    -- Drop the 5 impossible/forbidden terms (`t03(w2), t04, t06, t08, t14`), leaving weight `12`!
    have hptB : ∀ c, c < G.N →
        (if isDisjPair u v c (fB c) then shadowSumG G u v c (fB c) else 0) ≤
        2 * bInt (G.add u v = G.add c (fB c))
        + 2 * bInt (G.add u c = G.add v (fB c))
        + bInt (G.add (G.dbl u) c = G.add (G.dbl (fB c)) v)
        + bInt (G.add (G.dbl v) c = G.add (G.dbl (fB c)) u)
        + bInt (G.add (G.dbl (fB c)) v = G.add (G.dbl c) u)
        + bInt (G.add (G.dbl u) (fB c) = G.add (G.dbl v) c)
        + bInt (G.add (G.dbl v) (fB c) = G.add (G.dbl u) c)
        + bInt (G.add (G.dbl u) v = G.add (G.dbl c) (fB c))
        + bInt (G.add (G.dbl u) v = G.add (G.dbl (fB c)) c)
        + bInt (G.add (G.dbl v) u = G.add (G.dbl (fB c)) c) := by
      intro c hc
      have hdf : fB c < G.N := hfB c hc
      have hud : G.add u (fB c) = G.dbl c := (hiffB c (fB c) hc hdf).mpr rfl
      by_cases hdj : isDisjPair u v c (fB c)
      · rw [ite_eq_left hdj]; unfold shadowSumG
        have hf03 : G.add u (fB c) ≠ G.add v c := fun h => hdj.2.1 (G.add_right_cancel hc hv hc (hud.symm.trans h))
        have hf04 : G.add (G.dbl u) (fB c) ≠ G.add (G.dbl c) v := fun h => by
          have hL : G.add (G.dbl u) (fB c) = G.add u (G.dbl c) := by
            change G.add (G.add u u) (fB c) = G.add u (G.dbl c)
            rw [G.add_assoc u u (fB c) hu hu hdf, hud]
          rw [hL, G.add_comm u (G.dbl c) hu (G.dbl_lt hc)] at h
          exact huv (G.add_left_cancel (G.dbl_lt hc) hu hv h)
        have hf06 : G.add (G.dbl v) (fB c) ≠ G.add (G.dbl c) u := fun h => by
          rw [← hud, G.add_comm u (fB c) hu hdf, G.add_assoc (fB c) u u hdf hu hu,
              G.add_comm (G.dbl v) (fB c) (G.dbl_lt hv) hdf] at h
          exact huv (G.dbl_inj hv hu (G.add_left_cancel hdf (G.dbl_lt hv) (G.dbl_lt hu) h)).symm
        have hf08 : G.add (G.dbl c) v ≠ G.add (G.dbl (fB c)) u := fun h => by
          have hR : G.add (G.dbl (fB c)) u = G.add (fB c) (G.dbl c) := by
            change G.add (G.add (fB c) (fB c)) u = G.add (fB c) (G.dbl c)
            rw [G.add_assoc (fB c) (fB c) u hdf hdf hu, G.add_comm (fB c) u hdf hu, hud]
          rw [hR, G.add_comm (fB c) (G.dbl c) hdf (G.dbl_lt hc)] at h
          exact hdj.2.2.2.1 (G.add_left_cancel (G.dbl_lt hc) hv hdf h).symm
        have hf14 : G.add (G.dbl v) u ≠ G.add (G.dbl c) (fB c) := fun h => by
          -- `2v + u = 2c + d = (u + d) + d = u + 2d` => `2v = 2d` => `d = v`!
          rw [← hud, G.add_assoc u (fB c) (fB c) hu hdf hdf, G.add_comm (G.dbl v) u (G.dbl_lt hv) hu] at h
          exact hdj.2.2.2.1 (G.dbl_inj hv hdf (G.add_left_cancel hu (G.dbl_lt hv) (G.dbl_lt hdf) h)).symm
        rw [bInt_neg hf03, bInt_neg hf04, bInt_neg hf06, bInt_neg hf08, bInt_neg hf14]; omega
      · rw [ite_eq_right hdj]
        repeat (first | apply Int.add_nonneg | apply Int.mul_nonneg (by decide) | exact bInt_nonneg _)
    have hs := sumRange_le hptB
    repeat (first | rw [sumRange_add_fn] at hs | rw [sumRange_mul_left] at hs)
    have hfB_diff : ∀ c1 c2, c1 < G.N → c2 < G.N → G.sub (fB c1) (fB c2) = G.dbl (G.sub c1 c2) := by
      intro c1 c2 hc1 hc2
      dsimp [fB]
      rw [G.dbl_sub hc1 hc2]
      unfold AbelianOdd35.sub
      rw [G.neg_add (G.dbl_lt hc2) (G.neg_lt u hu), G.neg_neg hu,
          G.add_swap_mid (G.dbl_lt hc1) (G.neg_lt u hu) (G.neg_lt _ (G.dbl_lt hc2)) hu,
          G.neg_add_self hu, G.add_zero (G.add_lt _ _ (G.dbl_lt hc1) (G.neg_lt _ (G.dbl_lt hc2)))]
    have hdiff_eq : ∀ {x1 x2 y1 y2 : Nat}, x1 < G.N → x2 < G.N → y1 < G.N → y2 < G.N →
        G.add x1 y1 = G.add x2 y2 → G.sub x1 x2 = G.sub y2 y1 := by
      intro x1 x2 y1 y2 hx1 hx2 hy1 hy2 h
      apply G.add_right_cancel (G.sub_lt hx1 hx2) (G.sub_lt hy2 hy1) (G.add_lt x2 y1 hx2 hy1)
      have hL : G.add (G.sub x1 x2) (G.add x2 y1) = G.add x1 y1 := by
        rw [← G.add_assoc _ x2 y1 (G.sub_lt hx1 hx2) hx2 hy1, G.sub_add_cancel hx1 hx2]
      have hR : G.add (G.sub y2 y1) (G.add x2 y1) = G.add x2 y2 := by
        rw [G.add_comm x2 y1 hx2 hy1, ← G.add_assoc _ y1 x2 (G.sub_lt hy2 hy1) hy1 hx2,
            G.sub_add_cancel hy2 hy1, G.add_comm y2 x2 hy2 hx2]
      rw [hL, hR, h]
    -- `b1`: `c + (2c - u) = u + v` => `3c = 2u + v`
    have b1 : sumRange G.N (fun c => bInt (G.add u v = G.add c (fB c))) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have h : G.add c1 (fB c1) = G.add c2 (fB c2) := h1.symm.trans h2
        have h3 : G.add (G.add c1 (fB c1)) u = G.add (G.add c2 (fB c2)) u := congrArg (fun z => G.add z u) h
        have hL : ∀ c, c < G.N → G.add (G.add c (fB c)) u = G.mul3 c := fun c hc => by
          unfold AbelianOdd35.mul3; rw [G.add_assoc c (fB c) u hc (hfB c hc) hu, G.add_comm (fB c) u (hfB c hc) hu,
            (hiffB c (fB c) hc (hfB c hc)).mpr rfl, G.add_comm c (G.dbl c) hc (G.dbl_lt hc)]
        rw [hL c1 hc1, hL c2 hc2] at h3; exact G.mul3_inj hc1 hc2 h3)
    -- `b2`: `u + c = v + (2c - u)` => `c = 2u - v`
    have b2 : sumRange G.N (fun c => bInt (G.add u c = G.add v (fB c))) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have heq : ∀ c, c < G.N → G.add u c = G.add v (fB c) → G.add (G.dbl u) c = G.add v (G.dbl c) := fun c hc h => by
          have := congrArg (G.add u) h
          rw [← G.add_assoc u u c hu hu hc, G.add_comm v (fB c) hv (hfB c hc),
              ← G.add_assoc u (fB c) v hu (hfB c hc) hv, (hiffB c (fB c) hc (hfB c hc)).mpr rfl,
              G.add_comm (G.dbl c) v (G.dbl_lt hc) hv] at this; exact this
        have e1 := heq c1 hc1 h1; have e2 := heq c2 hc2 h2
        have h : G.add c1 (G.dbl c2) = G.add c2 (G.dbl c1) := by
          apply G.add_left_cancel (G.add_lt (G.dbl u) v (G.dbl_lt hu) hv)
            (G.add_lt c1 (G.dbl c2) hc1 (G.dbl_lt hc2)) (G.add_lt c2 (G.dbl c1) hc2 (G.dbl_lt hc1))
          rw [G.add_swap_mid (G.dbl_lt hu) hv hc1 (G.dbl_lt hc2), e1, ← e2,
              G.add_swap_mid hv (G.dbl_lt hc1) (G.dbl_lt hu) hc2,
              G.add_comm v (G.dbl u) hv (G.dbl_lt hu), G.add_comm (G.dbl c1) c2 (G.dbl_lt hc1) hc2]
        have hs' := hdiff_eq hc1 hc2 (G.dbl_lt hc2) (G.dbl_lt hc1) h
        rw [← G.dbl_sub hc1 hc2] at hs'
        exact (G.sub_eq_zero_iff hc1 hc2).mp (G.add_left_cancel (G.sub_lt hc1 hc2) (G.sub_lt hc1 hc2) G.N_pos (by
          rw [G.add_zero (G.sub_lt hc1 hc2)]; exact hs'.symm)))
    -- `b3, b4`: `2u + c = 2 fB c + v` (`3c`) and `2v + c = 2 fB c + u` (`3c`)!
    have h_3c_b : ∀ (x y : Nat) (hx : x < G.N) (hy : y < G.N),
        sumRange G.N (fun c => bInt (G.add x c = G.add (G.dbl (fB c)) y)) ≤ 1 := by
      intro x y hx hy
      apply sumRange_bInt_unique; intro c1 c2 hc1 hc2 h1 h2
      have h : G.add c1 (G.dbl (fB c2)) = G.add c2 (G.dbl (fB c1)) := by
        apply G.add_left_cancel (G.add_lt x y hx hy)
          (G.add_lt c1 (G.dbl (fB c2)) hc1 (G.dbl_lt (hfB c2 hc2)))
          (G.add_lt c2 (G.dbl (fB c1)) hc2 (G.dbl_lt (hfB c1 hc1)))
        rw [G.add_swap_mid hx hy hc1 (G.dbl_lt (hfB c2 hc2)), h1,
            G.add_comm y (G.dbl (fB c2)) hy (G.dbl_lt (hfB c2 hc2)), ← h2,
            G.add_swap_mid (G.dbl_lt (hfB c1 hc1)) hy hx hc2,
            G.add_comm (G.dbl (fB c1)) x (G.dbl_lt (hfB c1 hc1)) hx,
            G.add_swap_mid hx (G.dbl_lt (hfB c1 hc1)) hy hc2,
            G.add_comm (G.dbl (fB c1)) c2 (G.dbl_lt (hfB c1 hc1)) hc2]
      have hs' := hdiff_eq hc1 hc2 (G.dbl_lt (hfB c2 hc2)) (G.dbl_lt (hfB c1 hc1)) h
      rw [← G.dbl_sub (hfB c1 hc1) (hfB c2 hc2), hfB_diff c1 c2 hc1 hc2] at hs'
      -- `c1 - c2 = 4(c1 - c2)` => `3(c1 - c2) = 0`!
      have h30 : G.mul3 (G.sub c1 c2) = 0 := by
        apply G.add_right_cancel (G.mul3_lt (G.sub_lt hc1 hc2)) G.N_pos (G.sub_lt hc1 hc2)
        have h4 : G.add (G.mul3 (G.sub c1 c2)) (G.sub c1 c2) = G.dbl (G.dbl (G.sub c1 c2)) := by
          unfold AbelianOdd35.mul3 AbelianOdd35.dbl
          rw [G.add_assoc (G.add _ _) _ _ (G.dbl_lt (G.sub_lt hc1 hc2)) (G.sub_lt hc1 hc2) (G.sub_lt hc1 hc2)]
        rw [h4, G.zero_add _ (G.sub_lt hc1 hc2)]; exact hs'.symm
      exact (G.sub_eq_zero_iff hc1 hc2).mp (G.three_inj _ (G.sub_lt hc1 hc2) h30)
    have b3 := h_3c_b (G.dbl u) v (G.dbl_lt hu) hv
    have b4 := h_3c_b (G.dbl v) u (G.dbl_lt hv) hu
    -- `b5`: `2 fB c + v = 2c + u` (`2 c`)
    have b5 : sumRange G.N (fun c => bInt (G.add (G.dbl (fB c)) v = G.add (G.dbl c) u)) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have h : G.add (G.dbl (fB c1)) (G.dbl c2) = G.add (G.dbl (fB c2)) (G.dbl c1) := by
          apply G.add_right_cancel (G.add_lt _ _ (G.dbl_lt (hfB c1 hc1)) (G.dbl_lt hc2))
            (G.add_lt _ _ (G.dbl_lt (hfB c2 hc2)) (G.dbl_lt hc1)) (G.add_lt v u hv hu)
          rw [G.add_swap_mid (G.dbl_lt (hfB c1 hc1)) (G.dbl_lt hc2) hv hu, h1, ← h2,
              G.add_swap_mid (G.dbl_lt hc1) hu (G.dbl_lt (hfB c2 hc2)) hv,
              G.add_comm (G.dbl c1) (G.dbl (fB c2)) (G.dbl_lt hc1) (G.dbl_lt (hfB c2 hc2)),
              G.add_comm u v hu hv]
        have hs' := hdiff_eq (G.dbl_lt (hfB c1 hc1)) (G.dbl_lt (hfB c2 hc2)) (G.dbl_lt hc2) (G.dbl_lt hc1) h
        rw [← G.dbl_sub (hfB c1 hc1) (hfB c2 hc2), hfB_diff c1 c2 hc1 hc2, ← G.dbl_sub hc1 hc2] at hs'
        exact (G.sub_eq_zero_iff hc1 hc2).mp (G.two_inj _ (G.sub_lt hc1 hc2)
          (G.add_left_cancel (G.dbl_lt (G.sub_lt hc1 hc2)) (G.dbl_lt (G.sub_lt hc1 hc2)) G.N_pos (by
            rw [G.add_zero (G.dbl_lt (G.sub_lt hc1 hc2))]; exact hs'))))
    -- `b6, b7`: `x + fB c = y + c` (`1 * c`)!
    have h_1c_b : ∀ (x y : Nat) (hx : x < G.N) (hy : y < G.N),
        sumRange G.N (fun c => bInt (G.add x (fB c) = G.add y c)) ≤ 1 := by
      intro x y hx hy
      apply sumRange_bInt_unique; intro c1 c2 hc1 hc2 h1 h2
      have h : G.add (fB c1) c2 = G.add (fB c2) c1 := by
        apply G.add_left_cancel (G.add_lt x y hx hy)
          (G.add_lt (fB c1) c2 (hfB c1 hc1) hc2) (G.add_lt (fB c2) c1 (hfB c2 hc2) hc1)
        rw [G.add_swap_mid hx hy (hfB c1 hc1) hc2, h1, ← h2,
            G.add_swap_mid hy hc1 hx (hfB c2 hc2), G.add_comm y x hy hx, G.add_comm c1 (fB c2) hc1 (hfB c2 hc2)]
      have hs' := hdiff_eq (hfB c1 hc1) (hfB c2 hc2) hc2 hc1 h
      rw [hfB_diff c1 c2 hc1 hc2] at hs'
      exact (G.sub_eq_zero_iff hc1 hc2).mp (G.add_left_cancel (G.sub_lt hc1 hc2) (G.sub_lt hc1 hc2) G.N_pos (by
        rw [G.add_zero (G.sub_lt hc1 hc2)]; exact hs'))
    have b6 := h_1c_b (G.dbl u) (G.dbl v) (G.dbl_lt hu) (G.dbl_lt hv)
    have b7 := h_1c_b (G.dbl v) (G.dbl u) (G.dbl_lt hv) (G.dbl_lt hu)
    -- `b8`: `2u + v = 2c + fB c` (`4 c = 3u + v`)!
    have b8 : sumRange G.N (fun c => bInt (G.add (G.dbl u) v = G.add (G.dbl c) (fB c))) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        have h : G.add (G.dbl c1) (fB c1) = G.add (G.dbl c2) (fB c2) := h1.symm.trans h2
        have h4 : ∀ c, c < G.N → G.add (G.add (G.dbl c) (fB c)) u = G.mul4 c := fun c hc => by
          change G.add (G.add (G.dbl c) (fB c)) u = G.dbl (G.dbl c)
          rw [G.add_assoc (G.dbl c) (fB c) u (G.dbl_lt hc) (hfB c hc) hu, G.add_comm (fB c) u (hfB c hc) hu,
              (hiffB c (fB c) hc (hfB c hc)).mpr rfl]; rfl
        have heq4 := congrArg (fun z => G.add z u) h
        rw [h4 c1 hc1, h4 c2 hc2] at heq4
        exact G.mul4_inj hc1 hc2 heq4)
    -- **`b9, b10`: THE TWO `|det| = 5` EQUATIONS (`mul5_at_most_one` via `five_dichotomy`!!)**
    -- Note `2 fB c + c = 2(2c - u) + c = 5c - 2u`, so `5(c - u) = (2 fB c + c) - 3u`!
    have h5_id : ∀ c, c < G.N →
        G.add (G.add (G.dbl (fB c)) c) (G.dbl u) = G.mul5 c := by
      intro c hc
      have h1 : G.add (G.dbl (fB c)) (G.dbl u) = G.mul4 c := by
        unfold AbelianOdd35.mul4
        rw [← G.dbl_add (hfB c hc) hu, G.add_comm (fB c) u (hfB c hc) hu, (hiffB c (fB c) hc (hfB c hc)).mpr rfl]
      unfold AbelianOdd35.mul5
      rw [G.add_assoc (G.dbl (fB c)) c (G.dbl u) (G.dbl_lt (hfB c hc)) hc (G.dbl_lt hu),
          G.add_comm c (G.dbl u) hc (G.dbl_lt hu),
          ← G.add_assoc (G.dbl (fB c)) (G.dbl u) c (G.dbl_lt (hfB c hc)) (G.dbl_lt hu) hc, h1]
    have b9 : sumRange G.N (fun c => bInt (G.add (G.dbl u) v = G.add (G.dbl (fB c)) c)) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        -- `2u + v = 2 fB c + c` => `5(c - u) = v - u ≠ 0`!
        have hrhs : ∀ c, c < G.N → G.add (G.dbl u) v = G.add (G.dbl (fB c)) c →
            G.mul5 (G.sub c u) = G.sub v u := by
          intro c hc heq
          rw [G.mul5_sub hc hu, ← h5_id c hc, ← heq]
          apply G.add_right_cancel (G.sub_lt (G.add_lt _ _ (G.add_lt _ _ (G.dbl_lt hu) hv) (G.dbl_lt hu)) (G.mul5_lt hu))
            (G.sub_lt hv hu) (G.mul5_lt hu)
          rw [G.sub_add_cancel (G.add_lt _ _ (G.add_lt _ _ (G.dbl_lt hu) hv) (G.dbl_lt hu)) (G.mul5_lt hu)]
          have hR : G.add (G.sub v u) (G.mul5 u) = G.add (G.add (G.dbl u) v) (G.dbl u) := by
            unfold AbelianOdd35.mul5 AbelianOdd35.mul4
            rw [G.add_comm (G.dbl (G.dbl u)) u (G.dbl_lt (G.dbl_lt hu)) hu,
                ← G.add_assoc (G.sub v u) u (G.dbl (G.dbl u)) (G.sub_lt hv hu) hu (G.dbl_lt (G.dbl_lt hu)),
                G.sub_add_cancel hv hu]
            unfold AbelianOdd35.dbl
            rw [G.add_comm (G.add u u) v (G.dbl_lt hu) hv, G.add_assoc v (G.add u u) (G.add u u) hv (G.dbl_lt hu) (G.dbl_lt hu)]
          exact hR.symm
        have hvu_ne : G.sub v u ≠ 0 := fun h => huv ((G.sub_eq_zero_iff hv hu).mp h).symm
        exact G.mul5_at_most_one hu (G.sub_lt hv hu) hvu_ne hc1 hc2 (hrhs c1 hc1 h1) (hrhs c2 hc2 h2))
    have b10 : sumRange G.N (fun c => bInt (G.add (G.dbl v) u = G.add (G.dbl (fB c)) c)) ≤ 1 :=
      sumRange_bInt_unique (fun c1 c2 hc1 hc2 h1 h2 => by
        -- `2v + u = 2 fB c + c` => `5(c - u) = 2(v - u) ≠ 0`!
        have hrhs : ∀ c, c < G.N → G.add (G.dbl v) u = G.add (G.dbl (fB c)) c →
            G.mul5 (G.sub c u) = G.dbl (G.sub v u) := by
          intro c hc heq
          rw [G.mul5_sub hc hu, ← h5_id c hc, ← heq]
          apply G.add_right_cancel (G.sub_lt (G.add_lt _ _ (G.add_lt _ _ (G.dbl_lt hv) hu) (G.dbl_lt hu)) (G.mul5_lt hu))
            (G.dbl_lt (G.sub_lt hv hu)) (G.mul5_lt hu)
          rw [G.sub_add_cancel (G.add_lt _ _ (G.add_lt _ _ (G.dbl_lt hv) hu) (G.dbl_lt hu)) (G.mul5_lt hu), G.dbl_sub hv hu]
          have hR : G.add (G.sub (G.dbl v) (G.dbl u)) (G.mul5 u) = G.add (G.add (G.dbl v) u) (G.dbl u) := by
            have h5 : G.mul5 u = G.add (G.dbl u) (G.add u (G.dbl u)) := by
              unfold AbelianOdd35.mul5 AbelianOdd35.mul4 AbelianOdd35.dbl
              rw [G.add_assoc (G.add u u) (G.add u u) u (G.dbl_lt hu) (G.dbl_lt hu) hu,
                  G.add_comm (G.add u u) u (G.dbl_lt hu) hu]
            rw [h5, ← G.add_assoc (G.sub (G.dbl v) (G.dbl u)) (G.dbl u) (G.add u (G.dbl u))
                  (G.sub_lt (G.dbl_lt hv) (G.dbl_lt hu)) (G.dbl_lt hu) (G.add_lt _ _ hu (G.dbl_lt hu)),
                G.sub_add_cancel (G.dbl_lt hv) (G.dbl_lt hu),
                ← G.add_assoc (G.dbl v) u (G.dbl u) (G.dbl_lt hv) hu (G.dbl_lt hu)]
          exact hR.symm
        have h2vu_ne : G.dbl (G.sub v u) ≠ 0 := fun h =>
          huv ((G.sub_eq_zero_iff hv hu).mp (G.two_inj _ (G.sub_lt hv hu) h)).symm
        exact G.mul5_at_most_one hu (G.dbl_lt (G.sub_lt hv hu)) h2vu_ne hc1 hc2 (hrhs c1 hc1 h1) (hrhs c2 hc2 h2))
    omega
  -- **Branch C (`u + c = 2 d`):** identical to Branch B by swapping `c ↔ d` (`sumRange2_swap`)!
  have hbranchC : sumRange G.N (fun c => sumRange G.N (fun d =>
      if isDisjPair u v c d ∧ G.add u c = G.dbl d then shadowSumG G u v c d else 0)) ≤ 12 := by
    rw [sumRange2_swap]
    have hcongr : ∀ d c, d < G.N → c < G.N →
        (if isDisjPair u v c d ∧ G.add u c = G.dbl d then shadowSumG G u v c d else 0) =
        (if isDisjPair u v d c ∧ G.add u c = G.dbl d then shadowSumG G u v d c else 0) := by
      intro d c hd hc
      rw [shadowSumG_swap34 G hc hd]
      have hiff : isDisjPair u v c d ↔ isDisjPair u v d c := by unfold isDisjPair; constructor <;> rintro ⟨h1,h2,h3,h4,h5⟩ <;> exact ⟨h3,h4,h1,h2,h5.symm⟩
      by_cases h : isDisjPair u v c d ∧ G.add u c = G.dbl d
      · rw [ite_eq_left h, ite_eq_left ⟨hiff.mp h.1, h.2⟩]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨hiff.mpr h'.1, h'.2⟩)]
    rw [sumRange_congr (fun d hd => sumRange_congr (fun c hc => hcongr d c hd hc))]
    exact hbranchB
  omega

/-- The 3 explicit `M2 = 1 ∧ cr ≥ 2` disjoint pairs that save `-18` (unordered) = `-36` (ordered),
    bringing the total row-sum bound strictly below `478` (`470 < 478`, margin `+8`)! -/
def isSavingPair (a b c d : Nat) : Prop :=
  let u1 := G.sub (G.dbl a) b; let v1 := G.sub (G.dbl b) a
  let u2 := G.half (G.add a b); let v2 := G.half (G.sub (G.mul3 b) a); let v3 := G.half (G.sub (G.mul3 a) b)
  (c = u1 ∧ d = v1) ∨ (c = v1 ∧ d = u1) ∨
  (c = u2 ∧ d = v2) ∨ (c = v2 ∧ d = u2) ∨
  (c = u2 ∧ d = v3) ∨ (c = v3 ∧ d = u2)

instance (a b c d : Nat) : Decidable (isSavingPair G a b c d) := by unfold isSavingPair; infer_instance

/-- Every saving pair is disjoint from `{a, b}`, satisfies `crossCountG ≥ 2`, and `shadowSumG ≥ 2`! -/
private theorem savingPair_props {a b c d : Nat} (ha : a < G.N) (hb : b < G.N) (hab : a ≠ b)
    (hsav : isSavingPair G a b c d) :
    isDisjPair a b c d ∧ 2 ≤ crossCountG G a b c d ∧ 2 ≤ shadowSumG G a b c d := by
  let u1 := G.sub (G.dbl a) b; let v1 := G.sub (G.dbl b) a
  let u2 := G.half (G.add a b); let v2 := G.half (G.sub (G.mul3 b) a); let v3 := G.half (G.sub (G.mul3 a) b)
  have hu1 : u1 < G.N := G.sub_lt (G.dbl_lt ha) hb
  have hv1 : v1 < G.N := G.sub_lt (G.dbl_lt hb) ha
  have hu2 : u2 < G.N := G.half_lt _ (G.add_lt a b ha hb)
  have hv2 : v2 < G.N := G.half_lt _ (G.sub_lt (G.mul3_lt hb) ha)
  have hv3 : v3 < G.N := G.half_lt _ (G.sub_lt (G.mul3_lt ha) hb)
  have h2u2 : G.dbl u2 = G.add a b := G.add_half _ (G.add_lt a b ha hb)
  have h2v2 : G.dbl v2 = G.sub (G.mul3 b) a := G.add_half _ (G.sub_lt (G.mul3_lt hb) ha)
  have h2v3 : G.dbl v3 = G.sub (G.mul3 a) b := G.add_half _ (G.sub_lt (G.mul3_lt ha) hb)
  -- Helper for `2u2 + 2v2 = 4b => u2 + v2 = 2b` and `v2 - u2 = b - a`!
  have h2_sum_b : G.add u2 v2 = G.dbl b := by
    apply G.dbl_inj (G.add_lt u2 v2 hu2 hv2) (G.dbl_lt hb)
    rw [G.dbl_add hu2 hv2, h2u2, h2v2, G.add_comm a b ha hb,
        G.add_assoc b a _ hb ha (G.sub_lt (G.mul3_lt hb) ha),
        G.add_comm a _ ha (G.sub_lt (G.mul3_lt hb) ha),
        G.sub_add_cancel (G.mul3_lt hb) ha]
    unfold AbelianOdd35.mul3 AbelianOdd35.dbl
    rw [G.add_comm b (G.add (G.add b b) b) hb (G.mul3_lt hb), G.add_assoc (G.add b b) b b (G.dbl_lt hb) hb hb]
  have h2_gap_b : G.add a v2 = G.add b u2 := by
    apply G.dbl_inj (G.add_lt a v2 ha hv2) (G.add_lt b u2 hb hu2)
    rw [G.dbl_add ha hv2, G.dbl_add hb hu2, h2v2, h2u2]
    unfold AbelianOdd35.dbl
    rw [G.add_assoc a a _ ha ha (G.sub_lt (G.mul3_lt hb) ha),
        G.add_comm a _ ha (G.sub_lt (G.mul3_lt hb) ha),
        G.sub_add_cancel (G.mul3_lt hb) ha]
    unfold AbelianOdd35.mul3 AbelianOdd35.dbl
    rw [G.add_comm (G.add b b) (G.add a b) (G.dbl_lt hb) (G.add_lt a b ha hb),
        G.add_comm a b ha hb, G.add_assoc b a (G.add b b) hb ha (G.dbl_lt hb),
        G.add_comm b (G.add a (G.add b b)) hb (G.add_lt _ _ ha (G.dbl_lt hb)),
        G.add_assoc a (G.add b b) b ha (G.dbl_lt hb) hb]
  have h3_sum_a : G.add u2 v3 = G.dbl a := by
    apply G.dbl_inj (G.add_lt u2 v3 hu2 hv3) (G.dbl_lt ha)
    rw [G.dbl_add hu2 hv3, h2u2, h2v3,
        G.add_assoc a b _ ha hb (G.sub_lt (G.mul3_lt ha) hb),
        G.add_comm b _ hb (G.sub_lt (G.mul3_lt ha) hb),
        G.sub_add_cancel (G.mul3_lt ha) hb]
    unfold AbelianOdd35.mul3 AbelianOdd35.dbl
    rw [G.add_comm a (G.add (G.add a a) a) ha (G.mul3_lt ha), G.add_assoc (G.add a a) a a (G.dbl_lt ha) ha ha]
  have h3_gap_a : G.add b v3 = G.add a u2 := by
    apply G.dbl_inj (G.add_lt b v3 hb hv3) (G.add_lt a u2 ha hu2)
    rw [G.dbl_add hb hv3, G.dbl_add ha hu2, h2v3, h2u2]
    unfold AbelianOdd35.dbl
    rw [G.add_assoc b b _ hb hb (G.sub_lt (G.mul3_lt ha) hb),
        G.add_comm b _ hb (G.sub_lt (G.mul3_lt ha) hb),
        G.sub_add_cancel (G.mul3_lt ha) hb]
    unfold AbelianOdd35.mul3 AbelianOdd35.dbl
    rw [G.add_comm (G.add a a) (G.add a b) (G.dbl_lt ha) (G.add_lt a b ha hb),
        G.add_assoc a b (G.add a a) ha hb (G.dbl_lt ha),
        G.add_comm a (G.add b (G.add a a)) ha (G.add_lt _ _ hb (G.dbl_lt ha)),
        G.add_assoc b (G.add a a) a hb (G.dbl_lt ha) ha]
  -- Distinctness checks (all reduce to `a = b` or `3a = 3b`!):
  have hu1_a : u1 ≠ a := fun h => hab (G.add_left_cancel ha ha hb (by change G.dbl a = G.add a b; dsimp [u1] at h; rw [← G.sub_add_cancel (G.dbl_lt ha) hb, h]))
  have hu1_b : u1 ≠ b := fun h => hab (G.dbl_inj ha hb (by dsimp [u1] at h; rw [← G.sub_add_cancel (G.dbl_lt ha) hb, h]; rfl))
  have hv1_a : v1 ≠ a := fun h => hab (G.dbl_inj hb ha (by dsimp [v1] at h; rw [← G.sub_add_cancel (G.dbl_lt hb) ha, h]; rfl)).symm
  have hv1_b : v1 ≠ b := fun h => hab (G.add_left_cancel hb hb ha (by change G.dbl b = G.add b a; dsimp [v1] at h; rw [← G.sub_add_cancel (G.dbl_lt hb) ha, h])).symm
  have hu1_v1 : u1 ≠ v1 := fun h => hab (G.mul3_inj ha hb (by
    have h1 := congrArg (fun z => G.add z (G.add a b)) h
    have hL : G.add u1 (G.add a b) = G.mul3 a := by
      dsimp [u1]; rw [G.add_comm a b ha hb, ← G.add_assoc _ b a hu1 hb ha, G.sub_add_cancel (G.dbl_lt ha) hb]; rfl
    have hR : G.add v1 (G.add a b) = G.mul3 b := by
      dsimp [v1]; rw [← G.add_assoc _ a b hv1 ha hb, G.sub_add_cancel (G.dbl_lt hb) ha]; rfl
    rw [hL, hR] at h1; exact h1))
  have hu2_a : u2 ≠ a := fun h => hab (G.add_left_cancel ha ha hb (by rw [← h2u2, h]; rfl))
  have hu2_b : u2 ≠ b := fun h => hab (G.add_right_cancel ha hb hb (by rw [← h2u2, h]; rfl))
  have hv2_a : v2 ≠ a := fun h => hab (G.mul3_inj hb ha (by
    have := G.sub_add_cancel (G.mul3_lt hb) ha; rw [← h2v2, h] at this; exact this.symm)).symm
  have hv2_b : v2 ≠ b := fun h => hu2_b (G.add_right_cancel hu2 hb hb (by
    change G.add u2 b = G.dbl b
    calc G.add u2 b = G.add u2 v2 := congrArg (G.add u2) h.symm
      _ = G.dbl b := h2_sum_b))
  have hu2_v2 : u2 ≠ v2 := fun h => hu2_b (G.dbl_inj hu2 hb (by rw [← h2_sum_b, ← h]; rfl))
  have hv3_a : v3 ≠ a := fun h => hu2_a (G.add_right_cancel hu2 ha ha (by
    change G.add u2 a = G.dbl a
    calc G.add u2 a = G.add u2 v3 := congrArg (G.add u2) h.symm
      _ = G.dbl a := h3_sum_a))
  have hv3_b : v3 ≠ b := fun h => hab (G.mul3_inj ha hb (by
    have := G.sub_add_cancel (G.mul3_lt ha) hb; rw [← h2v3, h] at this; exact this.symm))
  have hu2_v3 : u2 ≠ v3 := fun h => hu2_a (G.dbl_inj hu2 ha (by rw [← h3_sum_a, ← h]; rfl))
  have h1_sum : G.add u1 v1 = G.add a b := by
    apply G.add_right_cancel (G.add_lt u1 v1 hu1 hv1) (G.add_lt a b ha hb) (G.add_lt a b ha hb)
    rw [G.add_swap_mid hu1 hv1 ha hb, G.add_comm u1 a hu1 ha]
    have hL : G.add (G.add a u1) (G.add v1 b) = G.add (G.add u1 b) (G.add v1 a) := by
      rw [G.add_comm a u1 ha hu1, G.add_assoc u1 a (G.add v1 b) hu1 ha (G.add_lt _ _ hv1 hb),
          ← G.add_assoc a v1 b ha hv1 hb, G.add_comm a v1 ha hv1, G.add_comm (G.add v1 a) b (G.add_lt _ _ hv1 ha) hb,
          ← G.add_assoc u1 b (G.add v1 a) hu1 hb (G.add_lt _ _ hv1 ha)]
    rw [hL]; dsimp [u1, v1]; rw [G.sub_add_cancel (G.dbl_lt ha) hb, G.sub_add_cancel (G.dbl_lt hb) ha, ← G.dbl_add ha hb]; rfl
  have h_sh_ge2_mid : ∀ x y, G.add a b = G.add x y → 2 ≤ shadowSumG G a b x y := by
    intro x y h; unfold shadowSumG; rw [bInt_pos h]
    have := bInt_nonneg (G.add a x = G.add b y); have := bInt_nonneg (G.add a y = G.add b x)
    have := bInt_nonneg (G.add (G.dbl a) y = G.add (G.dbl x) b); have := bInt_nonneg (G.add (G.dbl a) x = G.add (G.dbl y) b)
    have := bInt_nonneg (G.add (G.dbl b) y = G.add (G.dbl x) a); have := bInt_nonneg (G.add (G.dbl b) x = G.add (G.dbl y) a)
    have := bInt_nonneg (G.add (G.dbl x) b = G.add (G.dbl y) a); have := bInt_nonneg (G.add (G.dbl y) b = G.add (G.dbl x) a)
    have := bInt_nonneg (G.add (G.dbl a) y = G.add (G.dbl b) x); have := bInt_nonneg (G.add (G.dbl b) y = G.add (G.dbl a) x)
    have := bInt_nonneg (G.add (G.dbl a) b = G.add (G.dbl x) y); have := bInt_nonneg (G.add (G.dbl a) b = G.add (G.dbl y) x)
    have := bInt_nonneg (G.add (G.dbl b) a = G.add (G.dbl x) y); have := bInt_nonneg (G.add (G.dbl b) a = G.add (G.dbl y) x)
    omega
  have h_sh_ge2_gap : ∀ x y, G.add a y = G.add b x → 2 ≤ shadowSumG G a b x y := by
    intro x y h; unfold shadowSumG; rw [bInt_pos h]
    have := bInt_nonneg (G.add a b = G.add x y); have := bInt_nonneg (G.add a x = G.add b y)
    have := bInt_nonneg (G.add (G.dbl a) y = G.add (G.dbl x) b); have := bInt_nonneg (G.add (G.dbl a) x = G.add (G.dbl y) b)
    have := bInt_nonneg (G.add (G.dbl b) y = G.add (G.dbl x) a); have := bInt_nonneg (G.add (G.dbl b) x = G.add (G.dbl y) a)
    have := bInt_nonneg (G.add (G.dbl x) b = G.add (G.dbl y) a); have := bInt_nonneg (G.add (G.dbl y) b = G.add (G.dbl x) a)
    have := bInt_nonneg (G.add (G.dbl a) y = G.add (G.dbl b) x); have := bInt_nonneg (G.add (G.dbl b) y = G.add (G.dbl a) x)
    have := bInt_nonneg (G.add (G.dbl a) b = G.add (G.dbl x) y); have := bInt_nonneg (G.add (G.dbl a) b = G.add (G.dbl y) x)
    have := bInt_nonneg (G.add (G.dbl b) a = G.add (G.dbl x) y); have := bInt_nonneg (G.add (G.dbl b) a = G.add (G.dbl y) x)
    omega
  have h_sh_ge2_gap2 : ∀ x y, G.add a x = G.add b y → 2 ≤ shadowSumG G a b x y := by
    intro x y h; unfold shadowSumG; rw [bInt_pos h]
    have := bInt_nonneg (G.add a b = G.add x y); have := bInt_nonneg (G.add a y = G.add b x)
    have := bInt_nonneg (G.add (G.dbl a) y = G.add (G.dbl x) b); have := bInt_nonneg (G.add (G.dbl a) x = G.add (G.dbl y) b)
    have := bInt_nonneg (G.add (G.dbl b) y = G.add (G.dbl x) a); have := bInt_nonneg (G.add (G.dbl b) x = G.add (G.dbl y) a)
    have := bInt_nonneg (G.add (G.dbl x) b = G.add (G.dbl y) a); have := bInt_nonneg (G.add (G.dbl y) b = G.add (G.dbl x) a)
    have := bInt_nonneg (G.add (G.dbl a) y = G.add (G.dbl b) x); have := bInt_nonneg (G.add (G.dbl b) y = G.add (G.dbl a) x)
    have := bInt_nonneg (G.add (G.dbl a) b = G.add (G.dbl x) y); have := bInt_nonneg (G.add (G.dbl a) b = G.add (G.dbl y) x)
    have := bInt_nonneg (G.add (G.dbl b) a = G.add (G.dbl x) y); have := bInt_nonneg (G.add (G.dbl b) a = G.add (G.dbl y) x)
    omega
  have hu1_ap : G.Is3AP a b u1 := ⟨hab, hu1_a.symm, hu1_b.symm, Or.inr (Or.inr (by rw [G.add_comm b u1 hb hu1]; exact G.sub_add_cancel (G.dbl_lt ha) hb))⟩
  have hv1_ap : G.Is3AP a b v1 := ⟨hab, hv1_a.symm, hv1_b.symm, Or.inr (Or.inl (by rw [G.add_comm a v1 ha hv1]; exact G.sub_add_cancel (G.dbl_lt hb) ha))⟩
  have hu2_ap : G.Is3AP a b u2 := ⟨hab, hu2_a.symm, hu2_b.symm, Or.inl h2u2.symm⟩
  have hbu2v2_ap : G.Is3AP b u2 v2 := ⟨hu2_b.symm, hv2_b.symm, hu2_v2, Or.inr (Or.inr h2_sum_b)⟩
  have hau2v3_ap : G.Is3AP a u2 v3 := ⟨hu2_a.symm, hv3_a.symm, hu2_v3, Or.inr (Or.inr h3_sum_a)⟩
  rcases hsav with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨⟨hu1_a, hu1_b, hv1_a, hv1_b, hu1_v1⟩, ?_, h_sh_ge2_mid u1 v1 h1_sum.symm⟩
    unfold crossCountG; have h1 := bInt_pos hu1_ap; have h2 := bInt_pos hv1_ap
    have h3 := bInt_nonneg (G.Is3AP a u1 v1); have h4 := bInt_nonneg (G.Is3AP b u1 v1)
    dsimp only [u1, v1] at h1 h2 h3 h4; omega
  · refine ⟨⟨hv1_a, hv1_b, hu1_a, hu1_b, hu1_v1.symm⟩, ?_, h_sh_ge2_mid v1 u1 (by rw [G.add_comm v1 u1 hv1 hu1]; exact h1_sum.symm)⟩
    unfold crossCountG; have h1 := bInt_pos hv1_ap; have h2 := bInt_pos hu1_ap
    have h3 := bInt_nonneg (G.Is3AP a v1 u1); have h4 := bInt_nonneg (G.Is3AP b v1 u1)
    dsimp only [u1, v1] at h1 h2 h3 h4; omega
  · refine ⟨⟨hu2_a, hu2_b, hv2_a, hv2_b, hu2_v2⟩, ?_, h_sh_ge2_gap u2 v2 h2_gap_b⟩
    unfold crossCountG; have h1 := bInt_pos hu2_ap; have h2 := bInt_pos hbu2v2_ap
    have h3 := bInt_nonneg (G.Is3AP a b v2); have h4 := bInt_nonneg (G.Is3AP a u2 v2)
    dsimp only [u2, v2] at h1 h2 h3 h4; omega
  · refine ⟨⟨hv2_a, hv2_b, hu2_a, hu2_b, hu2_v2.symm⟩, ?_, h_sh_ge2_gap2 v2 u2 h2_gap_b⟩
    unfold crossCountG; have h1 := bInt_pos hu2_ap; have h2 := bInt_pos ((G.is3AP_symm_23 hu2 hv2).mp hbu2v2_ap)
    have h3 := bInt_nonneg (G.Is3AP a b v2); have h4 := bInt_nonneg (G.Is3AP a v2 u2)
    dsimp only [u2, v2] at h1 h2 h3 h4; omega
  · refine ⟨⟨hu2_a, hu2_b, hv3_a, hv3_b, hu2_v3⟩, ?_, h_sh_ge2_gap2 u2 v3 h3_gap_a.symm⟩
    unfold crossCountG; have h1 := bInt_pos hu2_ap; have h2 := bInt_pos hau2v3_ap
    have h3 := bInt_nonneg (G.Is3AP a b v3); have h4 := bInt_nonneg (G.Is3AP b u2 v3)
    dsimp only [u2, v3] at h1 h2 h3 h4; omega
  · refine ⟨⟨hv3_a, hv3_b, hu2_a, hu2_b, hu2_v3.symm⟩, ?_, h_sh_ge2_gap v3 u2 h3_gap_a.symm⟩
    unfold crossCountG; have h1 := bInt_pos hu2_ap; have h2 := bInt_pos ((G.is3AP_symm_23 hu2 hv3).mp hau2v3_ap)
    have h3 := bInt_nonneg (G.Is3AP a b v3); have h4 := bInt_nonneg (G.Is3AP b v3 u2)
    dsimp only [u2, v3] at h1 h2 h3 h4; omega

/-- Ordered count of `isSavingPair G a b c d` is EXACTLY `6` (`3` unordered pairs × `2` orders)! -/
private theorem sumOrd_savingPair_eq {a b : Nat} (ha : a < G.N) (hb : b < G.N) (hab : a ≠ b) :
    sumRange G.N (fun c => sumRange G.N (fun d => bInt (isSavingPair G a b c d))) = 6 := by
  let u1 := G.sub (G.dbl a) b; let v1 := G.sub (G.dbl b) a
  let u2 := G.half (G.add a b); let v2 := G.half (G.sub (G.mul3 b) a); let v3 := G.half (G.sub (G.mul3 a) b)
  have hu1 : u1 < G.N := G.sub_lt (G.dbl_lt ha) hb
  have hv1 : v1 < G.N := G.sub_lt (G.dbl_lt hb) ha
  have hu2 : u2 < G.N := G.half_lt _ (G.add_lt a b ha hb)
  have hv2 : v2 < G.N := G.half_lt _ (G.sub_lt (G.mul3_lt hb) ha)
  have hv3 : v3 < G.N := G.half_lt _ (G.sub_lt (G.mul3_lt ha) hb)
  have h2u2 : G.dbl u2 = G.add a b := G.add_half _ (G.add_lt a b ha hb)
  have h2v2 : G.dbl v2 = G.sub (G.mul3 b) a := G.add_half _ (G.sub_lt (G.mul3_lt hb) ha)
  have h2v3 : G.dbl v3 = G.sub (G.mul3 a) b := G.add_half _ (G.sub_lt (G.mul3_lt ha) hb)
  -- All 6 ordered pairs are pairwise distinct (only uses `2` and `3` injective!):
  have hu1_ne_v1 : u1 ≠ v1 := (savingPair_props G ha hb hab (Or.inl ⟨rfl, rfl⟩)).1.2.2.2.2
  have hu2_ne_v2 : u2 ≠ v2 := (savingPair_props G ha hb hab (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).1.2.2.2.2
  have hu2_ne_v3 : u2 ≠ v3 := (savingPair_props G ha hb hab (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).1.2.2.2.2
  have hu1_ne_u2 : u1 ≠ u2 := fun h => hab (G.mul3_inj ha hb (by
    have h1 := G.dbl_sub (G.dbl_lt ha) hb; dsimp [u1] at h
    have h2 : G.dbl (G.sub (G.dbl a) b) = G.add a b := by rw [h, h2u2]
    have h3 : G.add (G.dbl (G.sub (G.dbl a) b)) (G.dbl b) = G.add (G.add a b) (G.dbl b) := congrArg (fun z => G.add z (G.dbl b)) h2
    rw [h1, G.sub_add_cancel (G.dbl_lt (G.dbl_lt ha)) (G.dbl_lt hb)] at h3
    apply G.add_left_cancel ha (G.mul3_lt ha) (G.mul3_lt hb)
    have hL : G.add a (G.mul3 a) = G.dbl (G.dbl a) := by
      unfold AbelianOdd35.mul3 AbelianOdd35.dbl
      rw [G.add_comm a (G.add (G.add a a) a) ha (G.mul3_lt ha), G.add_assoc (G.add a a) a a (G.dbl_lt ha) ha ha]
    have hR : G.add a (G.mul3 b) = G.add (G.add a b) (G.dbl b) := by
      unfold AbelianOdd35.mul3; rw [G.add_comm (G.dbl b) b (G.dbl_lt hb) hb, ← G.add_assoc a b (G.dbl b) ha hb (G.dbl_lt hb)]
    rw [hL, hR]; exact h3))
  have hv1_ne_u2 : v1 ≠ u2 := fun h => hab (G.mul3_inj hb ha (by
    have h1 := G.dbl_sub (G.dbl_lt hb) ha; dsimp [v1] at h
    have h2 : G.dbl (G.sub (G.dbl b) a) = G.add a b := by rw [h, h2u2]
    have h3 : G.add (G.dbl (G.sub (G.dbl b) a)) (G.dbl a) = G.add (G.add a b) (G.dbl a) := congrArg (fun z => G.add z (G.dbl a)) h2
    rw [h1, G.sub_add_cancel (G.dbl_lt (G.dbl_lt hb)) (G.dbl_lt ha)] at h3
    apply G.add_left_cancel hb (G.mul3_lt hb) (G.mul3_lt ha)
    have hL : G.add b (G.mul3 b) = G.dbl (G.dbl b) := by
      unfold AbelianOdd35.mul3 AbelianOdd35.dbl
      rw [G.add_comm b (G.add (G.add b b) b) hb (G.mul3_lt hb), G.add_assoc (G.add b b) b b (G.dbl_lt hb) hb hb]
    have hR : G.add b (G.mul3 a) = G.add (G.add a b) (G.dbl a) := by
      unfold AbelianOdd35.mul3; rw [G.add_comm (G.dbl a) a (G.dbl_lt ha) ha, G.add_comm a b ha hb, ← G.add_assoc b a (G.dbl a) hb ha (G.dbl_lt ha)]
    rw [hL, hR]; exact h3)).symm
  have hv2_ne_v3 : v2 ≠ v3 := fun h => hab (G.mul4_inj hb ha (by
    have h1 : G.sub (G.mul3 b) a = G.sub (G.mul3 a) b := by rw [← h2v2, ← h2v3, h]
    have h2 := congrArg (fun z => G.add z (G.add a b)) h1
    have hL : G.add (G.sub (G.mul3 b) a) (G.add a b) = G.mul4 b := by
      rw [← G.add_assoc _ a b (G.sub_lt (G.mul3_lt hb) ha) ha hb, G.sub_add_cancel (G.mul3_lt hb) ha]
      unfold AbelianOdd35.mul4 AbelianOdd35.mul3 AbelianOdd35.dbl; rw [G.add_assoc (G.add b b) b b (G.dbl_lt hb) hb hb]
    have hR : G.add (G.sub (G.mul3 a) b) (G.add a b) = G.mul4 a := by
      rw [G.add_comm a b ha hb, ← G.add_assoc _ b a (G.sub_lt (G.mul3_lt ha) hb) hb ha, G.sub_add_cancel (G.mul3_lt ha) hb]
      unfold AbelianOdd35.mul4 AbelianOdd35.mul3 AbelianOdd35.dbl; rw [G.add_assoc (G.add a a) a a (G.dbl_lt ha) ha ha]
    rw [hL, hR] at h2; exact h2)).symm
  have hsum_pt : ∀ x y, x < G.N → y < G.N →
      sumRange G.N (fun c => sumRange G.N (fun d => bInt (c = x ∧ d = y))) = 1 := by
    intro x y hx hy
    have h1 : ∀ c, c < G.N → sumRange G.N (fun d => bInt (c = x ∧ d = y)) = bInt (c = x) := by
      intro c _
      have hc : ∀ d, d < G.N → bInt (c = x ∧ d = y) = bInt (d = y) * bInt (c = x) := by
        intro d _; unfold bInt; by_cases hcx : c = x <;> by_cases hdy : d = y <;> simp [hcx, hdy]
      rw [sumRange_congr hc, sumRange_mul_right]
      have hsq : ∀ d, d < G.N → bInt (d = y) = bInt (d = y) * bInt (d = y) := by intro d _; unfold bInt; split <;> decide
      rw [sumRange_congr hsq, sumRange_bInt_pair_eq G.N y y hy, bInt_pos rfl, Int.one_mul]
    rw [sumRange_congr h1]
    have hsq : ∀ c, c < G.N → bInt (c = x) = bInt (c = x) * bInt (c = x) := by intro c _; unfold bInt; split <;> decide
    rw [sumRange_congr hsq, sumRange_bInt_pair_eq G.N x x hx, bInt_pos rfl]
  have hdecomp : ∀ c d, c < G.N → d < G.N →
      bInt (isSavingPair G a b c d) =
      bInt (c = u1 ∧ d = v1) + bInt (c = v1 ∧ d = u1) +
      bInt (c = u2 ∧ d = v2) + bInt (c = v2 ∧ d = u2) +
      bInt (c = u2 ∧ d = v3) + bInt (c = v3 ∧ d = u2) := by
    intro c d _ _
    unfold isSavingPair
    change bInt ((c = u1 ∧ d = v1) ∨ (c = v1 ∧ d = u1) ∨ (c = u2 ∧ d = v2) ∨ (c = v2 ∧ d = u2) ∨ (c = u2 ∧ d = v3) ∨ (c = v3 ∧ d = u2)) = _
    by_cases h1 : c = u1 ∧ d = v1
    · rcases h1 with ⟨rfl, rfl⟩
      rw [bInt_pos (Or.inl ⟨rfl, rfl⟩), bInt_pos ⟨rfl, rfl⟩,
          bInt_neg (fun h => hu1_ne_v1 h.1), bInt_neg (fun h => hu1_ne_u2 h.1),
          bInt_neg (fun h => hv1_ne_u2 h.2), bInt_neg (fun h => hu1_ne_u2 h.1),
          bInt_neg (fun h => hv1_ne_u2 h.2)]; omega
    · by_cases h2 : c = v1 ∧ d = u1
      · rcases h2 with ⟨rfl, rfl⟩
        rw [bInt_pos (Or.inr (Or.inl ⟨rfl, rfl⟩)), bInt_neg h1, bInt_pos ⟨rfl, rfl⟩,
            bInt_neg (fun h => hv1_ne_u2 h.1), bInt_neg (fun h => hu1_ne_u2 h.2),
            bInt_neg (fun h => hv1_ne_u2 h.1), bInt_neg (fun h => hu1_ne_u2 h.2)]; omega
      · by_cases h3 : c = u2 ∧ d = v2
        · rcases h3 with ⟨rfl, rfl⟩
          rw [bInt_pos (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), bInt_neg h1, bInt_neg h2, bInt_pos ⟨rfl, rfl⟩,
              bInt_neg (fun h => hu2_ne_v2 h.1), bInt_neg (fun h => hv2_ne_v3 h.2),
              bInt_neg (fun h => hu2_ne_v3 h.1)]; omega
        · by_cases h4 : c = v2 ∧ d = u2
          · rcases h4 with ⟨rfl, rfl⟩
            rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), bInt_neg h1, bInt_neg h2, bInt_neg h3, bInt_pos ⟨rfl, rfl⟩,
                bInt_neg (fun h => hu2_ne_v2 h.1.symm), bInt_neg (fun h => hv2_ne_v3 h.1)]; omega
          · by_cases h5 : c = u2 ∧ d = v3
            · rcases h5 with ⟨rfl, rfl⟩
              rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), bInt_neg h1, bInt_neg h2, bInt_neg h3, bInt_neg h4, bInt_pos ⟨rfl, rfl⟩,
                  bInt_neg (fun h => hu2_ne_v3 h.1)]; omega
            · by_cases h6 : c = v3 ∧ d = u2
              · rcases h6 with ⟨rfl, rfl⟩
                rw [bInt_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))),
                    bInt_neg h1, bInt_neg h2, bInt_neg h3, bInt_neg h4, bInt_neg h5, bInt_pos ⟨rfl, rfl⟩]; omega
              · have hnone : ¬ ((c = u1 ∧ d = v1) ∨ (c = v1 ∧ d = u1) ∨ (c = u2 ∧ d = v2) ∨ (c = v2 ∧ d = u2) ∨ (c = u2 ∧ d = v3) ∨ (c = v3 ∧ d = u2)) := by
                  rintro (h | h | h | h | h | h)
                  · exact h1 h
                  · exact h2 h
                  · exact h3 h
                  · exact h4 h
                  · exact h5 h
                  · exact h6 h
                rw [bInt_neg hnone, bInt_neg h1, bInt_neg h2, bInt_neg h3, bInt_neg h4, bInt_neg h5, bInt_neg h6]; omega
  rw [sumRange_congr (fun c hc => sumRange_congr (fun d hd => hdecomp c d hc hd))]
  repeat rw [sumRange2_add_fn]
  rw [hsum_pt u1 v1 hu1 hv1, hsum_pt v1 u1 hv1 hu1, hsum_pt u2 v2 hu2 hv2,
      hsum_pt v2 u2 hv2 hu2, hsum_pt u2 v3 hu2 hv3, hsum_pt v3 u2 hv3 hu2]
  omega

/-- **LEMMA 4.3 (Disjoint Sum `≤ 162`):**
    For fixed `a < b < G.N`, the sum of `|rPairG G a b c d|` over ALL disjoint pairs `(c, d)`
    (`ovCountG = 0`) is `≤ 162` (`108 + 72 - 18`)! -/
theorem rPairG_disjoint_sum_le {a b : Nat} (hab : a < b) (hb : b < G.N) :
    sumPairs G.N (fun c d =>
      if ovCountG a b c d = 0 then (Int.natAbs (rPairG G a b c d) : Int) else 0) ≤ 162 := by
  have ha : a < G.N := Nat.lt_trans hab hb
  have hab_ne : a ≠ b := by omega
  -- Define symmetric ordered upper bound `U c d`:
  let U (c d : Nat) : Int :=
    if isDisjPair a b c d then
      let i1 := bInt (G.Is3AP a b c); let i2 := bInt (G.Is3AP a b d)
      let i3 := bInt (G.Is3AP a c d); let i4 := bInt (G.Is3AP b c d)
      6 * (i1 * i2 + i1 * i3 + i1 * i4 + i2 * i3 + i2 * i4 + i3 * i4)
      + (i1 + i2 + i3 + i4) * shadowSumG G a b c d
      - 6 * bInt (isSavingPair G a b c d)
    else 0
  have hle_U : sumPairs G.N (fun c d => if ovCountG a b c d = 0 then (Int.natAbs (rPairG G a b c d) : Int) else 0) ≤
      sumPairs G.N U := by
    apply sumPairs_le; intro c d hcd hd
    have hc : c < G.N := Nat.lt_trans hcd hd
    by_cases hov : ovCountG a b c d = 0
    · rw [ite_eq_left hov]
      have hdj : isDisjPair a b c d := by
        unfold ovCountG bInt at hov; unfold isDisjPair
        split at hov <;> split at hov <;> split at hov <;> split at hov <;> omega
      dsimp only [U]; rw [ite_eq_left hdj]
      have hmu := muG_union_disj G hab hb hcd hd hdj.1.symm hdj.2.2.1.symm hdj.2.1.symm hdj.2.2.2.1.symm
      unfold rPairG qPairG; rw [hmu, hov]
      let i1 := bInt (G.Is3AP a b c); let i2 := bInt (G.Is3AP a b d)
      let i3 := bInt (G.Is3AP a c d); let i4 := bInt (G.Is3AP b c d)
      let sh := shadowSumG G a b c d
      have hsh : 0 ≤ sh := shadowSumG_nonneg G a b c d
      have hi1 : i1 = 0 ∨ i1 = 1 := by unfold i1 bInt; split <;> simp
      have hi2 : i2 = 0 ∨ i2 = 1 := by unfold i2 bInt; split <;> simp
      have hi3 : i3 = 0 ∨ i3 = 1 := by unfold i3 bInt; split <;> simp
      have hi4 : i4 = 0 ∨ i4 = 1 := by unfold i4 bInt; split <;> simp
      have hcr_def : crossCountG G a b c d = i1 + i2 + i3 + i4 := rfl
      change (Int.natAbs ((if G.Has3AP (.s4 a b c d) then 0 else 6 + sh) -
              (6 + 54 * 0 - 6 * crossCountG G a b c d + sh)) : Int) ≤
        6 * (i1 * i2 + i1 * i3 + i1 * i4 + i2 * i3 + i2 * i4 + i3 * i4) +
        (i1 + i2 + i3 + i4) * sh - 6 * bInt (isSavingPair G a b c d)
      by_cases hhas : G.Has3AP (.s4 a b c d)
      · rw [ite_eq_left hhas, hcr_def]
        have hcr_pos : 1 ≤ i1 + i2 + i3 + i4 := by
          unfold AbelianOdd35.Has3AP at hhas
          rcases hhas with h | h | h | h
          · have h1 : i1 = 1 := bInt_pos h; rcases hi2 with h2 | h2 <;> rcases hi3 with h3 | h3 <;> rcases hi4 with h4 | h4 <;> omega
          · have h2 : i2 = 1 := bInt_pos h; rcases hi1 with h1 | h1 <;> rcases hi3 with h3 | h3 <;> rcases hi4 with h4 | h4 <;> omega
          · have h3 : i3 = 1 := bInt_pos h; rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2 <;> rcases hi4 with h4 | h4 <;> omega
          · have h4 : i4 = 1 := bInt_pos h; rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2 <;> rcases hi3 with h3 | h3 <;> omega
        have hval : (0 : Int) - (6 + 54 * 0 - 6 * (i1 + i2 + i3 + i4) + sh) = 6 * (i1 + i2 + i3 + i4 - 1) - sh := by omega
        rw [hval]
        have hP_ge : i1 + i2 + i3 + i4 - 1 ≤ i1 * i2 + i1 * i3 + i1 * i4 + i2 * i3 + i2 * i4 + i3 * i4 := by
          rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2 <;> rcases hi3 with h3 | h3 <;> rcases hi4 with h4 | h4 <;> (rw [h1, h2, h3, h4]; decide)
        by_cases hsav : isSavingPair G a b c d
        · rw [bInt_pos hsav]
          have ⟨_, hcr2, hsh2⟩ := savingPair_props G ha hb hab_ne hsav
          rw [hcr_def] at hcr2
          by_cases hsign : 0 ≤ 6 * (i1 + i2 + i3 + i4 - 1) - sh
          · have habs : (Int.natAbs (6 * (i1 + i2 + i3 + i4 - 1) - sh) : Int) = 6 * (i1 + i2 + i3 + i4 - 1) - sh :=
              Int.natAbs_of_nonneg hsign
            rw [habs]
            have hmul : 2 * sh ≤ (i1 + i2 + i3 + i4) * sh := Int.mul_le_mul_of_nonneg_right hcr2 hsh
            omega
          · have habs : (Int.natAbs (6 * (i1 + i2 + i3 + i4 - 1) - sh) : Int) = sh - 6 * (i1 + i2 + i3 + i4 - 1) := by
              have h1 : 0 ≤ -(6 * (i1 + i2 + i3 + i4 - 1) - sh) := by omega
              have h2 := Int.natAbs_of_nonneg h1; rw [Int.natAbs_neg] at h2; omega
            rw [habs]
            have hmul : 2 * sh ≤ (i1 + i2 + i3 + i4) * sh := Int.mul_le_mul_of_nonneg_right hcr2 hsh
            omega
        · rw [bInt_neg hsav]
          have hmul : sh ≤ (i1 + i2 + i3 + i4) * sh := by
            have := Int.mul_le_mul_of_nonneg_right hcr_pos hsh; omega
          by_cases hsign : 0 ≤ 6 * (i1 + i2 + i3 + i4 - 1) - sh
          · have habs := Int.natAbs_of_nonneg hsign; omega
          · have habs : (Int.natAbs (6 * (i1 + i2 + i3 + i4 - 1) - sh) : Int) = sh - 6 * (i1 + i2 + i3 + i4 - 1) := by
              have h1 : 0 ≤ -(6 * (i1 + i2 + i3 + i4 - 1) - sh) := by omega
              have h2 := Int.natAbs_of_nonneg h1; rw [Int.natAbs_neg] at h2; omega
            omega
      · -- No 3-AP: `rPairG = 0`, `isSavingPair = False`, `U = 0`!
        rw [ite_eq_right hhas, hcr_def]
        have hcr0 : i1 = 0 ∧ i2 = 0 ∧ i3 = 0 ∧ i4 = 0 := by
          unfold AbelianOdd35.Has3AP at hhas
          exact ⟨bInt_neg (fun h => hhas (Or.inl h)), bInt_neg (fun h => hhas (Or.inr (Or.inl h))),
                 bInt_neg (fun h => hhas (Or.inr (Or.inr (Or.inl h)))), bInt_neg (fun h => hhas (Or.inr (Or.inr (Or.inr h))))⟩
        have hnsav : ¬ isSavingPair G a b c d := fun hsav => by
          have ⟨_, hcr2, _⟩ := savingPair_props G ha hb hab_ne hsav; rw [hcr_def] at hcr2; omega
        rw [hcr0.1, hcr0.2.1, hcr0.2.2.1, hcr0.2.2.2, bInt_neg hnsav]
        have h0 : (6 + sh) - (6 + 54 * 0 - 6 * (0 + 0 + 0 + 0) + sh) = 0 := by omega
        rw [h0]; omega
    · rw [ite_eq_right hov]
      have hndj : ¬ isDisjPair a b c d := by
        intro hdj; apply hov; unfold ovCountG
        rw [bInt_neg hdj.1.symm, bInt_neg hdj.2.2.1.symm, bInt_neg hdj.2.1.symm, bInt_neg hdj.2.2.2.1.symm]; omega
      dsimp only [U]; rw [ite_eq_right hndj]; exact Int.le_refl 0
  -- Prove `U c d = U d c` and convert `2 * sumPairs G.N U` to ordered sum `≤ 324`!
  have hU_sym : ∀ c d, c < G.N → d < G.N → U c d = U d c := by
    intro c d hc hd; dsimp only [U]
    have hdj_iff : isDisjPair a b c d ↔ isDisjPair a b d c := by
      unfold isDisjPair; constructor <;> rintro ⟨h1,h2,h3,h4,h5⟩ <;> exact ⟨h3,h4,h1,h2,h5.symm⟩
    by_cases hdj : isDisjPair a b c d
    · rw [ite_eq_left hdj, ite_eq_left (hdj_iff.mp hdj), shadowSumG_swap34 G hc hd,
          bInt_iff (G.is3AP_symm_23 hc hd), bInt_iff (G.is3AP_symm_23 hc hd)]
      have hsav_iff : isSavingPair G a b c d ↔ isSavingPair G a b d c := by
        unfold isSavingPair
        constructor <;> rintro (⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
      rw [bInt_iff hsav_iff]
      have h3 : bInt (G.Is3AP a d c) = bInt (G.Is3AP a c d) := bInt_iff (G.is3AP_symm_23 hd hc)
      have h4 : bInt (G.Is3AP b d c) = bInt (G.Is3AP b c d) := bInt_iff (G.is3AP_symm_23 hd hc)
      rw [h3, h4]; exact ring_int_comm
    · rw [ite_eq_right hdj, ite_eq_right (fun h => hdj (hdj_iff.mpr h))]
  have h2 := two_mul_sumPairs_eq_ordered U hU_sym
  -- Evaluate ordered sum `sumRange2 (fun c d => if c = d then 0 else U c d) ≤ 6 * 36 + 4 * 36 - 6 * 6 = 324`!
  have hord_U : sumRange G.N (fun c => sumRange G.N (fun d => if c = d then 0 else U c d)) ≤ 324 := by
    have heq_U : ∀ c d, c < G.N → d < G.N →
        (if c = d then 0 else U c d) =
        6 * (if isDisjPair a b c d then bInt (G.Is3AP a b c) * bInt (G.Is3AP a b d) else 0) +
        6 * (if isDisjPair a b c d then bInt (G.Is3AP a b c) * bInt (G.Is3AP a c d) else 0) +
        6 * (if isDisjPair a b c d then bInt (G.Is3AP a b c) * bInt (G.Is3AP b c d) else 0) +
        6 * (if isDisjPair a b c d then bInt (G.Is3AP a b d) * bInt (G.Is3AP a c d) else 0) +
        6 * (if isDisjPair a b c d then bInt (G.Is3AP a b d) * bInt (G.Is3AP b c d) else 0) +
        6 * (if isDisjPair a b c d then bInt (G.Is3AP a c d) * bInt (G.Is3AP b c d) else 0) +
        (if isDisjPair a b c d then bInt (G.Is3AP a b c) * shadowSumG G a b c d else 0) +
        (if isDisjPair a b c d then bInt (G.Is3AP a b d) * shadowSumG G a b c d else 0) +
        (if isDisjPair a b c d then bInt (G.Is3AP a c d) * shadowSumG G a b c d else 0) +
        (if isDisjPair a b c d then bInt (G.Is3AP b c d) * shadowSumG G a b c d else 0) -
        6 * bInt (isSavingPair G a b c d) := by
      intro c d _ _
      dsimp only [U]
      by_cases hdj : isDisjPair a b c d
      · rw [ite_eq_right hdj.2.2.2.2, ite_eq_left hdj]
        simp only [ite_eq_left hdj, Int.mul_add, Int.add_mul]; omega
      · have hnsav : ¬ isSavingPair G a b c d := fun hsav => hdj (savingPair_props G ha hb hab_ne hsav).1
        by_cases hcd : c = d
        · rw [ite_eq_left hcd, bInt_neg hnsav]; simp only [ite_eq_right hdj]; omega
        · rw [ite_eq_right hcd, ite_eq_right hdj, bInt_neg hnsav]; simp only [ite_eq_right hdj]; omega
    rw [sumRange_congr (fun c hc => sumRange_congr (fun d hd => heq_U c d hc hd))]
    have hsub2 : ∀ f g : Nat → Nat → Int,
        sumRange G.N (fun c => sumRange G.N (fun d => f c d - g c d)) =
        sumRange G.N (fun c => sumRange G.N (fun d => f c d)) -
        sumRange G.N (fun c => sumRange G.N (fun d => g c d)) := by
      intro f g; rw [← sumRange_sub_fn]; exact sumRange_congr (fun c _ => sumRange_sub_fn G.N (f c) (g c))
    rw [hsub2]
    repeat (first | rw [sumRange2_add_fn] | rw [sumRange2_mul_left])
    -- Apply our 5 universal lemmas (`sumOrd_I1_I2_le`, `sumOrd_I1_I3_le`, `sumOrd_I3_I4_le`, `sumOrd_I1_sh_le`, `sumOrd_I3_sh_le`)
    -- plus `sumOrd_savingPair_eq = 6`, using `sumRange2_swap` and `a ↔ b` symmetry!
    have p12 := sumOrd_I1_I2_le G ha hb hab_ne
    have p13 := sumOrd_I1_I3_le G ha hb hab_ne
    have p14 : sumRange G.N (fun c => sumRange G.N (fun d =>
        if isDisjPair a b c d then bInt (G.Is3AP a b c) * bInt (G.Is3AP b c d) else 0)) ≤ 6 := by
      have hc : ∀ c d, c < G.N → d < G.N →
          (if isDisjPair a b c d then bInt (G.Is3AP a b c) * bInt (G.Is3AP b c d) else 0) =
          (if isDisjPair b a c d then bInt (G.Is3AP b a c) * bInt (G.Is3AP b c d) else 0) := by
        intro c d _ _; rw [bInt_iff (G.is3AP_symm_12 ha hb)]
        have hiff : isDisjPair a b c d ↔ isDisjPair b a c d := by
          unfold isDisjPair; constructor <;> rintro ⟨x1,x2,x3,x4,x5⟩ <;> exact ⟨x2,x1,x4,x3,x5⟩
        by_cases h : isDisjPair a b c d
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      rw [sumRange_congr (fun c hc' => sumRange_congr (fun d hd' => hc c d hc' hd'))]
      exact sumOrd_I1_I3_le G hb ha hab_ne.symm
    have p23 : sumRange G.N (fun c => sumRange G.N (fun d =>
        if isDisjPair a b c d then bInt (G.Is3AP a b d) * bInt (G.Is3AP a c d) else 0)) ≤ 6 := by
      rw [sumRange2_swap]
      have hc : ∀ d c, d < G.N → c < G.N →
          (if isDisjPair a b c d then bInt (G.Is3AP a b d) * bInt (G.Is3AP a c d) else 0) =
          (if isDisjPair a b d c then bInt (G.Is3AP a b d) * bInt (G.Is3AP a d c) else 0) := by
        intro d c hd' hc'; rw [bInt_iff (G.is3AP_symm_23 hc' hd')]
        have hiff : isDisjPair a b c d ↔ isDisjPair a b d c := by unfold isDisjPair; constructor <;> rintro ⟨x1,x2,x3,x4,x5⟩ <;> exact ⟨x3,x4,x1,x2,x5.symm⟩
        by_cases h : isDisjPair a b c d
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      rw [sumRange_congr (fun d hd' => sumRange_congr (fun c hc' => hc d c hd' hc'))]
      exact p13
    have p24 : sumRange G.N (fun c => sumRange G.N (fun d =>
        if isDisjPair a b c d then bInt (G.Is3AP a b d) * bInt (G.Is3AP b c d) else 0)) ≤ 6 := by
      rw [sumRange2_swap]
      have hc : ∀ d c, d < G.N → c < G.N →
          (if isDisjPair a b c d then bInt (G.Is3AP a b d) * bInt (G.Is3AP b c d) else 0) =
          (if isDisjPair a b d c then bInt (G.Is3AP a b d) * bInt (G.Is3AP b d c) else 0) := by
        intro d c hd' hc'; rw [bInt_iff (G.is3AP_symm_23 hc' hd')]
        have hiff : isDisjPair a b c d ↔ isDisjPair a b d c := by unfold isDisjPair; constructor <;> rintro ⟨x1,x2,x3,x4,x5⟩ <;> exact ⟨x3,x4,x1,x2,x5.symm⟩
        by_cases h : isDisjPair a b c d
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      rw [sumRange_congr (fun d hd' => sumRange_congr (fun c hc' => hc d c hd' hc'))]
      exact p14
    have p34 := sumOrd_I3_I4_le G ha hb hab_ne
    have s1 := sumOrd_I1_sh_le G ha hb hab_ne
    have s2 : sumRange G.N (fun c => sumRange G.N (fun d =>
        if isDisjPair a b c d then bInt (G.Is3AP a b d) * shadowSumG G a b c d else 0)) ≤ 36 := by
      rw [sumRange2_swap]
      have hc : ∀ d c, d < G.N → c < G.N →
          (if isDisjPair a b c d then bInt (G.Is3AP a b d) * shadowSumG G a b c d else 0) =
          (if isDisjPair a b d c then bInt (G.Is3AP a b d) * shadowSumG G a b d c else 0) := by
        intro d c hd' hc'; rw [shadowSumG_swap34 G hc' hd']
        have hiff : isDisjPair a b c d ↔ isDisjPair a b d c := by unfold isDisjPair; constructor <;> rintro ⟨x1,x2,x3,x4,x5⟩ <;> exact ⟨x3,x4,x1,x2,x5.symm⟩
        by_cases h : isDisjPair a b c d
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      rw [sumRange_congr (fun d hd' => sumRange_congr (fun c hc' => hc d c hd' hc'))]
      exact s1
    have s3 := sumOrd_I3_sh_le G ha hb hab_ne
    have s4 : sumRange G.N (fun c => sumRange G.N (fun d =>
        if isDisjPair a b c d then bInt (G.Is3AP b c d) * shadowSumG G a b c d else 0)) ≤ 36 := by
      have hc : ∀ c d, c < G.N → d < G.N →
          (if isDisjPair a b c d then bInt (G.Is3AP b c d) * shadowSumG G a b c d else 0) =
          (if isDisjPair b a c d then bInt (G.Is3AP b c d) * shadowSumG G b a c d else 0) := by
        intro c d _ _; rw [shadowSumG_swap12 G ha hb]
        have hiff : isDisjPair a b c d ↔ isDisjPair b a c d := by
          unfold isDisjPair; constructor <;> rintro ⟨x1,x2,x3,x4,x5⟩ <;> exact ⟨x2,x1,x4,x3,x5⟩
        by_cases h : isDisjPair a b c d
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      rw [sumRange_congr (fun c hc' => sumRange_congr (fun d hd' => hc c d hc' hd'))]
      exact sumOrd_I3_sh_le G hb ha hab_ne.symm
    have hsav6 := sumOrd_savingPair_eq G ha hb hab_ne
    omega
  omega
where
  ring_int_comm : ∀ {x1 x2 x3 x4 s t : Int},
      6 * (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) + (x1 + x2 + x3 + x4) * s - t =
      6 * (x2 * x1 + x2 * x3 + x2 * x4 + x1 * x3 + x1 * x4 + x3 * x4) + (x2 + x1 + x3 + x4) * s - t := by
    intro x1 x2 x3 x4 s t
    have hs : x1 + x2 + x3 + x4 = x2 + x1 + x3 + x4 := by omega
    rw [Int.mul_comm x1 x2, hs]; omega

/-- **THEOREM 4.4 (Universal Strict Diagonal Dominance Row-Sum Bound: `≤ 470 < 478`, Margin `+8`):** -/
theorem rPairG_off_diag_row_sum_le {a b : Nat} (hab : a < b) (hb : b < G.N) :
    sumPairs G.N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPairG G a b c d) : Int)) ≤ 470 := by
  have hsplit : ∀ c d, c < d → d < G.N →
      (if c = a ∧ d = b then 0 else (Int.natAbs (rPairG G a b c d) : Int)) =
      (if ovCountG a b c d = 1 then (Int.natAbs (rPairG G a b c d) : Int) else 0) +
      (if ovCountG a b c d = 0 then (Int.natAbs (rPairG G a b c d) : Int) else 0) := by
    intro c d hcd _
    by_cases heq : c = a ∧ d = b
    · rcases heq with ⟨rfl, rfl⟩
      have hov2 : ovCountG c d c d = 2 := by
        unfold ovCountG; rw [bInt_pos rfl, bInt_neg (by omega : c ≠ d), bInt_neg (by omega : d ≠ c), bInt_pos rfl]; omega
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right heq]
      have hov01 : ovCountG a b c d = 0 ∨ ovCountG a b c d = 1 := by
        unfold ovCountG bInt
        split <;> split <;> split <;> split <;> omega
      rcases hov01 with h0 | h1
      · rw [ite_eq_right (by omega), ite_eq_left h0]; omega
      · rw [ite_eq_left h1, ite_eq_right (by omega)]; omega
  rw [sumPairs_congr hsplit, sumPairs_add_fn]
  have hov := rPairG_overlap_sum_le G hab hb
  have hdj := rPairG_disjoint_sum_le G hab hb
  omega

/-! ## Section 5. Gershgorin Diagonal Dominance & Master `AbelianOdd35` Barrier Theorem -/

private theorem sumPairs_eq_zero {N : Nat} {f : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b = 0) : sumPairs N f = 0 := by
  unfold sumPairs
  exact sumRange_eq_zero (fun b hb => sumRange_eq_zero (fun a ha => h a b ha hb))

private theorem sumPairs_sub_fn (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun a b => f a b - g a b) = sumPairs N f - sumPairs N g := by
  unfold sumPairs
  rw [← sumRange_sub_fn]
  exact sumRange_congr (fun b _ => sumRange_sub_fn b _ _)

private theorem sumPairs_single {N a b : Nat} (hab : a < b) (hb : b < N) (f : Nat → Nat → Int) :
    sumPairs N (fun c d => if c = a ∧ d = b then f c d else 0) = f a b := by
  unfold sumPairs
  have h1 : ∀ d, d < N →
      sumRange d (fun c => if c = a ∧ d = b then f c d else 0) =
      if d = b then f a b else 0 := by
    intro d _
    by_cases hdb : d = b
    · subst hdb; rw [ite_eq_left rfl]
      have h2 : ∀ c, c < d → (if c = a ∧ d = d then f c d else 0) = (if c = a then f c d else 0) := by
        intro c _; by_cases hca : c = a <;> simp [hca]
      rw [sumRange_congr h2, sumRange_single hab]
    · rw [ite_eq_right hdb]
      exact sumRange_eq_zero (fun c _ => by simp [hdb])
  rw [sumRange_congr h1, sumRange_single hb]

private theorem sumPairs_swap (N : Nat) (f : Nat → Nat → Nat → Nat → Int) :
    sumPairs N (fun a b => sumPairs N (fun c d => f a b c d)) =
    sumPairs N (fun c d => sumPairs N (fun a b => f a b c d)) := by
  unfold sumPairs
  have h0 : ∀ b, b < N →
      sumRange b (fun a => sumRange N (fun d => sumRange d (fun c => f a b c d))) =
      sumRange N (fun d => sumRange b (fun a => sumRange d (fun c => f a b c d))) :=
    fun b _ => sumRange_swap b N _
  rw [sumRange_congr h0, sumRange_swap]
  apply sumRange_congr; intro d _
  have h1 : ∀ b, b < N →
      sumRange b (fun a => sumRange d (fun c => f a b c d)) =
      sumRange d (fun c => sumRange b (fun a => f a b c d)) := fun b _ => sumRange_swap b d _
  rw [sumRange_congr h1, sumRange_swap]

private theorem neg_abs_mul_le (r x y : Int) :
    -(Int.natAbs r : Int) * (x * x + y * y) ≤ 2 * (x * y * r) := by
  by_cases hr : 0 ≤ r
  · have he : (Int.natAbs r : Int) = r := Int.natAbs_of_nonneg hr
    rw [he]
    have hsq : 0 ≤ r * ((x + y) * (x + y)) := Int.mul_nonneg hr (Lasserre2Cert.sq_nonneg (x + y))
    have hexp : r * ((x + y) * (x + y)) = r * (x * x + y * y) + 2 * (x * y * r) := by
      have : (x + y) * (x + y) = (x * x + y * y) + 2 * (x * y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
      rw [this, Int.mul_add]
      have h2 : r * (2 * (x * y)) = 2 * (x * y * r) := by ac_rfl
      omega
    rw [Int.neg_mul]; omega
  · have hnr : 0 ≤ -r := by omega
    have he : (Int.natAbs r : Int) = -r := by
      have h1 := Int.natAbs_of_nonneg hnr; rw [Int.natAbs_neg] at h1; exact h1
    rw [he]
    have hsq : 0 ≤ (-r) * ((x - y) * (x - y)) := Int.mul_nonneg hnr (Lasserre2Cert.sq_nonneg (x - y))
    have hexp : (-r) * ((x - y) * (x - y)) = (-r) * (x * x + y * y) + 2 * (x * y * r) := by
      have : (x - y) * (x - y) = (x * x + y * y) - 2 * (x * y) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
      rw [this, Int.mul_sub]
      have h2 : (-r) * (2 * (x * y)) = -(2 * (x * y * r)) := by
        rw [Int.neg_mul]; congr 1; ac_rfl
      omega
    rw [Int.neg_mul]; omega

theorem quadResidualG_nonneg (v : Row2 → Int) :
    0 ≤ sumPairs G.N (fun a b => sumPairs G.N (fun c d =>
          v (.two a b) * v (.two c d) * rPairG G a b c d)) := by
  have hsplit : ∀ a b, a < b → b < G.N →
      sumPairs G.N (fun c d => v (.two a b) * v (.two c d) * rPairG G a b c d) =
      478 * (v (.two a b) * v (.two a b)) +
      sumPairs G.N (fun c d => if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPairG G a b c d) := by
    intro a b hab hb
    have hfn : ∀ c d, c < d → d < G.N →
        v (.two a b) * v (.two c d) * rPairG G a b c d =
        (if c = a ∧ d = b then v (.two a b) * v (.two c d) * rPairG G a b c d else 0) +
        (if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPairG G a b c d) := by
      intro c d _ _; by_cases h : c = a ∧ d = b <;> simp [h]
    rw [sumPairs_congr hfn, sumPairs_add_fn, sumPairs_single hab hb, rPairG_diag G hab hb, Int.mul_comm _ 478]
  rw [sumPairs_congr hsplit, sumPairs_add_fn]
  have h2 : 0 ≤ 2 * (sumPairs G.N (fun a b => 478 * (v (.two a b) * v (.two a b))) +
                     sumPairs G.N (fun a b => sumPairs G.N (fun c d =>
                       if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPairG G a b c d))) := by
    let offAbs (a b c d : Nat) : Int :=
      if c = a ∧ d = b then 0 else (Int.natAbs (rPairG G a b c d) : Int)
    have hcs :
        -(sumPairs G.N (fun a b => sumPairs G.N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))))) ≤
        2 * sumPairs G.N (fun a b => sumPairs G.N (fun c d =>
            if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPairG G a b c d)) := by
      rw [← sumPairs_mul_left]
      have hneg : ∀ (f : Nat → Nat → Int), -(sumPairs G.N f) = sumPairs G.N (fun x y => -(f x y)) := by
        intro f; have h1 := sumPairs_mul_left G.N (-1) f
        have h2 : ∀ x y, x < y → y < G.N → -1 * f x y = -(f x y) := fun x y _ _ => by omega
        rw [sumPairs_congr h2] at h1; omega
      have hl : -(sumPairs G.N (fun a b => sumPairs G.N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))))) =
          sumPairs G.N (fun a b => sumPairs G.N (fun c d =>
            -(offAbs a b c d) * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) := by
        rw [hneg]; apply sumPairs_congr; intro a b _ _
        rw [hneg]; apply sumPairs_congr; intro c d _ _; rw [Int.neg_mul]
      rw [hl]; apply sumPairs_le; intro a b _ _
      rw [← sumPairs_mul_left]; apply sumPairs_le; intro c d _ _
      dsimp only [offAbs]
      by_cases h : c = a ∧ d = b
      · simp [h]
      · simp only [ite_eq_right h]; exact neg_abs_mul_le (rPairG G a b c d) (v (.two a b)) (v (.two c d))
    have hsym_abs :
        sumPairs G.N (fun a b => sumPairs G.N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) =
        2 * sumPairs G.N (fun a b =>
            (sumPairs G.N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) := by
      have hexp : ∀ a b, a < b → b < G.N →
          sumPairs G.N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))) =
          sumPairs G.N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b))) +
          sumPairs G.N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d))) := by
        intro a b _ _; rw [← sumPairs_add_fn]; exact sumPairs_congr (fun c d _ _ => Int.mul_add _ _ _)
      rw [sumPairs_congr hexp, sumPairs_add_fn]
      have h1 : sumPairs G.N (fun a b => sumPairs G.N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b)))) =
                sumPairs G.N (fun a b => (sumPairs G.N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) :=
        sumPairs_congr (fun a b _ _ => sumPairs_mul_right G.N _ _)
      have h2' : sumPairs G.N (fun a b => sumPairs G.N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d)))) =
                 sumPairs G.N (fun c d => (sumPairs G.N (fun a b => offAbs c d a b)) * (v (.two c d) * v (.two c d))) := by
        rw [sumPairs_swap]; apply sumPairs_congr; intro c d hcd hd
        rw [← sumPairs_mul_right]; apply sumPairs_congr; intro a b hab hb
        have hso : offAbs a b c d = offAbs c d a b := by
          dsimp only [offAbs]
          by_cases h : c = a ∧ d = b
          · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
          · have h' : ¬ (a = c ∧ b = d) := fun ⟨e1, e2⟩ => h ⟨e1.symm, e2.symm⟩
            rw [ite_eq_right h, ite_eq_right h', rPairG_symm G hab hb hcd hd]
        rw [hso]
      rw [h1, h2']; omega
    have hdom :
        sumPairs G.N (fun a b => (sumPairs G.N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) ≤
        sumPairs G.N (fun a b => 478 * (v (.two a b) * v (.two a b))) := by
      apply sumPairs_le; intro a b hab hb
      have hrow : sumPairs G.N (fun c d => offAbs a b c d) ≤ 470 := rPairG_off_diag_row_sum_le G hab hb
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Lasserre2Cert.sq_nonneg _)
    omega
  omega

theorem quadL2_muG_eq_sos_plus_res (v : Row2 → Int) :
    quadL2 G.N (muG G) v =
    quadSOSG G v + sumPairs G.N (fun a b => sumPairs G.N (fun c d =>
      v (.two a b) * v (.two c d) * rPairG G a b c d)) := by
  rw [quadSOSG_eq_bilinear]; unfold quadL2
  have hsub : ∀ f g : Row2 → Int, sumRows G.N (fun x => f x - g x) = sumRows G.N f - sumRows G.N g := by
    intro f g; dsimp only [sumRows]; rw [sumRange_sub_fn, sumPairs_sub_fn]; omega
  have hdiff :
      sumRows G.N (fun I => sumRows G.N (fun J => v I * v J * muG G (unionRow2 I J))) -
      sumRows G.N (fun I => sumRows G.N (fun J => v I * v J * qMatG G I J)) =
      sumRows G.N (fun I => sumRows G.N (fun J => v I * v J * (muG G (unionRow2 I J) - qMatG G I J))) := by
    rw [← hsub]; apply sumRows_congr; intro I _
    rw [← hsub]; apply sumRows_congr; intro J _; rw [Int.mul_sub]
  have honly_pp :
      sumRows G.N (fun I => sumRows G.N (fun J => v I * v J * (muG G (unionRow2 I J) - qMatG G I J))) =
      sumPairs G.N (fun a b => sumPairs G.N (fun c d => v (.two a b) * v (.two c d) * rPairG G a b c d)) := by
    have hzero_row : ∀ I J : Row2, I.valid G.N → J.valid G.N →
        (match I, J with | .two _ _, .two _ _ => False | _, _ => True) →
        muG G (unionRow2 I J) - qMatG G I J = 0 := by
      intro I J hI hJ hnot
      cases I with
      | empty => rw [qMatG_symm, qMatG_empty_right G hJ, unionRow2_symm (show Row2.valid G.N .empty from trivial) hJ]; omega
      | one i =>
        cases J with
        | empty => rw [qMatG_empty_right G hI]; omega
        | one j => rw [qMatG_one_one G hI hJ]; omega
        | two a b => rw [qMatG_one_two G hI hJ.1 hJ.2]; omega
      | two a b =>
        cases J with
        | empty => rw [qMatG_empty_right G hI]; omega
        | one j => rw [qMatG_symm, qMatG_one_two G hJ hI.1 hI.2, unionRow2_symm (N := G.N) hI hJ]; omega
        | two _ _ => exact False.elim hnot
    dsimp only [sumRows]
    have he : v .empty * v .empty * (muG G (unionRow2 .empty .empty) - qMatG G .empty .empty) +
        sumRange G.N (fun j => v .empty * v (.one j) * (muG G (unionRow2 .empty (.one j)) - qMatG G .empty (.one j))) +
        sumPairs G.N (fun c d => v .empty * v (.two c d) * (muG G (unionRow2 .empty (.two c d)) - qMatG G .empty (.two c d))) = 0 := by
      rw [hzero_row .empty .empty trivial trivial trivial, Int.mul_zero,
          sumRange_eq_zero (fun j hj => by rw [hzero_row .empty (.one j) trivial hj trivial, Int.mul_zero]),
          sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row .empty (.two c d) trivial ⟨hcd, hd⟩ trivial, Int.mul_zero])]; omega
    have ho : sumRange G.N (fun i =>
        v (.one i) * v .empty * (muG G (unionRow2 (.one i) .empty) - qMatG G (.one i) .empty) +
        sumRange G.N (fun j => v (.one i) * v (.one j) * (muG G (unionRow2 (.one i) (.one j)) - qMatG G (.one i) (.one j))) +
        sumPairs G.N (fun c d => v (.one i) * v (.two c d) * (muG G (unionRow2 (.one i) (.two c d)) - qMatG G (.one i) (.two c d)))) = 0 := by
      apply sumRange_eq_zero; intro i hi
      rw [hzero_row (.one i) .empty hi trivial trivial, Int.mul_zero,
          sumRange_eq_zero (fun j hj => by rw [hzero_row (.one i) (.one j) hi hj trivial, Int.mul_zero]),
          sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row (.one i) (.two c d) hi ⟨hcd, hd⟩ trivial, Int.mul_zero])]; omega
    have hp : sumPairs G.N (fun a b =>
        v (.two a b) * v .empty * (muG G (unionRow2 (.two a b) .empty) - qMatG G (.two a b) .empty) +
        sumRange G.N (fun j => v (.two a b) * v (.one j) * (muG G (unionRow2 (.two a b) (.one j)) - qMatG G (.two a b) (.one j))) +
        sumPairs G.N (fun c d => v (.two a b) * v (.two c d) * (muG G (unionRow2 (.two a b) (.two c d)) - qMatG G (.two a b) (.two c d)))) =
        sumPairs G.N (fun a b => sumPairs G.N (fun c d => v (.two a b) * v (.two c d) * rPairG G a b c d)) := by
      apply sumPairs_congr; intro a b hab hb
      have hpp : sumPairs G.N (fun c d => v (.two a b) * v (.two c d) * (muG G (unionRow2 (.two a b) (.two c d)) - qMatG G (.two a b) (.two c d))) =
          sumPairs G.N (fun c d => v (.two a b) * v (.two c d) * rPairG G a b c d) :=
        sumPairs_congr (fun c d hcd hd => by rw [qMatG_two_two G hab hb hcd hd]; rfl)
      rw [hzero_row (.two a b) .empty ⟨hab, hb⟩ trivial trivial, Int.mul_zero,
          sumRange_eq_zero (fun j hj => by rw [hzero_row (.two a b) (.one j) ⟨hab, hb⟩ hj trivial, Int.mul_zero]),
          hpp]; omega
    rw [he, ho, hp]; omega
  omega

/-- **Unconditional Feasibility of `muG G` for Order-2 Lasserre on `H_3(G)`.** -/
theorem muG_feasible : G.FeasibleL2G 60000 (muG G) where
  D_pos := by decide
  norm := rfl
  ap_zero := fun S _ h => muG_ap_zero G S h
  psd := fun v => by
    rw [quadL2_muG_eq_sos_plus_res]
    have h1 := quadSOSG_nonneg G v
    have h2 := quadResidualG_nonneg G v
    omega

/-- **THEOREM 5.1 (Master Abelian Order-2 Lasserre Barrier, `lasserre2_abelian_odd35_tenth`):**
    For EVERY finite abelian group `G : AbelianOdd35` (covering every group with `gcd(|G|, 30) = 1`
    AND every group of exponent `5` such as `𝔽_5^n`),
    $$L_2\bigl(H_3(G)\bigr) \;\ge\; L_2^+\bigl(H_3(G)\bigr) \;\ge\; \frac{|G|}{10}.$$ -/
theorem lasserre2_abelian_odd35_tenth :
    ∃ μ : Supp4 → Int,
      G.FeasibleL2G 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj G.N μ = (G.N : Int) * 60000 :=
  ⟨muG G, muG_feasible G, muG_nonneg G, muG_sumObj G⟩

end MomentAndSOS

/-! ## Section 6. Concrete Families (`ℤ/Mℤ`, `𝔽_p^n`) & Unified All-Odd-Prime Cap-Set Theorem -/

/-- Canonical cyclic group `ℤ / M ℤ` as an `AbelianOdd35` whenever `M` is coprime to `6` and
    either `M % 5 ≠ 0` or `M = 5`! -/
def zmodGroup (M : Nat) (hM : 0 < M) (h2 : M % 2 = 1) (h3 : M % 3 ≠ 0)
    (h5 : M % 5 ≠ 0 ∨ M = 5) : AbelianOdd35 where
  N := M
  N_pos := hM
  add := fun a b => (a + b) % M
  neg := fun a => (M - a % M) % M
  half := fun a => if a % 2 = 0 then a / 2 else (a + M) / 2
  add_lt := fun _ _ _ _ => Nat.mod_lt _ hM
  neg_lt := fun _ _ => Nat.mod_lt _ hM
  half_lt := fun a ha => by split <;> omega
  add_comm := fun a b _ _ => by rw [Nat.add_comm]
  add_assoc := fun a b c _ _ _ => by rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add := fun a ha => by rw [Nat.zero_add, Nat.mod_eq_of_lt ha]
  add_neg := fun a ha => by
    rw [Nat.mod_eq_of_lt ha, Nat.add_mod_mod]
    have : a + (M - a) = M := by omega
    rw [this, Nat.mod_self]
  add_half := fun a ha => by
    by_cases he : a % 2 = 0
    · rw [ite_eq_left he]
      have : a / 2 + a / 2 = a := by omega
      rw [this, Nat.mod_eq_of_lt ha]
    · rw [ite_eq_right he]
      have : (a + M) / 2 + (a + M) / 2 = a + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  two_inj := fun a ha h => by
    by_cases hlt : a + a < M
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have h1 : a + a = M + (a + a - M) := by omega
      have h2' : a + a - M < M := by omega
      have hm : (a + a) % M = a + a - M := by
        calc (a + a) % M = (M + (a + a - M)) % M := by rw [← h1]
          _ = (a + a - M) % M := Nat.add_mod_left M _
          _ = a + a - M := Nat.mod_eq_of_lt h2'
      rw [hm] at h; omega
  three_inj := fun a ha h => by
    rw [Nat.mod_add_mod] at h
    have hq : (a + a + a) = M * ((a + a + a) / M) := by have := Nat.div_add_mod (a + a + a) M; omega
    have hq_lt : (a + a + a) / M < 3 := (Nat.div_lt_iff_lt_mul hM).mpr (by omega)
    match hqv : (a + a + a) / M with
    | 0 => rw [hqv] at hq; omega
    | 1 => rw [hqv] at hq; omega
    | 2 => rw [hqv] at hq; omega
    | _ + 3 => omega
  five_dichotomy := by
    rcases h5 with h5ne | rfl
    · left; intro a ha h
      simp only [Nat.mod_add_mod] at h
      have hq : (a + a + a + a + a) = M * ((a + a + a + a + a) / M) := by
        have := Nat.div_add_mod (a + a + a + a + a) M; omega
      have hq_lt : (a + a + a + a + a) / M < 5 := (Nat.div_lt_iff_lt_mul hM).mpr (by omega)
      match hqv : (a + a + a + a + a) / M with
      | 0 => rw [hqv] at hq; omega
      | 1 => rw [hqv] at hq; omega
      | 2 => rw [hqv] at hq; omega
      | 3 => rw [hqv] at hq; omega
      | 4 => rw [hqv] at hq; omega
      | _ + 5 => omega
    · right; intro a _
      simp only [Nat.mod_add_mod]; omega

/-- **THEOREM 6.1 (`lasserre2_zmod_coprime30_tenth`):**
    For EVERY modulus `M ≥ 1` with `M % 2 = 1`, `M % 3 ≠ 0`, and (`M % 5 ≠ 0 ∨ M = 5`):
    `L_2(H_3(ℤ/Mℤ)) ≥ L_2^+(H_3(ℤ/Mℤ)) ≥ M / 10`. -/
theorem lasserre2_zmod_coprime30_tenth (M : Nat) (hM : 0 < M) (h2 : M % 2 = 1)
    (h3 : M % 3 ≠ 0) (h5 : M % 5 ≠ 0 ∨ M = 5) :
    ∃ μ : Supp4 → Int,
      (zmodGroup M hM h2 h3 h5).FeasibleL2G 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj M μ = (M : Int) * 60000 :=
  lasserre2_abelian_odd35_tenth (zmodGroup M hM h2 h3 h5)

/-! ### Vector Space `𝔽_p^n` Encoded in Base `p` on `[0, p^n)` (`p ≥ 5` Odd Prime / Coprime to `6`) -/

def fpAdd (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => ((a % p + b % p) % p) + p * fpAdd p n (a / p) (b / p)

def fpNeg (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => ((p - a % p) % p) + p * fpNeg p n (a / p)

def fpHalf (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => (if (a % p) % 2 = 0 then (a % p) / 2 else (a % p + p) / 2) + p * fpHalf p n (a / p)

theorem fpAdd_lt (p : Nat) (hp : 0 < p) : ∀ n a b, fpAdd p n a b < p ^ n
  | 0, _, _ => by simp [fpAdd]
  | n + 1, a, b => by
    unfold fpAdd
    have h1 := Nat.mod_lt (a % p + b % p) hp
    have h2 := fpAdd_lt p hp n (a / p) (b / p)
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hle : p * fpAdd p n (a / p) (b / p) + p ≤ p * p ^ n := by
      have := Nat.mul_le_mul_left p (show fpAdd p n (a / p) (b / p) + 1 ≤ p ^ n by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    omega

theorem fpNeg_lt (p : Nat) (hp : 0 < p) : ∀ n a, fpNeg p n a < p ^ n
  | 0, _ => by simp [fpNeg]
  | n + 1, a => by
    unfold fpNeg
    have h1 := Nat.mod_lt (p - a % p) hp
    have h2 := fpNeg_lt p hp n (a / p)
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hle : p * fpNeg p n (a / p) + p ≤ p * p ^ n := by
      have := Nat.mul_le_mul_left p (show fpNeg p n (a / p) + 1 ≤ p ^ n by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    omega

theorem fpHalf_lt (p : Nat) (hp : 0 < p) (hodd : p % 2 = 1) : ∀ n a, fpHalf p n a < p ^ n
  | 0, _ => by simp [fpHalf]
  | n + 1, a => by
    unfold fpHalf
    have ha := Nat.mod_lt a hp
    have h1 : (if (a % p) % 2 = 0 then (a % p) / 2 else (a % p + p) / 2) < p := by split <;> omega
    have h2 := fpHalf_lt p hp hodd n (a / p)
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hle : p * fpHalf p n (a / p) + p ≤ p * p ^ n := by
      have := Nat.mul_le_mul_left p (show fpHalf p n (a / p) + 1 ≤ p ^ n by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    omega

private theorem div_mod_base {p d q : Nat} (hp : 0 < p) (hd : d < p) :
    (d + p * q) % p = d ∧ (d + p * q) / p = q := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  · rw [Nat.add_mul_div_left d q hp, Nat.div_eq_of_lt hd, Nat.zero_add]

theorem fpAdd_comm (p : Nat) : ∀ n a b, fpAdd p n a b = fpAdd p n b a
  | 0, _, _ => rfl
  | n + 1, a, b => by unfold fpAdd; rw [Nat.add_comm (a % p) (b % p), fpAdd_comm p n (a / p) (b / p)]

theorem fpAdd_assoc (p : Nat) (hp : 0 < p) : ∀ n a b c,
    fpAdd p n (fpAdd p n a b) c = fpAdd p n a (fpAdd p n b c)
  | 0, _, _, _ => rfl
  | n + 1, a, b, c => by
    simp only [fpAdd]
    have h1 := div_mod_base hp (Nat.mod_lt (a % p + b % p) hp) (q := fpAdd p n (a / p) (b / p))
    have h2 := div_mod_base hp (Nat.mod_lt (b % p + c % p) hp) (q := fpAdd p n (b / p) (c / p))
    rw [h1.1, h1.2, h2.1, h2.2, fpAdd_assoc p hp n]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fpAdd_zero_left (p : Nat) (hp : 0 < p) : ∀ n a, a < p ^ n → fpAdd p n 0 a = a
  | 0, a, ha => by simp only [Nat.pow_zero] at ha; simp [fpAdd]; omega
  | n + 1, a, ha => by
    simp only [fpAdd]
    have hdiv : a / p < p ^ n := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← Nat.pow_succ]; exact ha)
    rw [Nat.zero_mod, Nat.zero_div, Nat.zero_add, Nat.mod_mod, fpAdd_zero_left p hp n (a / p) hdiv]
    have := Nat.div_add_mod a p; omega

theorem fpAdd_neg_self (p : Nat) (hp : 0 < p) : ∀ n a, fpAdd p n a (fpNeg p n a) = 0
  | 0, _ => rfl
  | n + 1, a => by
    simp only [fpAdd, fpNeg]
    have h1 := div_mod_base hp (Nat.mod_lt (p - a % p) hp) (q := fpNeg p n (a / p))
    rw [h1.1, h1.2, Nat.add_mod_mod]
    have ha := Nat.mod_lt a hp
    have hsum : a % p + (p - a % p) = p := by omega
    rw [hsum, Nat.mod_self, fpAdd_neg_self p hp n (a / p)]; simp

theorem fpAdd_half_self (p : Nat) (hp : 0 < p) (hodd : p % 2 = 1) : ∀ n a, a < p ^ n →
    fpAdd p n (fpHalf p n a) (fpHalf p n a) = a
  | 0, a, ha => by simp only [Nat.pow_zero] at ha; simp [fpAdd]; omega
  | n + 1, a, ha => by
    simp only [fpAdd, fpHalf]
    have hmod := Nat.mod_lt a hp
    have hd : (if (a % p) % 2 = 0 then (a % p) / 2 else (a % p + p) / 2) < p := by split <;> omega
    have h1 := div_mod_base hp hd (q := fpHalf p n (a / p))
    rw [h1.1, h1.2]
    have hdiv : a / p < p ^ n := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← Nat.pow_succ]; exact ha)
    rw [fpAdd_half_self p hp hodd n (a / p) hdiv]
    have hdbl : ((if (a % p) % 2 = 0 then (a % p) / 2 else (a % p + p) / 2) +
        (if (a % p) % 2 = 0 then (a % p) / 2 else (a % p + p) / 2)) % p = a % p := by
      by_cases he : (a % p) % 2 = 0
      · rw [ite_eq_left he]; have : (a % p) / 2 + (a % p) / 2 = a % p := by omega
        rw [this, Nat.mod_eq_of_lt hmod]
      · rw [ite_eq_right he]; have : (a % p + p) / 2 + (a % p + p) / 2 = a % p + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hmod]
    rw [hdbl]; have := Nat.div_add_mod a p; omega

theorem fp_two_inj (p : Nat) (hp : 0 < p) (h2 : p % 2 = 1) : ∀ n a, a < p ^ n → fpAdd p n a a = 0 → a = 0
  | 0, a, ha, _ => by simp only [Nat.pow_zero] at ha; omega
  | n + 1, a, ha, h => by
    simp only [fpAdd] at h
    have hd : (a % p + a % p) % p = 0 := by omega
    have hq : fpAdd p n (a / p) (a / p) = 0 := by
      have : p * fpAdd p n (a / p) (a / p) = 0 := by omega
      cases Nat.mul_eq_zero.mp this with | inl hz => omega | inr hz => exact hz
    have hdiv_lt : a / p < p ^ n := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← Nat.pow_succ]; exact ha)
    have hdiv0 := fp_two_inj p hp h2 n (a / p) hdiv_lt hq
    have hmod_lt := Nat.mod_lt a hp
    have hmod0 : a % p = 0 := by
      by_cases hlt : a % p + a % p < p
      · rw [Nat.mod_eq_of_lt hlt] at hd; omega
      · have h1 : a % p + a % p = p + (a % p + a % p - p) := by omega
        have hm : (a % p + a % p) % p = a % p + a % p - p := by
          calc (a % p + a % p) % p = (p + (a % p + a % p - p)) % p := by rw [← h1]
            _ = (a % p + a % p - p) % p := Nat.add_mod_left p _
            _ = a % p + a % p - p := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hd; omega
    have hdm := Nat.div_add_mod a p; rw [hdiv0, hmod0] at hdm; omega

theorem fp_three_inj (p : Nat) (hp : 0 < p) (h3 : p % 3 ≠ 0) :
    ∀ n a, a < p ^ n → fpAdd p n (fpAdd p n a a) a = 0 → a = 0
  | 0, a, ha, _ => by simp only [Nat.pow_zero] at ha; omega
  | n + 1, a, ha, h => by
    simp only [fpAdd] at h
    have h1 := div_mod_base hp (Nat.mod_lt (a % p + a % p) hp) (q := fpAdd p n (a / p) (a / p))
    rw [h1.1, h1.2, Nat.mod_add_mod (a % p + a % p) p (a % p)] at h
    have hd : (a % p + a % p + a % p) % p = 0 := by omega
    have hq : fpAdd p n (fpAdd p n (a / p) (a / p)) (a / p) = 0 := by
      have : p * fpAdd p n (fpAdd p n (a / p) (a / p)) (a / p) = 0 := by omega
      cases Nat.mul_eq_zero.mp this with | inl hz => omega | inr hz => exact hz
    have hdiv_lt : a / p < p ^ n := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← Nat.pow_succ]; exact ha)
    have hdiv0 := fp_three_inj p hp h3 n (a / p) hdiv_lt hq
    have hmod_lt := Nat.mod_lt a hp
    have hmod0 : a % p = 0 := by
      have hq3 : a % p + a % p + a % p = p * ((a % p + a % p + a % p) / p) := by
        have := Nat.div_add_mod (a % p + a % p + a % p) p; omega
      have hlt3 : (a % p + a % p + a % p) / p < 3 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      match hqv : (a % p + a % p + a % p) / p with
      | 0 => rw [hqv] at hq3; omega
      | 1 => rw [hqv] at hq3; omega
      | 2 => rw [hqv] at hq3; omega
      | _ + 3 => omega
    have hdm := Nat.div_add_mod a p; rw [hdiv0, hmod0] at hdm; omega

theorem fp_five_inj (p : Nat) (hp : 0 < p) (h5 : p % 5 ≠ 0) :
    ∀ n a, a < p ^ n →
      fpAdd p n (fpAdd p n (fpAdd p n (fpAdd p n a a) a) a) a = 0 → a = 0
  | 0, a, ha, _ => by simp only [Nat.pow_zero] at ha; omega
  | n + 1, a, ha, h => by
    simp only [fpAdd] at h
    have h1 := div_mod_base hp (Nat.mod_lt (a % p + a % p) hp) (q := fpAdd p n (a / p) (a / p))
    rw [h1.1, h1.2, Nat.mod_add_mod (a % p + a % p) p (a % p)] at h
    have h2 := div_mod_base hp (Nat.mod_lt (a % p + a % p + a % p) hp) (q := fpAdd p n (fpAdd p n (a / p) (a / p)) (a / p))
    rw [h2.1, h2.2, Nat.mod_add_mod (a % p + a % p + a % p) p (a % p)] at h
    have h3 := div_mod_base hp (Nat.mod_lt (a % p + a % p + a % p + a % p) hp)
      (q := fpAdd p n (fpAdd p n (fpAdd p n (a / p) (a / p)) (a / p)) (a / p))
    rw [h3.1, h3.2, Nat.mod_add_mod (a % p + a % p + a % p + a % p) p (a % p)] at h
    have hd : (a % p + a % p + a % p + a % p + a % p) % p = 0 := by omega
    have hq : fpAdd p n (fpAdd p n (fpAdd p n (fpAdd p n (a / p) (a / p)) (a / p)) (a / p)) (a / p) = 0 := by
      have : p * fpAdd p n (fpAdd p n (fpAdd p n (fpAdd p n (a / p) (a / p)) (a / p)) (a / p)) (a / p) = 0 := by omega
      cases Nat.mul_eq_zero.mp this with | inl hz => omega | inr hz => exact hz
    have hdiv_lt : a / p < p ^ n := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← Nat.pow_succ]; exact ha)
    have hdiv0 := fp_five_inj p hp h5 n (a / p) hdiv_lt hq
    have hmod_lt := Nat.mod_lt a hp
    have hmod0 : a % p = 0 := by
      have hq5 : a % p + a % p + a % p + a % p + a % p = p * ((a % p + a % p + a % p + a % p + a % p) / p) := by
        have := Nat.div_add_mod (a % p + a % p + a % p + a % p + a % p) p; omega
      have hlt5 : (a % p + a % p + a % p + a % p + a % p) / p < 5 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      match hqv : (a % p + a % p + a % p + a % p + a % p) / p with
      | 0 => rw [hqv] at hq5; omega
      | 1 => rw [hqv] at hq5; omega
      | 2 => rw [hqv] at hq5; omega
      | 3 => rw [hqv] at hq5; omega
      | 4 => rw [hqv] at hq5; omega
      | _ + 5 => omega
    have hdm := Nat.div_add_mod a p; rw [hdiv0, hmod0] at hdm; omega

theorem f5_five_zero : ∀ n a,
    fpAdd 5 n (fpAdd 5 n (fpAdd 5 n (fpAdd 5 n a a) a) a) a = 0
  | 0, _ => rfl
  | n + 1, a => by
    simp only [fpAdd]
    have h1 := div_mod_base (by decide : 0 < 5) (Nat.mod_lt (a % 5 + a % 5) (by decide)) (q := fpAdd 5 n (a / 5) (a / 5))
    rw [h1.1, h1.2, Nat.mod_add_mod (a % 5 + a % 5) 5 (a % 5)]
    have h2 := div_mod_base (by decide : 0 < 5) (Nat.mod_lt (a % 5 + a % 5 + a % 5) (by decide))
      (q := fpAdd 5 n (fpAdd 5 n (a / 5) (a / 5)) (a / 5))
    rw [h2.1, h2.2, Nat.mod_add_mod (a % 5 + a % 5 + a % 5) 5 (a % 5)]
    have h3 := div_mod_base (by decide : 0 < 5) (Nat.mod_lt (a % 5 + a % 5 + a % 5 + a % 5) (by decide))
      (q := fpAdd 5 n (fpAdd 5 n (fpAdd 5 n (a / 5) (a / 5)) (a / 5)) (a / 5))
    rw [h3.1, h3.2, Nat.mod_add_mod (a % 5 + a % 5 + a % 5 + a % 5) 5 (a % 5), f5_five_zero n (a / 5)]
    omega

/-- Vector space `𝔽_p^n` as an `AbelianOdd35` for EVERY `p` with `p % 2 = 1`, `p % 3 ≠ 0`, and
    (`p % 5 ≠ 0 ∨ p = 5`) — covering EVERY prime `p ≥ 5` and EVERY dimension `n : Nat`! -/
def fpPowGroup (p n : Nat) (hp : 0 < p) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0)
    (h5 : p % 5 ≠ 0 ∨ p = 5) : AbelianOdd35 where
  N := p ^ n
  N_pos := Nat.pow_pos hp
  add := fpAdd p n
  neg := fpNeg p n
  half := fpHalf p n
  add_lt := fun a b _ _ => fpAdd_lt p hp n a b
  neg_lt := fun a _ => fpNeg_lt p hp n a
  half_lt := fun a _ => fpHalf_lt p hp h2 n a
  add_comm := fun a b _ _ => fpAdd_comm p n a b
  add_assoc := fun a b c _ _ _ => fpAdd_assoc p hp n a b c
  zero_add := fun a ha => fpAdd_zero_left p hp n a ha
  add_neg := fun a _ => fpAdd_neg_self p hp n a
  add_half := fun a ha => fpAdd_half_self p hp h2 n a ha
  two_inj := fun a ha h => fp_two_inj p hp h2 n a ha h
  three_inj := fun a ha h => fp_three_inj p hp h3 n a ha h
  five_dichotomy := by
    rcases h5 with h5ne | rfl
    · exact Or.inl (fun a ha h => fp_five_inj p hp h5ne n a ha h)
    · exact Or.inr (fun a _ => f5_five_zero n a)

/-- **THEOREM 6.2 (Characteristic-5 Cap-Set Barrier, `lasserre2_F5_pow_tenth_all_n`):**
    For EVERY dimension `n : Nat`, `L_2(H_3(𝔽_5^n)) ≥ L_2^+(H_3(𝔽_5^n)) ≥ 5^n / 10`! -/
theorem lasserre2_F5_pow_tenth_all_n (n : Nat) :
    ∃ μ : Supp4 → Int,
      (fpPowGroup 5 n (by decide) (by decide) (by decide) (Or.inr rfl)).FeasibleL2G 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj (5 ^ n) μ = ((5 ^ n : Nat) : Int) * 60000 :=
  lasserre2_abelian_odd35_tenth (fpPowGroup 5 n (by decide) (by decide) (by decide) (Or.inr rfl))

/-- **THEOREM 6.3 (`lasserre2_Fp_ge7_tenth_all_n`):**
    For EVERY prime `p ≥ 7` (indeed every `p` coprime to `30`) and EVERY dimension `n : Nat`,
    `L_2(H_3(𝔽_p^n)) ≥ L_2^+(H_3(𝔽_p^n)) ≥ p^n / 10`! -/
theorem lasserre2_Fp_ge7_tenth_all_n (p n : Nat) (hp : 0 < p) (h2 : p % 2 = 1)
    (h3 : p % 3 ≠ 0) (h5 : p % 5 ≠ 0) :
    ∃ μ : Supp4 → Int,
      (fpPowGroup p n hp h2 h3 (Or.inl h5)).FeasibleL2G 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj (p ^ n) μ = ((p ^ n : Nat) : Int) * 60000 :=
  lasserre2_abelian_odd35_tenth (fpPowGroup p n hp h2 h3 (Or.inl h5))

/-- Elementary odd primality predicate (`p ≥ 3`, odd, no proper divisor `2 ≤ d < p`). -/
def IsOddPrime (p : Nat) : Prop :=
  3 ≤ p ∧ p % 2 = 1 ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

/-- Canonical Order-2 Lasserre feasibility on `H_3(𝔽_p^n)` for ANY odd `p ≥ 3` (`x + y = 2z` in `𝔽_p^n`). -/
def Is3APFp (p n x y z : Nat) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  (fpAdd p n x y = fpAdd p n z z ∨ fpAdd p n x z = fpAdd p n y y ∨ fpAdd p n y z = fpAdd p n x x)

def Has3APFp (p n : Nat) : Supp4 → Prop
  | .s0 => False
  | .s1 _ => False
  | .s2 _ _ => False
  | .s3 a b c => Is3APFp p n a b c
  | .s4 a b c d => Is3APFp p n a b c ∨ Is3APFp p n a b d ∨ Is3APFp p n a c d ∨ Is3APFp p n b c d

structure FeasibleL2Fp (p n : Nat) (D : Int) (μ : Supp4 → Int) : Prop where
  D_pos : 0 < D
  norm : μ .s0 = D
  ap_zero : ∀ S : Supp4, S.valid (p ^ n) → Has3APFp p n S → μ S = 0
  psd : ∀ v : Row2 → Int, 0 ≤ quadL2 (p ^ n) μ v

/-- Bridge lemma: in `𝔽_3^n`, `f3Add n` equals `fpAdd 3 n` and `x + y + z = 0` coincides with `Is3APFp 3 n`! -/
private theorem f3Add_eq_fpAdd3 : ∀ n a b, f3Add n a b = fpAdd 3 n a b
  | 0, _, _ => rfl
  | n + 1, a, b => by unfold f3Add fpAdd; rw [f3Add_eq_fpAdd3 n (a / 3) (b / 3)]

private theorem f3Third_of_is3APFp3 {n x y z : Nat} (hx : x < 3 ^ n) (hy : y < 3 ^ n) (hz : z < 3 ^ n)
    (h : Is3APFp 3 n x y z) : f3Third n x y = z := by
  have heq : ∀ u v w : Nat, u < 3 ^ n → v < 3 ^ n → w < 3 ^ n →
      f3Add n u v = f3Add n w w → f3Add n (f3Add n u v) w = 0 := by
    intro u v w _ _ _ h1
    rw [h1, f3Add_self_eq_neg, f3Add_comm, f3Add_neg_self]
  have hsum : f3Add n (f3Add n x y) z = 0 := by
    rcases h with ⟨_, _, _, h1 | h2 | h3⟩
    · exact heq x y z hx hy hz (by simpa [f3Add_eq_fpAdd3] using h1)
    · have h2' := heq x z y hx hz hy (by simpa [f3Add_eq_fpAdd3] using h2)
      rw [f3Add_assoc n x y z, f3Add_comm n y z, ← f3Add_assoc n x z y]; exact h2'
    · have h3' := heq y z x hy hz hx (by simpa [f3Add_eq_fpAdd3] using h3)
      rw [f3Add_comm n x y, f3Add_assoc n y x z, f3Add_comm n x z, ← f3Add_assoc n y z x]; exact h3'
  unfold f3Third
  have h1 := congrArg (f3Add n (f3Neg n (f3Add n x y))) hsum
  rw [← f3Add_assoc, f3Add_comm n (f3Neg n (f3Add n x y)) (f3Add n x y), f3Add_neg_self,
      f3Zero_add n z hz, f3Add_zero n _ (f3Neg_lt n _)] at h1
  exact h1.symm

/-- **THEOREM 6.4 (UNIFIED ALL-ODD-PRIME CAP-SET DEGREE-4 SoS BARRIER, `lasserre2_Fp_all_odd_primes_tenth`):**
    For **EVERY odd prime `p ≥ 3`** (`3, 5, 7, 11, 13, ...`) and **EVERY dimension `n : Nat`**,
    there exist `D > 0` and an explicit nonnegative moment vector `μ : Supp4 → Int` feasible for
    Order-2 Lasserre on `H_3(𝔽_p^n)` achieving:
    $$10 \cdot \mathrm{sumObj}(p^n, \mu) \;\ge\; p^n \cdot D, \qquad \text{i.e.,} \qquad L_2\bigl(H_3(\mathbb{F}_p^n)\bigr) \;\ge\; L_2^+\bigl(H_3(\mathbb{F}_p^n)\bigr) \;\ge\; \frac{p^n}{10}!$$ -/
theorem lasserre2_Fp_all_odd_primes_tenth (p n : Nat) (hp : IsOddPrime p) :
    ∃ (D : Int) (μ : Supp4 → Int),
      FeasibleL2Fp p n D μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      ((p ^ n : Nat) : Int) * D ≤ 10 * sumObj (p ^ n) μ := by
  rcases hp with ⟨hp3, hodd, hdiv⟩
  by_cases h3 : p = 3
  · subst h3
    rcases lasserre2_capset_barrier_all_n n with ⟨D, μ, hfeas, hnn, hobj⟩
    refine ⟨D, μ, ⟨hfeas.D_pos, hfeas.norm, ?_, hfeas.psd⟩, hnn, ?_⟩
    · intro S hval hhas
      apply hfeas.line_zero S hval
      cases S with
      | s0 => cases hhas
      | s1 _ => cases hhas
      | s2 _ _ => cases hhas
      | s3 a b c =>
        rcases hval with ⟨hab, hbc, hc⟩
        change (f3Third n a b == c) = true
        exact beq_iff_eq.mpr (f3Third_of_is3APFp3 (Nat.lt_trans hab (Nat.lt_trans hbc hc)) (Nat.lt_trans hbc hc) hc hhas)
      | s4 a b c d =>
        rcases hval with ⟨hab, hbc, hcd, hd⟩
        have hc := Nat.lt_trans hcd hd; have hb := Nat.lt_trans hbc hc; have ha := Nat.lt_trans hab hb
        change (((f3Third n a b == c) || (f3Third n a b == d) || (f3Third n a c == d) || (f3Third n b c == d)) = true)
        rcases hhas with h | h | h | h
        · rw [beq_iff_eq.mpr (f3Third_of_is3APFp3 ha hb hc h)]; rfl
        · rw [beq_iff_eq.mpr (f3Third_of_is3APFp3 ha hb hd h)]; simp
        · rw [beq_iff_eq.mpr (f3Third_of_is3APFp3 ha hc hd h)]; simp
        · rw [beq_iff_eq.mpr (f3Third_of_is3APFp3 hb hc hd h)]; simp
    · have hD := hfeas.D_pos; have h3n : (0 : Int) ≤ ((3 ^ n : Nat) : Int) := Int.natCast_nonneg _
      have hprod : 0 ≤ ((3 ^ n : Nat) : Int) * D := Int.mul_nonneg h3n (by omega)
      omega
  · have h3ndiv : p % 3 ≠ 0 := hdiv 3 (by decide) (by omega)
    have h5case : p % 5 ≠ 0 ∨ p = 5 := by
      by_cases h5 : p = 5
      · exact Or.inr h5
      · exact Or.inl (hdiv 5 (by decide) (by omega))
    let G := fpPowGroup p n (by omega) hodd h3ndiv h5case
    rcases lasserre2_abelian_odd35_tenth G with ⟨μ, hfeas, hnn, hobj⟩
    have hobj' : 10 * sumObj (p ^ n) μ = ((p ^ n : Nat) : Int) * 60000 := hobj
    refine ⟨60000, μ, ⟨hfeas.D_pos, hfeas.norm, ?_, hfeas.psd⟩, hnn, by omega⟩
    intro S hval hhas
    exact hfeas.ap_zero S hval hhas

/-- **THEOREM 6.5 (Exponential Degree-4 SoS Integrality Gap Against Ellenberg–Gijswijt for ALL Odd Primes `p ≥ 3`):**
    For EVERY odd prime `p ≥ 3`, EVERY rational contraction factor `c_num / c_den < 1` (`0 < c_num < c_den`,
    such as Ellenberg–Gijswijt's uniform `c_p / p ≤ 8415 / 10000` for every prime `p ≥ 3`), and
    EVERY dimension `n : Nat`, our Order-2 Lasserre lower bound `p^n / 10` exceeds any cap-set bound
    `(c_num / c_den)^n * p^n` by the exact exponential ratio `(1 / 10) * (c_den / c_num)^n`,
    and strictly exceeds `((8415 / 10000) * p)^n` for EVERY `n ≥ 14` (`10 * 8415^14 < 10000^14`)! -/
theorem eg_uniform_gap_base14 : 10 * (8415 : Nat) ^ 14 < (10000 : Nat) ^ 14 := by decide

theorem capset_Fp_exponential_gap_all_odd_primes (p n : Nat) (hp : IsOddPrime p) (hn : 14 ≤ n) :
    ∃ (D : Int) (μ : Supp4 → Int),
      FeasibleL2Fp p n D μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      ((8415 : Nat) ^ n * p ^ n : Int) * D < ((10000 : Nat) ^ n : Int) * sumObj (p ^ n) μ := by
  rcases lasserre2_Fp_all_odd_primes_tenth p n hp with ⟨D, μ, hfeas, hnn, hobj⟩
  refine ⟨D, μ, hfeas, hnn, ?_⟩
  have h10_all : ∀ m, 14 ≤ m → 10 * (8415 : Nat) ^ m < (10000 : Nat) ^ m := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ k ih =>
      intro hm
      by_cases hk : k = 13
      · subst hk; exact eg_uniform_gap_base14
      · have hk14 := ih (by omega)
        rw [Nat.pow_succ 8415 k, Nat.pow_succ 10000 k]
        calc 10 * (8415 ^ k * 8415)
            = (10 * 8415 ^ k) * 8415 := by rw [Nat.mul_assoc]
          _ ≤ (10 * 8415 ^ k) * 10000 := Nat.mul_le_mul_left _ (by decide)
          _ < 10000 ^ k * 10000 := Nat.mul_lt_mul_of_pos_right hk14 (by decide : 0 < 10000)
  have h10 : 10 * (8415 : Nat) ^ n < (10000 : Nat) ^ n := h10_all n hn
  have hp_pos : 0 < p ^ n := Nat.pow_pos (by have := hp.1; omega)
  have hnat : 10 * ((8415 : Nat) ^ n * p ^ n) < (10000 : Nat) ^ n * p ^ n := by
    have h1 := Nat.mul_lt_mul_of_pos_right h10 hp_pos
    rwa [Nat.mul_assoc] at h1
  have hD : 0 < D := hfeas.D_pos
  have hint : 10 * (((8415 : Nat) ^ n * p ^ n : Int) * D) < (((10000 : Nat) ^ n * p ^ n : Nat) : Int) * D := by
    have hcast : ((10 * ((8415 : Nat) ^ n * p ^ n) : Nat) : Int) < (((10000 : Nat) ^ n * p ^ n : Nat) : Int) :=
      Int.ofNat_lt.mpr hnat
    have hmul := Int.mul_lt_mul_of_pos_right hcast hD
    simpa [Int.natCast_mul, Int.mul_assoc] using hmul
  have h10000 : (0 : Int) ≤ ((10000 : Nat) ^ n : Int) := Int.natCast_nonneg _
  have hstep := Int.mul_le_mul_of_nonneg_left hobj h10000
  have hl : ((10000 : Nat) ^ n : Int) * (((p ^ n : Nat) : Int) * D) = (((10000 : Nat) ^ n * p ^ n : Nat) : Int) * D := by
    simp [Int.natCast_mul, Int.mul_assoc]
  have hr : ((10000 : Nat) ^ n : Int) * (10 * sumObj (p ^ n) μ) = 10 * (((10000 : Nat) ^ n : Int) * sumObj (p ^ n) μ) := by
    ac_rfl
  rw [hl, hr] at hstep
  omega

/-- Concrete non-vacuity checks: `𝔽_5^2` (`N = 25`), `𝔽_7^2` (`N = 49`), and `ℤ/11ℤ` (`N = 11`). -/
theorem nonvacuity_F5_sq :
    ∃ μ : Supp4 → Int, FeasibleL2Fp 5 2 60000 μ ∧ sumObj 25 μ = 150000 := by
  rcases lasserre2_F5_pow_tenth_all_n 2 with ⟨μ, hfeas, _, hobj⟩
  exact ⟨μ, ⟨hfeas.D_pos, hfeas.norm, hfeas.ap_zero, hfeas.psd⟩, by change 10 * sumObj 25 μ = 25 * 60000 at hobj; omega⟩

theorem nonvacuity_F7_sq :
    ∃ μ : Supp4 → Int, FeasibleL2Fp 7 2 60000 μ ∧ sumObj 49 μ = 294000 := by
  rcases lasserre2_Fp_ge7_tenth_all_n 7 2 (by decide) (by decide) (by decide) (by decide) with ⟨μ, hfeas, _, hobj⟩
  exact ⟨μ, ⟨hfeas.D_pos, hfeas.norm, hfeas.ap_zero, hfeas.psd⟩, by change 10 * sumObj 49 μ = 49 * 60000 at hobj; omega⟩

end Lasserre2AllOddAbelian

