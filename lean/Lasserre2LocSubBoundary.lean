-- SPDX-License-Identifier: Apache-2.0
import Lasserre2CapSetBarrier
import Lasserre2Sharp10

/-!
# Sub-Boundary Full Localizing Order-2 Lasserre Barriers Below `k = 2t`:
  Zero-Gap Cap-Set `L_2^{loc+}(H_3(F_3^n)) ≥ 3^{n-1}` and Sharp Interval `L_2^{loc+}(H_3(N)) ≥ N/10`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

Resolves the Order-2 half of Open Problem `TL26F2` (Paper 12): crossing below the universal
Krawtchouk–Lasserre boundary `k = 2t` (`t = 2, k = 3 < 4`) with BOTH the full Order-2 moment
matrix `M_2(μ) ⪰ 0` AND **all** Order-1 hyperedge localizing matrices
`M_1((2 - x_a - x_b - x_c) · μ) ⪰ 0` simultaneously PSD, with **zero density loss** relative
to the unlocalized moment-only bounds:

1. **Theorem 1A (`lasserre2_loc_capset_all_n`):**
   For EVERY `n : Nat`, `Lasserre2CapSetBarrier.muCap n` (`D = 162`) satisfies BOTH
   `FeasibleL2F3 n 162 (muCap n)` AND every affine-line Order-1 localizing matrix
   `M_1((2 - x_a - x_b - x_c) · muCap n) ⪰ 0` via an **exact zero-residual 5-term algebraic
   Sum-of-Squares identity** (`quadLoc1F3_muCap_exact_sos`):
   ```
     2 · vᵀ M_1((2 - x_a - x_b - x_c) · μ_cap) v
       = 4 · (9 v_∅ + v_a + v_b + v_c + 3 ∑_{u ∉ e} v_u)²
       + 24 · (v_a² + v_b² + v_c²)
       + 4 · ((v_a - v_b)² + (v_a - v_c)² + (v_b - v_c)²)
       + 36 · ∑_{u ∉ e} v_u²
       + 6 · ∑_{x ∈ e} ∑_{u ∉ e} (v_u + v_{-(x+u)})².
   ```
   Yields `L_2^{loc+}(H_3(F_3^n)) ≥ 3^{n-1}` for every `n ≥ 1` and exponential integrality gap
   `(1/3) · (3000/2756)^n` against Ellenberg–Gijswijt (`n ≥ 14`).

2. **Theorem 1B (`lasserre2_loc_interval_all_N`):**
   For EVERY `N : Nat`, `Lasserre2Sharp10.mu10` (`D = 60,000`) satisfies BOTH
   `FeasibleL2 N 60000 mu10` AND every integer 3-AP Order-1 localizing matrix
   `M_1((2 - x_a - x_b - x_c) · mu10) ⪰ 0` via exact rank-1 subtraction + integer Gershgorin
   domination (`129,600 ≥ 19,600` on `x ∈ e` and `260,100 ≥ 25,500` on `u ∉ e`), proving
   `L_2^{loc+}(H_3(N)) ≥ N / 10` for all `N : Nat`.

3. **Soundness & Sharpness Controls:**
   - `indicator_feasibleL2LocF3` and `indicator_feasibleL2LocH3`: every true cap set / 3-AP-free
     subset is feasible for the full localizing relaxation.
   - `loc1_sharpness_violated_above_two_thirds`: any Bernoulli pseudo-distribution with density
     `p / q > 2 / 3` violates Order-1 localizing PSD on a single 3-AP `{0, 1, 2}` (witness `v_∅ = 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2LocSubBoundary

open Lasserre2Cert Lasserre2CapSetBarrier Lasserre2Sharp10

/-! ## Section 1. Common Order-1 Localizing Quadratic Form & Algebraic Helpers -/

/-- Exact Order-1 localizing moment `ν_e(S) = 2 μ(S) - μ(S ∪ {a}) - μ(S ∪ {b}) - μ(S ∪ {c})`
    on a degree-≤2 support `S : Supp4`. -/
def locMoment3 (a b c : Nat) (μ : Supp4 → Int) (S : Supp4) : Int :=
  2 * μ S - μ (Supp4.insert a S) - μ (Supp4.insert b S) - μ (Supp4.insert c S)

/-- Sorted union of two singleton vertices `u, w` as a `Supp4`. -/
def suppPair (u w : Nat) : Supp4 :=
  if u < w then .s2 u w
  else if u = w then .s1 u
  else .s2 w u

/-- Exact Order-1 localizing quadratic form `vᵀ M_1((2 - x_a - x_b - x_c) · μ) v`
    parameterized by `(v0 : Int, v : Nat → Int)` over `[0, N)`. -/
def quadLoc1 (N a b c : Nat) (μ : Supp4 → Int) (v0 : Int) (v : Nat → Int) : Int :=
  v0 * v0 * locMoment3 a b c μ .s0
  + 2 * v0 * sumRange N (fun u => v u * locMoment3 a b c μ (.s1 u))
  + sumRange N (fun u => sumRange N (fun w => v u * v w * locMoment3 a b c μ (suppPair u w)))

private theorem sq_nn (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h1 := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul_neg] at h1; exact h1

private theorem two_mul_le_sq_add_sq (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h := sq_nn (x - y)
  have hc : y * x = x * y := Int.mul_comm y x
  have h1 : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hc]; omega
  omega

private theorem neg_two_mul_le_sq_add_sq (x y : Int) : -(2 * (x * y)) ≤ x * x + y * y := by
  have h := sq_nn (x + y)
  have hc : y * x = x * y := Int.mul_comm y x
  have h1 : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, hc]; omega
  omega

private theorem sumRange_sub (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i - g i) = sumRange N f - sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

private theorem sumRange_single_val {N k : Nat} (hk : k < N) (val : Int) :
    sumRange N (fun i => if i = k then val else 0) = val := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [sumRange_succ]
    by_cases hkn : k = n
    · subst hkn
      have h0 : sumRange k (fun i => if i = k then val else 0) = 0 :=
        sumRange_eq_zero (fun i hi => by rw [ite_eq_right (by omega)])
      rw [h0, ite_eq_left rfl, Int.zero_add]
    · rw [ite_eq_right (by omega), Int.add_zero]
      exact ih (by omega)

private theorem sumRange_split_three {N a b c : Nat}
    (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Int) :
    sumRange N f = f a + f b + f c +
      sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else f u) := by
  have hpt : ∀ u, u < N →
      f u = (if u = a then f a else 0) + (if u = b then f b else 0) + (if u = c then f c else 0)
            + (if u = a ∨ u = b ∨ u = c then 0 else f u) := by
    intro u _
    by_cases hua : u = a
    · subst hua; simp [hab, hac]
    · by_cases hub : u = b
      · subst hub; simp [hua, hbc]
      · by_cases huc : u = c
        · subst huc; simp [hua, hub]
        · simp [hua, hub, huc]
  rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_single_val ha, sumRange_single_val hb, sumRange_single_val hc]

private theorem sq3_expand (x y z : Int) :
    (x + y + z) * (x + y + z) =
      x * x + y * y + z * z + 2 * (x * y) + 2 * (x * z) + 2 * (y * z) := by
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have c1 : y * x = x * y := Int.mul_comm _ _
  have c2 : z * x = x * z := Int.mul_comm _ _
  have c3 : z * y = y * z := Int.mul_comm _ _
  omega

private theorem mul_const_pair (a b x y : Int) :
    (a * x) * (b * y) = (a * b) * (x * y) := by ac_rfl

private theorem sumRange_mul_sumRange (N : Nat) (f g : Nat → Int) :
    sumRange N f * sumRange N g = sumRange N (fun u => sumRange N (fun w => f u * g w)) := by
  rw [← sumRange_mul_right]
  apply sumRange_congr; intro u _
  rw [← sumRange_mul_left]

/-! ## Section 2. Theorem 1A — Zero-Gap Full Localizing Order-2 Lasserre on `H_3(F_3^n)` -/

/-- Exact integer-scaled **Full Localizing** Order-2 Lasserre feasibility on `H_3(F_3^n)`:
    requires `FeasibleL2F3 n D μ` AND every affine-line Order-1 localizing matrix
    `M_1((2 - x_a - x_b - x_c) · μ) ⪰ 0`. -/
structure FeasibleL2LocF3 (n : Nat) (D : Int) (μ : Supp4 → Int) : Prop where
  base : FeasibleL2F3 n D μ
  loc_psd : ∀ a b c : Nat, a < 3 ^ n → b < 3 ^ n → c < 3 ^ n →
    a < b → b < c → f3Third n a b = c →
    ∀ (v0 : Int) (v : Nat → Int), 0 ≤ quadLoc1 (3 ^ n) a b c μ v0 v

/-- Indicator moment of a subset `A : Nat → Bool` on `Supp4`. -/
def indMoment (A : Nat → Bool) (S : Supp4) : Int :=
  if S.allSat A then 1 else 0

private theorem b2i_and (x y : Bool) :
    (if (x && y) = true then (1 : Int) else 0) =
      (if x = true then 1 else 0) * (if y = true then 1 else 0) := by
  cases x <;> cases y <;> rfl

private theorem indMoment_insert (A : Nat → Bool) (x : Nat) (S : Supp4)
    (hnot4 : ∀ a b c d, S ≠ .s4 a b c d) :
    indMoment A (Supp4.insert x S) = (if A x = true then 1 else 0) * indMoment A S := by
  unfold indMoment
  rw [Supp4.insert_allSat A x S hnot4, b2i_and]

private theorem suppPair_not4 (u w : Nat) : ∀ a b c d, suppPair u w ≠ .s4 a b c d := by
  intro a b c d
  unfold suppPair
  split
  · exact Supp4.noConfusion
  · split <;> exact Supp4.noConfusion

private theorem indMoment_suppPair (A : Nat → Bool) (u w : Nat) :
    indMoment A (suppPair u w) = (if A u = true then 1 else 0) * (if A w = true then 1 else 0) := by
  unfold suppPair indMoment
  by_cases h1 : u < w
  · simp only [h1, ↓reduceIte, Supp4.allSat]; rw [b2i_and]
  · by_cases h2 : u = w
    · subst h2; simp only [h1, ↓reduceIte, Supp4.allSat]
      by_cases hAu : A u = true <;> simp [hAu]
    · simp only [h1, h2, ↓reduceIte, Supp4.allSat]; rw [b2i_and, Int.mul_comm]

private theorem indMoment_locMoment3 (A : Nat → Bool) (a b c : Nat) (S : Supp4)
    (hnot4 : ∀ p q r s, S ≠ .s4 p q r s) :
    locMoment3 a b c (indMoment A) S =
      (2 - (if A a = true then 1 else 0) - (if A b = true then 1 else 0) - (if A c = true then 1 else 0)) *
      indMoment A S := by
  unfold locMoment3
  rw [indMoment_insert A a S hnot4, indMoment_insert A b S hnot4, indMoment_insert A c S hnot4,
      Int.sub_mul, Int.sub_mul, Int.sub_mul]

/-- **Soundness of Order-1 Localizing Matrix for ANY Subset Avoiding Triple `(a, b, c)`:**
    If at most 2 of `{a, b, c}` lie in `A`, then `vᵀ M_1((2 - x_a - x_b - x_c) · μ_A) v ≥ 0`. -/
theorem indicator_quadLoc1_nonneg (N a b c : Nat) (A : Nat → Bool)
    (hno : ¬ (A a = true ∧ A b = true ∧ A c = true))
    (v0 : Int) (v : Nat → Int) :
    0 ≤ quadLoc1 N a b c (indMoment A) v0 v := by
  let coeff : Int := 2 - (if A a = true then 1 else 0) - (if A b = true then 1 else 0) - (if A c = true then 1 else 0)
  have hcoeff : 0 ≤ coeff := by
    dsimp only [coeff]
    by_cases ha : A a = true <;> by_cases hb : A b = true <;> by_cases hc : A c = true
    · exact False.elim (hno ⟨ha, hb, hc⟩)
    all_goals simp [ha, hb, hc]
  let T : Int := sumRange N (fun u => if A u = true then v u else 0)
  let Sval : Int := v0 + T
  have hfact : quadLoc1 N a b c (indMoment A) v0 v = coeff * (Sval * Sval) := by
    unfold quadLoc1
    have h0 : locMoment3 a b c (indMoment A) .s0 = coeff := by
      rw [indMoment_locMoment3 A a b c .s0 (fun _ _ _ _ => Supp4.noConfusion)]
      simp [indMoment, Supp4.allSat, coeff]
    have h1 : sumRange N (fun u => v u * locMoment3 a b c (indMoment A) (.s1 u)) =
        coeff * T := by
      dsimp only [T]
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro u _
      rw [indMoment_locMoment3 A a b c (.s1 u) (fun _ _ _ _ => Supp4.noConfusion)]
      simp only [indMoment, Supp4.allSat]
      by_cases hAu : A u = true
      · simp only [hAu, ↓reduceIte, Int.mul_one]; exact Int.mul_comm _ _
      · simp [hAu]
    have h2 : sumRange N (fun u => sumRange N (fun w => v u * v w * locMoment3 a b c (indMoment A) (suppPair u w))) =
        coeff * (T * T) := by
      dsimp only [T]
      rw [sumRange_mul_sumRange, ← sumRange_mul_left]
      apply sumRange_congr; intro u _
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro w _
      rw [indMoment_locMoment3 A a b c (suppPair u w) (suppPair_not4 u w), indMoment_suppPair]
      by_cases hAu : A u = true <;> by_cases hAw : A w = true <;> simp [hAu, hAw, coeff] <;> ac_rfl
    rw [h0, h1, h2]
    dsimp only [Sval]
    have hsq : (v0 + T) * (v0 + T) = v0 * v0 + 2 * (v0 * T) + T * T := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm T v0]; omega
    rw [hsq, Int.mul_add, Int.mul_add]
    have e1 : coeff * (v0 * v0) = v0 * v0 * coeff := Int.mul_comm _ _
    have e2 : coeff * (2 * (v0 * T)) = 2 * v0 * (coeff * T) := by ac_rfl
    rw [e1, e2]
  rw [hfact]
  exact Int.mul_nonneg hcoeff (sq_nn Sval)

/-- General rank-1 PSDness of `M_2(indMoment A)` for ANY Boolean subset `A : Nat → Bool`! -/
private theorem indicator_quadL2_nonneg (N : Nat) (A : Nat → Bool) (v : Row2 → Int) :
    0 ≤ quadL2 N (indMoment A) v := by
  have hsq : quadL2 N (indMoment A) v =
      sumRows N (fun I => (if I.allSat A = true then 1 else 0) * v I) *
      sumRows N (fun J => (if J.allSat A = true then 1 else 0) * v J) := by
    unfold quadL2
    rw [← sumRows_mul_sumRows]
    apply sumRows_congr; intro I _
    apply sumRows_congr; intro J _
    unfold indMoment
    rw [unionRow2_allSat A I J, b2i_and]
    ac_rfl
  rw [hsq]; exact sq_nn _

/-- **Soundness of `FeasibleL2LocF3`:** Every cap set `A ⊆ F_3^n` induces a feasible
    `FeasibleL2LocF3 n 1 (indMoment A)` point whose objective equals `|A|`. -/
theorem indicator_feasibleL2LocF3 (n : Nat) (A : Nat → Bool)
    (hcap : ∀ a b c, a < b → b < c → c < 3 ^ n → f3Third n a b = c →
      ¬ (A a = true ∧ A b = true ∧ A c = true)) :
    FeasibleL2LocF3 n 1 (indMoment A) where
  base := {
    D_pos := by omega
    norm := rfl
    line_zero := by
      intro S hval hln
      cases S with
      | s0 | s1 _ | s2 _ _ => simp [hasLineF3] at hln
      | s3 a b c =>
        simp only [hasLineF3, beq_iff_eq] at hln
        rcases hval with ⟨hab, hbc, hc⟩
        have hno := hcap a b c hab hbc hc hln
        simp only [indMoment, Supp4.allSat]
        by_cases ha : A a = true <;> by_cases hb : A b = true <;> by_cases hc' : A c = true
        · exact False.elim (hno ⟨ha, hb, hc'⟩)
        all_goals simp [ha, hb, hc']
      | s4 a b c d =>
        simp only [hasLineF3, Bool.or_eq_true, beq_iff_eq] at hln
        rcases hval with ⟨hab, hbc, hcd, hd⟩
        simp only [indMoment, Supp4.allSat]
        by_cases ha : A a = true <;> by_cases hb : A b = true <;>
        by_cases hc' : A c = true <;> by_cases hd' : A d = true
        · rcases hln with ((h1 | h2) | h3) | h4
          · exact False.elim (hcap a b c hab hbc (by omega) h1 ⟨ha, hb, hc'⟩)
          · exact False.elim (hcap a b d hab (by omega) hd h2 ⟨ha, hb, hd'⟩)
          · exact False.elim (hcap a c d (by omega) hcd hd h3 ⟨ha, hc', hd'⟩)
          · exact False.elim (hcap b c d hbc hcd hd h4 ⟨hb, hc', hd'⟩)
        all_goals simp [ha, hb, hc', hd']
    psd := indicator_quadL2_nonneg (3 ^ n) A
  }
  loc_psd := by
    intro a b c ha hb hc hab hbc hline v0 v
    exact indicator_quadLoc1_nonneg (3 ^ n) a b c A (hcap a b c hab hbc hc hline) v0 v

/-! ### Exact `F_3^n` Line-Complement Involution & Pointwise `locMoment3` Evaluation -/

private theorem f3Third_invol {n x u : Nat} (hx : x < 3 ^ n) (hu : u < 3 ^ n) :
    f3Third n x (f3Third n x u) = u :=
  (f3Third_rot1 hx hu (f3Third_lt n x u)).mp rfl

private theorem f3Third_not_mem_line {n a b c x u : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hline : f3Third n a b = c)
    (hx : x = a ∨ x = b ∨ x = c)
    (hu : u < 3 ^ n) (hu_ne : ¬ (u = a ∨ u = b ∨ u = c)) :
    ¬ (f3Third n x u = a ∨ f3Third n x u = b ∨ f3Third n x u = c) := by
  intro hmem
  have hca : f3Third n b c = a := (f3Third_rot2 ha hb hc).mp hline
  have hab' : f3Third n a c = b := (f3Third_rot1 ha hb hc).mp hline
  rcases hx with rfl | rfl | rfl
  · rcases hmem with h1 | h2 | h3
    · exact f3Third_ne_left ha hu (fun he => hu_ne (Or.inl he.symm)) h1
    · have : u = c := by rw [← hline, ← h2, f3Third_invol ha hu]
      exact hu_ne (Or.inr (Or.inr this))
    · have : u = b := by rw [← hab', ← h3, f3Third_invol ha hu]
      exact hu_ne (Or.inr (Or.inl this))
  · rcases hmem with h1 | h2 | h3
    · have : u = c := by rw [← hline, f3Third_comm, ← h1, f3Third_invol hb hu]
      exact hu_ne (Or.inr (Or.inr this))
    · exact f3Third_ne_left hb hu (fun he => hu_ne (Or.inr (Or.inl he.symm))) h2
    · have : u = a := by rw [← hca, ← h3, f3Third_invol hb hu]
      exact hu_ne (Or.inl this)
  · rcases hmem with h1 | h2 | h3
    · have : u = b := by rw [← hab', f3Third_comm, ← h1, f3Third_invol hc hu]
      exact hu_ne (Or.inr (Or.inl this))
    · have : u = a := by rw [← hca, f3Third_comm, ← h2, f3Third_invol hc hu]
      exact hu_ne (Or.inl this)
    · exact f3Third_ne_left hc hu (fun he => hu_ne (Or.inr (Or.inr he.symm))) h3

private theorem muCap_insert_s1 (n x u : Nat) :
    muCap n (Supp4.insert x (.s1 u)) = if x = u then 54 else 18 := by
  simp only [Supp4.insert]
  by_cases h1 : x < u
  · simp [h1, show x ≠ u by omega, muCap]
  · by_cases h2 : x = u
    · simp [h2, muCap]
    · simp [h1, h2, muCap]

private theorem muCap_s3_eq (n x y z : Nat) :
    muCap n (.s3 x y z) = if f3Third n x y = z then 0 else 6 := by
  simp only [muCap, beq_iff_eq]

private theorem muCap_insert_s2 (n x u w : Nat)
    (hx : x < 3 ^ n) (hu : u < 3 ^ n) (hw : w < 3 ^ n) (_huw : u < w) :
    muCap n (Supp4.insert x (.s2 u w)) =
      if x = u ∨ x = w then 18
      else if f3Third n u w = x then 0 else 6 := by
  simp only [Supp4.insert]
  by_cases h1 : x < u
  · rw [ite_eq_left h1, ite_eq_right (by omega), muCap_s3_eq]
    have hiff : f3Third n x u = w ↔ f3Third n u w = x := f3Third_rot2 hx hu hw
    by_cases h : f3Third n u w = x
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  · rw [ite_eq_right h1]
    by_cases h2 : x = u
    · rw [ite_eq_left h2, ite_eq_left (Or.inl h2)]; rfl
    · rw [ite_eq_right h2]
      by_cases h3 : x < w
      · rw [ite_eq_left h3, ite_eq_right (by omega), muCap_s3_eq]
        have hiff : f3Third n u x = w ↔ f3Third n u w = x := f3Third_rot1 hu hx hw
        by_cases h : f3Third n u w = x
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
      · rw [ite_eq_right h3]
        by_cases h4 : x = w
        · rw [ite_eq_left h4, ite_eq_left (Or.inr h4)]; rfl
        · rw [ite_eq_right h4, ite_eq_right (by omega), muCap_s3_eq]

private theorem locMoment3_muCap_s0 (n a b c : Nat) :
    locMoment3 a b c (muCap n) .s0 = 162 := rfl

private theorem locMoment3_muCap_s1 {n a b c u : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    locMoment3 a b c (muCap n) (.s1 u) = if u = a ∨ u = b ∨ u = c then 18 else 54 := by
  unfold locMoment3
  rw [muCap_insert_s1, muCap_insert_s1, muCap_insert_s1]
  have hm : muCap n (.s1 u) = 54 := rfl
  rw [hm]
  by_cases hua : u = a
  · subst hua; simp [hab.symm, hac.symm]
  · by_cases hub : u = b
    · subst hub; simp [hua, Ne.symm hua, hbc.symm]
    · by_cases huc : u = c
      · subst huc; simp [hua, hub, Ne.symm hua, Ne.symm hub]
      · simp [hua, hub, huc, Ne.symm hua, Ne.symm hub, Ne.symm huc]

private theorem locMoment3_muCap_pair {n a b c u w : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hline : f3Third n a b = c)
    (hu : u < 3 ^ n) (hw : w < 3 ^ n) :
    locMoment3 a b c (muCap n) (suppPair u w) =
      if u = w then (if u = a ∨ u = b ∨ u = c then 18 else 54)
      else if (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c) then 0
      else if (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c) then 6
      else 18 + 6 * bInt (f3Third n a u = w ∨ f3Third n b u = w ∨ f3Third n c u = w) := by
  by_cases huw : u = w
  · subst huw
    have hsp : suppPair u u = .s1 u := by simp [suppPair]
    rw [hsp, ite_eq_left rfl, locMoment3_muCap_s1 hab hac hbc]
  · rw [ite_eq_right huw]
    have hord : ∀ p q : Nat, p < 3 ^ n → q < 3 ^ n → p < q →
        locMoment3 a b c (muCap n) (.s2 p q) =
          if (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) then 0
          else if (p = a ∨ p = b ∨ p = c) ∨ (q = a ∨ q = b ∨ q = c) then 6
          else 18 + 6 * bInt (f3Third n a p = q ∨ f3Third n b p = q ∨ f3Third n c p = q) := by
      intro p q hp hq hpq
      have hca : f3Third n b c = a := (f3Third_rot2 ha hb hc).mp hline
      have hab' : f3Third n a c = b := (f3Third_rot1 ha hb hc).mp hline
      have hne_pq : p ≠ q := by omega
      by_cases hp_in : p = a ∨ p = b ∨ p = c
      · by_cases hq_in : q = a ∨ q = b ∨ q = c
        · rw [ite_eq_left ⟨hp_in, hq_in⟩]
          unfold locMoment3
          rw [muCap_insert_s2 n a p q ha hp hq hpq,
              muCap_insert_s2 n b p q hb hp hq hpq,
              muCap_insert_s2 n c p q hc hp hq hpq]
          have hm2 : muCap n (.s2 p q) = 18 := rfl
          rw [hm2]
          rcases hp_in with rfl | rfl | rfl
          · rcases hq_in with rfl | rfl | rfl
            · omega
            · rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl),
                  ite_eq_right (show ¬ (c = p ∨ c = q) by omega),
                  ite_eq_left hline]; omega
            · rw [ite_eq_left (Or.inl rfl),
                  ite_eq_right (show ¬ (b = p ∨ b = q) by omega),
                  ite_eq_left (Or.inr rfl),
                  ite_eq_left hab']; omega
          · rcases hq_in with rfl | rfl | rfl
            · rw [ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl),
                  ite_eq_right (show ¬ (c = p ∨ c = q) by omega),
                  ite_eq_left (show f3Third n p q = c by rw [f3Third_comm]; exact hline)]; omega
            · omega
            · rw [ite_eq_right (show ¬ (a = p ∨ a = q) by omega),
                  ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl),
                  ite_eq_left hca]; omega
          · rcases hq_in with rfl | rfl | rfl
            · rw [ite_eq_left (Or.inr rfl),
                  ite_eq_right (show ¬ (b = p ∨ b = q) by omega),
                  ite_eq_left (Or.inl rfl),
                  ite_eq_left (show f3Third n p q = b by rw [f3Third_comm]; exact hab')]; omega
            · rw [ite_eq_right (show ¬ (a = p ∨ a = q) by omega),
                  ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl),
                  ite_eq_left (show f3Third n p q = a by rw [f3Third_comm]; exact hca)]; omega
            · omega
        · rw [ite_eq_right (fun h => hq_in h.2), ite_eq_left (Or.inl hp_in)]
          unfold locMoment3
          rw [muCap_insert_s2 n a p q ha hp hq hpq,
              muCap_insert_s2 n b p q hb hp hq hpq,
              muCap_insert_s2 n c p q hc hp hq hpq]
          have hm2 : muCap n (.s2 p q) = 18 := rfl
          rw [hm2]
          have hnot := f3Third_not_mem_line ha hb hc hline hp_in hq hq_in
          have hqne : q ≠ a ∧ q ≠ b ∧ q ≠ c := ⟨fun h => hq_in (Or.inl h), fun h => hq_in (Or.inr (Or.inl h)), fun h => hq_in (Or.inr (Or.inr h))⟩
          rcases hp_in with rfl | rfl | rfl
          · have hbne : f3Third n p q ≠ b := fun h => hnot (Or.inr (Or.inl h))
            have hcne : f3Third n p q ≠ c := fun h => hnot (Or.inr (Or.inr h))
            rw [ite_eq_left (Or.inl rfl),
                ite_eq_right (show ¬ (b = p ∨ b = q) from fun h => Or.elim h (fun h => hab h.symm) (fun h => hqne.2.1 h.symm)),
                ite_eq_right (show ¬ (c = p ∨ c = q) from fun h => Or.elim h (fun h => hac h.symm) (fun h => hqne.2.2 h.symm)),
                ite_eq_right hbne, ite_eq_right hcne]; omega
          · have hane : f3Third n p q ≠ a := fun h => hnot (Or.inl h)
            have hcne : f3Third n p q ≠ c := fun h => hnot (Or.inr (Or.inr h))
            rw [ite_eq_right (show ¬ (a = p ∨ a = q) from fun h => Or.elim h (fun h => hab h) (fun h => hqne.1 h.symm)),
                ite_eq_left (Or.inl rfl),
                ite_eq_right (show ¬ (c = p ∨ c = q) from fun h => Or.elim h (fun h => hbc h.symm) (fun h => hqne.2.2 h.symm)),
                ite_eq_right hane, ite_eq_right hcne]; omega
          · have hane : f3Third n p q ≠ a := fun h => hnot (Or.inl h)
            have hbne : f3Third n p q ≠ b := fun h => hnot (Or.inr (Or.inl h))
            rw [ite_eq_right (show ¬ (a = p ∨ a = q) from fun h => Or.elim h (fun h => hac h) (fun h => hqne.1 h.symm)),
                ite_eq_right (show ¬ (b = p ∨ b = q) from fun h => Or.elim h (fun h => hbc h) (fun h => hqne.2.1 h.symm)),
                ite_eq_left (Or.inl rfl),
                ite_eq_right hane, ite_eq_right hbne]; omega
      · by_cases hq_in : q = a ∨ q = b ∨ q = c
        · rw [ite_eq_right (fun h => hp_in h.1), ite_eq_left (Or.inr hq_in)]
          unfold locMoment3
          rw [muCap_insert_s2 n a p q ha hp hq hpq,
              muCap_insert_s2 n b p q hb hp hq hpq,
              muCap_insert_s2 n c p q hc hp hq hpq]
          have hm2 : muCap n (.s2 p q) = 18 := rfl
          rw [hm2]
          have hnot := f3Third_not_mem_line ha hb hc hline hq_in hp hp_in
          have hpne : p ≠ a ∧ p ≠ b ∧ p ≠ c := ⟨fun h => hp_in (Or.inl h), fun h => hp_in (Or.inr (Or.inl h)), fun h => hp_in (Or.inr (Or.inr h))⟩
          rcases hq_in with rfl | rfl | rfl
          · have hbne : f3Third n p q ≠ b := fun h => hnot (Or.inr (Or.inl (by rwa [f3Third_comm])))
            have hcne : f3Third n p q ≠ c := fun h => hnot (Or.inr (Or.inr (by rwa [f3Third_comm])))
            rw [ite_eq_left (Or.inr rfl),
                ite_eq_right (show ¬ (b = p ∨ b = q) from fun h => Or.elim h (fun h => hpne.2.1 h.symm) (fun h => hab h.symm)),
                ite_eq_right (show ¬ (c = p ∨ c = q) from fun h => Or.elim h (fun h => hpne.2.2 h.symm) (fun h => hac h.symm)),
                ite_eq_right hbne, ite_eq_right hcne]; omega
          · have hane : f3Third n p q ≠ a := fun h => hnot (Or.inl (by rwa [f3Third_comm]))
            have hcne : f3Third n p q ≠ c := fun h => hnot (Or.inr (Or.inr (by rwa [f3Third_comm])))
            rw [ite_eq_right (show ¬ (a = p ∨ a = q) from fun h => Or.elim h (fun h => hpne.1 h.symm) (fun h => hab h)),
                ite_eq_left (Or.inr rfl),
                ite_eq_right (show ¬ (c = p ∨ c = q) from fun h => Or.elim h (fun h => hpne.2.2 h.symm) (fun h => hbc h.symm)),
                ite_eq_right hane, ite_eq_right hcne]; omega
          · have hane : f3Third n p q ≠ a := fun h => hnot (Or.inl (by rwa [f3Third_comm]))
            have hbne : f3Third n p q ≠ b := fun h => hnot (Or.inr (Or.inl (by rwa [f3Third_comm])))
            rw [ite_eq_right (show ¬ (a = p ∨ a = q) from fun h => Or.elim h (fun h => hpne.1 h.symm) (fun h => hac h)),
                ite_eq_right (show ¬ (b = p ∨ b = q) from fun h => Or.elim h (fun h => hpne.2.1 h.symm) (fun h => hbc h)),
                ite_eq_left (Or.inr rfl),
                ite_eq_right hane, ite_eq_right hbne]; omega
        · rw [ite_eq_right (fun h => hp_in h.1), ite_eq_right (fun h => by rcases h with h | h; exact hp_in h; exact hq_in h)]
          unfold locMoment3
          rw [muCap_insert_s2 n a p q ha hp hq hpq,
              muCap_insert_s2 n b p q hb hp hq hpq,
              muCap_insert_s2 n c p q hc hp hq hpq]
          have hm2 : muCap n (.s2 p q) = 18 := rfl
          rw [hm2]
          have hne_a : ¬ (a = p ∨ a = q) := fun h => by rcases h with rfl | rfl; exact hp_in (Or.inl rfl); exact hq_in (Or.inl rfl)
          have hne_b : ¬ (b = p ∨ b = q) := fun h => by rcases h with rfl | rfl; exact hp_in (Or.inr (Or.inl rfl)); exact hq_in (Or.inr (Or.inl rfl))
          have hne_c : ¬ (c = p ∨ c = q) := fun h => by rcases h with rfl | rfl; exact hp_in (Or.inr (Or.inr rfl)); exact hq_in (Or.inr (Or.inr rfl))
          rw [ite_eq_right hne_a, ite_eq_right hne_b, ite_eq_right hne_c]
          have heq_a : f3Third n p q = a ↔ f3Third n a p = q :=
            ⟨fun h => by rw [← h, f3Third_comm n (f3Third n p q) p, f3Third_invol hp hq],
             fun h => by rw [← h, f3Third_comm n a p, f3Third_invol hp ha]⟩
          have heq_b : f3Third n p q = b ↔ f3Third n b p = q :=
            ⟨fun h => by rw [← h, f3Third_comm n (f3Third n p q) p, f3Third_invol hp hq],
             fun h => by rw [← h, f3Third_comm n b p, f3Third_invol hp hb]⟩
          have heq_c : f3Third n p q = c ↔ f3Third n c p = q :=
            ⟨fun h => by rw [← h, f3Third_comm n (f3Third n p q) p, f3Third_invol hp hq],
             fun h => by rw [← h, f3Third_comm n c p, f3Third_invol hp hc]⟩
          by_cases hfa : f3Third n p q = a
          · rw [ite_eq_left hfa, ite_eq_right (by rw [hfa]; exact hab), ite_eq_right (by rw [hfa]; exact hac),
                bInt_pos (Or.inl (heq_a.mp hfa))]; omega
          · by_cases hfb : f3Third n p q = b
            · rw [ite_eq_right hfa, ite_eq_left hfb, ite_eq_right (by rw [hfb]; exact hbc),
                  bInt_pos (Or.inr (Or.inl (heq_b.mp hfb)))]; omega
            · by_cases hfc : f3Third n p q = c
              · rw [ite_eq_right hfa, ite_eq_right hfb, ite_eq_left hfc,
                    bInt_pos (Or.inr (Or.inr (heq_c.mp hfc)))]; omega
              · rw [ite_eq_right hfa, ite_eq_right hfb, ite_eq_right hfc,
                    bInt_neg (fun h => by
                      rcases h with h | h | h
                      · exact hfa (heq_a.mpr h)
                      · exact hfb (heq_b.mpr h)
                      · exact hfc (heq_c.mpr h))]; omega
    by_cases hlt : u < w
    · have hsp : suppPair u w = .s2 u w := by simp [suppPair, hlt]
      rw [hsp]; exact hord u w hu hw hlt
    · have hgt : w < u := by omega
      have hsp : suppPair u w = .s2 w u := by simp [suppPair, hlt, huw]
      rw [hsp, hord w u hw hu hgt]
      have hs1 : ((w = a ∨ w = b ∨ w = c) ∧ (u = a ∨ u = b ∨ u = c)) ↔
          ((u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)) := and_comm
      have hs2 : ((w = a ∨ w = b ∨ w = c) ∨ (u = a ∨ u = b ∨ u = c)) ↔
          ((u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c)) := or_comm
      have hs3 : (f3Third n a w = u ∨ f3Third n b w = u ∨ f3Third n c w = u) ↔
          (f3Third n a u = w ∨ f3Third n b u = w ∨ f3Third n c u = w) := by
        constructor <;> (intro h; rcases h with h | h | h)
        · left; rw [← h, f3Third_invol ha hw]
        · right; left; rw [← h, f3Third_invol hb hw]
        · right; right; rw [← h, f3Third_invol hc hw]
        · left; rw [← h, f3Third_invol ha hu]
        · right; left; rw [← h, f3Third_invol hb hu]
        · right; right; rw [← h, f3Third_invol hc hu]
      by_cases h1 : (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)
      · rw [ite_eq_left (hs1.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 (hs1.mp h)), ite_eq_right h1]
        by_cases h2 : (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c)
        · rw [ite_eq_left (hs2.mpr h2), ite_eq_left h2]
        · rw [ite_eq_right (fun h => h2 (hs2.mp h)), ite_eq_right h2, bInt_iff hs3]

/-- Involution sum reindexing on `[0, 3^n) \ {a, b, c}`: `∑_{u ∉ e} g(f3Third n x u) = ∑_{u ∉ e} g(u)`. -/
private theorem sumRange_f3Third_off {n a b c x : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hline : f3Third n a b = c)
    (hx : x = a ∨ x = b ∨ x = c)
    (g : Nat → Int) :
    sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else g (f3Third n x u)) =
    sumRange (3 ^ n) (fun w => if w = a ∨ w = b ∨ w = c then 0 else g w) := by
  have hxlt : x < 3 ^ n := by rcases hx with rfl | rfl | rfl <;> assumption
  have h1 : sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else g (f3Third n x u)) =
      sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
        if (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c) then 0
        else if f3Third n x u = w then g w else 0)) := by
    apply sumRange_congr; intro u hu
    by_cases hu_in : u = a ∨ u = b ∨ u = c
    · rw [ite_eq_left hu_in]
      symm; exact sumRange_eq_zero (fun w _ => by rw [ite_eq_left (Or.inl hu_in)])
    · rw [ite_eq_right hu_in]
      have hnot := f3Third_not_mem_line ha hb hc hline hx hu hu_in
      have hin : ∀ w, w < 3 ^ n →
          (if (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c) then 0
           else if f3Third n x u = w then g w else 0) =
          (if w = f3Third n x u then g (f3Third n x u) else 0) := by
        intro w _
        by_cases hweq : w = f3Third n x u
        · subst hweq; simp [hu_in, hnot]
        · rw [ite_eq_right hweq]
          by_cases hw_in : w = a ∨ w = b ∨ w = c
          · rw [ite_eq_left (Or.inr hw_in)]
          · rw [ite_eq_right (fun h => by rcases h with h | h; exact hu_in h; exact hw_in h),
                ite_eq_right (fun h => hweq h.symm)]
      rw [sumRange_congr hin, sumRange_single_val (f3Third_lt n x u)]
  rw [h1, sumRange_swap]
  apply sumRange_congr; intro w hw
  by_cases hw_in : w = a ∨ w = b ∨ w = c
  · rw [ite_eq_left hw_in]
    exact sumRange_eq_zero (fun u _ => by rw [ite_eq_left (Or.inr hw_in)])
  · rw [ite_eq_right hw_in]
    have hnot := f3Third_not_mem_line ha hb hc hline hx hw hw_in
    have hin : ∀ u, u < 3 ^ n →
        (if (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c) then 0
         else if f3Third n x u = w then g w else 0) =
        (if u = f3Third n x w then g w else 0) := by
      intro u hu
      by_cases hueq : u = f3Third n x w
      · subst hueq; simp [hnot, hw_in, f3Third_invol hxlt hw]
      · rw [ite_eq_right hueq]
        by_cases hu_in : u = a ∨ u = b ∨ u = c
        · rw [ite_eq_left (Or.inl hu_in)]
        · rw [ite_eq_right (fun h => by rcases h with h | h; exact hu_in h; exact hw_in h),
              ite_eq_right (fun h => hueq (by rw [← h, f3Third_invol hxlt hu]))]
    rw [sumRange_congr hin, sumRange_single_val (f3Third_lt n x w)]

/-- **EXACT ZERO-RESIDUAL 5-TERM ALGEBRAIC SUM-OF-SQUARES IDENTITY FOR `M_1((2 - x_a - x_b - x_c)·μ_cap)`:**
    For EVERY dimension `n : Nat`, EVERY affine line `{a, b, c}` in `F_3^n`, and EVERY vector `(v0, v)`:
    `2 * quadLoc1 (3^n) a b c (muCap n) v0 v` equals an exact sum of 5 non-negative integer squares! -/
theorem quadLoc1F3_muCap_exact_sos (n a b c : Nat)
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hab : a < b) (hbc : b < c) (hline : f3Third n a b = c)
    (v0 : Int) (v : Nat → Int) :
    2 * quadLoc1 (3 ^ n) a b c (muCap n) v0 v =
      4 * (9 * v0 + v a + v b + v c + 3 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)) *
          (9 * v0 + v a + v b + v c + 3 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u))
      + 24 * (v a * v a + v b * v b + v c * v c)
      + 4 * ((v a - v b) * (v a - v b) + (v a - v c) * (v a - v c) + (v b - v c) * (v b - v c))
      + 36 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u)
      + 6 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else
            (v u + v (f3Third n a u)) * (v u + v (f3Third n a u)))
      + 6 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else
            (v u + v (f3Third n b u)) * (v u + v (f3Third n b u)))
      + 6 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else
            (v u + v (f3Third n c u)) * (v u + v (f3Third n c u))) := by
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hbc' : b ≠ c := by omega
  let N := 3 ^ n
  let sOff := sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)
  let sSq  := sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u)
  let pairX := fun x : Nat =>
    sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v (f3Third n x u))
  -- Expand each matching square `∑_{u ∉ e} (v u + v (f3Third x u))^2 = 2 sSq + 2 pairX x`!
  have hmatch : ∀ x : Nat, (x = a ∨ x = b ∨ x = c) →
      sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else
        (v u + v (f3Third n x u)) * (v u + v (f3Third n x u))) =
      2 * sSq + 2 * pairX x := by
    intro x hx
    have hsplit : ∀ u, u < N →
        (if u = a ∨ u = b ∨ u = c then 0 else (v u + v (f3Third n x u)) * (v u + v (f3Third n x u))) =
        (if u = a ∨ u = b ∨ u = c then 0 else v u * v u)
        + (if u = a ∨ u = b ∨ u = c then 0 else v (f3Third n x u) * v (f3Third n x u))
        + 2 * (if u = a ∨ u = b ∨ u = c then 0 else v u * v (f3Third n x u)) := by
      intro u _
      by_cases hu : u = a ∨ u = b ∨ u = c
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (v (f3Third n x u)) (v u)]
        omega
    rw [sumRange_congr hsplit, sumRange_add_fn, sumRange_add_fn, sumRange_mul_left]
    dsimp only [N, sSq, pairX]
    rw [sumRange_f3Third_off ha hb hc hline hx (fun w => v w * v w)]; omega
  -- Evaluate the linear sum `∑_u v u * locMoment3 (s1 u)`:
  have hlin : sumRange N (fun u => v u * locMoment3 a b c (muCap n) (.s1 u)) =
      18 * (v a + v b + v c) + 54 * sOff := by
    rw [sumRange_split_three ha hb hc hab' hac' hbc']
    have hfa : locMoment3 a b c (muCap n) (.s1 a) = 18 := by
      rw [locMoment3_muCap_s1 hab' hac' hbc']; simp
    have hfb : locMoment3 a b c (muCap n) (.s1 b) = 18 := by
      rw [locMoment3_muCap_s1 hab' hac' hbc']; simp
    have hfc : locMoment3 a b c (muCap n) (.s1 c) = 18 := by
      rw [locMoment3_muCap_s1 hab' hac' hbc']; simp
    have hoff : sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * locMoment3 a b c (muCap n) (.s1 u)) =
        54 * sOff := by
      dsimp only [sOff]; rw [← sumRange_mul_left]
      apply sumRange_congr; intro u _
      by_cases hu : u = a ∨ u = b ∨ u = c
      · simp [hu]
      · simp only [hu, ↓reduceIte, locMoment3_muCap_s1 hab' hac' hbc']; omega
    rw [hfa, hfb, hfc, hoff]; omega
  -- Evaluate the bilinear sum `∑_{u, w} v u * v w * locMoment3 (suppPair u w)`:
  have hbilin : sumRange N (fun u => sumRange N (fun w => v u * v w * locMoment3 a b c (muCap n) (suppPair u w))) =
      18 * (v a * v a + v b * v b + v c * v c)
      + 12 * (v a + v b + v c) * sOff
      + 36 * sSq
      + 18 * (sOff * sOff)
      + 6 * (pairX a + pairX b + pairX c) := by
    -- Helper for an in-line vertex `x ∈ {a, b, c}`:
    have hrow_in : ∀ x : Nat, x < N → (x = a ∨ x = b ∨ x = c) →
        sumRange N (fun w => v x * v w * locMoment3 a b c (muCap n) (suppPair x w)) =
        18 * (v x * v x) + 6 * v x * sOff := by
      intro x hx hxin
      rw [sumRange_split_three ha hb hc hab' hac' hbc']
      have hin3 : ∀ y : Nat, y < N → (y = a ∨ y = b ∨ y = c) →
          locMoment3 a b c (muCap n) (suppPair x y) = if x = y then 18 else 0 := by
        intro y hy hyin
        rw [locMoment3_muCap_pair ha hb hc hab' hac' hbc' hline hx hy]
        by_cases hxy : x = y
        · rw [ite_eq_left hxy, ite_eq_left hxy, ite_eq_left hxin]
        · rw [ite_eq_right hxy, ite_eq_right hxy, ite_eq_left ⟨hxin, hyin⟩]
      rw [hin3 a ha (Or.inl rfl), hin3 b hb (Or.inr (Or.inl rfl)), hin3 c hc (Or.inr (Or.inr rfl))]
      have hoffw : sumRange N (fun w => if w = a ∨ w = b ∨ w = c then 0 else
            v x * v w * locMoment3 a b c (muCap n) (suppPair x w)) = 6 * v x * sOff := by
        dsimp only [sOff]; rw [← sumRange_mul_left]
        apply sumRange_congr; intro w hw
        by_cases hwin : w = a ∨ w = b ∨ w = c
        · simp [hwin]
        · rw [ite_eq_right hwin, ite_eq_right hwin, locMoment3_muCap_pair ha hb hc hab' hac' hbc' hline hx hw]
          have hne : x ≠ w := fun h => hwin (h ▸ hxin)
          rw [ite_eq_right hne, ite_eq_right (fun h => hwin h.2), ite_eq_left (Or.inl hxin)]; ac_rfl
      rw [hoffw]
      rcases hxin with rfl | rfl | rfl
      · simp [hab', hac']; omega
      · simp [hab'.symm, hbc']; omega
      · simp [hac'.symm, hbc'.symm]; omega
    -- Helper for an off-line vertex `u ∉ {a, b, c}`:
    have hrow_off : ∀ u : Nat, u < N → ¬ (u = a ∨ u = b ∨ u = c) →
        sumRange N (fun w => v u * v w * locMoment3 a b c (muCap n) (suppPair u w)) =
        6 * v u * (v a + v b + v c)
        + 36 * (v u * v u)
        + 18 * v u * sOff
        + 6 * (v u * v (f3Third n a u) + v u * v (f3Third n b u) + v u * v (f3Third n c u)) := by
      intro u hu huout
      rw [sumRange_split_three ha hb hc hab' hac' hbc']
      have hin3 : ∀ y : Nat, y < N → (y = a ∨ y = b ∨ y = c) →
          locMoment3 a b c (muCap n) (suppPair u y) = 6 := by
        intro y hy hyin
        rw [locMoment3_muCap_pair ha hb hc hab' hac' hbc' hline hu hy]
        have hne : u ≠ y := fun h => huout (h ▸ hyin)
        rw [ite_eq_right hne, ite_eq_right (fun h => huout h.1), ite_eq_left (Or.inr hyin)]
      rw [hin3 a ha (Or.inl rfl), hin3 b hb (Or.inr (Or.inl rfl)), hin3 c hc (Or.inr (Or.inr rfl))]
      have hna := f3Third_not_mem_line ha hb hc hline (Or.inl rfl) hu huout
      have hnb := f3Third_not_mem_line ha hb hc hline (Or.inr (Or.inl rfl)) hu huout
      have hnc := f3Third_not_mem_line ha hb hc hline (Or.inr (Or.inr rfl)) hu huout
      -- `f3Third n a u`, `f3Third n b u`, `f3Third n c u` are pairwise distinct and ≠ `u`!
      have hd_ab : f3Third n a u ≠ f3Third n b u := fun h =>
        hab' (by have := congrArg (f3Third n u) h; rw [f3Third_comm n a u, f3Third_comm n b u, f3Third_invol hu ha, f3Third_invol hu hb] at this; exact this)
      have hd_ac : f3Third n a u ≠ f3Third n c u := fun h =>
        hac' (by have := congrArg (f3Third n u) h; rw [f3Third_comm n a u, f3Third_comm n c u, f3Third_invol hu ha, f3Third_invol hu hc] at this; exact this)
      have hd_bc : f3Third n b u ≠ f3Third n c u := fun h =>
        hbc' (by have := congrArg (f3Third n u) h; rw [f3Third_comm n b u, f3Third_comm n c u, f3Third_invol hu hb, f3Third_invol hu hc] at this; exact this)
      have hne_au : f3Third n a u ≠ u := f3Third_ne_right ha hu (fun h => huout (Or.inl h.symm))
      have hne_bu : f3Third n b u ≠ u := f3Third_ne_right hb hu (fun h => huout (Or.inr (Or.inl h.symm)))
      have hne_cu : f3Third n c u ≠ u := f3Third_ne_right hc hu (fun h => huout (Or.inr (Or.inr h.symm)))
      have hoffw : sumRange N (fun w => if w = a ∨ w = b ∨ w = c then 0 else
            v u * v w * locMoment3 a b c (muCap n) (suppPair u w)) =
          36 * (v u * v u) + 18 * v u * sOff
          + 6 * (v u * v (f3Third n a u) + v u * v (f3Third n b u) + v u * v (f3Third n c u)) := by
        have hpt : ∀ w, w < N →
            (if w = a ∨ w = b ∨ w = c then 0 else v u * v w * locMoment3 a b c (muCap n) (suppPair u w)) =
            (if w = u then 36 * (v u * v u) else 0)
            + 18 * v u * (if w = a ∨ w = b ∨ w = c then 0 else v w)
            + (if w = f3Third n a u then 6 * (v u * v (f3Third n a u)) else 0)
            + (if w = f3Third n b u then 6 * (v u * v (f3Third n b u)) else 0)
            + (if w = f3Third n c u then 6 * (v u * v (f3Third n c u)) else 0) := by
          intro w hw
          by_cases hwin : w = a ∨ w = b ∨ w = c
          · rw [ite_eq_left hwin, ite_eq_left hwin,
                ite_eq_right (fun (h : w = u) => huout (h ▸ hwin)),
                ite_eq_right (fun (h : w = f3Third n a u) => hna (h ▸ hwin)),
                ite_eq_right (fun (h : w = f3Third n b u) => hnb (h ▸ hwin)),
                ite_eq_right (fun (h : w = f3Third n c u) => hnc (h ▸ hwin))]
            omega
          · rw [ite_eq_right hwin, ite_eq_right hwin, locMoment3_muCap_pair ha hb hc hab' hac' hbc' hline hu hw]
            by_cases hwu : w = u
            · subst hwu
              rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right huout,
                  ite_eq_right hne_au.symm, ite_eq_right hne_bu.symm, ite_eq_right hne_cu.symm]
              have h18 : 18 * v w * v w = 18 * (v w * v w) := by ac_rfl
              omega
            · rw [ite_eq_right (Ne.symm hwu), ite_eq_right hwu,
                  ite_eq_right (fun h => huout h.1),
                  ite_eq_right (fun h => by rcases h with h | h; exact huout h; exact hwin h)]
              have h18 : 18 * v u * v w = 18 * (v u * v w) := by ac_rfl
              by_cases hwa : w = f3Third n a u
              · subst hwa
                rw [ite_eq_left rfl, ite_eq_right hd_ab, ite_eq_right hd_ac, bInt_pos (Or.inl rfl)]
                have hm : v u * v (f3Third n a u) * (18 + 6 * 1) = 24 * (v u * v (f3Third n a u)) := by omega
                rw [hm, h18]; omega
              · by_cases hwb : w = f3Third n b u
                · subst hwb
                  rw [ite_eq_right hwa, ite_eq_left rfl, ite_eq_right hd_bc, bInt_pos (Or.inr (Or.inl rfl))]
                  have hm : v u * v (f3Third n b u) * (18 + 6 * 1) = 24 * (v u * v (f3Third n b u)) := by omega
                  rw [hm, h18]; omega
                · by_cases hwc : w = f3Third n c u
                  · subst hwc
                    rw [ite_eq_right hwa, ite_eq_right hwb, ite_eq_left rfl, bInt_pos (Or.inr (Or.inr rfl))]
                    have hm : v u * v (f3Third n c u) * (18 + 6 * 1) = 24 * (v u * v (f3Third n c u)) := by omega
                    rw [hm, h18]; omega
                  · rw [ite_eq_right hwa, ite_eq_right hwb, ite_eq_right hwc,
                        bInt_neg (fun h => by rcases h with h | h | h; exact hwa h.symm; exact hwb h.symm; exact hwc h.symm)]
                    have hm : v u * v w * (18 + 6 * 0) = 18 * (v u * v w) := by omega
                    rw [hm, h18]; omega
        rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
            sumRange_single_val hu, sumRange_mul_left,
            sumRange_single_val (f3Third_lt n a u),
            sumRange_single_val (f3Third_lt n b u),
            sumRange_single_val (f3Third_lt n c u)]
        dsimp only [sOff]; omega
      rw [hoffw]
      have hd : v u * v a * 6 + v u * v b * 6 + v u * v c * 6 = 6 * v u * (v a + v b + v c) := by
        rw [Int.mul_add, Int.mul_add]; ac_rfl
      omega
    -- Combine outer sum over `u`:
    rw [sumRange_split_three ha hb hc hab' hac' hbc',
        hrow_in a ha (Or.inl rfl), hrow_in b hb (Or.inr (Or.inl rfl)), hrow_in c hc (Or.inr (Or.inr rfl))]
    have hoff_u : sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else
          sumRange N (fun w => v u * v w * locMoment3 a b c (muCap n) (suppPair u w))) =
        6 * (v a + v b + v c) * sOff + 36 * sSq + 18 * (sOff * sOff) + 6 * (pairX a + pairX b + pairX c) := by
      have hpt : ∀ u, u < N →
          (if u = a ∨ u = b ∨ u = c then 0 else sumRange N (fun w => v u * v w * locMoment3 a b c (muCap n) (suppPair u w))) =
          6 * (v a + v b + v c) * (if u = a ∨ u = b ∨ u = c then 0 else v u)
          + 36 * (if u = a ∨ u = b ∨ u = c then 0 else v u * v u)
          + 18 * sOff * (if u = a ∨ u = b ∨ u = c then 0 else v u)
          + 6 * (if u = a ∨ u = b ∨ u = c then 0 else v u * v (f3Third n a u))
          + 6 * (if u = a ∨ u = b ∨ u = c then 0 else v u * v (f3Third n b u))
          + 6 * (if u = a ∨ u = b ∨ u = c then 0 else v u * v (f3Third n c u)) := by
        intro u hu
        by_cases huin : u = a ∨ u = b ∨ u = c
        · simp [huin]
        · rw [ite_eq_right huin, ite_eq_right huin, ite_eq_right huin, ite_eq_right huin, ite_eq_right huin, ite_eq_right huin,
              hrow_off u hu huin]
          have h1 : 6 * (v a + v b + v c) * v u = 6 * v u * (v a + v b + v c) := by ac_rfl
          have h2 : 18 * sOff * v u = 18 * v u * sOff := by ac_rfl
          rw [h1, h2]; omega
      rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
          sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left]
      dsimp only [sOff, sSq, pairX]
      have hm18 : 18 * sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) *
            sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) =
          18 * (sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) *
                sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)) := by ac_rfl
      rw [hm18]; omega
    rw [hoff_u]
    have h6 : 6 * v a * sOff + 6 * v b * sOff + 6 * v c * sOff = 6 * (v a + v b + v c) * sOff := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
    have h12 : 12 * (v a + v b + v c) * sOff = 6 * (v a + v b + v c) * sOff + 6 * (v a + v b + v c) * sOff := by
      rw [show (12 : Int) * (v a + v b + v c) = 6 * (v a + v b + v c) + 6 * (v a + v b + v c) by omega, Int.add_mul]
    omega
  -- Assemble both sides and close by pure polynomial arithmetic!
  rw [hmatch a (Or.inl rfl), hmatch b (Or.inr (Or.inl rfl)), hmatch c (Or.inr (Or.inr rfl))]
  unfold quadLoc1
  rw [locMoment3_muCap_s0, hlin, hbilin]
  let L := v a + v b + v c
  have hsq1 : (9 * v0 + L + 3 * sOff) * (9 * v0 + L + 3 * sOff) =
      81 * (v0 * v0) + 18 * (v0 * L) + 54 * (v0 * sOff) + L * L + 6 * (L * sOff) + 9 * (sOff * sOff) := by
    rw [sq3_expand, mul_const_pair 9 9 v0 v0, mul_const_pair 3 3 sOff sOff,
        mul_const_pair 9 3 v0 sOff]
    have e1 : 9 * v0 * L = 9 * (v0 * L) := by ac_rfl
    have e2 : L * (3 * sOff) = 3 * (L * sOff) := by ac_rfl
    rw [e1, e2]; omega
  have hdiff : L * L + ((v a - v b) * (v a - v b) + (v a - v c) * (v a - v c) + (v b - v c) * (v b - v c)) =
      3 * (v a * v a + v b * v b + v c * v c) := by
    dsimp only [L]
    rw [sq3_expand,
        Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : v a * v b = v b * v a := Int.mul_comm _ _
    have c2 : v a * v c = v c * v a := Int.mul_comm _ _
    have c3 : v b * v c = v c * v b := Int.mul_comm _ _
    omega
  have hsumL : 9 * v0 + v a + v b + v c + 3 * sOff = 9 * v0 + L + 3 * sOff := by
    dsimp only [L]; omega
  have hmul1 : 4 * (9 * v0 + v a + v b + v c + 3 * sOff) * (9 * v0 + v a + v b + v c + 3 * sOff) =
      4 * ((9 * v0 + L + 3 * sOff) * (9 * v0 + L + 3 * sOff)) := by
    rw [hsumL, Int.mul_assoc]
  rw [hmul1, hsq1]
  have hv0L : 2 * v0 * (18 * L + 54 * sOff) = 36 * (v0 * L) + 108 * (v0 * sOff) := by
    rw [Int.mul_add, mul_const_pair 2 18 v0 L, mul_const_pair 2 54 v0 sOff]; rfl
  have h12Ls : 12 * L * sOff = 12 * (L * sOff) := by ac_rfl
  change 2 * (v0 * v0 * 162 + 2 * v0 * (18 * L + 54 * sOff) +
    (18 * (v a * v a + v b * v b + v c * v c) + 12 * L * sOff + 36 * sSq + 18 * (sOff * sOff) +
     6 * (pairX a + pairX b + pairX c))) =
    4 * (81 * (v0 * v0) + 18 * (v0 * L) + 54 * (v0 * sOff) + L * L + 6 * (L * sOff) + 9 * (sOff * sOff)) +
    24 * (v a * v a + v b * v b + v c * v c) +
    4 * ((v a - v b) * (v a - v b) + (v a - v c) * (v a - v c) + (v b - v c) * (v b - v c)) +
    36 * sSq + 6 * (2 * sSq + 2 * pairX a) + 6 * (2 * sSq + 2 * pairX b) + 6 * (2 * sSq + 2 * pairX c)
  rw [hv0L, h12Ls]
  omega

/-- Every Order-1 affine-line localizing matrix of `muCap n` is PSD! -/
theorem quadLoc1F3_muCap_nonneg (n a b c : Nat)
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hab : a < b) (hbc : b < c) (hline : f3Third n a b = c)
    (v0 : Int) (v : Nat → Int) :
    0 ≤ quadLoc1 (3 ^ n) a b c (muCap n) v0 v := by
  have heq := quadLoc1F3_muCap_exact_sos n a b c ha hb hc hab hbc hline v0 v
  have h1 : 0 ≤ (9 * v0 + v a + v b + v c + 3 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)) *
      (9 * v0 + v a + v b + v c + 3 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)) := sq_nn _
  have h2 : 0 ≤ v a * v a + v b * v b + v c * v c := by
    have := sq_nn (v a); have := sq_nn (v b); have := sq_nn (v c); omega
  have h3 : 0 ≤ (v a - v b) * (v a - v b) + (v a - v c) * (v a - v c) + (v b - v c) * (v b - v c) := by
    have := sq_nn (v a - v b); have := sq_nn (v a - v c); have := sq_nn (v b - v c); omega
  have h4 : 0 ≤ sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u) :=
    sumRange_nonneg (fun u _ => by split; exact Int.le_refl 0; exact sq_nn _)
  have h5a : 0 ≤ sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else
      (v u + v (f3Third n a u)) * (v u + v (f3Third n a u))) :=
    sumRange_nonneg (fun u _ => by split; exact Int.le_refl 0; exact sq_nn _)
  have h5b : 0 ≤ sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else
      (v u + v (f3Third n b u)) * (v u + v (f3Third n b u))) :=
    sumRange_nonneg (fun u _ => by split; exact Int.le_refl 0; exact sq_nn _)
  have h5c : 0 ≤ sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else
      (v u + v (f3Third n c u)) * (v u + v (f3Third n c u))) :=
    sumRange_nonneg (fun u _ => by split; exact Int.le_refl 0; exact sq_nn _)
  have hmul : 0 ≤ 4 * ((9 * v0 + v a + v b + v c + 3 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)) *
      (9 * v0 + v a + v b + v c + 3 * sumRange (3 ^ n) (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u))) := by omega
  rw [Int.mul_assoc] at heq
  omega

/-- **THEOREM 1A (Zero-Gap Full Localizing Order-2 Lasserre Cap-Set Barrier, ALL `n : Nat`):**
    `L_2^{loc+}(H_3(F_3^n)) ≥ 3^{n-1}` for EVERY `n : Nat`, upgrading `Lasserre2CapSetBarrier`
    to full Order-1 affine-line localizing PSD with zero density loss! -/
theorem lasserre2_loc_capset_all_n (n : Nat) :
    ∃ (D : Int) (μ : Supp4 → Int),
      FeasibleL2LocF3 n D μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      3 * sumObj (3 ^ n) μ = ((3 ^ n : Nat) : Int) * D := by
  refine ⟨162, muCap n, ?_, muCap_nonneg n, muCap_sumObj n⟩
  exact ⟨muCap_feasible n, fun a b c ha hb hc hab hbc hline v0 v =>
    quadLoc1F3_muCap_nonneg n a b c ha hb hc hab hbc hline v0 v⟩

/-- **Exponential Gap Corollary for Full Localizing `L_2^{loc+}(H_3(F_3^n))` vs. Ellenberg–Gijswijt:**
    For EVERY `n ≥ 14`, `2756^n < 1000^n · 3^{n-1} ≤ 1000^n · L_2^{loc+}(H_3(F_3^n))`. -/
theorem lasserre2_loc_capset_exp_gap_all_ge_14 (n : Nat) (hn : 14 ≤ n) :
    2756 ^ n < 1000 ^ n * 3 ^ (n - 1) ∧
    (∃ (D : Int) (μ : Supp4 → Int),
      FeasibleL2LocF3 n D μ ∧ (∀ S, 0 ≤ μ S) ∧ 3 * sumObj (3 ^ n) μ = ((3 ^ n : Nat) : Int) * D) :=
  ⟨capset_exponential_gap_all_ge_14 n hn, lasserre2_loc_capset_all_n n⟩

/-! ## Section 3. Theorem 1B — Full Localizing Order-2 Lasserre on Integer 3-APs `H_3(N)` at `N / 10` -/

/-- Exact integer-scaled **Full Localizing** Order-2 Lasserre feasibility on `H_3(N)`:
    requires `Lasserre2Cert.FeasibleL2 N D μ` AND every integer 3-AP Order-1 localizing matrix
    `M_1((2 - x_a - x_b - x_c) · μ) ⪰ 0`. -/
structure FeasibleL2LocH3 (N : Nat) (D : Nat) (μ : Supp4 → Int) : Prop where
  base : FeasibleL2 N D μ
  loc_psd : ∀ a b c : Nat, a < b → b < c → c < N → a + c = 2 * b →
    ∀ (v0 : Int) (v : Nat → Int), 0 ≤ quadLoc1 N a b c μ v0 v

/-- **Soundness of `FeasibleL2LocH3`:** Every 3-AP-free set `A ⊆ [0, N)` induces a feasible
    `FeasibleL2LocH3 N 1 (indMoment A)` point whose objective equals `|A|`. -/
theorem indicator_feasibleL2LocH3 (N : Nat) (A : Nat → Bool)
    (hfree : ∀ a b c, a < b → b < c → c < N → a + c = 2 * b →
      ¬ (A a = true ∧ A b = true ∧ A c = true)) :
    FeasibleL2LocH3 N 1 (indMoment A) where
  base := {
    D_pos := by decide
    norm := rfl
    ap_zero := by
      intro S hval hap
      cases S with
      | s0 | s1 _ | s2 _ _ => simp [Supp4.has3AP] at hap
      | s3 a b c =>
        simp only [Supp4.has3AP, beq_iff_eq] at hap
        rcases hval with ⟨hab, hbc, hc⟩
        have hno := hfree a b c hab hbc hc hap
        simp only [indMoment, Supp4.allSat]
        by_cases ha : A a = true <;> by_cases hb : A b = true <;> by_cases hc' : A c = true
        · exact False.elim (hno ⟨ha, hb, hc'⟩)
        all_goals simp [ha, hb, hc']
      | s4 a b c d =>
        simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq] at hap
        rcases hval with ⟨hab, hbc, hcd, hd⟩
        simp only [indMoment, Supp4.allSat]
        by_cases ha : A a = true <;> by_cases hb : A b = true <;>
        by_cases hc' : A c = true <;> by_cases hd' : A d = true
        · rcases hap with ((h1 | h2) | h3) | h4
          · exact False.elim (hfree a b c hab hbc (by omega) h1 ⟨ha, hb, hc'⟩)
          · exact False.elim (hfree a b d hab (by omega) hd h2 ⟨ha, hb, hd'⟩)
          · exact False.elim (hfree a c d (by omega) hcd hd h3 ⟨ha, hc', hd'⟩)
          · exact False.elim (hfree b c d hbc hcd hd h4 ⟨hb, hc', hd'⟩)
        all_goals simp [ha, hb, hc', hd']
    psd := indicator_quadL2_nonneg N A
  }
  loc_psd := by
    intro a b c hab hbc hc hap v0 v
    exact indicator_quadLoc1_nonneg N a b c A (hfree a b c hab hbc hc hap) v0 v

/-- Unordered 3-AP predicate on three distinct naturals `{x, y, z}`. -/
def is3APUnord (x y z : Nat) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x + z = 2 * y ∨ x + y = 2 * z ∨ y + z = 2 * x)

instance (x y z : Nat) : Decidable (is3APUnord x y z) := by
  unfold is3APUnord; infer_instance

private theorem is3APUnord_comm12 (x y z : Nat) : is3APUnord x y z ↔ is3APUnord y x z := by
  unfold is3APUnord; omega

private theorem is3APUnord_comm23 (x y z : Nat) : is3APUnord x y z ↔ is3APUnord x z y := by
  unfold is3APUnord; omega

private theorem mu10_insert_s1 (x u : Nat) :
    mu10 (Supp4.insert x (.s1 u)) = if x = u then 6000 else 600 := by
  simp only [Supp4.insert]
  by_cases h1 : x < u
  · simp [h1, show x ≠ u by omega, mu10]
  · by_cases h2 : x = u
    · simp [h2, mu10]
    · simp [h1, h2, mu10]

private theorem mu10_insert_s2 (x u w : Nat) (huw : u < w) :
    mu10 (Supp4.insert x (.s2 u w)) =
      if x = u ∨ x = w then 600
      else if is3APUnord x u w then 0 else 60 := by
  simp only [Supp4.insert]
  by_cases h1 : x < u
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
    change (if (x + w == 2 * u) = true then (0 : Int) else 60) = _
    have hiff : x + w = 2 * u ↔ is3APUnord x u w := by unfold is3APUnord; omega
    by_cases h : x + w = 2 * u
    · have hb : (x + w == 2 * u) = true := beq_iff_eq.mpr h
      rw [ite_eq_left hb, ite_eq_left (hiff.mp h)]
    · have hb : (x + w == 2 * u) ≠ true := fun he => h (beq_iff_eq.mp he)
      rw [ite_eq_right hb, ite_eq_right (fun h' => h (hiff.mpr h'))]
  · rw [ite_eq_right h1]
    by_cases h2 : x = u
    · rw [ite_eq_left h2, ite_eq_left (Or.inl h2)]; rfl
    · rw [ite_eq_right h2]
      by_cases h3 : x < w
      · rw [ite_eq_left h3, ite_eq_right (by omega)]
        change (if (u + w == 2 * x) = true then (0 : Int) else 60) = _
        have hiff : u + w = 2 * x ↔ is3APUnord x u w := by unfold is3APUnord; omega
        by_cases h : u + w = 2 * x
        · have hb : (u + w == 2 * x) = true := beq_iff_eq.mpr h
          rw [ite_eq_left hb, ite_eq_left (hiff.mp h)]
        · have hb : (u + w == 2 * x) ≠ true := fun he => h (beq_iff_eq.mp he)
          rw [ite_eq_right hb, ite_eq_right (fun h' => h (hiff.mpr h'))]
      · rw [ite_eq_right h3]
        by_cases h4 : x = w
        · rw [ite_eq_left h4, ite_eq_left (Or.inr h4)]; rfl
        · rw [ite_eq_right h4, ite_eq_right (by omega)]
          change (if (u + x == 2 * w) = true then (0 : Int) else 60) = _
          have hiff : u + x = 2 * w ↔ is3APUnord x u w := by unfold is3APUnord; omega
          by_cases h : u + x = 2 * w
          · have hb : (u + x == 2 * w) = true := beq_iff_eq.mpr h
            rw [ite_eq_left hb, ite_eq_left (hiff.mp h)]
          · have hb : (u + x == 2 * w) ≠ true := fun he => h (beq_iff_eq.mp he)
            rw [ite_eq_right hb, ite_eq_right (fun h' => h (hiff.mpr h'))]

/-- Count of `3`-AP completions of `{u, w}` with a vertex in `e = {a, b, c}` (not equal to `u` or `w`). -/
private def apHitCount (a b c u w : Nat) : Int :=
  bInt (is3APUnord a u w) + bInt (is3APUnord b u w) + bInt (is3APUnord c u w)

private theorem apHitCount_symm (a b c u w : Nat) :
    apHitCount a b c u w = apHitCount a b c w u := by
  unfold apHitCount
  rw [bInt_iff (is3APUnord_comm23 a u w), bInt_iff (is3APUnord_comm23 b u w), bInt_iff (is3APUnord_comm23 c u w)]

private theorem apHitCount_nonneg (a b c u w : Nat) : 0 ≤ apHitCount a b c u w := by
  unfold apHitCount
  have := bInt_nonneg (is3APUnord a u w)
  have := bInt_nonneg (is3APUnord b u w)
  have := bInt_nonneg (is3APUnord c u w)
  omega

/-- For any fixed distinct `x, y`, at most `3` vertices `w ∈ [0, N)` satisfy `is3APUnord x y w`! -/
private theorem sumRange_is3APUnord_le_3 (N x y : Nat) :
    sumRange N (fun w => bInt (is3APUnord x y w)) ≤ 3 := by
  have hpt : ∀ w, w < N →
      bInt (is3APUnord x y w) ≤
        (if w = 2 * y - x then 1 else 0)
        + (if w = 2 * x - y then 1 else 0)
        + (if w = (x + y) / 2 then 1 else 0) := by
    intro w _
    by_cases h : is3APUnord x y w
    · rw [bInt_pos h]
      rcases h with ⟨_, _, _, h1 | h2 | h3⟩
      · have hw : w = 2 * y - x := by omega
        rw [ite_eq_left hw]; split <;> split <;> omega
      · have hw : w = (x + y) / 2 := by omega
        rw [ite_eq_left hw]; split <;> split <;> omega
      · have hw : w = 2 * x - y := by omega
        rw [ite_eq_left hw]; split <;> split <;> omega
    · rw [bInt_neg h]; split <;> split <;> split <;> omega
  have h1 := sumRange_le hpt
  rw [sumRange_add_fn, sumRange_add_fn] at h1
  have hle1 : ∀ k : Nat, sumRange N (fun w => if w = k then (1 : Int) else 0) ≤ 1 := by
    intro k
    by_cases hk : k < N
    · rw [sumRange_single_val hk]; omega
    · rw [sumRange_eq_zero (fun w hw => by rw [ite_eq_right (by omega)])]; omega
  have a1 := hle1 (2 * y - x)
  have a2 := hle1 (2 * x - y)
  have a3 := hle1 ((x + y) / 2)
  omega

private theorem sumRange_apHitCount_le_9 (N a b c u : Nat) :
    sumRange N (fun w => apHitCount a b c u w) ≤ 9 := by
  unfold apHitCount
  rw [sumRange_add_fn, sumRange_add_fn]
  have h1 := sumRange_is3APUnord_le_3 N a u
  have h2 := sumRange_is3APUnord_le_3 N b u
  have h3 := sumRange_is3APUnord_le_3 N c u
  omega

private theorem locMoment3_mu10_s0 (a b c : Nat) :
    locMoment3 a b c mu10 .s0 = 102000 := rfl

private theorem locMoment3_mu10_s1 {a b c u : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    locMoment3 a b c mu10 (.s1 u) = if u = a ∨ u = b ∨ u = c then 4800 else 10200 := by
  unfold locMoment3
  rw [mu10_insert_s1, mu10_insert_s1, mu10_insert_s1]
  have hm : mu10 (.s1 u) = 6000 := rfl
  rw [hm]
  by_cases hua : u = a
  · subst hua; simp [hab.symm, hac.symm]
  · by_cases hub : u = b
    · subst hub; simp [hua, Ne.symm hua, hbc.symm]
    · by_cases huc : u = c
      · subst huc; simp [hua, hub, Ne.symm hua, Ne.symm hub]
      · simp [hua, hub, huc, Ne.symm hua, Ne.symm hub, Ne.symm huc]

private theorem locMoment3_mu10_pair {a b c u w : Nat}
    (hab : a < b) (hbc : b < c) (hap : a + c = 2 * b) :
    locMoment3 a b c mu10 (suppPair u w) =
      if u = w then (if u = a ∨ u = b ∨ u = c then 4800 else 10200)
      else if (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c) then 0
      else if (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c) then
        480 + 60 * apHitCount a b c u w
      else 1020 + 60 * apHitCount a b c u w := by
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hbc' : b ≠ c := by omega
  by_cases huw : u = w
  · subst huw
    have hsp : suppPair u u = .s1 u := by simp [suppPair]
    rw [hsp, ite_eq_left rfl, locMoment3_mu10_s1 hab' hac' hbc']
  · rw [ite_eq_right huw]
    have hord : ∀ p q : Nat, p < q →
        locMoment3 a b c mu10 (.s2 p q) =
          if (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) then 0
          else if (p = a ∨ p = b ∨ p = c) ∨ (q = a ∨ q = b ∨ q = c) then
            480 + 60 * apHitCount a b c p q
          else 1020 + 60 * apHitCount a b c p q := by
      intro p q hpq
      have hap_abc : is3APUnord a b c := ⟨hab', hac', hbc', Or.inl hap⟩
      by_cases hpin : p = a ∨ p = b ∨ p = c
      · by_cases hqin : q = a ∨ q = b ∨ q = c
        · rw [ite_eq_left ⟨hpin, hqin⟩]
          unfold locMoment3
          rw [mu10_insert_s2 a p q hpq, mu10_insert_s2 b p q hpq, mu10_insert_s2 c p q hpq]
          have hm2 : mu10 (.s2 p q) = 600 := rfl
          rw [hm2]
          rcases hpin with rfl | rfl | rfl <;> rcases hqin with rfl | rfl | rfl
          all_goals try omega
          · have hc3 : is3APUnord c p q := by unfold is3APUnord; omega
            rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl),
                ite_eq_right (by omega), ite_eq_left hc3]; omega
          · have hb3 : is3APUnord b p q := by unfold is3APUnord; omega
            rw [ite_eq_left (Or.inl rfl), ite_eq_right (by omega),
                ite_eq_left hb3, ite_eq_left (Or.inr rfl)]; omega
          · have ha3 : is3APUnord a p q := by unfold is3APUnord; omega
            rw [ite_eq_right (by omega), ite_eq_left ha3,
                ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]; omega
        · rw [ite_eq_right (fun h => hqin h.2), ite_eq_left (Or.inl hpin)]
          unfold locMoment3 apHitCount
          rw [mu10_insert_s2 a p q hpq, mu10_insert_s2 b p q hpq, mu10_insert_s2 c p q hpq]
          have hm2 : mu10 (.s2 p q) = 600 := rfl
          rw [hm2]
          have hq1 : q ≠ a := fun h => hqin (Or.inl h)
          have hq2 : q ≠ b := fun h => hqin (Or.inr (Or.inl h))
          have hq3 : q ≠ c := fun h => hqin (Or.inr (Or.inr h))
          rcases hpin with rfl | rfl | rfl
          · have hnot1 : ¬ is3APUnord p p q := by unfold is3APUnord; omega
            rw [ite_eq_left (Or.inl rfl),
                ite_eq_right (show ¬ (b = p ∨ b = q) by omega),
                ite_eq_right (show ¬ (c = p ∨ c = q) by omega), bInt_neg hnot1]
            by_cases h1 : is3APUnord b p q <;> by_cases h2 : is3APUnord c p q
            all_goals simp [h1, h2, bInt]
          · have hnot1 : ¬ is3APUnord p p q := by unfold is3APUnord; omega
            rw [ite_eq_right (show ¬ (a = p ∨ a = q) by omega),
                ite_eq_left (Or.inl rfl),
                ite_eq_right (show ¬ (c = p ∨ c = q) by omega), bInt_neg hnot1]
            by_cases h1 : is3APUnord a p q <;> by_cases h2 : is3APUnord c p q
            all_goals simp [h1, h2, bInt]
          · have hnot1 : ¬ is3APUnord p p q := by unfold is3APUnord; omega
            rw [ite_eq_right (show ¬ (a = p ∨ a = q) by omega),
                ite_eq_right (show ¬ (b = p ∨ b = q) by omega),
                ite_eq_left (Or.inl rfl), bInt_neg hnot1]
            by_cases h1 : is3APUnord a p q <;> by_cases h2 : is3APUnord b p q
            all_goals simp [h1, h2, bInt]
      · by_cases hqin : q = a ∨ q = b ∨ q = c
        · rw [ite_eq_right (fun h => hpin h.1), ite_eq_left (Or.inr hqin)]
          unfold locMoment3 apHitCount
          rw [mu10_insert_s2 a p q hpq, mu10_insert_s2 b p q hpq, mu10_insert_s2 c p q hpq]
          have hm2 : mu10 (.s2 p q) = 600 := rfl
          rw [hm2]
          have hp1 : p ≠ a := fun h => hpin (Or.inl h)
          have hp2 : p ≠ b := fun h => hpin (Or.inr (Or.inl h))
          have hp3 : p ≠ c := fun h => hpin (Or.inr (Or.inr h))
          rcases hqin with rfl | rfl | rfl
          · have hnot1 : ¬ is3APUnord q p q := by unfold is3APUnord; omega
            rw [ite_eq_left (Or.inr rfl),
                ite_eq_right (show ¬ (b = p ∨ b = q) by omega),
                ite_eq_right (show ¬ (c = p ∨ c = q) by omega), bInt_neg hnot1]
            by_cases h1 : is3APUnord b p q <;> by_cases h2 : is3APUnord c p q
            all_goals simp [h1, h2, bInt]
          · have hnot1 : ¬ is3APUnord q p q := by unfold is3APUnord; omega
            rw [ite_eq_right (show ¬ (a = p ∨ a = q) by omega),
                ite_eq_left (Or.inr rfl),
                ite_eq_right (show ¬ (c = p ∨ c = q) by omega), bInt_neg hnot1]
            by_cases h1 : is3APUnord a p q <;> by_cases h2 : is3APUnord c p q
            all_goals simp [h1, h2, bInt]
          · have hnot1 : ¬ is3APUnord q p q := by unfold is3APUnord; omega
            rw [ite_eq_right (show ¬ (a = p ∨ a = q) by omega),
                ite_eq_right (show ¬ (b = p ∨ b = q) by omega),
                ite_eq_left (Or.inr rfl), bInt_neg hnot1]
            by_cases h1 : is3APUnord a p q <;> by_cases h2 : is3APUnord b p q
            all_goals simp [h1, h2, bInt]
        · rw [ite_eq_right (fun h => hpin h.1), ite_eq_right (fun h => by rcases h with h | h; exact hpin h; exact hqin h)]
          unfold locMoment3 apHitCount
          rw [mu10_insert_s2 a p q hpq, mu10_insert_s2 b p q hpq, mu10_insert_s2 c p q hpq]
          have hm2 : mu10 (.s2 p q) = 600 := rfl
          rw [hm2]
          have hna : ¬ (a = p ∨ a = q) := fun h => by rcases h with rfl | rfl; exact hpin (Or.inl rfl); exact hqin (Or.inl rfl)
          have hnb : ¬ (b = p ∨ b = q) := fun h => by rcases h with rfl | rfl; exact hpin (Or.inr (Or.inl rfl)); exact hqin (Or.inr (Or.inl rfl))
          have hnc : ¬ (c = p ∨ c = q) := fun h => by rcases h with rfl | rfl; exact hpin (Or.inr (Or.inr rfl)); exact hqin (Or.inr (Or.inr rfl))
          rw [ite_eq_right hna, ite_eq_right hnb, ite_eq_right hnc]
          by_cases h1 : is3APUnord a p q <;> by_cases h2 : is3APUnord b p q <;> by_cases h3 : is3APUnord c p q
          all_goals simp [h1, h2, h3, bInt]
    by_cases hlt : u < w
    · have hsp : suppPair u w = .s2 u w := by simp [suppPair, hlt]
      rw [hsp]; exact hord u w hlt
    · have hgt : w < u := by omega
      have hsp : suppPair u w = .s2 w u := by simp [suppPair, hlt, huw]
      rw [hsp, hord w u hgt, apHitCount_symm a b c w u]
      have hs1 : ((w = a ∨ w = b ∨ w = c) ∧ (u = a ∨ u = b ∨ u = c)) ↔
          ((u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)) := and_comm
      have hs2 : ((w = a ∨ w = b ∨ w = c) ∨ (u = a ∨ u = b ∨ u = c)) ↔
          ((u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c)) := or_comm
      by_cases h1 : (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)
      · rw [ite_eq_left (hs1.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 (hs1.mp h)), ite_eq_right h1]
        by_cases h2 : (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c)
        · rw [ite_eq_left (hs2.mpr h2), ite_eq_left h2]
        · rw [ite_eq_right (fun h => h2 (hs2.mp h)), ite_eq_right h2]

private def baseEntry10 (a b c : Nat) (v : Nat → Int) (u w : Nat) : Int :=
  if u = w then (if u = a ∨ u = b ∨ u = c then 4800 * (v u * v u) else 10200 * (v u * v u))
  else if (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c) then 0
  else if (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c) then 480 * (v u * v w)
  else 1020 * (v u * v w)

private def hitAll10 (N a b c : Nat) (v : Nat → Int) : Int :=
  sumRange N (fun u => sumRange N (fun w =>
    if u = w ∨ ((u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)) then 0
    else v u * v w * apHitCount a b c u w))

private theorem quadLoc1H3_mu10_lin (N a b c : Nat)
    (hab : a < b) (hbc : b < c) (hc : c < N) (v : Nat → Int) :
    sumRange N (fun u => v u * locMoment3 a b c mu10 (.s1 u)) =
      4800 * (v a + v b + v c)
      + 10200 * sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) := by
  have ha : a < N := by omega
  have hb : b < N := by omega
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hbc' : b ≠ c := by omega
  rw [sumRange_split_three ha hb hc hab' hac' hbc']
  have hfa : locMoment3 a b c mu10 (.s1 a) = 4800 := by rw [locMoment3_mu10_s1 hab' hac' hbc']; simp
  have hfb : locMoment3 a b c mu10 (.s1 b) = 4800 := by rw [locMoment3_mu10_s1 hab' hac' hbc']; simp
  have hfc : locMoment3 a b c mu10 (.s1 c) = 4800 := by rw [locMoment3_mu10_s1 hab' hac' hbc']; simp
  have hoff : sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * locMoment3 a b c mu10 (.s1 u)) =
      10200 * sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro u _
    by_cases hu : u = a ∨ u = b ∨ u = c
    · simp [hu]
    · simp only [hu, ↓reduceIte, locMoment3_mu10_s1 hab' hac' hbc']; omega
  rw [hfa, hfb, hfc, hoff]; omega

private theorem quadLoc1H3_mu10_bilin (N a b c : Nat)
    (hab : a < b) (hbc : b < c) (hc : c < N) (hap : a + c = 2 * b) (v : Nat → Int) :
    sumRange N (fun u => sumRange N (fun w => v u * v w * locMoment3 a b c mu10 (suppPair u w))) =
      4800 * (v a * v a + v b * v b + v c * v c)
      + 960 * (v a + v b + v c) * sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)
      + 9180 * sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u)
      + 1020 * (sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) *
                sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u))
      + 60 * hitAll10 N a b c v := by
  have ha : a < N := by omega
  have hb : b < N := by omega
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hbc' : b ≠ c := by omega
  let sOff := sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)
  let sSq  := sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u)
  let L := v a + v b + v c
  have hbase : ∀ u, u < N → ∀ w, w < N →
      v u * v w * locMoment3 a b c mu10 (suppPair u w) =
      baseEntry10 a b c v u w
      + 60 * (if u = w ∨ ((u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)) then 0
              else v u * v w * apHitCount a b c u w) := by
    intro u _ w _
    unfold baseEntry10
    rw [locMoment3_mu10_pair hab hbc hap]
    by_cases huw : u = w
    · subst huw; simp only [↓reduceIte, true_or]; split <;> omega
    · by_cases hboth : (u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)
      · simp only [huw, hboth, ↓reduceIte, or_true, and_self, Int.mul_zero]; omega
      · by_cases hone : (u = a ∨ u = b ∨ u = c) ∨ (w = a ∨ w = b ∨ w = c)
        · simp only [huw, hboth, hone, ↓reduceIte, or_self]
          rw [Int.mul_add]; ac_rfl
        · simp only [huw, hboth, hone, ↓reduceIte, or_self]
          rw [Int.mul_add]; ac_rfl
  have hsum_split : sumRange N (fun u => sumRange N (fun w => v u * v w * locMoment3 a b c mu10 (suppPair u w))) =
      sumRange N (fun u => sumRange N (fun w => baseEntry10 a b c v u w))
      + 60 * hitAll10 N a b c v := by
    unfold hitAll10
    rw [← sumRange_mul_left]
    have h1 : ∀ u, u < N →
        sumRange N (fun w => v u * v w * locMoment3 a b c mu10 (suppPair u w)) =
        sumRange N (fun w => baseEntry10 a b c v u w)
        + 60 * sumRange N (fun w =>
            if u = w ∨ ((u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)) then 0
            else v u * v w * apHitCount a b c u w) := by
      intro u hu
      rw [← sumRange_mul_left, ← sumRange_add_fn]
      exact sumRange_congr (hbase u hu)
    rw [sumRange_congr h1, sumRange_add_fn]
  rw [hsum_split]
  have hrow_in : ∀ x : Nat, x < N → (x = a ∨ x = b ∨ x = c) →
      sumRange N (fun w => baseEntry10 a b c v x w) =
      4800 * (v x * v x) + 480 * v x * sOff := by
    intro x hx hxin
    have hpt : ∀ w, w < N →
        baseEntry10 a b c v x w =
        (if w = x then 4800 * (v x * v x) else 0)
        + 480 * v x * (if w = a ∨ w = b ∨ w = c then 0 else v w) := by
      intro w _
      unfold baseEntry10
      by_cases hwx : w = x
      · subst hwx; simp [hxin]
      · rw [ite_eq_right (Ne.symm hwx), ite_eq_right hwx]
        by_cases hwin : w = a ∨ w = b ∨ w = c
        · rw [ite_eq_left ⟨hxin, hwin⟩, ite_eq_left hwin]; omega
        · rw [ite_eq_right (fun h => hwin h.2), ite_eq_left (Or.inl hxin), ite_eq_right hwin]; ac_rfl
    rw [sumRange_congr hpt, sumRange_add_fn, sumRange_single_val hx, sumRange_mul_left]
  have hrow_off : ∀ u : Nat, u < N → ¬ (u = a ∨ u = b ∨ u = c) →
      sumRange N (fun w => baseEntry10 a b c v u w) =
      480 * v u * L + 9180 * (v u * v u) + 1020 * v u * sOff := by
    intro u hu huout
    have hpt : ∀ w, w < N →
        baseEntry10 a b c v u w =
        (if w = a then 480 * (v u * v a) else 0)
        + (if w = b then 480 * (v u * v b) else 0)
        + (if w = c then 480 * (v u * v c) else 0)
        + (if w = u then 9180 * (v u * v u) else 0)
        + 1020 * v u * (if w = a ∨ w = b ∨ w = c then 0 else v w) := by
      intro w _
      unfold baseEntry10
      by_cases hwu : w = u
      · subst hwu
        have hne : w ≠ a ∧ w ≠ b ∧ w ≠ c := ⟨fun h => huout (Or.inl h), fun h => huout (Or.inr (Or.inl h)), fun h => huout (Or.inr (Or.inr h))⟩
        simp only [↓reduceIte, hne.1, hne.2.1, hne.2.2, or_self]
        have hm : 1020 * v w * v w = 1020 * (v w * v w) := by ac_rfl
        omega
      · rw [ite_eq_right (Ne.symm hwu), ite_eq_right hwu, ite_eq_right (fun h => huout h.1)]
        by_cases hwa : w = a
        · subst hwa; simp [hab', hac']
        · by_cases hwb : w = b
          · subst hwb; simp [hab'.symm, hbc']
          · by_cases hwc : w = c
            · subst hwc; simp [hac'.symm, hbc'.symm]
            · have hwin : ¬ (w = a ∨ w = b ∨ w = c) := fun h => by rcases h with rfl | rfl | rfl <;> contradiction
              rw [ite_eq_right (fun h => by rcases h with h | h; exact huout h; exact hwin h),
                  ite_eq_right hwa, ite_eq_right hwb, ite_eq_right hwc, ite_eq_right hwin]; ac_rfl
    rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_single_val ha, sumRange_single_val hb, sumRange_single_val hc,
        sumRange_single_val hu, sumRange_mul_left]
    dsimp only [L, sOff]
    have hd : 480 * v u * (v a + v b + v c) = 480 * (v u * v a) + 480 * (v u * v b) + 480 * (v u * v c) := by
      rw [Int.mul_add, Int.mul_add]; ac_rfl
    omega
  have hbase_eval : sumRange N (fun u => sumRange N (fun w => baseEntry10 a b c v u w)) =
      4800 * (v a * v a + v b * v b + v c * v c) + 960 * L * sOff + 9180 * sSq + 1020 * (sOff * sOff) := by
    rw [sumRange_split_three ha hb hc hab' hac' hbc',
        hrow_in a ha (Or.inl rfl), hrow_in b hb (Or.inr (Or.inl rfl)), hrow_in c hc (Or.inr (Or.inr rfl))]
    have hoff_u : sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else
          sumRange N (fun w => baseEntry10 a b c v u w)) =
        480 * L * sOff + 9180 * sSq + 1020 * (sOff * sOff) := by
      have hpt : ∀ u, u < N →
          (if u = a ∨ u = b ∨ u = c then 0 else sumRange N (fun w => baseEntry10 a b c v u w)) =
          480 * L * (if u = a ∨ u = b ∨ u = c then 0 else v u)
          + 9180 * (if u = a ∨ u = b ∨ u = c then 0 else v u * v u)
          + 1020 * sOff * (if u = a ∨ u = b ∨ u = c then 0 else v u) := by
        intro u hu
        by_cases huin : u = a ∨ u = b ∨ u = c
        · simp [huin]
        · simp only [huin, ↓reduceIte]
          rw [hrow_off u hu huin]
          have h1 : 480 * L * v u = 480 * v u * L := by ac_rfl
          have h2 : 1020 * sOff * v u = 1020 * v u * sOff := by ac_rfl
          rw [h1, h2]
      rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left]
      dsimp only [sOff, sSq]
      have hm : 1020 * sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) *
            sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) =
          1020 * (sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u) *
                  sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)) := by ac_rfl
      rw [hm]
    rw [hoff_u]
    have h480 : 480 * v a * sOff + 480 * v b * sOff + 480 * v c * sOff = 480 * L * sOff := by
      dsimp only [L]; rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
    have h960 : 960 * L * sOff = 480 * L * sOff + 480 * L * sOff := by
      rw [show (960 : Int) * L = 480 * L + 480 * L by omega, Int.add_mul]
    omega
  rw [hbase_eval]

private theorem quadLoc1H3_mu10_hit_bound (N a b c : Nat)
    (hab : a < b) (hbc : b < c) (hc : c < N) (v : Nat → Int) :
    -(2 * hitAll10 N a b c v) ≤
      18 * (v a * v a + v b * v b + v c * v c
            + sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u)) := by
  have ha : a < N := by omega
  have hb : b < N := by omega
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hbc' : b ≠ c := by omega
  have hpt : ∀ u, u < N → ∀ w, w < N →
      -(2 * (if u = w ∨ ((u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c)) then 0
             else v u * v w * apHitCount a b c u w)) ≤
      apHitCount a b c u w * (v u * v u + v w * v w) := by
    intro u _ w _
    have hap_nn := apHitCount_nonneg a b c u w
    by_cases h0 : u = w ∨ ((u = a ∨ u = b ∨ u = c) ∧ (w = a ∨ w = b ∨ w = c))
    · rw [ite_eq_left h0]
      have hsq_nn : 0 ≤ v u * v u + v w * v w := by have := sq_nn (v u); have := sq_nn (v w); omega
      have := Int.mul_nonneg hap_nn hsq_nn; omega
    · rw [ite_eq_right h0]
      have hm := Int.mul_le_mul_of_nonneg_left (neg_two_mul_le_sq_add_sq (v u) (v w)) hap_nn
      have hl : apHitCount a b c u w * -(2 * (v u * v w)) = -(2 * (v u * v w * apHitCount a b c u w)) := by
        rw [Int.mul_neg]; congr 1; ac_rfl
      rw [hl] at hm; exact hm
  have hsum1 : -(2 * hitAll10 N a b c v) ≤ sumRange N (fun u => sumRange N (fun w =>
        apHitCount a b c u w * (v u * v u + v w * v w))) := by
    unfold hitAll10
    have hs : ∀ f : Nat → Int, -(2 * sumRange N f) = sumRange N (fun i => -(2 * f i)) := by
      intro f; rw [show -(2 * sumRange N f) = (-2) * sumRange N f by omega, ← sumRange_mul_left]
      exact sumRange_congr (fun i _ => by omega)
    rw [hs, sumRange_congr (fun u _ => hs _)]
    exact sumRange_le (fun u hu => sumRange_le (fun w hw => hpt u hu w hw))
  have hsplit_sym : sumRange N (fun u => sumRange N (fun w => apHitCount a b c u w * (v u * v u + v w * v w))) =
      2 * sumRange N (fun u => (v u * v u) * sumRange N (fun w => apHitCount a b c u w)) := by
    have h1 : ∀ u, u < N →
        sumRange N (fun w => apHitCount a b c u w * (v u * v u + v w * v w)) =
        (v u * v u) * sumRange N (fun w => apHitCount a b c u w)
        + sumRange N (fun w => (v w * v w) * apHitCount a b c u w) := by
      intro u _
      rw [← sumRange_mul_left, ← sumRange_add_fn]
      exact sumRange_congr (fun w _ => by rw [Int.mul_add]; ac_rfl)
    rw [sumRange_congr h1, sumRange_add_fn, sumRange_swap]
    have h2 : sumRange N (fun w => sumRange N (fun u => (v w * v w) * apHitCount a b c u w)) =
        sumRange N (fun w => (v w * v w) * sumRange N (fun u => apHitCount a b c w u)) := by
      apply sumRange_congr; intro w _
      rw [← sumRange_mul_left]
      exact sumRange_congr (fun u _ => by rw [apHitCount_symm])
    rw [h2]; omega
  have hle9 : sumRange N (fun u => (v u * v u) * sumRange N (fun w => apHitCount a b c u w)) ≤
      9 * (v a * v a + v b * v b + v c * v c
           + sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u)) := by
    have hall : sumRange N (fun u => v u * v u) =
        v a * v a + v b * v b + v c * v c
        + sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u) :=
      sumRange_split_three ha hb hc hab' hac' hbc' (fun u => v u * v u)
    rw [← hall, ← sumRange_mul_left]
    apply sumRange_le; intro u _
    have hm := Int.mul_le_mul_of_nonneg_left (sumRange_apHitCount_le_9 N a b c u) (sq_nn (v u))
    rw [Int.mul_comm _ 9] at hm; exact hm
  omega

/-- Every Order-1 3-AP localizing matrix of `Lasserre2Sharp10.mu10` is PSD for ALL `N : Nat`!
    Proof: `170 * quadLoc1 = 600 * (170 v0 + 8 L + 17 sOff)^2 + ...`, leaving exact integer
    Gershgorin margins `609,000 ≥ 0` on `x ∈ e` and `1,468,800 ≥ 0` on `u ∉ e`! -/
theorem quadLoc1H3_mu10_nonneg (N a b c : Nat)
    (hab : a < b) (hbc : b < c) (hc : c < N) (hap : a + c = 2 * b)
    (v0 : Int) (v : Nat → Int) :
    0 ≤ quadLoc1 N a b c mu10 v0 v := by
  let sOff := sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u)
  let sSq  := sumRange N (fun u => if u = a ∨ u = b ∨ u = c then 0 else v u * v u)
  let L := v a + v b + v c
  have hlin := quadLoc1H3_mu10_lin N a b c hab hbc hc v
  have hbilin := quadLoc1H3_mu10_bilin N a b c hab hbc hc hap v
  have hhit_bound := quadLoc1H3_mu10_hit_bound N a b c hab hbc hc v
  let Q : Int := 17 * ((10 * v0) * (10 * v0)) + 2 * (10 * v0) * (8 * L + 17 * sOff)
      + 80 * (v a * v a + v b * v b + v c * v c) + 16 * (L * sOff) + 153 * sSq + 17 * (sOff * sOff)
      + hitAll10 N a b c v
  have hq60 : quadLoc1 N a b c mu10 v0 v = 60 * Q := by
    unfold quadLoc1
    rw [locMoment3_mu10_s0, hlin, hbilin]
    dsimp only [Q]
    have e1 : v0 * v0 * 102000 = 60 * (17 * ((10 * v0) * (10 * v0))) := by
      rw [mul_const_pair 10 10 v0 v0]
      have h100 : (10 : Int) * 10 = 100 := by decide
      rw [h100]; omega
    have e2 : 2 * v0 * (4800 * L + 10200 * sOff) = 60 * (2 * (10 * v0) * (8 * L + 17 * sOff)) := by
      rw [Int.mul_add (2 * v0), Int.mul_add (2 * (10 * v0)),
          mul_const_pair 2 4800 v0 L, mul_const_pair 2 10200 v0 sOff]
      have p1 : 2 * (10 * v0) * (8 * L) = 160 * (v0 * L) := by
        have : 2 * (10 * v0) * (8 * L) = (2 * 10 * 8) * (v0 * L) := by ac_rfl
        rw [this]; rfl
      have p2 : 2 * (10 * v0) * (17 * sOff) = 340 * (v0 * sOff) := by
        have : 2 * (10 * v0) * (17 * sOff) = (2 * 10 * 17) * (v0 * sOff) := by ac_rfl
        rw [this]; rfl
      have c1 : (2 : Int) * 4800 = 9600 := by omega
      have c2 : (2 : Int) * 10200 = 20400 := by omega
      rw [p1, p2, c1, c2]; omega
    have e3 : 960 * L * sOff = 60 * (16 * (L * sOff)) := by
      have h1 : 960 * L * sOff = 960 * (L * sOff) := by ac_rfl
      rw [h1]; omega
    change v0 * v0 * 102000 + 2 * v0 * (4800 * L + 10200 * sOff) +
      (4800 * (v a * v a + v b * v b + v c * v c) + 960 * L * sOff + 9180 * sSq + 1020 * (sOff * sOff) +
       60 * hitAll10 N a b c v) = _
    rw [e1, e2, e3]; omega
  let u0 : Int := 10 * v0
  have hr1 : 17 * Q =
      (17 * u0 + 8 * L + 17 * sOff) * (17 * u0 + 8 * L + 17 * sOff)
      + 1360 * (v a * v a + v b * v b + v c * v c) - 64 * (L * L)
      + 2601 * sSq
      + 17 * hitAll10 N a b c v := by
    dsimp only [Q, u0]
    have hsq1 : (17 * (10 * v0) + 8 * L + 17 * sOff) * (17 * (10 * v0) + 8 * L + 17 * sOff) =
        289 * ((10 * v0) * (10 * v0)) + 272 * ((10 * v0) * L) + 578 * ((10 * v0) * sOff)
        + 64 * (L * L) + 272 * (L * sOff) + 289 * (sOff * sOff) := by
      rw [sq3_expand, mul_const_pair 17 17 (10 * v0) (10 * v0), mul_const_pair 8 8 L L,
          mul_const_pair 17 17 sOff sOff, mul_const_pair 17 8 (10 * v0) L,
          mul_const_pair 17 17 (10 * v0) sOff, mul_const_pair 8 17 L sOff]
      omega
    have hu0L : 2 * (10 * v0) * (8 * L + 17 * sOff) = 16 * ((10 * v0) * L) + 34 * ((10 * v0) * sOff) := by
      rw [Int.mul_add, mul_const_pair 2 8 (10 * v0) L, mul_const_pair 2 17 (10 * v0) sOff]; rfl
    rw [hsq1, hu0L]; omega
  have hL2 : L * L ≤ 3 * (v a * v a + v b * v b + v c * v c) := by
    have h1 := sq_nn (v a - v b)
    have h2 := sq_nn (v a - v c)
    have h3 := sq_nn (v b - v c)
    dsimp only [L]
    rw [sq3_expand]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h1 h2 h3
    have c1 : v a * v b = v b * v a := Int.mul_comm _ _
    have c2 : v a * v c = v c * v a := Int.mul_comm _ _
    have c3 : v b * v c = v c * v b := Int.mul_comm _ _
    omega
  have hsq_main : 0 ≤ (17 * u0 + 8 * L + 17 * sOff) * (17 * u0 + 8 * L + 17 * sOff) := sq_nn _
  have hsq_abc : 0 ≤ v a * v a + v b * v b + v c * v c := by
    have := sq_nn (v a); have := sq_nn (v b); have := sq_nn (v c); omega
  have hsq_off : 0 ≤ sSq := sumRange_nonneg (fun u _ => by split; exact Int.le_refl 0; exact sq_nn _)
  change -(2 * hitAll10 N a b c v) ≤ 18 * (v a * v a + v b * v b + v c * v c + sSq) at hhit_bound
  -- `1360 - 3 * 64 - 153 = 1015 ≥ 0` and `2601 - 153 = 2448 ≥ 0`!
  have hQ_nn : 0 ≤ Q := by omega
  rw [hq60]; omega

/-- **THEOREM 1B (Sharp Full Localizing Order-2 Lasserre Interval Barrier, ALL `N : Nat`):**
    `L_2^{loc+}(H_3(N)) ≥ N / 10` for EVERY `N : Nat`, upgrading `Lasserre2Sharp10` to full
    Order-1 3-AP localizing PSD with zero density loss! -/
theorem lasserre2_loc_interval_all_N (N : Nat) :
    ∃ (D : Nat) (μ : Supp4 → Int),
      FeasibleL2LocH3 N D μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj N μ = (N : Int) * (D : Int) :=
  ⟨60000, mu10, ⟨mu10_feasible N, fun a b c hab hbc hc hap v0 v =>
    quadLoc1H3_mu10_nonneg N a b c hab hbc hc hap v0 v⟩, mu10_nonneg, mu10_sumObj N⟩

/-! ## Section 4. Non-Vacuity & Sharpness Negative Controls -/

/-- Concrete non-vacuity for both sub-boundary full localizing barriers:
    - On `F_3^4` (`N = 81`): `L_2^{loc+}(H_3(F_3^4)) ≥ 27 > 20 = r_3(F_3^4)`,
    - On `[0, 1000)`: `L_2^{loc+}(H_3(1000)) ≥ 100`. -/
theorem lasserre2_loc_subboundary_nonvacuity :
    (FeasibleL2LocF3 4 162 (muCap 4) ∧ sumObj 81 (muCap 4) = 27 * 162) ∧
    (FeasibleL2LocH3 1000 60000 mu10 ∧ sumObj 1000 mu10 = 100 * 60000) := by
  refine ⟨⟨⟨muCap_feasible 4, fun a b c ha hb hc hab hbc hline v0 v =>
      quadLoc1F3_muCap_nonneg 4 a b c ha hb hc hab hbc hline v0 v⟩, ?_⟩,
    ⟨⟨mu10_feasible 1000, fun a b c hab hbc hc hap v0 v =>
      quadLoc1H3_mu10_nonneg 1000 a b c hab hbc hc hap v0 v⟩, ?_⟩⟩
  · have h := muCap_sumObj 4
    have h81 : (3 ^ 4 : Nat) = 81 := by decide
    rw [h81] at h; omega
  · have h := mu10_sumObj 1000; omega

/-- **Sharpness Negative Control:** On any 3-AP `{0, 1, 2}`, a uniform moment functional with
    density `p / q > 2 / 3` (i.e., `3 * p > 2 * q`) strictly violates Order-1 localizing PSD
    at the constant test vector `(v0 = 1, v = 0)`! -/
theorem loc1_sharpness_violated_above_two_thirds (p q : Int) (hgt : 2 * q < 3 * p)
    (μ : Supp4 → Int) (h0 : μ .s0 = q)
    (ha : μ (.s1 0) = p) (hb : μ (.s1 1) = p) (hc : μ (.s1 2) = p) :
    quadLoc1 3 0 1 2 μ 1 (fun _ => 0) < 0 := by
  unfold quadLoc1 locMoment3
  simp only [Supp4.insert, h0, ha, hb, hc, sumRange]
  omega

end Lasserre2LocSubBoundary
