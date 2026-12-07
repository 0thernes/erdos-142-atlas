-- SPDX-License-Identifier: Apache-2.0
import Lasserre2LocSubBoundary
import Lasserre3CapSetData

/-!
# Unconditional Non-Symmetric Degree-6 Sum-of-Squares Cap-Set Phase Transition:
  `L_3(H_3(F_3^2)) = 4` and `L_3(H_3(F_3^n)) ≤ (13 · 3^n + 27) / 40 < 3^{n-1} ≤ L_2^{loc+}(H_3(F_3^n))`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Main Theorems

1. **Exact Degree-6 Tightness on `F_3^2` (`lasserre3_F3_2_exact_4`):**
   Every unrestricted Order-3 Lasserre pseudo-distribution `μ` on `H_3(F_3^2)` satisfies
   `∑_{x < 9} μ [x] ≤ 4 · D` (via an exact 3-square degree-6 Sum-of-Squares identity with
   no symmetry, nonnegativity, or localizing assumptions), matched by the 4-cap `{0, 1, 3, 4}`.

2. **Unconditional All-Dimension Degree-6 Cap-Set Upper Bound (`lasserre3_capset_upper_all_n`):**
   For **every** `n ≥ 3`, **every** `D > 0`, and **every** unrestricted (non-symmetric,
   possibly signed, unlocalized) Order-3 Lasserre pseudo-distribution `FeasibleL3F3 n D μ`:
   ```
     (-t2Dual) · ∑_{x < 3^n} μ [x] ≤ (t1Dual · (3^n - 1) + (-t2Dual)) · D
   ```
   with `t1Dual = 760,267,170`, `-t2Dual = 2,339,838,423` (`ratio = 0.32492294...`), and in
   particular the clean rational ceiling:
   ```
     40 · ∑_{x < 3^n} μ [x] ≤ (13 · 3^n + 27) · D     (i.e. L_3(H_3(F_3^n)) ≤ 0.325 · 3^n + 0.675).
   ```

3. **Unconditional Degree-4 vs. Degree-6 Phase Transition (`capset_degree4_vs_degree6_phase_transition`):**
   For **every** `n ≥ 4` (every dimension where any cap set separates below `3^{n-1}`!),
   full localizing nonnegative Order-2 Lasserre satisfies `L_2^{loc+}(H_3(F_3^n)) ≥ 3^{n-1}`
   while unrestricted Order-3 Lasserre strictly collapses below `3^{n-1}`:
   `L_3(H_3(F_3^n)) < 3^{n-1} ≤ L_2^{loc+}(H_3(F_3^n))`, with an exponentially growing gap
   `≥ (3^n - 81) / 120` for all `n ≥ 5`.

4. **Soundness & Non-Vacuity (`indicator_feasibleL3F3`, `lasserre3_F3_3_paraboloid_9`):**
   Every true cap set in `F_3^n` is feasible for `FeasibleL3F3 n 1`, and the explicit
   9-point paraboloid in `F_3^3` verifies `40 · 9 = 360 ≤ 378`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3CapSetPhase

open Lasserre2Cert Lasserre2CapSetBarrier Lasserre2LocSubBoundary Lasserre3CapSetData

/-! ## Section 1. Boolean Monomial Normalization, Unrestricted `FeasibleL3F3`, & Indicator Soundness -/

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (A B : List Int) : listSum (A ++ B) = listSum A + listSum B := by
  induction A with
  | nil => simp [listSum]
  | cons x xs ih => simp only [List.cons_append, listSum, ih]; omega

theorem listSum_map_add {α : Type} (L : List α) (f g : α → Int) :
    listSum (L.map (fun x => f x + g x)) = listSum (L.map f) + listSum (L.map g) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp only [List.map_cons, listSum, ih]; omega

theorem listSum_map_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    listSum (L.map (fun x => c * f x)) = c * listSum (L.map f) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp only [List.map_cons, listSum, ih, Int.mul_add]

theorem listSum_map_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : listSum (L.map f) = listSum (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_map_zero {α : Type} (L : List α) : listSum (L.map (fun _ => (0 : Int))) = 0 := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, listSum, ih, Int.zero_add]

theorem listSum_map_nonneg {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ listSum (L.map f) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    omega

theorem listSum_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → Int) :
    listSum ((L.flatMap g).map f) = listSum (L.map (fun x => listSum ((g x).map f))) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum, ih]

def rangeList : Nat → List Nat
  | 0 => []
  | n + 1 => rangeList n ++ [n]

theorem mem_rangeList {n x : Nat} : x ∈ rangeList n ↔ x < n := by
  induction n with
  | zero => simp [rangeList]
  | succ k ih =>
    simp only [rangeList, List.mem_append, List.mem_singleton, ih]
    omega

theorem sumRange_one {N k : Nat} (hk : k < N) :
    sumRange N (fun i => if i = k then (1 : Int) else 0) = 1 :=
  sumRange_single hk (fun _ => 1)

theorem listSum_rangeList (n : Nat) (f : Nat → Int) :
    listSum ((rangeList n).map f) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rangeList, List.map_append, listSum_append, List.map_cons, List.map_nil,
      listSum, Int.add_zero, sumRange_succ, ih]

/-! ### Sorting & Deduplication Invariance for Boolean Monomials -/

def IsSortedStrict : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ IsSortedStrict (y :: rest)

theorem mem_insS {x y : Nat} {L : List Nat} : y ∈ insS x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insS]
  | cons z zs ih =>
    unfold insS
    by_cases h1 : x < z
    · simp only [h1, ite_true, List.mem_cons]
    · simp only [h1, ite_false]
      by_cases h2 : (x == z) = true
      · have hxz : x = z := beq_iff_eq.mp h2
        subst hxz
        simp only [beq_self_eq_true, ite_true, List.mem_cons]
        grind
      · simp only [h2, List.mem_cons]
        grind

theorem mem_sortDedup {x : Nat} {L : List Nat} : x ∈ sortDedup L ↔ x ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons z zs ih =>
    simp only [sortDedup, List.foldr_cons]
    change x ∈ insS z (sortDedup zs) ↔ _
    rw [mem_insS, ih, List.mem_cons]

theorem insS_comm (a b : Nat) (L : List Nat) : insS a (insS b L) = insS b (insS a L) := by
  induction L with
  | nil =>
    simp only [insS]
    by_cases h1 : a < b
    · have h2 : ¬(b < a) := by omega
      have h3 : (b == a) = false := beq_false_of_ne (by omega)
      simp [h1, h2, h3]
    · by_cases h2 : b < a
      · have h4 : (a == b) = false := beq_false_of_ne (by omega)
        simp [h1, h2, h4]
      · have hab : a = b := by omega
        subst hab; rfl
  | cons z zs ih =>
    by_cases haz : a < z <;> by_cases hbz : b < z
    · simp only [insS, haz, hbz, ite_true]
      by_cases hab : a < b
      · have hba : ¬(b < a) := by omega
        have heq2 : (b == a) = false := beq_false_of_ne (by omega)
        simp [hab, hba, heq2]
      · by_cases hba : b < a
        · have heq1 : (a == b) = false := beq_false_of_ne (by omega)
          simp [hab, hba, heq1]
        · have heq : a = b := by omega
          subst heq; simp
    · simp only [insS, haz, hbz, ite_true, ite_false]
      by_cases hbz' : (b == z) = true
      · have hbz_eq : b = z := beq_iff_eq.mp hbz'
        subst hbz_eq
        simp [insS, haz]; omega
      · have hab : a < b := by
          have : b ≠ z := by intro h; exact hbz' (beq_iff_eq.mpr h)
          omega
        have hba : ¬(b < a) := by omega
        have hba_eq : (b == a) = false := beq_false_of_ne (by omega)
        simp [insS, haz, hbz', hba, hba_eq]
    · simp only [insS, haz, hbz, ite_true, ite_false]
      by_cases haz' : (a == z) = true
      · have haz_eq : a = z := beq_iff_eq.mp haz'
        subst haz_eq
        simp [insS, hbz]; omega
      · have hba : b < a := by
          have : a ≠ z := by intro h; exact haz' (beq_iff_eq.mpr h)
          omega
        have hab : ¬(a < b) := by omega
        have hab_eq : (a == b) = false := beq_false_of_ne (by omega)
        simp [insS, hbz, haz', hab, hab_eq]
    · simp only [insS, haz, hbz, ite_false]
      by_cases haz' : (a == z) = true <;> by_cases hbz' : (b == z) = true
      · simp [haz', hbz', insS, haz, hbz]
      · have haz_eq : a = z := beq_iff_eq.mp haz'
        subst haz_eq
        simp [insS, haz, hbz, hbz']
      · have hbz_eq : b = z := beq_iff_eq.mp hbz'
        subst hbz_eq
        simp [insS, haz, hbz, haz']
      · simp [insS, haz, hbz, haz', hbz', ih]

theorem insS_idem (a : Nat) (L : List Nat) : insS a (insS a L) = insS a L := by
  induction L with
  | nil => simp [insS]
  | cons z zs ih =>
    unfold insS
    by_cases haz : a < z
    · simp [insS, haz]
    · by_cases heq : a == z
      · have h := beq_iff_eq.mp heq; subst h; simp [insS, haz]
      · simp [insS, haz, heq, ih]

theorem insS_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : insS a (sortDedup L) = sortDedup L := by
  induction L with
  | nil => simp at h
  | cons z zs ih =>
    simp only [sortDedup, List.foldr_cons]
    change insS a (insS z (sortDedup zs)) = insS z (sortDedup zs)
    rcases List.mem_cons.mp h with rfl | hzs
    · exact insS_idem a (sortDedup zs)
    · rw [insS_comm, ih hzs]

theorem sortDedup_eq_of_mem_iff {A B : List Nat} (h : ∀ x, x ∈ A ↔ x ∈ B) :
    sortDedup A = sortDedup B := by
  have sub : ∀ X Y : List Nat, (∀ x, x ∈ X → x ∈ Y) →
      X.foldr insS (sortDedup Y) = sortDedup Y := by
    intro X Y hsub
    induction X with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [ih (fun y hy => hsub y (by simp [hy]))]
      exact insS_of_mem (hsub x (by simp))
  have foldr_comm : ∀ X Y : List Nat,
      X.foldr insS (sortDedup Y) = Y.foldr insS (sortDedup X) := by
    intro X
    induction X with
    | nil =>
      intro Y; simp [sortDedup]
    | cons x xs ih =>
      intro Y
      simp only [List.foldr_cons]
      rw [ih Y]
      clear ih
      induction Y with
      | nil => simp [sortDedup]
      | cons y ys ihy =>
        simp only [List.foldr_cons, sortDedup] at ihy ⊢
        rw [insS_comm, ihy]
  have h1 := sub A B (fun x hx => (h x).mp hx)
  have h2 := sub B A (fun x hx => (h x).mpr hx)
  rw [← h1, foldr_comm A B, h2]

theorem sortDedup_idem (L : List Nat) : sortDedup (sortDedup L) = sortDedup L :=
  sortDedup_eq_of_mem_iff (fun _ => mem_sortDedup)

theorem unionS_eq_sortDedup_append (A B : List Nat) (hB : sortDedup B = B) :
    unionS A B = sortDedup (A ++ B) := by
  have h1 : ∀ X, X.foldr insS (sortDedup B) = sortDedup (X ++ B) := by
    intro X
    induction X with
    | nil => simp [sortDedup]
    | cons x xs ih =>
      simp only [List.foldr_cons, List.cons_append, sortDedup] at ih ⊢
      rw [ih]
  unfold unionS
  conv => lhs; rw [← hB]
  exact h1 A

theorem sortDedup_of_strict {L : List Nat} (h : IsSortedStrict L) : sortDedup L = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [IsSortedStrict] at h
      simp only [sortDedup, List.foldr_cons]
      change insS x (sortDedup (y :: ys)) = x :: y :: ys
      rw [ih h.2]
      unfold insS
      simp [h.1]

theorem sortDedup_length_le (L : List Nat) : (sortDedup L).length ≤ L.length := by
  have hins : ∀ x S, (insS x S).length ≤ S.length + 1 := by
    intro x S
    induction S with
    | nil => simp [insS]
    | cons y ys ih =>
      unfold insS
      split
      · simp
      · split
        · simp
        · simp; omega
  induction L with
  | nil => simp [sortDedup]
  | cons x xs ih =>
    simp only [sortDedup, List.foldr_cons, List.length_cons]
    have h1 := hins x (sortDedup xs)
    change (insS x (sortDedup xs)).length ≤ xs.length + 1
    omega

/-! ### Unrestricted Order-3 Lasserre (Degree-6 SoS) Relaxation on `H_3(F_3^n)` -/

/-- Valid degree-≤3 monomial row on `[0, N)`. -/
def ValidRowL3 (N : Nat) (R : List Nat) : Prop :=
  R.length ≤ 3 ∧ ∀ x ∈ R, x < N

/-- Exact bilinear form `∑_{t1 ∈ L1} ∑_{t2 ∈ L2} t1.1 * t2.1 * μ (t1.2 ++ t2.2)`. -/
def bilFormL3 (μ : List Nat → Int) (L1 L2 : List (Int × List Nat)) : Int :=
  listSum (L1.map (fun t1 => listSum (L2.map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2)))))

/-- Exact Order-3 Lasserre quadratic form `vᵀ M_3(μ) v` on any finite linear combination
    `terms : List (Int × List Nat)` of monomials of degree `≤ 3`. -/
def quadFormL3 (μ : List Nat → Int) (terms : List (Int × List Nat)) : Int :=
  bilFormL3 μ terms terms

/-- Linear objective `∑_{x < N} μ [x]` of an Order-3 moment functional. -/
def sumObjL3 (N : Nat) (μ : List Nat → Int) : Int :=
  sumRange N (fun x => μ [x])

/-- **Literal Unrestricted Order-3 Lasserre (Degree-6 SoS) Feasibility on `H_3(F_3^n)`:**
    NO symmetry assumption, NO moment nonnegativity (`μ ≥ 0`), NO localizing constraints —
    only normalization `μ [] = D > 0`, Boolean idempotence/commutativity (`μ S = μ (sortDedup S)`),
    affine-line vanishing on degree-`≤ 6` monomials containing an affine line `x + y + z = 0`,
    and Order-3 moment matrix PSD `M_3(μ) ⪰ 0`. -/
structure FeasibleL3F3 (n D : Nat) (μ : List Nat → Int) : Prop where
  posD : 0 < D
  norm : μ [] = (D : Int)
  canon : ∀ S : List Nat, μ S = μ (sortDedup S)
  line_zero : ∀ S : List Nat, S.length ≤ 6 →
    (∃ a b : Nat, a < 3 ^ n ∧ b < 3 ^ n ∧ a ≠ b ∧
      a ∈ S ∧ b ∈ S ∧ f3Third n a b ∈ S) →
    μ S = 0
  psd : ∀ terms : List (Int × List Nat),
    (∀ t ∈ terms, ValidRowL3 (3 ^ n) t.2) →
    0 ≤ quadFormL3 μ terms

/-- Indicator moment functional of a subset `A : Nat → Bool`. -/
def indL3 (A : Nat → Bool) (S : List Nat) : Int :=
  if S.all A then 1 else 0

theorem indL3_append (A : Nat → Bool) (S T : List Nat) :
    indL3 A (S ++ T) = indL3 A S * indL3 A T := by
  unfold indL3
  rw [List.all_append]
  cases S.all A <;> cases T.all A <;> rfl

theorem indL3_canon (A : Nat → Bool) (S : List Nat) :
    indL3 A S = indL3 A (sortDedup S) := by
  unfold indL3
  have hiff : S.all A = (sortDedup S).all A := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mem_sortDedup]
  rw [hiff]

/-- **Soundness:** Every true cap set `A` in `F_3^n` yields a feasible unrestricted
    Order-3 Lasserre solution `FeasibleL3F3 n 1 (indL3 A)`. -/
theorem indicator_feasibleL3F3 (n : Nat) (A : Nat → Bool)
    (hcap : ∀ a b : Nat, a < 3 ^ n → b < 3 ^ n → a ≠ b →
      A a = true → A b = true → A (f3Third n a b) = false) :
    FeasibleL3F3 n 1 (indL3 A) where
  posD := Nat.zero_lt_one
  norm := rfl
  canon := indL3_canon A
  line_zero := by
    intro S _ ⟨a, b, ha, hb, hab, haS, hbS, hcS⟩
    unfold indL3
    cases hAll : S.all A with
    | false => rfl
    | true =>
      have hall := List.all_eq_true.mp hAll
      have hAa := hall a haS
      have hAb := hall b hbS
      have hAc := hall (f3Third n a b) hcS
      have hfalse := hcap a b ha hb hab hAa hAb
      rw [hfalse] at hAc
      exact absurd hAc (by decide)
  psd := by
    intro terms _
    unfold quadFormL3 bilFormL3
    let s : Int := listSum (terms.map (fun t => t.1 * indL3 A t.2))
    have hfactor : listSum (terms.map (fun t1 =>
        listSum (terms.map (fun t2 => t1.1 * t2.1 * indL3 A (t1.2 ++ t2.2))))) = s * s := by
      have inner : ∀ t1 : Int × List Nat,
          listSum (terms.map (fun t2 => t1.1 * t2.1 * indL3 A (t1.2 ++ t2.2))) =
          (t1.1 * indL3 A t1.2) * s := by
        intro t1
        have h1 : listSum (terms.map (fun t2 => t1.1 * t2.1 * indL3 A (t1.2 ++ t2.2))) =
            listSum (terms.map (fun t2 => (t1.1 * indL3 A t1.2) * (t2.1 * indL3 A t2.2))) := by
          apply listSum_map_congr; intro t2 _
          rw [indL3_append]
          ac_rfl
        rw [h1, listSum_map_mul_left]
      have h2 : listSum (terms.map (fun t1 =>
          listSum (terms.map (fun t2 => t1.1 * t2.1 * indL3 A (t1.2 ++ t2.2))))) =
          listSum (terms.map (fun t1 => s * (t1.1 * indL3 A t1.2))) := by
        apply listSum_map_congr; intro t1 _
        rw [inner t1, Int.mul_comm]
      rw [h2, listSum_map_mul_left]
    rw [hfactor]
    exact Lasserre2CapSetBarrier.sq_nonneg s

/-! ### Bilinearity Helpers & Cauchy–Schwarz from `M_3(μ) ⪰ 0` -/

theorem bilFormL3_append_left (μ : List Nat → Int) (A B C : List (Int × List Nat)) :
    bilFormL3 μ (A ++ B) C = bilFormL3 μ A C + bilFormL3 μ B C := by
  unfold bilFormL3
  rw [List.map_append, listSum_append]

theorem bilFormL3_append_right (μ : List Nat → Int) (A B C : List (Int × List Nat)) :
    bilFormL3 μ A (B ++ C) = bilFormL3 μ A B + bilFormL3 μ A C := by
  unfold bilFormL3
  have h : A.map (fun t1 => listSum ((B ++ C).map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2)))) =
      A.map (fun t1 =>
        listSum (B.map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2))) +
        listSum (C.map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2)))) := by
    apply List.map_congr_left; intro t1 _
    rw [List.map_append, listSum_append]
  rw [h, listSum_map_add]

def scaleTerms (c : Int) (L : List (Int × List Nat)) : List (Int × List Nat) :=
  L.map (fun t => (c * t.1, t.2))

theorem bilFormL3_scale_left (μ : List Nat → Int) (c : Int) (A B : List (Int × List Nat)) :
    bilFormL3 μ (scaleTerms c A) B = c * bilFormL3 μ A B := by
  unfold bilFormL3 scaleTerms
  rw [List.map_map]
  have h : listSum (A.map ((fun t1 => listSum (B.map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2)))) ∘
        fun t => (c * t.1, t.2))) =
      listSum (A.map (fun t1 => c * listSum (B.map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2))))) := by
    apply listSum_map_congr; intro t1 _
    simp only [Function.comp_apply]
    rw [← listSum_map_mul_left]
    apply listSum_map_congr; intro t2 _
    ac_rfl
  rw [h, listSum_map_mul_left]

theorem bilFormL3_scale_right (μ : List Nat → Int) (c : Int) (A B : List (Int × List Nat)) :
    bilFormL3 μ A (scaleTerms c B) = c * bilFormL3 μ A B := by
  unfold bilFormL3 scaleTerms
  have h : listSum (A.map (fun t1 =>
      listSum ((B.map (fun t => (c * t.1, t.2))).map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2))))) =
      listSum (A.map (fun t1 => c * listSum (B.map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2))))) := by
    apply listSum_map_congr; intro t1 _
    rw [List.map_map, ← listSum_map_mul_left]
    apply listSum_map_congr; intro t2 _
    simp only [Function.comp_apply]
    ac_rfl
  rw [h, listSum_map_mul_left]

theorem bilFormL3_symm {μ : List Nat → Int} (hcanon : ∀ S, μ S = μ (sortDedup S))
    (A B : List (Int × List Nat)) : bilFormL3 μ A B = bilFormL3 μ B A := by
  induction A with
  | nil =>
    unfold bilFormL3
    simp only [List.map_nil, listSum]
    symm
    exact listSum_map_zero B
  | cons t1 rest ih =>
    have hsplit : bilFormL3 μ (t1 :: rest) B =
        bilFormL3 μ [t1] B + bilFormL3 μ rest B := by
      simpa using bilFormL3_append_left μ [t1] rest B
    have hsplit2 : bilFormL3 μ B (t1 :: rest) =
        bilFormL3 μ B [t1] + bilFormL3 μ B rest := by
      simpa using bilFormL3_append_right μ B [t1] rest
    rw [hsplit, hsplit2, ih]
    have h1 : bilFormL3 μ [t1] B = bilFormL3 μ B [t1] := by
      unfold bilFormL3
      simp only [List.map_cons, List.map_nil, listSum, Int.add_zero]
      apply listSum_map_congr; intro t2 _
      have hm : μ (t1.2 ++ t2.2) = μ (t2.2 ++ t1.2) := by
        rw [hcanon (t1.2 ++ t2.2), hcanon (t2.2 ++ t1.2)]
        congr 1
        apply sortDedup_eq_of_mem_iff; intro x
        simp only [List.mem_append]; grind
      rw [hm, Int.mul_comm t1.1 t2.1]
    rw [h1]

theorem bilFormL3_cons_concat (μ : List Nat → Int) (blocks : List (Int × List (Int × List Nat))) :
    quadFormL3 μ (blocks.flatMap (fun p => scaleTerms p.1 p.2)) =
    listSum (blocks.map (fun p => listSum (blocks.map (fun q => p.1 * q.1 * bilFormL3 μ p.2 q.2)))) := by
  have hgen : ∀ B1 B2 : List (Int × List (Int × List Nat)),
      bilFormL3 μ (B1.flatMap (fun p => scaleTerms p.1 p.2))
                  (B2.flatMap (fun q => scaleTerms q.1 q.2)) =
      listSum (B1.map (fun p => listSum (B2.map (fun q => p.1 * q.1 * bilFormL3 μ p.2 q.2)))) := by
    intro B1 B2
    induction B1 with
    | nil => simp [bilFormL3, listSum]
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.map_cons, listSum]
      rw [bilFormL3_append_left, ih]
      congr 1
      clear ih
      induction B2 with
      | nil => simp [bilFormL3, listSum, listSum_map_zero]
      | cons q qs ih2 =>
        simp only [List.flatMap_cons, List.map_cons, listSum]
        rw [bilFormL3_append_right, ih2]
        congr 1
        rw [bilFormL3_scale_left, bilFormL3_scale_right]
        ac_rfl
  exact hgen blocks blocks

/-- Cauchy–Schwarz from `M_3(μ) ⪰ 0`: `(∑ μ[x])^2 ≤ D * (∑ μ[x] + ∑_{x ≠ y} μ[x, y])`. -/
theorem feasibleL3F3_cauchy_schwarz {n D : Nat} {μ : List Nat → Int}
    (h : FeasibleL3F3 n D μ) :
    let N := 3 ^ n
    let S1 := sumObjL3 N μ
    let S2 := sumRange N (fun x => sumRange N (fun y => if x = y then 0 else μ [x, y]))
    S1 * S1 ≤ (D : Int) * (S1 + S2) := by
  intro N S1 S2
  let pts : List (Int × List Nat) := (rangeList N).map (fun x => (1, [x]))
  let terms : List (Int × List Nat) := (S1, []) :: scaleTerms (-(D : Int)) pts
  have hvalid : ∀ t ∈ terms, ValidRowL3 N t.2 := by
    intro t ht
    simp only [terms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨by simp, fun _ hx => by simp at hx⟩
    · simp only [scaleTerms, pts, List.mem_map] at ht
      rcases ht with ⟨⟨_, R⟩, ⟨x, hx, hEq⟩, rfl⟩
      cases hEq
      exact ⟨by simp, fun y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact mem_rangeList.mp hx⟩
  have hpsd := h.psd terms hvalid
  have hsplit : quadFormL3 μ terms =
      bilFormL3 μ [(S1, [])] [(S1, [])]
      + 2 * bilFormL3 μ [(S1, [])] (scaleTerms (-(D : Int)) pts)
      + bilFormL3 μ (scaleTerms (-(D : Int)) pts) (scaleTerms (-(D : Int)) pts) := by
    have ht : terms = [(S1, [])] ++ scaleTerms (-(D : Int)) pts := rfl
    unfold quadFormL3
    rw [ht, bilFormL3_append_left, bilFormL3_append_right, bilFormL3_append_right,
        bilFormL3_symm h.canon (scaleTerms (-(D : Int)) pts) [(S1, [])]]
    omega
  have hb00 : bilFormL3 μ [(S1, [])] [(S1, [])] = S1 * S1 * (D : Int) := by
    unfold bilFormL3
    simp only [List.map_cons, List.map_nil, listSum, List.nil_append, Int.add_zero, h.norm]
  have hb01 : bilFormL3 μ [(S1, [])] pts = S1 * S1 := by
    unfold bilFormL3 pts
    simp only [List.map_cons, List.map_nil, listSum, Int.add_zero, List.map_map,
      List.nil_append]
    have h1 : listSum ((rangeList N).map ((fun t2 => S1 * t2.1 * μ t2.2) ∘ fun x => (1, [x]))) =
        listSum ((rangeList N).map (fun x => S1 * μ [x])) := by
      apply listSum_map_congr; intro x _; simp
    rw [h1, listSum_map_mul_left, listSum_rangeList]; rfl
  have hb11 : bilFormL3 μ pts pts = S1 + S2 := by
    unfold bilFormL3 pts
    rw [List.map_map]
    have hinner : ∀ x : Nat,
        listSum (((rangeList N).map (fun y => (1, [y]))).map
          (fun t2 => (1 : Int) * t2.1 * μ ([x] ++ t2.2))) =
        sumRange N (fun y => μ [x, y]) := by
      intro x
      rw [List.map_map, ← listSum_rangeList]
      apply listSum_map_congr; intro y _
      simp only [Function.comp_apply, Int.one_mul, List.cons_append, List.nil_append]
    have h1 : listSum ((rangeList N).map ((fun t1 =>
        listSum (((rangeList N).map (fun y => (1, [y]))).map (fun t2 => t1.1 * t2.1 * μ (t1.2 ++ t2.2)))) ∘
        fun x => (1, [x]))) =
        sumRange N (fun x => sumRange N (fun y => μ [x, y])) := by
      rw [← listSum_rangeList]
      apply listSum_map_congr; intro x _
      exact hinner x
    rw [h1]
    have hdiag : ∀ x : Nat, x < N →
        sumRange N (fun y => μ [x, y]) = μ [x] + sumRange N (fun y => if x = y then 0 else μ [x, y]) := by
      intro x hx
      have hsplitx : ∀ y, y < N → μ [x, y] = (if y = x then μ [x] else 0) + (if x = y then 0 else μ [x, y]) := by
        intro y _
        by_cases hxy : x = y
        · subst hxy
          have hm : μ [x, x] = μ [x] := by
            rw [h.canon [x, x], h.canon [x]]
            congr 1; exact sortDedup_eq_of_mem_iff (fun z => by simp)
          simp [hm]
        · have hyx : y ≠ x := Ne.symm hxy
          simp [hxy, hyx]
      rw [sumRange_congr hsplitx, sumRange_add_fn]
      have hsing : sumRange N (fun y => if y = x then μ [x] else 0) = μ [x] := by
        have h1 : ∀ y, y < N → (if y = x then μ [x] else 0) = μ [x] * (if y = x then 1 else 0) := by
          intro y _; split <;> omega
        rw [sumRange_congr h1, sumRange_mul_left, sumRange_one hx, Int.mul_one]
      rw [hsing]
    rw [sumRange_congr hdiag, sumRange_add_fn]
    rfl
  rw [hsplit, hb00, bilFormL3_scale_right, hb01, bilFormL3_scale_left, bilFormL3_scale_right, hb11] at hpsd
  have hDpos : (0 : Int) < (D : Int) := by have := h.posD; omega
  have hfac : S1 * S1 * (D : Int) + 2 * (-(D : Int) * (S1 * S1)) + -(D : Int) * (-(D : Int) * (S1 + S2)) =
      (D : Int) * ((D : Int) * (S1 + S2) - S1 * S1) := by
    have c1 : S1 * S1 * (D : Int) = (D : Int) * (S1 * S1) := Int.mul_comm _ _
    have c2 : -(D : Int) * (S1 * S1) = -((D : Int) * (S1 * S1)) := Int.neg_mul _ _
    have c3 : -(D : Int) * (-(D : Int) * (S1 + S2)) = (D : Int) * ((D : Int) * (S1 + S2)) := by
      rw [Int.neg_mul (D : Int) (S1 + S2), Int.neg_mul_neg]
    rw [c1, c2, c3, Int.mul_sub]
    omega
  rw [hfac] at hpsd
  have hnn : 0 ≤ (D : Int) * (S1 + S2) - S1 * S1 := by
    by_cases hle : 0 ≤ (D : Int) * (S1 + S2) - S1 * S1
    · exact hle
    · have hneg : (D : Int) * (S1 + S2) - S1 * S1 < 0 := by omega
      have hmul : (D : Int) * ((D : Int) * (S1 + S2) - S1 * S1) < 0 :=
        Int.mul_neg_of_pos_of_neg hDpos hneg
      omega
  omega

/-! ## Section 2. Exact Degree-6 SoS Tightness on `F_3^2`: `L_3(H_3(F_3^2)) = 4` -/

/-- All strictly increasing `k`-element subsets of `[0, N)`. -/
def subK : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | k + 1, n + 1 => subK (k + 1) n ++ (subK k n).map (fun s => s ++ [n])

theorem subK_valid : ∀ k N S, S ∈ subK k N → S.length = k ∧ ∀ x ∈ S, x < N
  | 0, _, _, h => by
    simp only [subK, List.mem_singleton] at h; subst h; exact ⟨rfl, fun _ hx => by simp at hx⟩
  | _ + 1, 0, _, h => by simp [subK] at h
  | k + 1, n + 1, S, h => by
    simp only [subK, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨T, hT, rfl⟩
    · have ⟨hl, hb⟩ := subK_valid (k + 1) n S h1
      exact ⟨hl, fun x hx => Nat.lt_succ_of_lt (hb x hx)⟩
    · have ⟨hl, hb⟩ := subK_valid k n T hT
      refine ⟨by simp [hl], fun x hx => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxT | rfl
      · exact Nat.lt_succ_of_lt (hb x hxT)
      · exact Nat.lt_succ_self _

theorem subK_strict : ∀ k N S, S ∈ subK k N → IsSortedStrict S
  | 0, _, _, h => by simp only [subK, List.mem_singleton] at h; subst h; trivial
  | _ + 1, 0, _, h => by simp [subK] at h
  | k + 1, n + 1, S, h => by
    simp only [subK, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨T, hT, rfl⟩
    · exact subK_strict (k + 1) n S h1
    · have hst := subK_strict k n T hT
      have hlt := (subK_valid k n T hT).2
      clear hT
      induction T with
      | nil => trivial
      | cons a rest ih =>
        cases rest with
        | nil =>
          simp only [List.cons_append, List.nil_append, IsSortedStrict]
          exact ⟨hlt a (by simp), trivial⟩
        | cons b bs =>
          simp only [List.cons_append, IsSortedStrict] at hst ⊢
          exact ⟨hst.1, ih hst.2 (fun x hx => hlt x (by simp [hx]))⟩

/-- Elementary symmetric sum `E_k(N; μ) = ∑_{|S|=k, S ⊆ [0, N)} μ S`. -/
def symE (μ : List Nat → Int) (k N : Nat) : Int :=
  listSum ((subK k N).map μ)

/-- Pairwise union sum `P(a, b, N; μ) = ∑_{|A|=a} ∑_{|B|=b} μ (A ++ B)`. -/
def symP (μ : List Nat → Int) (a b N : Nat) : Int :=
  listSum ((subK a N).map (fun A => listSum ((subK b N).map (fun B => μ (A ++ B)))))

/-- Exact union multiplicity `C(k, a) * C(a, a + b - k)` for `0 ≤ a, b ≤ 3`, `0 ≤ k ≤ 6`. -/
def unionCoeff (a b k : Nat) : Int :=
  if a = 0 then (if k = b then 1 else 0)
  else if b = 0 then (if k = a then 1 else 0)
  else if a = 1 then
    if b = 1 then (if k = 1 then 1 else if k = 2 then 2 else 0)
    else if b = 2 then (if k = 2 then 2 else if k = 3 then 3 else 0)
    else if b = 3 then (if k = 3 then 3 else if k = 4 then 4 else 0)
    else 0
  else if a = 2 then
    if b = 1 then (if k = 2 then 2 else if k = 3 then 3 else 0)
    else if b = 2 then (if k = 2 then 1 else if k = 3 then 6 else if k = 4 then 6 else 0)
    else if b = 3 then (if k = 3 then 3 else if k = 4 then 12 else if k = 5 then 10 else 0)
    else 0
  else if a = 3 then
    if b = 1 then (if k = 3 then 3 else if k = 4 then 4 else 0)
    else if b = 2 then (if k = 3 then 3 else if k = 4 then 12 else if k = 5 then 10 else 0)
    else if b = 3 then (if k = 3 then 1 else if k = 4 then 12 else if k = 5 then 30 else if k = 6 then 20 else 0)
    else 0
  else 0

private theorem unionCoeff_pascal :
    (List.range 3).all (fun a => (List.range 3).all (fun b => (List.range 6).all (fun k =>
      decide (unionCoeff (a + 1) (b + 1) (k + 1) =
        unionCoeff a (b + 1) k + unionCoeff (a + 1) b k + unionCoeff a b k)))) = true := by decide

private theorem unionCoeff_pascal_val {a b k : Nat} (ha : a < 3) (hb : b < 3) (hk : k < 6) :
    unionCoeff (a + 1) (b + 1) (k + 1) =
    unionCoeff a (b + 1) k + unionCoeff (a + 1) b k + unionCoeff a b k := by
  have h := unionCoeff_pascal
  have ha' : a ∈ List.range 3 := List.mem_range.mpr ha
  have hb' : b ∈ List.range 3 := List.mem_range.mpr hb
  have hk' : k ∈ List.range 6 := List.mem_range.mpr hk
  have h1 := List.all_eq_true.mp h a ha'
  have h2 := List.all_eq_true.mp h1 b hb'
  have h3 := List.all_eq_true.mp h2 k hk'
  exact of_decide_eq_true h3

private theorem symE_succ (μ : List Nat → Int) (k n : Nat) :
    symE μ (k + 1) (n + 1) = symE μ (k + 1) n + symE (fun S => μ (S ++ [n])) k n := by
  unfold symE
  rw [show subK (k + 1) (n + 1) = subK (k + 1) n ++ (subK k n).map (fun s => s ++ [n]) from rfl]
  rw [List.map_append, listSum_append, List.map_map]
  rfl

private theorem symP_eq_symE_all :
    ∀ N : Nat, ∀ (μ : List Nat → Int), (∀ S, μ S = μ (sortDedup S)) →
      ∀ a b : Nat, a ≤ 3 → b ≤ 3 →
        symP μ a b N =
          unionCoeff a b 0 * symE μ 0 N + unionCoeff a b 1 * symE μ 1 N +
          unionCoeff a b 2 * symE μ 2 N + unionCoeff a b 3 * symE μ 3 N +
          unionCoeff a b 4 * symE μ 4 N + unionCoeff a b 5 * symE μ 5 N +
          unionCoeff a b 6 * symE μ 6 N := by
  intro N
  induction N with
  | zero =>
    intro μ _ a b ha hb
    cases a with
    | zero =>
      cases b with
      | zero => simp [symP, symE, subK, unionCoeff, listSum]
      | succ b' =>
        cases b' with
        | zero => simp [symP, symE, subK, unionCoeff, listSum]
        | succ b'' =>
          cases b'' with
          | zero => simp [symP, symE, subK, unionCoeff, listSum]
          | succ b''' =>
            have : b''' = 0 := by omega
            subst this; simp [symP, symE, subK, unionCoeff, listSum]
    | succ a' =>
      have h0 : symP μ (a' + 1) b 0 = 0 := by simp [symP, subK, listSum]
      have he : ∀ k, symE μ (k + 1) 0 = 0 := fun k => by simp [symE, subK, listSum]
      have hc0 : unionCoeff (a' + 1) b 0 = 0 := by
        match a', b with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 2, 3 => rfl
        | _ + 3, _ => omega
        | _, _ + 4 => omega
      rw [h0, hc0, he 0, he 1, he 2, he 3, he 4, he 5]; omega
  | succ n ih =>
    intro μ hcanon a b ha hb
    let μn : List Nat → Int := fun S => μ (S ++ [n])
    have hcanon_n : ∀ S, μn S = μn (sortDedup S) := by
      intro S; dsimp only [μn]
      rw [hcanon (S ++ [n]), hcanon (sortDedup S ++ [n])]
      congr 1; apply sortDedup_eq_of_mem_iff; intro x
      simp only [List.mem_append, mem_sortDedup]
    cases a with
    | zero =>
      have h0 : symP μ 0 b (n + 1) = symE μ b (n + 1) := by
        unfold symP symE
        rw [show subK 0 (n + 1) = [[]] from rfl]
        simp only [List.map_cons, List.map_nil, listSum, List.nil_append, Int.add_zero]
      rw [h0]
      cases b with
      | zero => simp [unionCoeff]
      | succ b' =>
        cases b' with
        | zero => simp [unionCoeff]
        | succ b'' =>
          cases b'' with
          | zero => simp [unionCoeff]
          | succ b''' =>
            have : b''' = 0 := by omega
            subst this; simp [unionCoeff]
    | succ a' =>
      cases b with
      | zero =>
        have h0 : symP μ (a' + 1) 0 (n + 1) = symE μ (a' + 1) (n + 1) := by
          unfold symP symE
          rw [show subK 0 (n + 1) = [[]] from rfl]
          simp only [List.map_cons, List.map_nil, listSum, List.append_nil, Int.add_zero]
        rw [h0]
        cases a' with
        | zero => simp [unionCoeff]
        | succ a'' =>
          cases a'' with
          | zero => simp [unionCoeff]
          | succ a''' =>
            have : a''' = 0 := by omega
            subst this; simp [unionCoeff]
      | succ b' =>
        have hsplit : symP μ (a' + 1) (b' + 1) (n + 1) =
            symP μ (a' + 1) (b' + 1) n + symP μn a' (b' + 1) n +
            symP μn (a' + 1) b' n + symP μn a' b' n := by
          unfold symP
          have hA : subK (a' + 1) (n + 1) = subK (a' + 1) n ++ (subK a' n).map (fun s => s ++ [n]) := rfl
          have hB : subK (b' + 1) (n + 1) = subK (b' + 1) n ++ (subK b' n).map (fun s => s ++ [n]) := rfl
          rw [hA, hB, List.map_append, listSum_append]
          have hpart1 :
              listSum ((subK (a' + 1) n).map (fun A =>
                listSum ((subK (b' + 1) n ++ (subK b' n).map (fun s => s ++ [n])).map (fun B => μ (A ++ B))))) =
              symP μ (a' + 1) (b' + 1) n + symP μn (a' + 1) b' n := by
            have h1 : ∀ A,
                listSum ((subK (b' + 1) n ++ (subK b' n).map (fun s => s ++ [n])).map (fun B => μ (A ++ B))) =
                listSum ((subK (b' + 1) n).map (fun B => μ (A ++ B))) +
                listSum ((subK b' n).map (fun B => μn (A ++ B))) := by
              intro A
              rw [List.map_append, listSum_append, List.map_map]
              congr 1
              apply listSum_map_congr; intro B _
              simp only [Function.comp_apply, μn, List.append_assoc]
            rw [listSum_map_congr (fun A _ => h1 A), listSum_map_add]
            rfl
          have hpart2 :
              listSum (((subK a' n).map (fun s => s ++ [n])).map (fun A =>
                listSum ((subK (b' + 1) n ++ (subK b' n).map (fun s => s ++ [n])).map (fun B => μ (A ++ B))))) =
              symP μn a' (b' + 1) n + symP μn a' b' n := by
            rw [List.map_map]
            have h1 : ∀ A,
                listSum ((subK (b' + 1) n ++ (subK b' n).map (fun s => s ++ [n])).map (fun B => μ ((A ++ [n]) ++ B))) =
                listSum ((subK (b' + 1) n).map (fun B => μn (A ++ B))) +
                listSum ((subK b' n).map (fun B => μn (A ++ B))) := by
              intro A
              rw [List.map_append, listSum_append, List.map_map]
              have hleft : listSum ((subK (b' + 1) n).map (fun B => μ ((A ++ [n]) ++ B))) =
                  listSum ((subK (b' + 1) n).map (fun B => μn (A ++ B))) := by
                apply listSum_map_congr; intro B _
                dsimp only [μn]
                rw [hcanon ((A ++ [n]) ++ B), hcanon ((A ++ B) ++ [n])]
                congr 1; apply sortDedup_eq_of_mem_iff; intro x
                simp only [List.mem_append]; grind
              have hright : listSum ((subK b' n).map ((fun B => μ ((A ++ [n]) ++ B)) ∘ fun s => s ++ [n])) =
                  listSum ((subK b' n).map (fun B => μn (A ++ B))) := by
                apply listSum_map_congr; intro B _
                simp only [Function.comp_apply, μn]
                rw [hcanon ((A ++ [n]) ++ (B ++ [n])), hcanon ((A ++ B) ++ [n])]
                congr 1; apply sortDedup_eq_of_mem_iff; intro x
                simp only [List.mem_append]; grind
              rw [hleft, hright]
            have hcomp_eq :
                listSum ((subK a' n).map ((fun A => listSum ((subK (b' + 1) n ++ (subK b' n).map (fun s => s ++ [n])).map (fun B => μ (A ++ B)))) ∘ fun s => s ++ [n])) =
                listSum ((subK a' n).map (fun A => listSum ((subK (b' + 1) n).map (fun B => μn (A ++ B))) + listSum ((subK b' n).map (fun B => μn (A ++ B))))) := by
              apply listSum_map_congr; intro A _; exact h1 A
            rw [hcomp_eq, listSum_map_add]
            rfl
          rw [hpart1, hpart2]; dsimp only [symP]; omega
        rw [hsplit]
        rw [ih μ hcanon (a' + 1) (b' + 1) ha hb,
            ih μn hcanon_n a' (b' + 1) (by omega) hb,
            ih μn hcanon_n (a' + 1) b' ha (by omega),
            ih μn hcanon_n a' b' (by omega) (by omega)]
        have hstep_comb : ∀ k, k < 6 →
            unionCoeff (a' + 1) (b' + 1) (k + 1) * symE μ (k + 1) (n + 1) =
            unionCoeff (a' + 1) (b' + 1) (k + 1) * symE μ (k + 1) n
            + unionCoeff a' (b' + 1) k * symE μn k n
            + unionCoeff (a' + 1) b' k * symE μn k n
            + unionCoeff a' b' k * symE μn k n := by
          intro k hk
          rw [symE_succ μ k n, Int.mul_add]
          have hp := unionCoeff_pascal_val (a := a') (b := b') (k := k) (by omega) (by omega) hk
          have hr : unionCoeff (a' + 1) (b' + 1) (k + 1) * symE (fun S => μ (S ++ [n])) k n =
              (unionCoeff a' (b' + 1) k + unionCoeff (a' + 1) b' k + unionCoeff a' b' k) * symE μn k n := by
            rw [hp]
          rw [hr, Int.add_mul, Int.add_mul]; omega
        have hc0 : unionCoeff (a' + 1) (b' + 1) 0 = 0 := by unfold unionCoeff; simp
        have hn6 : unionCoeff a' (b' + 1) 6 = 0 ∧ unionCoeff (a' + 1) b' 6 = 0 ∧ unionCoeff a' b' 6 = 0 := by
          match a', b' with
          | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide
          | _ + 3, _ => omega
          | _, _ + 3 => omega
        have hs0 := hstep_comb 0 (by decide)
        have hs1 := hstep_comb 1 (by decide)
        have hs2 := hstep_comb 2 (by decide)
        have hs3 := hstep_comb 3 (by decide)
        have hs4 := hstep_comb 4 (by decide)
        have hs5 := hstep_comb 5 (by decide)
        change _ =
          unionCoeff (a' + 1) (b' + 1) 0 * symE μ 0 (n + 1) +
          unionCoeff (a' + 1) (b' + 1) (0 + 1) * symE μ (0 + 1) (n + 1) +
          unionCoeff (a' + 1) (b' + 1) (1 + 1) * symE μ (1 + 1) (n + 1) +
          unionCoeff (a' + 1) (b' + 1) (2 + 1) * symE μ (2 + 1) (n + 1) +
          unionCoeff (a' + 1) (b' + 1) (3 + 1) * symE μ (3 + 1) (n + 1) +
          unionCoeff (a' + 1) (b' + 1) (4 + 1) * symE μ (4 + 1) (n + 1) +
          unionCoeff (a' + 1) (b' + 1) (5 + 1) * symE μ (5 + 1) (n + 1)
        rw [hc0, hs0, hs1, hs2, hs3, hs4, hs5, hn6.1, hn6.2.1, hn6.2.2]
        simp only [Nat.reduceAdd, Int.zero_mul]
        omega

/-- Symmetric Order-3 test vector with scalar weight `c_k` on all `k`-element subsets of `[0, N)`. -/
def symTerms (N : Nat) (c0 c1 c2 c3 : Int) : List (Int × List Nat) :=
  scaleTerms c0 ((subK 0 N).map (fun S => (1, S)))
  ++ scaleTerms c1 ((subK 1 N).map (fun S => (1, S)))
  ++ scaleTerms c2 ((subK 2 N).map (fun S => (1, S)))
  ++ scaleTerms c3 ((subK 3 N).map (fun S => (1, S)))

private theorem symTerms_valid (N : Nat) (c0 c1 c2 c3 : Int) :
    ∀ t ∈ symTerms N c0 c1 c2 c3, ValidRowL3 N t.2 := by
  intro t ht
  unfold symTerms at ht
  simp only [List.mem_append, scaleTerms, List.mem_map] at ht
  rcases ht with (((⟨s, ⟨T, hT, rfl⟩, rfl⟩ | ⟨s, ⟨T, hT, rfl⟩, rfl⟩)
    | ⟨s, ⟨T, hT, rfl⟩, rfl⟩) | ⟨s, ⟨T, hT, rfl⟩, rfl⟩)
  · have ⟨hl, hb⟩ := subK_valid 0 N T hT; exact ⟨by dsimp only; omega, hb⟩
  · have ⟨hl, hb⟩ := subK_valid 1 N T hT; exact ⟨by dsimp only; omega, hb⟩
  · have ⟨hl, hb⟩ := subK_valid 2 N T hT; exact ⟨by dsimp only; omega, hb⟩
  · have ⟨hl, hb⟩ := subK_valid 3 N T hT; exact ⟨by dsimp only; omega, hb⟩

private theorem bilFormL3_subK (μ : List Nat → Int) (a b N : Nat) :
    bilFormL3 μ ((subK a N).map (fun S => (1, S))) ((subK b N).map (fun S => (1, S))) =
    symP μ a b N := by
  unfold bilFormL3 symP
  rw [List.map_map]
  apply listSum_map_congr; intro A _
  simp only [Function.comp_apply]
  rw [List.map_map]
  apply listSum_map_congr; intro B _
  simp only [Function.comp_apply, Int.one_mul]

private theorem quadFormL3_symTerms {N : Nat} {μ : List Nat → Int}
    (hcanon : ∀ S, μ S = μ (sortDedup S)) (c0 c1 c2 c3 : Int) :
    quadFormL3 μ (symTerms N c0 c1 c2 c3) =
      (c0 * c0) * symE μ 0 N
      + (2 * c0 * c1 + c1 * c1) * symE μ 1 N
      + (2 * c0 * c2 + 2 * c1 * c1 + 4 * c1 * c2 + c2 * c2) * symE μ 2 N
      + (2 * c0 * c3 + 6 * c1 * c2 + 6 * c1 * c3 + 6 * c2 * c2 + 6 * c2 * c3 + c3 * c3) * symE μ 3 N
      + (8 * c1 * c3 + 6 * c2 * c2 + 24 * c2 * c3 + 12 * c3 * c3) * symE μ 4 N
      + (20 * c2 * c3 + 30 * c3 * c3) * symE μ 5 N
      + (20 * c3 * c3) * symE μ 6 N := by
  let L0 : List (Int × List Nat) := (subK 0 N).map (fun S => (1, S))
  let L1 : List (Int × List Nat) := (subK 1 N).map (fun S => (1, S))
  let L2 : List (Int × List Nat) := (subK 2 N).map (fun S => (1, S))
  let L3 : List (Int × List Nat) := (subK 3 N).map (fun S => (1, S))
  have hblocks : symTerms N c0 c1 c2 c3 =
      ([(c0, L0), (c1, L1), (c2, L2), (c3, L3)]).flatMap (fun p => scaleTerms p.1 p.2) := by
    simp [symTerms, L0, L1, L2, L3, List.append_assoc]
  rw [hblocks, bilFormL3_cons_concat]
  simp only [List.map_cons, List.map_nil, listSum, Int.add_zero]
  dsimp only [L0, L1, L2, L3]
  simp only [bilFormL3_subK]
  rw [symP_eq_symE_all N μ hcanon 0 0 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 0 1 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 0 2 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 0 3 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 1 0 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 1 1 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 1 2 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 1 3 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 2 0 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 2 1 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 2 2 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 2 3 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 3 0 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 3 1 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 3 2 (by decide) (by decide),
      symP_eq_symE_all N μ hcanon 3 3 (by decide) (by decide)]
  simp only [unionCoeff, ite_true, ite_false, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide,
    show (6 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide,
    show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 1 by decide,
    show (6 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide,
    show (3 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 2 by decide,
    show (6 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 3 by decide,
    show (2 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 3 by decide,
    show (6 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 4 by decide,
    show (2 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 4 by decide,
    show (6 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 5 by decide,
    show (2 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 5 by decide,
    show (6 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 6 by decide, show (1 : Nat) ≠ 6 by decide,
    show (2 : Nat) ≠ 6 by decide, show (3 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 6 by decide,
    show (5 : Nat) ≠ 6 by decide, Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
  -- Reduce each product c_i * c_j * (k * e_m) into k * (c_i * c_j * e_m) using normalized c_i * c_j!
  have comm10 : c1 * c0 = c0 * c1 := Int.mul_comm _ _
  have comm20 : c2 * c0 = c0 * c2 := Int.mul_comm _ _
  have comm30 : c3 * c0 = c0 * c3 := Int.mul_comm _ _
  have comm21 : c2 * c1 = c1 * c2 := Int.mul_comm _ _
  have comm31 : c3 * c1 = c1 * c3 := Int.mul_comm _ _
  have comm32 : c3 * c2 = c2 * c3 := Int.mul_comm _ _
  rw [comm10, comm20, comm30, comm21, comm31, comm32]
  have h2 : ∀ (a e : Int), a * (2 * e) = 2 * (a * e) := fun a e => by ac_rfl
  have h3 : ∀ (a e : Int), a * (3 * e) = 3 * (a * e) := fun a e => by ac_rfl
  have h4 : ∀ (a e : Int), a * (4 * e) = 4 * (a * e) := fun a e => by ac_rfl
  have h6 : ∀ (a e : Int), a * (6 * e) = 6 * (a * e) := fun a e => by ac_rfl
  have h10 : ∀ (a e : Int), a * (10 * e) = 10 * (a * e) := fun a e => by ac_rfl
  have h12 : ∀ (a e : Int), a * (12 * e) = 12 * (a * e) := fun a e => by ac_rfl
  have h20 : ∀ (a e : Int), a * (20 * e) = 20 * (a * e) := fun a e => by ac_rfl
  have h30 : ∀ (a e : Int), a * (30 * e) = 30 * (a * e) := fun a e => by ac_rfl
  have g2 : ∀ (a b e : Int), 2 * a * b * e = 2 * (a * b * e) := fun a b e => by ac_rfl
  have g4 : ∀ (a b e : Int), 4 * a * b * e = 4 * (a * b * e) := fun a b e => by ac_rfl
  have g6 : ∀ (a b e : Int), 6 * a * b * e = 6 * (a * b * e) := fun a b e => by ac_rfl
  have g8 : ∀ (a b e : Int), 8 * a * b * e = 8 * (a * b * e) := fun a b e => by ac_rfl
  have g12 : ∀ (a b e : Int), 12 * a * b * e = 12 * (a * b * e) := fun a b e => by ac_rfl
  have g20 : ∀ (a b e : Int), 20 * a * b * e = 20 * (a * b * e) := fun a b e => by ac_rfl
  have g24 : ∀ (a b e : Int), 24 * a * b * e = 24 * (a * b * e) := fun a b e => by ac_rfl
  have g30 : ∀ (a b e : Int), 30 * a * b * e = 30 * (a * b * e) := fun a b e => by ac_rfl
  simp only [Int.mul_add, Int.add_mul, h2, h3, h4, h6, h10, h12, h20, h30, g2, g4, g6, g8, g12, g20, g24, g30]
  omega

private theorem f3Third_2_eq_third3 (a b : Nat) (ha : a < 9) (hb : b < 9) :
    f3Third 2 a b = third3 a b := by
  revert a b
  have h : (List.range 9).all (fun a => (List.range 9).all (fun b =>
      decide (f3Third 2 a b = third3 a b))) = true := by decide
  intro a b ha hb
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))

private theorem hasLine3_exists_pair {S : List Nat} (h : hasLine3 S = true)
    (hstrict : IsSortedStrict S) :
    ∃ a b, a < b ∧ a ∈ S ∧ b ∈ S ∧ third3 a b ∈ S := by
  induction S with
  | nil => simp [hasLine3] at h
  | cons x xs ih =>
    have hlt : ∀ y ∈ xs, x < y := by
      clear ih h
      induction xs with
      | nil => intro _ hy; simp at hy
      | cons z zs ihz =>
        intro y hy
        simp only [IsSortedStrict] at hstrict
        rcases List.mem_cons.mp hy with rfl | hyz
        · exact hstrict.1
        · exact ihz (by
            cases zs with
            | nil => trivial
            | cons w ws =>
              simp only [IsSortedStrict] at hstrict ⊢
              exact ⟨Nat.lt_trans hstrict.1 hstrict.2.1, hstrict.2.2⟩) y hyz
    have hst_xs : IsSortedStrict xs := by
      cases xs with
      | nil => trivial
      | cons _ _ => exact hstrict.2
    unfold hasLine3 at h
    rw [Bool.or_eq_true] at h
    rcases h with hgo | htail
    · have hgo_ex : ∀ ys : List Nat, (∀ y ∈ ys, x < y) →
          hasLine3.go2 x ys = true → ∃ b c, b ∈ ys ∧ c ∈ ys ∧ isLine3 x b c = true := by
        intro ys
        induction ys with
        | nil => intro _ hg; simp [hasLine3.go2] at hg
        | cons y ys' ihy =>
          intro hxy hg
          unfold hasLine3.go2 at hg
          rw [Bool.or_eq_true] at hg
          rcases hg with hany | hrest
          · rcases List.any_eq_true.mp hany with ⟨z, hz, hlin⟩
            exact ⟨y, z, by simp, by simp [hz], hlin⟩
          · rcases ihy (fun u hu => hxy u (by simp [hu])) hrest with ⟨b, c, hb, hc, hlin⟩
            exact ⟨b, c, by simp [hb], by simp [hc], hlin⟩
      rcases hgo_ex xs hlt hgo with ⟨b, c, hb, hc, hlin⟩
      have heq : third3 x b = c := beq_iff_eq.mp hlin
      exact ⟨x, b, hlt b hb, by simp, by simp [hb], by rw [heq]; simp [hc]⟩
    · rcases ih htail hst_xs with ⟨a, b, hab, ha, hb, hc⟩
      exact ⟨a, b, hab, by simp [ha], by simp [hb], by simp [hc]⟩

private theorem f3_2_5subset_hasLine {S : List Nat}
    (hlen : S.length = 5) (hstrict : IsSortedStrict S) (hb : ∀ x ∈ S, x < 9) :
    hasLine3 S = true := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [IsSortedStrict] at hstrict
  have ha : a < b := hstrict.1
  have hab : b < c := hstrict.2.1
  have hbc : c < d := hstrict.2.2.1
  have hcd : d < e := hstrict.2.2.2.1
  have he : e < 9 := hb e (by simp)
  have hall := f3_2_every_5_has_line
  unfold all5SubsetsF32HaveLine at hall
  have h1 := List.all_eq_true.mp hall e (List.mem_range.mpr he)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hcd)
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hbc)
  have h4 := List.all_eq_true.mp h3 b (List.mem_range.mpr hab)
  exact List.all_eq_true.mp h4 a (List.mem_range.mpr ha)

private theorem f3_2_6subset_hasLine {S : List Nat}
    (hlen : S.length = 6) (hstrict : IsSortedStrict S) (hb : ∀ x ∈ S, x < 9) :
    hasLine3 S = true := by
  rcases S with _ | ⟨a, rest⟩
  · simp at hlen
  have hrest_len : rest.length = 5 := by simp at hlen; omega
  have hrest_st : IsSortedStrict rest := by
    cases rest with
    | nil => simp at hrest_len
    | cons _ _ => exact hstrict.2
  have hrest_b : ∀ x ∈ rest, x < 9 := fun x hx => hb x (by simp [hx])
  have h5 := f3_2_5subset_hasLine hrest_len hrest_st hrest_b
  unfold hasLine3
  rw [h5, Bool.or_true]

private theorem symE_1_eq_sumObjL3 (N : Nat) (μ : List Nat → Int) :
    symE μ 1 N = sumObjL3 N μ := by
  unfold sumObjL3
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [symE_succ, ih, sumRange_succ]
    simp [symE, subK, listSum]

/-- **THEOREM 2A (Unconditional Degree-6 SoS Upper Bound on `F_3^2`):**
    For EVERY unrestricted `FeasibleL3F3 2 D μ` (NO symmetry, NO nonnegativity, NO localizing),
    `∑_{x < 9} μ [x] ≤ 4 * D`, via the exact 3-square degree-6 Sum-of-Squares certificate
    `3 Q(8,-11,14,-12) + Q(16,5,-6,0) + 44 Q(4,-1,0,0) = 288 (4 D - S_1) + 2880 E_5 + 8640 E_6`. -/
theorem lasserre3_F3_2_upper_4 {D : Nat} {μ : List Nat → Int}
    (h : FeasibleL3F3 2 D μ) :
    sumObjL3 9 μ ≤ 4 * (D : Int) := by
  have h9 : 3 ^ 2 = 9 := by decide
  have hq1 : 0 ≤ quadFormL3 μ (symTerms 9 8 (-11) 14 (-12)) :=
    h.psd _ (by rw [h9]; exact symTerms_valid 9 8 (-11) 14 (-12))
  have hq2 : 0 ≤ quadFormL3 μ (symTerms 9 16 5 (-6) 0) :=
    h.psd _ (by rw [h9]; exact symTerms_valid 9 16 5 (-6) 0)
  have hq3 : 0 ≤ quadFormL3 μ (symTerms 9 4 (-1) 0 0) :=
    h.psd _ (by rw [h9]; exact symTerms_valid 9 4 (-1) 0 0)
  rw [quadFormL3_symTerms h.canon] at hq1 hq2 hq3
  have he0 : symE μ 0 9 = (D : Int) := by simp [symE, subK, listSum, h.norm]
  have he1 : symE μ 1 9 = sumObjL3 9 μ := symE_1_eq_sumObjL3 9 μ
  have he5 : symE μ 5 9 = 0 := by
    unfold symE
    have hz : ∀ S ∈ subK 5 9, μ S = 0 := by
      intro S hS
      have ⟨hl, hb⟩ := subK_valid 5 9 S hS
      have hst := subK_strict 5 9 S hS
      have hlin := f3_2_5subset_hasLine hl hst hb
      rcases hasLine3_exists_pair hlin hst with ⟨a, b, hab, haS, hbS, hcS⟩
      have ha9 := hb a haS; have hb9 := hb b hbS
      apply h.line_zero S (by omega)
      refine ⟨a, b, by rw [h9]; exact ha9, by rw [h9]; exact hb9, by omega, haS, hbS, ?_⟩
      rw [f3Third_2_eq_third3 a b ha9 hb9]; exact hcS
    rw [listSum_map_congr hz, listSum_map_zero]
  have he6 : symE μ 6 9 = 0 := by
    unfold symE
    have hz : ∀ S ∈ subK 6 9, μ S = 0 := by
      intro S hS
      have ⟨hl, hb⟩ := subK_valid 6 9 S hS
      have hst := subK_strict 6 9 S hS
      have hlin := f3_2_6subset_hasLine hl hst hb
      rcases hasLine3_exists_pair hlin hst with ⟨a, b, hab, haS, hbS, hcS⟩
      have ha9 := hb a haS; have hb9 := hb b hbS
      apply h.line_zero S (by omega)
      refine ⟨a, b, by rw [h9]; exact ha9, by rw [h9]; exact hb9, by omega, haS, hbS, ?_⟩
      rw [f3Third_2_eq_third3 a b ha9 hb9]; exact hcS
    rw [listSum_map_congr hz, listSum_map_zero]
  rw [he0, he1, he5, he6] at hq1 hq2 hq3
  omega

/-- Explicit 4-cap `{0, 1, 3, 4}` in `F_3^2`. -/
def cap4F32 (x : Nat) : Bool := x == 0 || x == 1 || x == 3 || x == 4

private theorem cap4F32_is_cap :
    ∀ a b : Nat, a < 3 ^ 2 → b < 3 ^ 2 → a ≠ b →
      cap4F32 a = true → cap4F32 b = true → cap4F32 (f3Third 2 a b) = false := by
  have h : (List.range 9).all (fun a => (List.range 9).all (fun b =>
      if a != b && cap4F32 a && cap4F32 b then !cap4F32 (f3Third 2 a b) else true)) = true := by decide
  intro a b ha hb hab hAa hAb
  have ha9 : a < 9 := by simpa using ha
  have hb9 : b < 9 := by simpa using hb
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha9)) b (List.mem_range.mpr hb9)
  have hne : (a != b) = true := bne_iff_ne.mpr hab
  simp only [hne, hAa, hAb, Bool.and_true, ite_true, Bool.not_eq_true'] at h1
  exact h1

/-- **THEOREM 2B (Exact Degree-6 Value `L_3(H_3(F_3^2)) = 4 = r_3(F_3^2)`):** -/
theorem lasserre3_F3_2_exact_4 :
    (∀ D μ, FeasibleL3F3 2 D μ → sumObjL3 9 μ ≤ 4 * (D : Int)) ∧
    (FeasibleL3F3 2 1 (indL3 cap4F32) ∧ sumObjL3 9 (indL3 cap4F32) = 4) := by
  refine ⟨fun _ _ h => lasserre3_F3_2_upper_4 h, indicator_feasibleL3F3 2 cap4F32 cap4F32_is_cap, ?_⟩
  decide

/-! ## Section 3. Affine 3-Frames on `F_3^n`, `AGL(3, 3)` Inverses, & Averaged `μBar` -/

/-- Scalar multiplication by `c ∈ F_3` on `F_3^n`. -/
def f3Smul (n c x : Nat) : Nat :=
  match c % 3 with
  | 0 => 0
  | 1 => x
  | _ => f3Neg n x

theorem f3Smul_lt {n c x : Nat} (hx : x < 3 ^ n) : f3Smul n c x < 3 ^ n := by
  unfold f3Smul
  cases h : c % 3 with
  | zero => exact pow3_pos n
  | succ k =>
    cases k with
    | zero => exact hx
    | succ _ => exact f3Neg_lt n x

theorem f3Smul_mod (n c x : Nat) : f3Smul n (c % 3) x = f3Smul n c x := by
  unfold f3Smul; rw [Nat.mod_mod]

theorem f3Smul_zero_vec (n c : Nat) : f3Smul n c 0 = 0 := by
  unfold f3Smul
  cases c % 3 with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ _ => exact f3Neg_zero n

theorem f3Smul_add_vec {n c x y : Nat} :
    f3Smul n c (f3Add n x y) = f3Add n (f3Smul n c x) (f3Smul n c y) := by
  unfold f3Smul
  cases c % 3 with
  | zero => exact (f3Add_zero n 0 (pow3_pos n)).symm
  | succ k =>
    cases k with
    | zero => rfl
    | succ _ => exact f3Neg_add n x y

theorem f3Smul_add_scalar {n c d x : Nat} (hx : x < 3 ^ n) :
    f3Smul n (c + d) x = f3Add n (f3Smul n c x) (f3Smul n d x) := by
  have hc : c % 3 < 3 := Nat.mod_lt _ (by decide)
  have hd : d % 3 < 3 := Nat.mod_lt _ (by decide)
  have hmod : (c + d) % 3 = (c % 3 + d % 3) % 3 := Nat.add_mod c d 3
  unfold f3Smul
  rw [hmod]
  generalize c % 3 = cm at hc ⊢
  generalize d % 3 = dm at hd ⊢
  match cm, dm with
  | 0, 0 => exact (f3Add_zero n 0 (pow3_pos n)).symm
  | 0, 1 => exact (f3Zero_add n x hx).symm
  | 0, 2 => exact (f3Zero_add n (f3Neg n x) (f3Neg_lt n x)).symm
  | 1, 0 => exact (f3Add_zero n x hx).symm
  | 1, 1 => exact (f3Add_self_eq_neg n x).symm
  | 1, 2 => exact (f3Add_neg_self n x).symm
  | 2, 0 => exact (f3Add_zero n (f3Neg n x) (f3Neg_lt n x)).symm
  | 2, 1 => show 0 = f3Add n (f3Neg n x) x; rw [f3Add_comm, f3Add_neg_self]
  | 2, 2 => show x = f3Add n (f3Neg n x) (f3Neg n x); rw [f3Add_self_eq_neg, f3Neg_neg n x hx]
  | _ + 3, _ => omega
  | _, _ + 3 => omega

theorem f3Smul_mul_scalar {n c d x : Nat} (hx : x < 3 ^ n) :
    f3Smul n (c * d) x = f3Smul n c (f3Smul n d x) := by
  have hc : c % 3 < 3 := Nat.mod_lt _ (by decide)
  have hd : d % 3 < 3 := Nat.mod_lt _ (by decide)
  have hmod : (c * d) % 3 = ((c % 3) * (d % 3)) % 3 := Nat.mul_mod c d 3
  unfold f3Smul
  rw [hmod]
  match hc' : c % 3, hd' : d % 3 with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, 2 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl
  | 1, 2 => rfl
  | 2, 0 => exact (f3Neg_zero n).symm
  | 2, 1 => rfl
  | 2, 2 => exact (f3Neg_neg n x hx).symm
  | _ + 3, _ => omega
  | _, _ + 3 => omega

/-- Linear map `(w1, w2, w3) : F_3^3 → F_3^n` acting on `x < 27`. -/
def lin3 (n w1 w2 w3 x : Nat) : Nat :=
  f3Add n (f3Smul n (x % 3) w1)
    (f3Add n (f3Smul n ((x / 3) % 3) w2) (f3Smul n ((x / 9) % 3) w3))

/-- Affine map `(q0, w1, w2, w3) : F_3^3 → F_3^n` acting on `x < 27`. -/
def embed3 (n q0 w1 w2 w3 x : Nat) : Nat :=
  f3Add n q0 (lin3 n w1 w2 w3 x)

theorem lin3_lt (n w1 w2 w3 x : Nat) : lin3 n w1 w2 w3 x < 3 ^ n :=
  f3Add_lt n _ _

theorem embed3_lt (n q0 w1 w2 w3 x : Nat) : embed3 n q0 w1 w2 w3 x < 3 ^ n :=
  f3Add_lt n _ _

theorem lin3_zero (n w1 w2 w3 : Nat) : lin3 n w1 w2 w3 0 = 0 := by
  simp only [lin3, Nat.zero_mod, Nat.zero_div, f3Smul, f3Add_zero n 0 (pow3_pos n)]

theorem embed3_zero {n q0 w1 w2 w3 : Nat} (hq : q0 < 3 ^ n) :
    embed3 n q0 w1 w2 w3 0 = q0 := by
  rw [embed3, lin3_zero, f3Add_zero n q0 hq]

theorem lin3_unit1 {n w1 w2 w3 : Nat} (hw1 : w1 < 3 ^ n) : lin3 n w1 w2 w3 1 = w1 := by
  simp only [lin3, f3Smul]
  rw [f3Add_zero n 0 (pow3_pos n), f3Add_zero n w1 hw1]

theorem lin3_unit2 {n w1 w2 w3 : Nat} (hw2 : w2 < 3 ^ n) : lin3 n w1 w2 w3 3 = w2 := by
  simp only [lin3, f3Smul]
  rw [f3Add_zero n w2 hw2, f3Zero_add n w2 hw2]

theorem lin3_unit3 {n w1 w2 w3 : Nat} (hw3 : w3 < 3 ^ n) : lin3 n w1 w2 w3 9 = w3 := by
  simp only [lin3, f3Smul]
  rw [f3Zero_add n w3 hw3, f3Zero_add n w3 hw3]

private theorem digit3_pack (a b c : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) :
    (a + 3 * b + 9 * c) % 3 = a ∧ ((a + 3 * b + 9 * c) / 3) % 3 = b ∧ ((a + 3 * b + 9 * c) / 9) % 3 = c := by
  omega

theorem lin3_add {n w1 w2 w3 x y : Nat} (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n) (hw3 : w3 < 3 ^ n) :
    lin3 n w1 w2 w3 (add3 x y) = f3Add n (lin3 n w1 w2 w3 x) (lin3 n w1 w2 w3 y) := by
  have dp := digit3_pack ((x % 3 + y % 3) % 3) (((x / 3) % 3 + (y / 3) % 3) % 3)
    (((x / 9) % 3 + (y / 9) % 3) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  unfold lin3 add3
  rw [dp.1, dp.2.1, dp.2.2, f3Smul_mod, f3Smul_mod, f3Smul_mod,
      f3Smul_add_scalar hw1, f3Smul_add_scalar hw2, f3Smul_add_scalar hw3]
  ac_rfl

theorem lin3_smul {n w1 w2 w3 c x : Nat}
    (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n) (hw3 : w3 < 3 ^ n) :
    lin3 n w1 w2 w3 (smul3 c x) = f3Smul n c (lin3 n w1 w2 w3 x) := by
  have hc : c % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold smul3
  rw [← f3Smul_mod n c]
  generalize c % 3 = cm at hc ⊢
  match cm with
  | 0 => exact lin3_zero n w1 w2 w3
  | 1 =>
    have d1 : (x % 27) % 3 = x % 3 := by omega
    have d2 : ((x % 27) / 3) % 3 = (x / 3) % 3 := by omega
    have d3 : ((x % 27) / 9) % 3 = (x / 9) % 3 := by omega
    show lin3 n w1 w2 w3 (x % 27) = lin3 n w1 w2 w3 x
    unfold lin3; rw [d1, d2, d3]
  | 2 =>
    have dp := digit3_pack ((3 - x % 3) % 3) ((3 - (x / 3) % 3) % 3) ((3 - (x / 9) % 3) % 3)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have e1 : (3 - x % 3) % 3 = (2 * (x % 3)) % 3 := by omega
    have e2 : (3 - (x / 3) % 3) % 3 = (2 * ((x / 3) % 3)) % 3 := by omega
    have e3 : (3 - (x / 9) % 3) % 3 = (2 * ((x / 9) % 3)) % 3 := by omega
    show lin3 n w1 w2 w3 (((3 - x % 3) % 3) + 3 * ((3 - (x / 3) % 3) % 3) + 9 * ((3 - (x / 9) % 3) % 3)) =
         f3Smul n 2 (lin3 n w1 w2 w3 x)
    unfold lin3
    rw [dp.1, dp.2.1, dp.2.2, e1, e2, e3, f3Smul_mod, f3Smul_mod, f3Smul_mod,
        f3Smul_mul_scalar hw1, f3Smul_mul_scalar hw2, f3Smul_mul_scalar hw3,
        ← f3Smul_add_vec, ← f3Smul_add_vec]
  | _ + 3 => omega

private theorem mod3_add_third (u v : Nat) (hu : u < 3) (hv : v < 3) :
    ((u + v) % 3 + (6 - u - v) % 3) % 3 = 0 := by omega

theorem embed3_third3 {n q0 w1 w2 w3 x y : Nat}
    (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n) (hw3 : w3 < 3 ^ n) :
    embed3 n q0 w1 w2 w3 (third3 x y) =
    f3Third n (embed3 n q0 w1 w2 w3 x) (embed3 n q0 w1 w2 w3 y) := by
  have hsum : add3 (add3 x y) (third3 x y) = 0 := by
    have dp1 := digit3_pack ((x % 3 + y % 3) % 3) (((x / 3) % 3 + (y / 3) % 3) % 3)
      (((x / 9) % 3 + (y / 9) % 3) % 3)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have dp2 := digit3_pack ((6 - x % 3 - y % 3) % 3) ((6 - (x / 3) % 3 - (y / 3) % 3) % 3)
      ((6 - (x / 9) % 3 - (y / 9) % 3) % 3)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    unfold add3 third3
    rw [dp1.1, dp1.2.1, dp1.2.2, dp2.1, dp2.2.1, dp2.2.2]
    rw [mod3_add_third _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
        mod3_add_third _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
        mod3_add_third _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  have hl : f3Add n (f3Add n (lin3 n w1 w2 w3 x) (lin3 n w1 w2 w3 y))
      (lin3 n w1 w2 w3 (third3 x y)) = 0 := by
    rw [← lin3_add hw1 hw2 hw3, ← lin3_add hw1 hw2 hw3, hsum, lin3_zero]
  have hq3 : f3Add n (f3Add n q0 q0) q0 = 0 := by
    rw [f3Add_self_eq_neg, f3Add_comm, f3Add_neg_self]
  symm
  apply (f3Third_eq_iff (embed3_lt n q0 w1 w2 w3 x) (embed3_lt n q0 w1 w2 w3 y)
      (embed3_lt n q0 w1 w2 w3 (third3 x y))).mpr
  unfold embed3
  have rearr : ∀ a b c : Nat,
      f3Add n (f3Add n (f3Add n q0 a) (f3Add n q0 b)) (f3Add n q0 c) =
      f3Add n (f3Add n (f3Add n q0 q0) q0) (f3Add n (f3Add n a b) c) :=
    fun a b c => by ac_rfl
  rw [rearr, hq3, hl, f3Add_zero n 0 (pow3_pos n)]

/-- Exact linear independence check for `(w1, w2, w3)` in `F_3^n`. -/
def isLinIndep3B (n w1 w2 w3 : Nat) : Bool :=
  w1 != 0 &&
  w2 != 0 && w2 != w1 && w2 != f3Neg n w1 &&
  (List.range 3).all (fun a => (List.range 3).all (fun b =>
    w3 != f3Add n (f3Smul n a w1) (f3Smul n b w2)))

theorem isLinIndep3B_iff_ker {n w1 w2 w3 : Nat}
    (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n) (hw3 : w3 < 3 ^ n) :
    isLinIndep3B n w1 w2 w3 = true ↔
    ∀ x : Nat, x < 27 → lin3 n w1 w2 w3 x = 0 → x = 0 := by
  constructor
  · intro hind x hx hlin
    unfold isLinIndep3B at hind
    simp only [Bool.and_eq_true, bne_iff_ne] at hind
    rcases hind with ⟨⟨⟨⟨hw1ne, hw2ne⟩, hw2w1⟩, hw2nw1⟩, hw3all⟩
    have hnot : ∀ a b : Nat, a < 3 → b < 3 → w3 ≠ f3Add n (f3Smul n a w1) (f3Smul n b w2) := by
      intro a b ha hb
      have h1 := List.all_eq_true.mp hw3all a (List.mem_range.mpr ha)
      exact bne_iff_ne.mp (List.all_eq_true.mp h1 b (List.mem_range.mpr hb))
    let a := x % 3; let b := (x / 3) % 3; let c := (x / 9) % 3
    have ha : a < 3 := Nat.mod_lt _ (by decide)
    have hb : b < 3 := Nat.mod_lt _ (by decide)
    have hc : c < 3 := Nat.mod_lt _ (by decide)
    have hsum : f3Add n (f3Add n (f3Smul n a w1) (f3Smul n b w2)) (f3Smul n c w3) = 0 := by
      rw [f3Add_assoc]; exact hlin
    have hc0 : c = 0 := by
      apply Classical.byContradiction; intro hcn
      have hcases : c = 1 ∨ c = 2 := by omega
      rcases hcases with hc1 | hc2
      · have hsm : f3Smul n c w3 = w3 := by rw [hc1]; rfl
        rw [hsm] at hsum
        have hw3eq : w3 = f3Neg n (f3Add n (f3Smul n a w1) (f3Smul n b w2)) := by
          have h1 := congrArg (f3Add n (f3Neg n (f3Add n (f3Smul n a w1) (f3Smul n b w2)))) hsum
          rw [← f3Add_assoc, f3Add_comm n (f3Neg n _) _, f3Add_neg_self,
              f3Zero_add n w3 hw3, f3Add_zero n _ (f3Neg_lt n _)] at h1
          exact h1
        rw [f3Neg_add] at hw3eq
        have hna : f3Neg n (f3Smul n a w1) = f3Smul n ((3 - a) % 3) w1 := by
          have h2 : f3Smul n 2 (f3Smul n a w1) = f3Smul n (2 * a) w1 := (f3Smul_mul_scalar hw1).symm
          have h2' : f3Smul n 2 (f3Smul n a w1) = f3Neg n (f3Smul n a w1) := rfl
          rw [← h2', h2, ← f3Smul_mod n (2 * a), show (2 * a) % 3 = (3 - a) % 3 by omega, f3Smul_mod]
        have hnb : f3Neg n (f3Smul n b w2) = f3Smul n ((3 - b) % 3) w2 := by
          have h2 : f3Smul n 2 (f3Smul n b w2) = f3Smul n (2 * b) w2 := (f3Smul_mul_scalar hw2).symm
          have h2' : f3Smul n 2 (f3Smul n b w2) = f3Neg n (f3Smul n b w2) := rfl
          rw [← h2', h2, ← f3Smul_mod n (2 * b), show (2 * b) % 3 = (3 - b) % 3 by omega, f3Smul_mod]
        rw [hna, hnb] at hw3eq
        exact hnot ((3 - a) % 3) ((3 - b) % 3) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hw3eq
      · have hsm : f3Smul n c w3 = f3Neg n w3 := by rw [hc2]; rfl
        rw [hsm] at hsum
        have hw3eq : w3 = f3Add n (f3Smul n a w1) (f3Smul n b w2) :=
          ((f3Sub_eq_zero_iff (f3Add_lt n _ _) hw3).mp hsum).symm
        exact hnot a b ha hb hw3eq
    have hsm0 : f3Smul n c w3 = 0 := by rw [hc0]; rfl
    rw [hsm0, f3Add_zero n _ (f3Add_lt n _ _)] at hsum
    have hb0 : b = 0 := by
      apply Classical.byContradiction; intro hbn
      have hcases : b = 1 ∨ b = 2 := by omega
      rcases hcases with hb1 | hb2
      · have hsb : f3Smul n b w2 = w2 := by rw [hb1]; rfl
        rw [hsb] at hsum
        have hw2eq : w2 = f3Neg n (f3Smul n a w1) := by
          have h1 := congrArg (f3Add n (f3Neg n (f3Smul n a w1))) hsum
          rw [← f3Add_assoc, f3Add_comm n (f3Neg n _) _, f3Add_neg_self,
              f3Zero_add n w2 hw2, f3Add_zero n _ (f3Neg_lt n _)] at h1
          exact h1
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with ha0 | ha1 | ha2
        · rw [ha0] at hw2eq; simp [f3Smul, f3Neg_zero] at hw2eq; exact hw2ne hw2eq
        · rw [ha1] at hw2eq; exact hw2nw1 hw2eq
        · rw [ha2] at hw2eq; simp [f3Smul, f3Neg_neg n w1 hw1] at hw2eq; exact hw2w1 hw2eq
      · have hsb : f3Smul n b w2 = f3Neg n w2 := by rw [hb2]; rfl
        rw [hsb] at hsum
        have hw2eq : w2 = f3Smul n a w1 := ((f3Sub_eq_zero_iff (f3Smul_lt hw1) hw2).mp hsum).symm
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with ha0 | ha1 | ha2
        · rw [ha0] at hw2eq; simp [f3Smul] at hw2eq; exact hw2ne hw2eq
        · rw [ha1] at hw2eq; exact hw2w1 hw2eq
        · rw [ha2] at hw2eq; exact hw2nw1 hw2eq
    have hsb0 : f3Smul n b w2 = 0 := by rw [hb0]; rfl
    rw [hsb0, f3Add_zero n _ (f3Smul_lt hw1)] at hsum
    have ha0 : a = 0 := by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with h0 | h1 | h2
      · exact h0
      · rw [h1] at hsum; exact absurd hsum hw1ne
      · rw [h2] at hsum
        have hneg0 : f3Neg n w1 = 0 := hsum
        have h1' := (f3Neg_eq_iff hw1 (pow3_pos n)).mp hneg0
        rw [f3Neg_zero] at h1'; exact absurd h1' hw1ne
    omega
  · intro hker
    unfold isLinIndep3B
    simp only [Bool.and_eq_true, bne_iff_ne]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro h0; have := hker 1 (by decide) (by rw [lin3_unit1 hw1]; exact h0); omega
    · intro h0; have := hker 3 (by decide) (by rw [lin3_unit2 hw2]; exact h0); omega
    · intro h0
      have hlin : lin3 n w1 w2 w3 7 = 0 := by
        change f3Add n w1 (f3Add n (f3Neg n w2) 0) = 0
        rw [f3Add_zero n _ (f3Neg_lt n _), h0, f3Add_neg_self]
      have := hker 7 (by decide) hlin; omega
    · intro h0
      have hlin : lin3 n w1 w2 w3 4 = 0 := by
        change f3Add n w1 (f3Add n w2 0) = 0
        rw [f3Add_zero n w2 hw2, h0, f3Add_neg_self]
      have := hker 4 (by decide) hlin; omega
    · apply List.all_eq_true.mpr; intro a ha
      apply List.all_eq_true.mpr; intro b hb
      apply bne_iff_ne.mpr; intro h3
      have ha3 := List.mem_range.mp ha
      have hb3 := List.mem_range.mp hb
      let x := a + 3 * b + 18
      have hx27 : x < 27 := by omega
      have hlin : lin3 n w1 w2 w3 x = 0 := by
        have d1 : x % 3 = a := by omega
        have d2 : (x / 3) % 3 = b := by omega
        have d3 : (x / 9) % 3 = 2 := by omega
        unfold lin3; rw [d1, d2, d3]
        have hs2 : f3Smul n 2 w3 = f3Neg n w3 := rfl
        rw [hs2, ← f3Add_assoc, h3, f3Add_neg_self]
      have := hker x hx27 hlin; omega

theorem embed3_inj {n q0 w1 w2 w3 x y : Nat}
    (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n) (hw3 : w3 < 3 ^ n)
    (hind : isLinIndep3B n w1 w2 w3 = true)
    (hx : x < 27) (hy : y < 27)
    (heq : embed3 n q0 w1 w2 w3 x = embed3 n q0 w1 w2 w3 y) : x = y := by
  have hl := f3Add_cancel_left (lin3_lt n w1 w2 w3 x) (lin3_lt n w1 w2 w3 y) heq
  let d := add3 x (smul3 2 y)
  have hd27 : d < 27 := by unfold d add3; omega
  have hlin0 : lin3 n w1 w2 w3 d = 0 := by
    rw [lin3_add hw1 hw2 hw3, lin3_smul hw1 hw2 hw3, hl]
    have hs2 : f3Smul n 2 (lin3 n w1 w2 w3 y) = f3Neg n (lin3 n w1 w2 w3 y) := rfl
    rw [hs2, f3Add_neg_self]
  have hd0 := (isLinIndep3B_iff_ker hw1 hw2 hw3).mp hind d hd27 hlin0
  have hs2 : smul3 2 y = ((3 - y % 3) % 3) + 3 * ((3 - (y / 3) % 3) % 3) + 9 * ((3 - (y / 9) % 3) % 3) := rfl
  have dp := digit3_pack ((3 - y % 3) % 3) ((3 - (y / 3) % 3) % 3) ((3 - (y / 9) % 3) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  unfold d add3 at hd0
  rw [hs2, dp.1, dp.2.1, dp.2.2] at hd0
  omega

/-- Composition of `embed3` with an `AGL(3, 3)` map `applyAGL3 p0 v1 v2 v3`. -/
theorem embed3_applyAGL3 {n q0 w1 w2 w3 p0 v1 v2 v3 x : Nat}
    (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n) (hw3 : w3 < 3 ^ n) :
    embed3 n q0 w1 w2 w3 (applyAGL3 p0 v1 v2 v3 x) =
    embed3 n (embed3 n q0 w1 w2 w3 p0) (lin3 n w1 w2 w3 v1) (lin3 n w1 w2 w3 v2) (lin3 n w1 w2 w3 v3) x := by
  unfold embed3 applyAGL3
  rw [lin3_add hw1 hw2 hw3, lin3_add hw1 hw2 hw3, lin3_add hw1 hw2 hw3,
      lin3_smul hw1 hw2 hw3, lin3_smul hw1 hw2 hw3, lin3_smul hw1 hw2 hw3]
  unfold lin3
  ac_rfl

/-- Exact `GL(3, 3)` inverse matrix `(det M) * adj(M) mod 3` (since `d⁻¹ = d` in `F_3*`!). -/
def det3F3 (v1 v2 v3 : Nat) : Nat :=
  let a00 := v1 % 3; let a10 := (v1 / 3) % 3; let a20 := (v1 / 9) % 3
  let a01 := v2 % 3; let a11 := (v2 / 3) % 3; let a21 := (v2 / 9) % 3
  let a02 := v3 % 3; let a12 := (v3 / 3) % 3; let a22 := (v3 / 9) % 3
  let d1 := (a00 * ((a11 * a22 + 9 - a12 * a21) % 3)) % 3
  let d2 := (a10 * ((a01 * a22 + 9 - a02 * a21) % 3)) % 3
  let d3 := (a20 * ((a01 * a12 + 9 - a02 * a11) % 3)) % 3
  (d1 + 3 - d2 + d3) % 3

def invMat3F3 (v1 v2 v3 : Nat) : Nat × Nat × Nat :=
  let d := det3F3 v1 v2 v3
  let a00 := v1 % 3; let a10 := (v1 / 3) % 3; let a20 := (v1 / 9) % 3
  let a01 := v2 % 3; let a11 := (v2 / 3) % 3; let a21 := (v2 / 9) % 3
  let a02 := v3 % 3; let a12 := (v3 / 3) % 3; let a22 := (v3 / 9) % 3
  -- Adjugate columns (cofactors transposed), multiplied by d = d⁻¹ mod 3
  let c00 := (d * (a11 * a22 + 9 - a12 * a21)) % 3
  let c01 := (d * (a21 * a02 + 9 - a22 * a01)) % 3
  let c02 := (d * (a01 * a12 + 9 - a02 * a11)) % 3
  let c10 := (d * (a12 * a20 + 9 - a10 * a22)) % 3
  let c11 := (d * (a22 * a00 + 9 - a20 * a02)) % 3
  let c12 := (d * (a02 * a10 + 9 - a00 * a12)) % 3
  let c20 := (d * (a10 * a21 + 9 - a11 * a20)) % 3
  let c21 := (d * (a20 * a01 + 9 - a21 * a00)) % 3
  let c22 := (d * (a00 * a11 + 9 - a01 * a10)) % 3
  (c00 + 3 * c10 + 9 * c20, c01 + 3 * c11 + 9 * c21, c02 + 3 * c12 + 9 * c22)

def invAGL3 (p0 v1 v2 v3 : Nat) : Nat × Nat × Nat × Nat :=
  let (u1, u2, u3) := invMat3F3 v1 v2 v3
  let q0 := smul3 2 (applyAGL3 0 u1 u2 u3 p0)
  (q0, u1, u2, u3)

/-- Trilinear 3×3 determinant over `Int` for instantaneous `det(A * B) = det(A) * det(B)`. -/
private def det3C (u v w : Int × Int × Int) : Int :=
  u.1 * (v.2.1 * w.2.2 - w.2.1 * v.2.2) -
  u.2.1 * (v.1 * w.2.2 - w.1 * v.2.2) +
  u.2.2 * (v.1 * w.2.1 - w.1 * v.2.1)

private theorem det3C_lin1 (a b c : Int) (u1 u2 u3 v w : Int × Int × Int) :
    det3C (a * u1.1 + b * u2.1 + c * u3.1, a * u1.2.1 + b * u2.2.1 + c * u3.2.1, a * u1.2.2 + b * u2.2.2 + c * u3.2.2) v w =
    a * det3C u1 v w + b * det3C u2 v w + c * det3C u3 v w := by
  unfold det3C; grind

private theorem det3C_lin2 (a b c : Int) (u v1 v2 v3 w : Int × Int × Int) :
    det3C u (a * v1.1 + b * v2.1 + c * v3.1, a * v1.2.1 + b * v2.2.1 + c * v3.2.1, a * v1.2.2 + b * v2.2.2 + c * v3.2.2) w =
    a * det3C u v1 w + b * det3C u v2 w + c * det3C u v3 w := by
  unfold det3C; grind

private theorem det3C_lin3 (a b c : Int) (u v w1 w2 w3 : Int × Int × Int) :
    det3C u v (a * w1.1 + b * w2.1 + c * w3.1, a * w1.2.1 + b * w2.2.1 + c * w3.2.1, a * w1.2.2 + b * w2.2.2 + c * w3.2.2) =
    a * det3C u v w1 + b * det3C u v w2 + c * det3C u v w3 := by
  unfold det3C; grind

private theorem det3C_alt (u v w : Int × Int × Int) :
    det3C u u w = 0 ∧ det3C u v u = 0 ∧ det3C u v v = 0 ∧
    det3C v u w = -det3C u v w ∧ det3C u w v = -det3C u v w := by
  unfold det3C; repeat first | constructor | grind

private theorem det3Int_mul (x00 x01 x02 x10 x11 x12 x20 x21 x22
    y00 y01 y02 y10 y11 y12 y20 y21 y22 : Int) :
    let p00 := x00*y00 + x01*y10 + x02*y20
    let p01 := x00*y01 + x01*y11 + x02*y21
    let p02 := x00*y02 + x01*y12 + x02*y22
    let p10 := x10*y00 + x11*y10 + x12*y20
    let p11 := x10*y01 + x11*y11 + x12*y21
    let p12 := x10*y02 + x11*y12 + x12*y22
    let p20 := x20*y00 + x21*y10 + x22*y20
    let p21 := x20*y01 + x21*y11 + x22*y21
    let p22 := x20*y02 + x21*y12 + x22*y22
    (p00*(p11*p22 - p12*p21) - p10*(p01*p22 - p02*p21) + p20*(p01*p12 - p02*p11)) =
    (x00*(x11*x22 - x12*x21) - x10*(x01*x22 - x02*x21) + x20*(x01*x12 - x02*x11)) *
    (y00*(y11*y22 - y12*y21) - y10*(y01*y22 - y02*y21) + y20*(y01*y12 - y02*y11)) := by
  let a0 : Int × Int × Int := (x00, x10, x20)
  let a1 : Int × Int × Int := (x01, x11, x21)
  let a2 : Int × Int × Int := (x02, x12, x22)
  have h1 : ∀ u v : Int, u * v = v * u := Int.mul_comm
  change det3C (x00*y00 + x01*y10 + x02*y20, x10*y00 + x11*y10 + x12*y20, x20*y00 + x21*y10 + x22*y20)
               (x00*y01 + x01*y11 + x02*y21, x10*y01 + x11*y11 + x12*y21, x20*y01 + x21*y11 + x22*y21)
               (x00*y02 + x01*y12 + x02*y22, x10*y02 + x11*y12 + x12*y22, x20*y02 + x21*y12 + x22*y22) =
         det3C a0 a1 a2 * (y00*(y11*y22 - y12*y21) - y10*(y01*y22 - y02*y21) + y20*(y01*y12 - y02*y11))
  have hc : ∀ u v w : Int × Int × Int, ∀ b0 b1 b2 : Int,
      (u.1*b0 + v.1*b1 + w.1*b2, u.2.1*b0 + v.2.1*b1 + w.2.1*b2, u.2.2*b0 + v.2.2*b1 + w.2.2*b2) =
      (b0*u.1 + b1*v.1 + b2*w.1, b0*u.2.1 + b1*v.2.1 + b2*w.2.1, b0*u.2.2 + b1*v.2.2 + b2*w.2.2) := by
    intro u v w b0 b1 b2; simp only [Int.mul_comm]
  rw [hc a0 a1 a2 y00 y10 y20, hc a0 a1 a2 y01 y11 y21, hc a0 a1 a2 y02 y12 y22]
  rw [det3C_lin1, det3C_lin2, det3C_lin2, det3C_lin2,
      det3C_lin3, det3C_lin3, det3C_lin3, det3C_lin3, det3C_lin3, det3C_lin3,
      det3C_lin3, det3C_lin3, det3C_lin3]
  have d000 := (det3C_alt a0 a0 a0).1; have d001 := (det3C_alt a0 a0 a1).1; have d002 := (det3C_alt a0 a0 a2).1
  have d010 := (det3C_alt a0 a1 a0).2.1; have d011 := (det3C_alt a0 a1 a1).2.2.1
  have d020 := (det3C_alt a0 a2 a0).2.1; have d022 := (det3C_alt a0 a2 a2).2.2.1
  have d100 := (det3C_alt a1 a0 a0).2.2.1; have d101 := (det3C_alt a1 a0 a1).2.1
  have d110 := (det3C_alt a1 a1 a0).1; have d111 := (det3C_alt a1 a1 a1).1; have d112 := (det3C_alt a1 a1 a2).1
  have d121 := (det3C_alt a1 a2 a1).2.1; have d122 := (det3C_alt a1 a2 a2).2.2.1
  have d200 := (det3C_alt a2 a0 a0).2.2.1; have d202 := (det3C_alt a2 a0 a2).2.1
  have d211 := (det3C_alt a2 a1 a1).2.2.1; have d212 := (det3C_alt a2 a1 a2).2.1
  have d220 := (det3C_alt a2 a2 a0).1; have d221 := (det3C_alt a2 a2 a1).1; have d222 := (det3C_alt a2 a2 a2).1
  have s021 : det3C a0 a2 a1 = -det3C a0 a1 a2 := (det3C_alt a0 a1 a2).2.2.2.2
  have s102 : det3C a1 a0 a2 = -det3C a0 a1 a2 := (det3C_alt a0 a1 a2).2.2.2.1
  have s120 : det3C a1 a2 a0 = det3C a0 a1 a2 := by
    rw [(det3C_alt a1 a0 a2).2.2.2.2, s102]; omega
  have s201 : det3C a2 a0 a1 = det3C a0 a1 a2 := by
    rw [(det3C_alt a0 a2 a1).2.2.2.1, s021]; omega
  have s210 : det3C a2 a1 a0 = -det3C a0 a1 a2 := by
    rw [(det3C_alt a2 a0 a1).2.2.2.2, s201]
  rw [d000, d001, d002, d010, d011, d020, d022, d100, d101, d110, d111, d112,
      d121, d122, d200, d202, d211, d212, d220, d221, d222,
      s021, s102, s120, s201, s210]
  generalize det3C a0 a1 a2 = D
  grind

/-- Pure `Int` matrix-adjugate identity mod 3 proving `invMat3F3` is a two-sided inverse! -/
private theorem mat3_adj_identity (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    let d := a00 * (a11 * a22 - a12 * a21) - a10 * (a01 * a22 - a02 * a21) + a20 * (a01 * a12 - a02 * a11)
    let c00 := a11 * a22 - a12 * a21; let c01 := a21 * a02 - a22 * a01; let c02 := a01 * a12 - a02 * a11
    let c10 := a12 * a20 - a10 * a22; let c11 := a22 * a00 - a20 * a02; let c12 := a02 * a10 - a00 * a12
    let c20 := a10 * a21 - a11 * a20; let c21 := a20 * a01 - a21 * a00; let c22 := a00 * a11 - a01 * a10
    (c00 * a00 + c01 * a10 + c02 * a20 = d ∧
     c00 * a01 + c01 * a11 + c02 * a21 = 0 ∧
     c00 * a02 + c01 * a12 + c02 * a22 = 0) ∧
    (c10 * a00 + c11 * a10 + c12 * a20 = 0 ∧
     c10 * a01 + c11 * a11 + c12 * a21 = d ∧
     c10 * a02 + c11 * a12 + c12 * a22 = 0) ∧
    (c20 * a00 + c21 * a10 + c22 * a20 = 0 ∧
     c20 * a01 + c21 * a11 + c22 * a21 = 0 ∧
     c20 * a02 + c21 * a12 + c22 * a22 = d) := by
  dsimp only
  repeat first | constructor | grind

private theorem mat3_right_adj_identity (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    let d := a00 * (a11 * a22 - a12 * a21) - a10 * (a01 * a22 - a02 * a21) + a20 * (a01 * a12 - a02 * a11)
    let c00 := a11 * a22 - a12 * a21; let c01 := a21 * a02 - a22 * a01; let c02 := a01 * a12 - a02 * a11
    let c10 := a12 * a20 - a10 * a22; let c11 := a22 * a00 - a20 * a02; let c12 := a02 * a10 - a00 * a12
    let c20 := a10 * a21 - a11 * a20; let c21 := a20 * a01 - a21 * a00; let c22 := a00 * a11 - a01 * a10
    (a00 * c00 + a01 * c10 + a02 * c20 = d ∧
     a10 * c00 + a11 * c10 + a12 * c20 = 0 ∧
     a20 * c00 + a21 * c10 + a22 * c20 = 0) ∧
    (a00 * c01 + a01 * c11 + a02 * c21 = 0 ∧
     a10 * c01 + a11 * c11 + a12 * c21 = d ∧
     a20 * c01 + a21 * c11 + a22 * c21 = 0) ∧
    (a00 * c02 + a01 * c12 + a02 * c22 = 0 ∧
     a10 * c02 + a11 * c12 + a12 * c22 = 0 ∧
     a20 * c02 + a21 * c12 + a22 * c22 = d) := by
  dsimp only
  repeat first | constructor | grind

private theorem det3Zero_zero_eq_det3F3 (v1 v2 v3 : Nat) :
    det3Zero 0 v1 v2 v3 = (det3F3 v1 v2 v3 == 0) := by
  have hsub0 : ∀ x, x < 3 → (x + 3 - 0) % 3 = x := fun x hx => by omega
  unfold det3Zero det3F3
  simp only [Nat.zero_mod, Nat.zero_div,
    hsub0 (v1 % 3) (Nat.mod_lt _ (by decide)),
    hsub0 ((v1 / 3) % 3) (Nat.mod_lt _ (by decide)),
    hsub0 ((v1 / 9) % 3) (Nat.mod_lt _ (by decide)),
    hsub0 (v2 % 3) (Nat.mod_lt _ (by decide)),
    hsub0 ((v2 / 3) % 3) (Nat.mod_lt _ (by decide)),
    hsub0 ((v2 / 9) % 3) (Nat.mod_lt _ (by decide)),
    hsub0 (v3 % 3) (Nat.mod_lt _ (by decide)),
    hsub0 ((v3 / 3) % 3) (Nat.mod_lt _ (by decide)),
    hsub0 ((v3 / 9) % 3) (Nat.mod_lt _ (by decide))]

private theorem det3F3_ne_zero_of_indep {v1 v2 v3 : Nat}
    (h : isLinIndep3F3 v1 v2 v3 = true) : det3F3 v1 v2 v3 = 1 ∨ det3F3 v1 v2 v3 = 2 := by
  unfold isLinIndep3F3 at h
  rw [det3Zero_zero_eq_det3F3] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  have hlt : det3F3 v1 v2 v3 < 3 := by unfold det3F3; exact Nat.mod_lt _ (by decide)
  have hne : det3F3 v1 v2 v3 ≠ 0 := h.2
  omega

private theorem ofNat_mod3 (n : Nat) : ((n % 3 : Nat) : Int) = (n : Int) % 3 := by omega

private theorem mod3_add_sub_nat (p q : Nat) (hq : q ≤ 9) :
    (((p + 9 - q) % 3 : Nat) : Int) = ((p : Int) - (q : Int)) % 3 := by omega

private theorem det3_nat_to_int (a00 a10 a20 a01 a11 a21 a02 a12 a22 : Nat)
    (_h00 : a00 < 3) (_h10 : a10 < 3) (_h20 : a20 < 3)
    (_h01 : a01 < 3) (h11 : a11 < 3) (h21 : a21 < 3)
    (h02 : a02 < 3) (h12 : a12 < 3) (_h22 : a22 < 3) :
    ((((a00 * ((a11 * a22 + 9 - a12 * a21) % 3)) % 3 + 3 -
      (a10 * ((a01 * a22 + 9 - a02 * a21) % 3)) % 3 +
      (a20 * ((a01 * a12 + 9 - a02 * a11) % 3)) % 3) % 3 : Nat) : Int) =
    (((a00 : Int) * ((a11 : Int) * (a22 : Int) - (a12 : Int) * (a21 : Int)) -
      (a10 : Int) * ((a01 : Int) * (a22 : Int) - (a02 : Int) * (a21 : Int)) +
      (a20 : Int) * ((a01 : Int) * (a12 : Int) - (a02 : Int) * (a11 : Int))) % 3) := by
  have h3 : ∀ (x u v : Nat), v ≤ 9 →
      (((x * ((u + 9 - v) % 3)) % 3 : Nat) : Int) = ((x : Int) * ((u : Int) - (v : Int))) % 3 := by
    intro x u v hv
    rw [ofNat_mod3, Int.natCast_mul, mod3_add_sub_nat u v hv, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hb : ∀ p q : Nat, p < 3 → q < 3 → p * q ≤ 9 := fun p q hp hq =>
    Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hp) (Nat.le_of_lt hq)) (by decide)
  have t1 := h3 a00 (a11 * a22) (a12 * a21) (hb a12 a21 h12 h21)
  have t2 := h3 a10 (a01 * a22) (a02 * a21) (hb a02 a21 h02 h21)
  have t3 := h3 a20 (a01 * a12) (a02 * a11) (hb a02 a11 h02 h11)
  simp only [Int.natCast_mul] at t1 t2 t3
  have hlin : ∀ (d1 d2 d3 : Nat) (x1 x2 x3 : Int),
      d1 < 3 → d2 < 3 → d3 < 3 → (d1 : Int) = x1 % 3 → (d2 : Int) = x2 % 3 → (d3 : Int) = x3 % 3 →
      (((d1 + 3 - d2 + d3) % 3 : Nat) : Int) = (x1 - x2 + x3) % 3 := by
    intro d1 d2 d3 x1 x2 x3 _ _ _ _ _ _; omega
  exact hlin _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) t1 t2 t3

private theorem cof_nat_to_int (d p q : Nat) (hq : q ≤ 9) :
    (((d * (p + 9 - q)) % 3 : Nat) : Int) = ((d : Int) * ((p : Int) - (q : Int))) % 3 := by
  rw [ofNat_mod3, Int.natCast_mul]
  have h : ((p + 9 - q : Nat) : Int) = ((p : Int) - (q : Int)) + 3 * 3 := by omega
  rw [h, Int.mul_add, Int.mul_left_comm, Int.add_mul_emod_self_left]

private theorem mod3_dot_reduce (r A B C a b c val : Int) (hval : a * A + b * B + c * C = val) :
    (((r * A) % 3) * a + ((r * B) % 3) * b + ((r * C) % 3) * c) % 3 = (r * val) % 3 := by
  have hq : ∀ x : Int, x % 3 = x - 3 * (x / 3) := fun x => by omega
  rw [hq (r * A), hq (r * B), hq (r * C)]
  have hex : ((r * A - 3 * ((r * A) / 3)) * a + (r * B - 3 * ((r * B) / 3)) * b + (r * C - 3 * ((r * C) / 3)) * c) =
      r * (a * A + b * B + c * C) + 3 * (-(((r * A) / 3) * a + ((r * B) / 3) * b + ((r * C) / 3) * c)) := by grind
  rw [hex, hval, Int.add_mul_emod_self_left]

private theorem mod3_dot_nat (a b c x y z : Nat) (A B C X Y Z : Int)
    (ha : (a : Int) = A) (hb : (b : Int) = B) (hc : (c : Int) = C)
    (hx : (x : Int) = X) (hy : (y : Int) = Y) (hz : (z : Int) = Z)
    (val : Nat) (_hv : val < 3) (hval : (A * X + B * Y + C * Z) % 3 = (val : Int)) :
    (a * x + b * y + c * z) % 3 = val := by
  have h : (((a * x + b * y + c * z) % 3 : Nat) : Int) = (A * X + B * Y + C * Z) % 3 := by
    rw [ofNat_mod3, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
        ha, hb, hc, hx, hy, hz]
  rw [hval] at h; omega

/-- Exact 9-entry mod-3 left & right matrix-inverse equations for `invMat3F3 v1 v2 v3`. -/
private theorem invMat3F3_mod3_both {v1 v2 v3 : Nat} (hind : isLinIndep3F3 v1 v2 v3 = true) :
    let u := invMat3F3 v1 v2 v3
    let u1 := u.1; let u2 := u.2.1; let u3 := u.2.2
    -- V * U ≡ I (mod 3):
    ((((u1 % 3) * (v1 % 3) + ((u1 / 3) % 3) * (v2 % 3) + ((u1 / 9) % 3) * (v3 % 3)) % 3 = 1 ∧
      ((u1 % 3) * ((v1 / 3) % 3) + ((u1 / 3) % 3) * ((v2 / 3) % 3) + ((u1 / 9) % 3) * ((v3 / 3) % 3)) % 3 = 0 ∧
      ((u1 % 3) * ((v1 / 9) % 3) + ((u1 / 3) % 3) * ((v2 / 9) % 3) + ((u1 / 9) % 3) * ((v3 / 9) % 3)) % 3 = 0) ∧
     (((u2 % 3) * (v1 % 3) + ((u2 / 3) % 3) * (v2 % 3) + ((u2 / 9) % 3) * (v3 % 3)) % 3 = 0 ∧
      ((u2 % 3) * ((v1 / 3) % 3) + ((u2 / 3) % 3) * ((v2 / 3) % 3) + ((u2 / 9) % 3) * ((v3 / 3) % 3)) % 3 = 1 ∧
      ((u2 % 3) * ((v1 / 9) % 3) + ((u2 / 3) % 3) * ((v2 / 9) % 3) + ((u2 / 9) % 3) * ((v3 / 9) % 3)) % 3 = 0) ∧
     (((u3 % 3) * (v1 % 3) + ((u3 / 3) % 3) * (v2 % 3) + ((u3 / 9) % 3) * (v3 % 3)) % 3 = 0 ∧
      ((u3 % 3) * ((v1 / 3) % 3) + ((u3 / 3) % 3) * ((v2 / 3) % 3) + ((u3 / 9) % 3) * ((v3 / 3) % 3)) % 3 = 0 ∧
      ((u3 % 3) * ((v1 / 9) % 3) + ((u3 / 3) % 3) * ((v2 / 9) % 3) + ((u3 / 9) % 3) * ((v3 / 9) % 3)) % 3 = 1)) ∧
    -- U * V ≡ I (mod 3):
    ((((v1 % 3) * (u1 % 3) + ((v1 / 3) % 3) * (u2 % 3) + ((v1 / 9) % 3) * (u3 % 3)) % 3 = 1 ∧
      ((v1 % 3) * ((u1 / 3) % 3) + ((v1 / 3) % 3) * ((u2 / 3) % 3) + ((v1 / 9) % 3) * ((u3 / 3) % 3)) % 3 = 0 ∧
      ((v1 % 3) * ((u1 / 9) % 3) + ((v1 / 3) % 3) * ((u2 / 9) % 3) + ((v1 / 9) % 3) * ((u3 / 9) % 3)) % 3 = 0) ∧
     (((v2 % 3) * (u1 % 3) + ((v2 / 3) % 3) * (u2 % 3) + ((v2 / 9) % 3) * (u3 % 3)) % 3 = 0 ∧
      ((v2 % 3) * ((u1 / 3) % 3) + ((v2 / 3) % 3) * ((u2 / 3) % 3) + ((v2 / 9) % 3) * ((u3 / 3) % 3)) % 3 = 1 ∧
      ((v2 % 3) * ((u1 / 9) % 3) + ((v2 / 3) % 3) * ((u2 / 9) % 3) + ((v2 / 9) % 3) * ((u3 / 9) % 3)) % 3 = 0) ∧
     (((v3 % 3) * (u1 % 3) + ((v3 / 3) % 3) * (u2 % 3) + ((v3 / 9) % 3) * (u3 % 3)) % 3 = 0 ∧
      ((v3 % 3) * ((u1 / 3) % 3) + ((v3 / 3) % 3) * ((u2 / 3) % 3) + ((v3 / 9) % 3) * ((u3 / 3) % 3)) % 3 = 0 ∧
      ((v3 % 3) * ((u1 / 9) % 3) + ((v3 / 3) % 3) * ((u2 / 9) % 3) + ((v3 / 9) % 3) * ((u3 / 9) % 3)) % 3 = 1)) := by
  intro u u1 u2 u3
  have hd := det3F3_ne_zero_of_indep hind
  have hb : ∀ p q : Nat, p < 3 → q < 3 → p * q ≤ 9 := fun p q hp hq =>
    Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hp) (Nat.le_of_lt hq)) (by decide)
  let a00 := v1 % 3; let a10 := (v1 / 3) % 3; let a20 := (v1 / 9) % 3
  let a01 := v2 % 3; let a11 := (v2 / 3) % 3; let a21 := (v2 / 9) % 3
  let a02 := v3 % 3; let a12 := (v3 / 3) % 3; let a22 := (v3 / 9) % 3
  have hlt00 : a00 < 3 := Nat.mod_lt _ (by decide); have hlt10 : a10 < 3 := Nat.mod_lt _ (by decide); have hlt20 : a20 < 3 := Nat.mod_lt _ (by decide)
  have hlt01 : a01 < 3 := Nat.mod_lt _ (by decide); have hlt11 : a11 < 3 := Nat.mod_lt _ (by decide); have hlt21 : a21 < 3 := Nat.mod_lt _ (by decide)
  have hlt02 : a02 < 3 := Nat.mod_lt _ (by decide); have hlt12 : a12 < 3 := Nat.mod_lt _ (by decide); have hlt22 : a22 < 3 := Nat.mod_lt _ (by decide)
  let d := det3F3 v1 v2 v3
  have hdet_int : (d : Int) =
      (((a00 : Int) * ((a11 : Int) * (a22 : Int) - (a12 : Int) * (a21 : Int)) -
        (a10 : Int) * ((a01 : Int) * (a22 : Int) - (a02 : Int) * (a21 : Int)) +
        (a20 : Int) * ((a01 : Int) * (a12 : Int) - (a02 : Int) * (a11 : Int))) % 3) :=
    det3_nat_to_int a00 a10 a20 a01 a11 a21 a02 a12 a22 hlt00 hlt10 hlt20 hlt01 hlt11 hlt21 hlt02 hlt12 hlt22
  have hdd : ((d : Int) * ((a00 : Int) * ((a11 : Int) * (a22 : Int) - (a12 : Int) * (a21 : Int)) -
      (a10 : Int) * ((a01 : Int) * (a22 : Int) - (a02 : Int) * (a21 : Int)) +
      (a20 : Int) * ((a01 : Int) * (a12 : Int) - (a02 : Int) * (a11 : Int)))) % 3 = 1 := by
    rw [Int.mul_emod, ← hdet_int]
    rcases hd with h1 | h2
    · rw [show d = 1 from h1]; decide
    · rw [show d = 2 from h2]; decide
  have hd0 : ((d : Int) * 0) % 3 = 0 := by simp
  have dp1 := digit3_pack
    ((d * (a11 * a22 + 9 - a12 * a21)) % 3)
    ((d * (a12 * a20 + 9 - a10 * a22)) % 3)
    ((d * (a10 * a21 + 9 - a11 * a20)) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have dp2 := digit3_pack
    ((d * (a21 * a02 + 9 - a22 * a01)) % 3)
    ((d * (a22 * a00 + 9 - a20 * a02)) % 3)
    ((d * (a20 * a01 + 9 - a21 * a00)) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have dp3 := digit3_pack
    ((d * (a01 * a12 + 9 - a02 * a11)) % 3)
    ((d * (a02 * a10 + 9 - a00 * a12)) % 3)
    ((d * (a00 * a11 + 9 - a01 * a10)) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hu1_0 : (u1 % 3 : Int) = ((d : Int) * ((a11 : Int) * a22 - a12 * a21)) % 3 := by
    change (((invMat3F3 v1 v2 v3).1 % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp1.1, cof_nat_to_int d _ _ (hb a12 a21 hlt12 hlt21)]; simp only [Int.natCast_mul]
  have hu1_1 : ((u1 / 3) % 3 : Int) = ((d : Int) * ((a12 : Int) * a20 - a10 * a22)) % 3 := by
    change ((((invMat3F3 v1 v2 v3).1 / 3) % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp1.2.1, cof_nat_to_int d _ _ (hb a10 a22 hlt10 hlt22)]; simp only [Int.natCast_mul]
  have hu1_2 : ((u1 / 9) % 3 : Int) = ((d : Int) * ((a10 : Int) * a21 - a11 * a20)) % 3 := by
    change ((((invMat3F3 v1 v2 v3).1 / 9) % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp1.2.2, cof_nat_to_int d _ _ (hb a11 a20 hlt11 hlt20)]; simp only [Int.natCast_mul]
  have hu2_0 : (u2 % 3 : Int) = ((d : Int) * ((a21 : Int) * a02 - a22 * a01)) % 3 := by
    change (((invMat3F3 v1 v2 v3).2.1 % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp2.1, cof_nat_to_int d _ _ (hb a22 a01 hlt22 hlt01)]; simp only [Int.natCast_mul]
  have hu2_1 : ((u2 / 3) % 3 : Int) = ((d : Int) * ((a22 : Int) * a00 - a20 * a02)) % 3 := by
    change ((((invMat3F3 v1 v2 v3).2.1 / 3) % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp2.2.1, cof_nat_to_int d _ _ (hb a20 a02 hlt20 hlt02)]; simp only [Int.natCast_mul]
  have hu2_2 : ((u2 / 9) % 3 : Int) = ((d : Int) * ((a20 : Int) * a01 - a21 * a00)) % 3 := by
    change ((((invMat3F3 v1 v2 v3).2.1 / 9) % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp2.2.2, cof_nat_to_int d _ _ (hb a21 a00 hlt21 hlt00)]; simp only [Int.natCast_mul]
  have hu3_0 : (u3 % 3 : Int) = ((d : Int) * ((a01 : Int) * a12 - a02 * a11)) % 3 := by
    change (((invMat3F3 v1 v2 v3).2.2 % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp3.1, cof_nat_to_int d _ _ (hb a02 a11 hlt02 hlt11)]; simp only [Int.natCast_mul]
  have hu3_1 : ((u3 / 3) % 3 : Int) = ((d : Int) * ((a02 : Int) * a10 - a00 * a12)) % 3 := by
    change ((((invMat3F3 v1 v2 v3).2.2 / 3) % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp3.2.1, cof_nat_to_int d _ _ (hb a00 a12 hlt00 hlt12)]; simp only [Int.natCast_mul]
  have hu3_2 : ((u3 / 9) % 3 : Int) = ((d : Int) * ((a00 : Int) * a11 - a01 * a10)) % 3 := by
    change ((((invMat3F3 v1 v2 v3).2.2 / 9) % 3 : Nat) : Int) = _; unfold invMat3F3; dsimp only
    rw [dp3.2.2, cof_nat_to_int d _ _ (hb a01 a10 hlt01 hlt10)]; simp only [Int.natCast_mul]
  have hR := mat3_right_adj_identity a00 a01 a02 a10 a11 a12 a20 a21 a22
  have hL := mat3_adj_identity a00 a01 a02 a10 a11 a12 a20 a21 a22
  dsimp only at hR hL
  have hswap : ∀ p q r x y z : Int, (x * p + y * q + z * r) % 3 = (p * x + q * y + r * z) % 3 := fun p q r x y z => by
    rw [Int.mul_comm x p, Int.mul_comm y q, Int.mul_comm z r]
  have hdotc : ∀ a b c A B C v : Int, A * a + B * b + C * c = v → a * A + b * B + c * C = v := fun a b c A B C _ h => by
    rw [Int.mul_comm A a, Int.mul_comm B b, Int.mul_comm C c] at h; exact h
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu1_0 hu1_1 hu1_2 rfl rfl rfl 1 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.1.1, hdd]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu1_0 hu1_1 hu1_2 rfl rfl rfl 0 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.1.2.1, hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu1_0 hu1_1 hu1_2 rfl rfl rfl 0 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.1.2.2, hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu2_0 hu2_1 hu2_2 rfl rfl rfl 0 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.2.1.1, hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu2_0 hu2_1 hu2_2 rfl rfl rfl 1 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.2.1.2.1, hdd]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu2_0 hu2_1 hu2_2 rfl rfl rfl 0 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.2.1.2.2, hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu3_0 hu3_1 hu3_2 rfl rfl rfl 0 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.2.2.1, hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu3_0 hu3_1 hu3_2 rfl rfl rfl 0 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.2.2.2.1, hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ hu3_0 hu3_1 hu3_2 rfl rfl rfl 1 (by decide) (by rw [mod3_dot_reduce _ _ _ _ _ _ _ _ hR.2.2.2.2, hdd]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_0 hu2_0 hu3_0 1 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.1.1), hdd]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_1 hu2_1 hu3_1 0 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.2.1.1), hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_2 hu2_2 hu3_2 0 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.2.2.1), hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_0 hu2_0 hu3_0 0 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.1.2.1), hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_1 hu2_1 hu3_1 1 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.2.1.2.1), hdd]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_2 hu2_2 hu3_2 0 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.2.2.2.1), hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_0 hu2_0 hu3_0 0 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.1.2.2), hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_1 hu2_1 hu3_1 0 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.2.1.2.2), hd0]; rfl)
  · exact mod3_dot_nat _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hu1_2 hu2_2 hu3_2 1 (by decide) (by rw [hswap, mod3_dot_reduce _ _ _ _ _ _ _ _ (hdotc _ _ _ _ _ _ _ hL.2.2.2.2), hdd]; rfl)

theorem lin3_invMat_left {n w1 w2 w3 v1 v2 v3 : Nat}
    (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n) (hw3 : w3 < 3 ^ n)
    (hind : isLinIndep3F3 v1 v2 v3 = true) :
    let u := invMat3F3 v1 v2 v3
    let u1 := u.1; let u2 := u.2.1; let u3 := u.2.2
    let w1' := lin3 n w1 w2 w3 v1
    let w2' := lin3 n w1 w2 w3 v2
    let w3' := lin3 n w1 w2 w3 v3
    lin3 n w1' w2' w3' u1 = w1 ∧
    lin3 n w1' w2' w3' u2 = w2 ∧
    lin3 n w1' w2' w3' u3 = w3 := by
  intro u u1 u2 u3 w1' w2' w3'
  have hcomp : ∀ x : Nat,
      lin3 n w1' w2' w3' x =
      f3Add n (f3Smul n (((x % 3) * (v1 % 3) + ((x / 3) % 3) * (v2 % 3) + ((x / 9) % 3) * (v3 % 3)) % 3) w1)
        (f3Add n
          (f3Smul n (((x % 3) * ((v1 / 3) % 3) + ((x / 3) % 3) * ((v2 / 3) % 3) + ((x / 9) % 3) * ((v3 / 3) % 3)) % 3) w2)
          (f3Smul n (((x % 3) * ((v1 / 9) % 3) + ((x / 3) % 3) * ((v2 / 9) % 3) + ((x / 9) % 3) * ((v3 / 9) % 3)) % 3) w3)) := by
    intro x
    simp only [f3Smul_mod]
    dsimp only [lin3, w1', w2', w3']
    simp only [f3Smul_add_vec, ← f3Smul_mul_scalar hw1, ← f3Smul_mul_scalar hw2, ← f3Smul_mul_scalar hw3,
      f3Smul_add_scalar hw1, f3Smul_add_scalar hw2, f3Smul_add_scalar hw3]
    ac_rfl
  have hm := (invMat3F3_mod3_both hind).1
  rw [hcomp u1, hcomp u2, hcomp u3]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.1.1, hm.1.2.1, hm.1.2.2]
    change f3Add n w1 (f3Add n 0 0) = w1
    rw [f3Add_zero n 0 (pow3_pos n), f3Add_zero n w1 hw1]
  · rw [hm.2.1.1, hm.2.1.2.1, hm.2.1.2.2]
    change f3Add n 0 (f3Add n w2 0) = w2
    rw [f3Add_zero n w2 hw2, f3Zero_add n w2 hw2]
  · rw [hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
    change f3Add n 0 (f3Add n 0 w3) = w3
    rw [f3Zero_add n w3 hw3, f3Zero_add n w3 hw3]

theorem lin3_invMat_right {n w1 w2 w3 v1 v2 v3 : Nat}
    (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n) (hw3 : w3 < 3 ^ n)
    (hind : isLinIndep3F3 v1 v2 v3 = true) :
    let u := invMat3F3 v1 v2 v3
    let u1 := u.1; let u2 := u.2.1; let u3 := u.2.2
    let w1' := lin3 n w1 w2 w3 u1
    let w2' := lin3 n w1 w2 w3 u2
    let w3' := lin3 n w1 w2 w3 u3
    lin3 n w1' w2' w3' v1 = w1 ∧
    lin3 n w1' w2' w3' v2 = w2 ∧
    lin3 n w1' w2' w3' v3 = w3 := by
  intro u u1 u2 u3 w1' w2' w3'
  have hcomp : ∀ x : Nat,
      lin3 n w1' w2' w3' x =
      f3Add n (f3Smul n (((x % 3) * (u1 % 3) + ((x / 3) % 3) * (u2 % 3) + ((x / 9) % 3) * (u3 % 3)) % 3) w1)
        (f3Add n
          (f3Smul n (((x % 3) * ((u1 / 3) % 3) + ((x / 3) % 3) * ((u2 / 3) % 3) + ((x / 9) % 3) * ((u3 / 3) % 3)) % 3) w2)
          (f3Smul n (((x % 3) * ((u1 / 9) % 3) + ((x / 3) % 3) * ((u2 / 9) % 3) + ((x / 9) % 3) * ((u3 / 9) % 3)) % 3) w3)) := by
    intro x
    simp only [f3Smul_mod]
    dsimp only [lin3, w1', w2', w3']
    simp only [f3Smul_add_vec, ← f3Smul_mul_scalar hw1, ← f3Smul_mul_scalar hw2, ← f3Smul_mul_scalar hw3,
      f3Smul_add_scalar hw1, f3Smul_add_scalar hw2, f3Smul_add_scalar hw3]
    ac_rfl
  have hm := (invMat3F3_mod3_both hind).2
  rw [hcomp v1, hcomp v2, hcomp v3]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.1.1, hm.1.2.1, hm.1.2.2]
    change f3Add n w1 (f3Add n 0 0) = w1
    rw [f3Add_zero n 0 (pow3_pos n), f3Add_zero n w1 hw1]
  · rw [hm.2.1.1, hm.2.1.2.1, hm.2.1.2.2]
    change f3Add n 0 (f3Add n w2 0) = w2
    rw [f3Add_zero n w2 hw2, f3Zero_add n w2 hw2]
  · rw [hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
    change f3Add n 0 (f3Add n 0 w3) = w3
    rw [f3Zero_add n w3 hw3, f3Zero_add n w3 hw3]

/-- `applyAGL3` on `F_3^3` IS `embed3 3`, giving immediate two-sided `invAGL3`! -/
theorem applyAGL3_eq_embed3 (p0 v1 v2 v3 x : Nat) (hp : p0 < 27)
    (hv1 : v1 < 27) (hv2 : v2 < 27) (hv3 : v3 < 27) :
    applyAGL3 p0 v1 v2 v3 x = embed3 3 p0 v1 v2 v3 x := by
  have hadd : ∀ a b, a < 27 → b < 27 → add3 a b = f3Add 3 a b := by
    intro a b ha hb
    change add3 a b = ((a % 3 + b % 3) % 3) + 3 * (((a / 3 % 3 + b / 3 % 3) % 3) + 3 * (((a / 3 / 3 % 3 + b / 3 / 3 % 3) % 3) + 3 * 0))
    rw [Nat.div_div_eq_div_mul a 3 3, Nat.div_div_eq_div_mul b 3 3]
    unfold add3; omega
  have hsm : ∀ c a, a < 27 → smul3 c a = f3Smul 3 c a := by
    intro c a ha
    have hc : c % 3 < 3 := Nat.mod_lt _ (by decide)
    unfold smul3 f3Smul
    generalize c % 3 = cm at hc ⊢
    match cm with
    | 0 => rfl
    | 1 => show a % 27 = a; omega
    | 2 =>
      show ((3 - a % 3) % 3) + 3 * ((3 - (a / 3) % 3) % 3) + 9 * ((3 - (a / 9) % 3) % 3) =
           ((3 - a % 3) % 3) + 3 * (((3 - a / 3 % 3) % 3) + 3 * (((3 - a / 3 / 3 % 3) % 3) + 3 * 0))
      rw [Nat.div_div_eq_div_mul a 3 3]; omega
    | _ + 3 => omega
  unfold applyAGL3 embed3 lin3
  rw [hsm _ v1 hv1, hsm _ v2 hv2, hsm _ v3 hv3]
  rw [hadd _ _ (f3Smul_lt (n := 3) (by simpa using hv2)) (f3Smul_lt (n := 3) (by simpa using hv3))]
  rw [hadd _ _ (f3Smul_lt (n := 3) (by simpa using hv1)) (f3Add_lt 3 _ _)]
  rw [hadd _ _ hp (f3Add_lt 3 _ _)]

private theorem mod3_det_congr (p00 p01 p02 p10 p11 p12 p20 p21 p22 : Int) :
    ((p00 % 3) * ((p11 % 3) * (p22 % 3) - (p12 % 3) * (p21 % 3)) -
     (p10 % 3) * ((p01 % 3) * (p22 % 3) - (p02 % 3) * (p21 % 3)) +
     (p20 % 3) * ((p01 % 3) * (p12 % 3) - (p02 % 3) * (p11 % 3))) % 3 =
    (p00 * (p11 * p22 - p12 * p21) - p10 * (p01 * p22 - p02 * p21) + p20 * (p01 * p12 - p02 * p11)) % 3 := by
  have h1 : ∀ a b c d : Int, ((a % 3) * (b % 3) - (c % 3) * (d % 3)) % 3 = (a * b - c * d) % 3 := by
    intro a b c d
    rw [Int.sub_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.sub_emod]
  have h2 : ∀ x a b c d : Int, ((x % 3) * ((a % 3) * (b % 3) - (c % 3) * (d % 3))) % 3 = (x * (a * b - c * d)) % 3 := by
    intro x a b c d
    rw [Int.mul_emod, Int.emod_emod, h1, ← Int.mul_emod]
  rw [Int.add_emod, Int.sub_emod, h2, h2, h2, ← Int.sub_emod, ← Int.add_emod]

private theorem smul3_2_eq_f3Neg_3 : ∀ x, x < 27 → smul3 2 x = f3Neg 3 x := by
  have h : (List.range 27).all (fun x => smul3 2 x == f3Neg 3 x) = true := by decide
  exact fun x hx => beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_range.mpr hx))

private theorem lin3_3_id : ∀ z, z < 27 → lin3 3 1 3 9 z = z := by
  have h : (List.range 27).all (fun z => lin3 3 1 3 9 z == z) = true := by decide
  exact fun z hz => beq_iff_eq.mp (List.all_eq_true.mp h z (List.mem_range.mpr hz))

theorem invAGL3_left_right {p0 v1 v2 v3 : Nat} (hp : p0 < 27)
    (hind : isLinIndep3F3 v1 v2 v3 = true) :
    let inv := invAGL3 p0 v1 v2 v3
    let q0 := inv.1; let u1 := inv.2.1; let u2 := inv.2.2.1; let u3 := inv.2.2.2
    q0 < 27 ∧ u1 < 27 ∧ u2 < 27 ∧ u3 < 27 ∧ isLinIndep3F3 u1 u2 u3 = true ∧
    (∀ x, x < 27 → applyAGL3 q0 u1 u2 u3 (applyAGL3 p0 v1 v2 v3 x) = x) ∧
    (∀ x, x < 27 → applyAGL3 p0 v1 v2 v3 (applyAGL3 q0 u1 u2 u3 x) = x) := by
  intro inv q0 u1 u2 u3
  have hv1 : v1 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.1
  have hv2 : v2 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.2
  have hv3 : v3 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.2
  have hpack_lt : ∀ a b c : Nat, a % 3 + 3 * (b % 3) + 9 * (c % 3) < 27 := fun _ _ _ => by omega
  have hu : u1 < 27 ∧ u2 < 27 ∧ u3 < 27 := by
    exact ⟨hpack_lt _ _ _, hpack_lt _ _ _, hpack_lt _ _ _⟩
  have hq0 : q0 < 27 := by
    change smul3 2 (applyAGL3 0 u1 u2 u3 p0) < 27
    rw [smul3_2_eq_f3Neg_3 _ (by unfold applyAGL3 add3; omega)]
    exact f3Neg_lt 3 _
  have hL := lin3_invMat_left (n := 3) (w1 := 1) (w2 := 3) (w3 := 9) (by decide) (by decide) (by decide) hind
  have hR := lin3_invMat_right (n := 3) (w1 := 1) (w2 := 3) (w3 := 9) (by decide) (by decide) (by decide) hind
  have hv_eq : lin3 3 1 3 9 v1 = v1 ∧ lin3 3 1 3 9 v2 = v2 ∧ lin3 3 1 3 9 v3 = v3 :=
    ⟨lin3_3_id v1 hv1, lin3_3_id v2 hv2, lin3_3_id v3 hv3⟩
  have hu_eq : lin3 3 1 3 9 u1 = u1 ∧ lin3 3 1 3 9 u2 = u2 ∧ lin3 3 1 3 9 u3 = u3 :=
    ⟨lin3_3_id u1 hu.1, lin3_3_id u2 hu.2.1, lin3_3_id u3 hu.2.2⟩
  dsimp only [u1, u2, u3, inv, invAGL3] at hu_eq
  dsimp only at hL hR
  rw [hv_eq.1, hv_eq.2.1, hv_eq.2.2] at hL
  rw [hu_eq.1, hu_eq.2.1, hu_eq.2.2] at hR
  have hL' : lin3 3 v1 v2 v3 u1 = 1 ∧ lin3 3 v1 v2 v3 u2 = 3 ∧ lin3 3 v1 v2 v3 u3 = 9 := hL
  have hR' : lin3 3 u1 u2 u3 v1 = 1 ∧ lin3 3 u1 u2 u3 v2 = 3 ∧ lin3 3 u1 u2 u3 v3 = 9 := hR
  have hL_all : ∀ x, x < 27 → lin3 3 u1 u2 u3 (lin3 3 v1 v2 v3 x) = x := by
    intro x hx
    have hc := embed3_applyAGL3 (n := 3) (q0 := 0) (w1 := u1) (w2 := u2) (w3 := u3)
      (p0 := 0) (v1 := v1) (v2 := v2) (v3 := v3) (x := x)
      (show u1 < 3 ^ 3 from hu.1) (show u2 < 3 ^ 3 from hu.2.1) (show u3 < 3 ^ 3 from hu.2.2)
    rw [applyAGL3_eq_embed3 0 v1 v2 v3 x (by decide) hv1 hv2 hv3] at hc
    simp only [embed3, f3Zero_add 3 _ (lin3_lt 3 _ _ _ _), lin3_zero,
      f3Zero_add 3 0 (pow3_pos 3)] at hc
    rw [hc, hR'.1, hR'.2.1, hR'.2.2, lin3_3_id x hx]
  have hR_all : ∀ x, x < 27 → lin3 3 v1 v2 v3 (lin3 3 u1 u2 u3 x) = x := by
    intro x hx
    have hc := embed3_applyAGL3 (n := 3) (q0 := 0) (w1 := v1) (w2 := v2) (w3 := v3)
      (p0 := 0) (v1 := u1) (v2 := u2) (v3 := u3) (x := x)
      (show v1 < 3 ^ 3 from hv1) (show v2 < 3 ^ 3 from hv2) (show v3 < 3 ^ 3 from hv3)
    rw [applyAGL3_eq_embed3 0 u1 u2 u3 x (by decide) hu.1 hu.2.1 hu.2.2] at hc
    simp only [embed3, f3Zero_add 3 _ (lin3_lt 3 _ _ _ _), lin3_zero,
      f3Zero_add 3 0 (pow3_pos 3)] at hc
    rw [hc, hL'.1, hL'.2.1, hL'.2.2, lin3_3_id x hx]
  have hu_ind : isLinIndep3F3 u1 u2 u3 = true := by
    have hdet_u_ne : det3F3 u1 u2 u3 ≠ 0 := by
      have hm :
          ((((u1 % 3) * (v1 % 3) + ((u1 / 3) % 3) * (v2 % 3) + ((u1 / 9) % 3) * (v3 % 3)) % 3 = 1 ∧
            ((u1 % 3) * ((v1 / 3) % 3) + ((u1 / 3) % 3) * ((v2 / 3) % 3) + ((u1 / 9) % 3) * ((v3 / 3) % 3)) % 3 = 0 ∧
            ((u1 % 3) * ((v1 / 9) % 3) + ((u1 / 3) % 3) * ((v2 / 9) % 3) + ((u1 / 9) % 3) * ((v3 / 9) % 3)) % 3 = 0) ∧
           (((u2 % 3) * (v1 % 3) + ((u2 / 3) % 3) * (v2 % 3) + ((u2 / 9) % 3) * (v3 % 3)) % 3 = 0 ∧
            ((u2 % 3) * ((v1 / 3) % 3) + ((u2 / 3) % 3) * ((v2 / 3) % 3) + ((u2 / 9) % 3) * ((v3 / 3) % 3)) % 3 = 1 ∧
            ((u2 % 3) * ((v1 / 9) % 3) + ((u2 / 3) % 3) * ((v2 / 9) % 3) + ((u2 / 9) % 3) * ((v3 / 9) % 3)) % 3 = 0) ∧
           (((u3 % 3) * (v1 % 3) + ((u3 / 3) % 3) * (v2 % 3) + ((u3 / 9) % 3) * (v3 % 3)) % 3 = 0 ∧
            ((u3 % 3) * ((v1 / 3) % 3) + ((u3 / 3) % 3) * ((v2 / 3) % 3) + ((u3 / 9) % 3) * ((v3 / 3) % 3)) % 3 = 0 ∧
            ((u3 % 3) * ((v1 / 9) % 3) + ((u3 / 3) % 3) * ((v2 / 9) % 3) + ((u3 / 9) % 3) * ((v3 / 9) % 3)) % 3 = 1)) :=
        (invMat3F3_mod3_both hind).1
      have hp := det3Int_mul
        ((v1 % 3 : Nat) : Int) ((v2 % 3 : Nat) : Int) ((v3 % 3 : Nat) : Int)
        (((v1 / 3) % 3 : Nat) : Int) (((v2 / 3) % 3 : Nat) : Int) (((v3 / 3) % 3 : Nat) : Int)
        (((v1 / 9) % 3 : Nat) : Int) (((v2 / 9) % 3 : Nat) : Int) (((v3 / 9) % 3 : Nat) : Int)
        ((u1 % 3 : Nat) : Int) ((u2 % 3 : Nat) : Int) ((u3 % 3 : Nat) : Int)
        (((u1 / 3) % 3 : Nat) : Int) (((u2 / 3) % 3 : Nat) : Int) (((u3 / 3) % 3 : Nat) : Int)
        (((u1 / 9) % 3 : Nat) : Int) (((u2 / 9) % 3 : Nat) : Int) (((u3 / 9) % 3 : Nat) : Int)
      have hcast : ∀ a b c x y z val : Nat,
          (a * x + b * y + c * z) % 3 = val →
          ((x : Int) * a + (y : Int) * b + (z : Int) * c) % 3 = (val : Int) := by
        intro a b c x y z val h
        have h1 : (((a * x + b * y + c * z) % 3 : Nat) : Int) = (val : Int) := by rw [h]
        rw [ofNat_mod3, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
            Int.mul_comm (a : Int) (x : Int), Int.mul_comm (b : Int) (y : Int), Int.mul_comm (c : Int) (z : Int)] at h1
        exact h1
      have e00 := hcast _ _ _ _ _ _ 1 hm.1.1
      have e10 := hcast _ _ _ _ _ _ 0 hm.1.2.1
      have e20 := hcast _ _ _ _ _ _ 0 hm.1.2.2
      have e01 := hcast _ _ _ _ _ _ 0 hm.2.1.1
      have e11 := hcast _ _ _ _ _ _ 1 hm.2.1.2.1
      have e21 := hcast _ _ _ _ _ _ 0 hm.2.1.2.2
      have e02 := hcast _ _ _ _ _ _ 0 hm.2.2.1
      have e12 := hcast _ _ _ _ _ _ 0 hm.2.2.2.1
      have e22 := hcast _ _ _ _ _ _ 1 hm.2.2.2.2
      have hcong := mod3_det_congr
        (((v1 % 3 : Nat) : Int)*((u1 % 3 : Nat) : Int) + ((v2 % 3 : Nat) : Int)*(((u1/3)%3 : Nat) : Int) + ((v3 % 3 : Nat) : Int)*(((u1/9)%3 : Nat) : Int))
        (((v1 % 3 : Nat) : Int)*((u2 % 3 : Nat) : Int) + ((v2 % 3 : Nat) : Int)*(((u2/3)%3 : Nat) : Int) + ((v3 % 3 : Nat) : Int)*(((u2/9)%3 : Nat) : Int))
        (((v1 % 3 : Nat) : Int)*((u3 % 3 : Nat) : Int) + ((v2 % 3 : Nat) : Int)*(((u3/3)%3 : Nat) : Int) + ((v3 % 3 : Nat) : Int)*(((u3/9)%3 : Nat) : Int))
        ((((v1/3)%3 : Nat) : Int)*((u1 % 3 : Nat) : Int) + (((v2/3)%3 : Nat) : Int)*(((u1/3)%3 : Nat) : Int) + (((v3/3)%3 : Nat) : Int)*(((u1/9)%3 : Nat) : Int))
        ((((v1/3)%3 : Nat) : Int)*((u2 % 3 : Nat) : Int) + (((v2/3)%3 : Nat) : Int)*(((u2/3)%3 : Nat) : Int) + (((v3/3)%3 : Nat) : Int)*(((u2/9)%3 : Nat) : Int))
        ((((v1/3)%3 : Nat) : Int)*((u3 % 3 : Nat) : Int) + (((v2/3)%3 : Nat) : Int)*(((u3/3)%3 : Nat) : Int) + (((v3/3)%3 : Nat) : Int)*(((u3/9)%3 : Nat) : Int))
        ((((v1/9)%3 : Nat) : Int)*((u1 % 3 : Nat) : Int) + (((v2/9)%3 : Nat) : Int)*(((u1/3)%3 : Nat) : Int) + (((v3/9)%3 : Nat) : Int)*(((u1/9)%3 : Nat) : Int))
        ((((v1/9)%3 : Nat) : Int)*((u2 % 3 : Nat) : Int) + (((v2/9)%3 : Nat) : Int)*(((u2/3)%3 : Nat) : Int) + (((v3/9)%3 : Nat) : Int)*(((u2/9)%3 : Nat) : Int))
        ((((v1/9)%3 : Nat) : Int)*((u3 % 3 : Nat) : Int) + (((v2/9)%3 : Nat) : Int)*(((u3/3)%3 : Nat) : Int) + (((v3/9)%3 : Nat) : Int)*(((u3/9)%3 : Nat) : Int))
      dsimp only at hp
      rw [e00, e01, e02, e10, e11, e12, e20, e21, e22, hp] at hcong
      have hdu := det3_nat_to_int (u1 % 3) ((u1 / 3) % 3) ((u1 / 9) % 3)
        (u2 % 3) ((u2 / 3) % 3) ((u2 / 9) % 3) (u3 % 3) ((u3 / 3) % 3) ((u3 / 9) % 3)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      intro h0
      have hdu0 : ((((u1 % 3 : Nat) : Int) * ((((u2 / 3) % 3 : Nat) : Int) * (((u3 / 9) % 3 : Nat) : Int) - (((u3 / 3) % 3 : Nat) : Int) * (((u2 / 9) % 3 : Nat) : Int)) -
          (((u1 / 3) % 3 : Nat) : Int) * (((u2 % 3 : Nat) : Int) * (((u3 / 9) % 3 : Nat) : Int) - ((u3 % 3 : Nat) : Int) * (((u2 / 9) % 3 : Nat) : Int)) +
          (((u1 / 9) % 3 : Nat) : Int) * (((u2 % 3 : Nat) : Int) * (((u3 / 3) % 3 : Nat) : Int) - ((u3 % 3 : Nat) : Int) * (((u2 / 3) % 3 : Nat) : Int))) % 3) = 0 := by
        rw [← hdu]; change (det3F3 u1 u2 u3 : Int) = 0; rw [h0]; rfl
      rw [Int.mul_emod, hdu0, Int.mul_zero] at hcong
      have h1 : (1 : Int) = 0 := by simp at hcong
      omega
    unfold isLinIndep3F3
    rw [det3Zero_zero_eq_det3F3]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩, hdet_u_ne⟩
  have hq0_eq : q0 = f3Neg 3 (lin3 3 u1 u2 u3 p0) := by
    change smul3 2 (applyAGL3 0 u1 u2 u3 p0) = f3Neg 3 (lin3 3 u1 u2 u3 p0)
    rw [applyAGL3_eq_embed3 0 u1 u2 u3 p0 (by decide) hu.1 hu.2.1 hu.2.2]
    simp only [embed3, f3Zero_add 3 _ (lin3_lt 3 _ _ _ _)]
    exact smul3_2_eq_f3Neg_3 _ (lin3_lt 3 u1 u2 u3 p0)
  have hadd3_eq : ∀ a b, a < 27 → b < 27 → f3Add 3 a b = add3 a b := by
    intro a b ha hb
    change ((a % 3 + b % 3) % 3) + 3 * (((a / 3 % 3 + b / 3 % 3) % 3) + 3 * (((a / 3 / 3 % 3 + b / 3 / 3 % 3) % 3) + 3 * 0)) = add3 a b
    rw [Nat.div_div_eq_div_mul a 3 3, Nat.div_div_eq_div_mul b 3 3]
    unfold add3; omega
  refine ⟨hq0, hu.1, hu.2.1, hu.2.2, hu_ind, ?_, ?_⟩
  · intro x hx
    rw [applyAGL3_eq_embed3 q0 u1 u2 u3 _ hq0 hu.1 hu.2.1 hu.2.2,
        applyAGL3_eq_embed3 p0 v1 v2 v3 x hp hv1 hv2 hv3]
    unfold embed3
    rw [hadd3_eq p0 _ hp (lin3_lt 3 _ _ _ _),
        lin3_add (show u1 < 3 ^ 3 from hu.1) (show u2 < 3 ^ 3 from hu.2.1) (show u3 < 3 ^ 3 from hu.2.2), hL_all x hx, hq0_eq,
        ← f3Add_assoc, f3Add_comm 3 (f3Neg 3 _) _, f3Add_neg_self, f3Zero_add 3 x (show x < 3 ^ 3 from hx)]
  · intro x hx
    rw [applyAGL3_eq_embed3 p0 v1 v2 v3 _ hp hv1 hv2 hv3,
        applyAGL3_eq_embed3 q0 u1 u2 u3 x hq0 hu.1 hu.2.1 hu.2.2]
    unfold embed3
    rw [hadd3_eq q0 _ hq0 (lin3_lt 3 _ _ _ _),
        lin3_add (show v1 < 3 ^ 3 from hv1) (show v2 < 3 ^ 3 from hv2) (show v3 < 3 ^ 3 from hv3), hR_all x hx, hq0_eq]
    have hneg : lin3 3 v1 v2 v3 (f3Neg 3 (lin3 3 u1 u2 u3 p0)) = f3Neg 3 p0 := by
      rw [← smul3_2_eq_f3Neg_3 _ (lin3_lt 3 u1 u2 u3 p0),
          lin3_smul (show v1 < 3 ^ 3 from hv1) (show v2 < 3 ^ 3 from hv2) (show v3 < 3 ^ 3 from hv3), hR_all p0 hp]; rfl
    rw [hneg, ← f3Add_assoc, f3Add_neg_self, f3Zero_add 3 x (show x < 3 ^ 3 from hx)]

/-! ### 4-Fold Bijection Invariance & Averaged Moment Functional `μBar` -/

def sum4 (N : Nat) (F : Nat → Nat → Nat → Nat → Int) : Int :=
  sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d => F a b c d))))

theorem sumRange_bij {N : Nat} (f : Nat → Int) (σ σInv : Nat → Nat)
    (hσ : ∀ x, x < N → σ x < N)
    (hσInv : ∀ y, y < N → σInv y < N)
    (hL : ∀ x, x < N → σInv (σ x) = x)
    (hR : ∀ y, y < N → σ (σInv y) = y) :
    sumRange N (fun x => f (σ x)) = sumRange N f := by
  have h1 : ∀ x, x < N → f (σ x) = sumRange N (fun y => if y = σ x then f y else 0) := by
    intro x hx
    have h2 : ∀ y, y < N → (if y = σ x then f y else 0) = f (σ x) * (if y = σ x then 1 else 0) := by
      intro y _; split
      · next heq => rw [heq, Int.mul_one]
      · simp
    rw [sumRange_congr h2, sumRange_mul_left, sumRange_one (hσ x hx), Int.mul_one]
  rw [sumRange_congr h1, sumRange_swap]
  apply sumRange_congr; intro y hy
  have h3 : ∀ x, x < N → (if y = σ x then f y else 0) = f y * (if x = σInv y then 1 else 0) := by
    intro x hx
    by_cases heq : y = σ x
    · have hxi : x = σInv y := by rw [heq, hL x hx]
      rw [ite_eq_left heq, ite_eq_left hxi, Int.mul_one]
    · have hxi : x ≠ σInv y := by
        intro h; apply heq; rw [h, hR y hy]
      rw [ite_eq_right heq, ite_eq_right hxi, Int.mul_zero]
  rw [sumRange_congr h3, sumRange_mul_left, sumRange_one (hσInv y hy), Int.mul_one]

theorem sum4_congr {N : Nat} {F G : Nat → Nat → Nat → Nat → Int}
    (h : ∀ a b c d, a < N → b < N → c < N → d < N → F a b c d = G a b c d) :
    sum4 N F = sum4 N G := by
  unfold sum4
  apply sumRange_congr; intro a ha
  apply sumRange_congr; intro b hb
  apply sumRange_congr; intro c hc
  apply sumRange_congr; intro d hd
  exact h a b c d ha hb hc hd

theorem sum4_nonneg {N : Nat} {F : Nat → Nat → Nat → Nat → Int}
    (h : ∀ a b c d, a < N → b < N → c < N → d < N → 0 ≤ F a b c d) :
    0 ≤ sum4 N F := by
  unfold sum4
  exact sumRange_nonneg (fun a ha => sumRange_nonneg (fun b hb =>
    sumRange_nonneg (fun c hc => sumRange_nonneg (fun d hd => h a b c d ha hb hc hd))))

theorem sum4_zero {N : Nat} : sum4 N (fun _ _ _ _ => 0) = 0 := by
  unfold sum4
  simp only [sumRange_eq_zero (fun _ _ => rfl)]

theorem sum4_add {N : Nat} (F G : Nat → Nat → Nat → Nat → Int) :
    sum4 N (fun a b c d => F a b c d + G a b c d) = sum4 N F + sum4 N G := by
  unfold sum4
  simp only [sumRange_add_fn]

theorem sum4_mul_left {N : Nat} (c : Int) (F : Nat → Nat → Nat → Nat → Int) :
    sum4 N (fun a b c' d => c * F a b c' d) = c * sum4 N F := by
  unfold sum4
  simp only [sumRange_mul_left]

theorem sum4_swap {N : Nat} (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sum4 N (fun a b c d => sum4 N (fun a' b' c' d' => F a b c d a' b' c' d')) =
    sum4 N (fun a' b' c' d' => sum4 N (fun a b c d => F a b c d a' b' c' d')) := by
  unfold sum4
  have s1 : ∀ A : Nat → Nat → Nat → Nat → Nat → Int,
      sumRange N (fun x => sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d => A x a b c d))))) =
      sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d => sumRange N (fun x => A x a b c d))))) := by
    intro A
    rw [sumRange_swap]
    apply sumRange_congr; intro a _
    rw [sumRange_swap]
    apply sumRange_congr; intro b _
    rw [sumRange_swap]
    apply sumRange_congr; intro c _
    rw [sumRange_swap]
  -- Swap d, then c, then b, then a across sum4 via pull1!
  have pull1 : ∀ G : Nat → Nat → Nat → Nat → Nat → Int,
      sumRange N (fun x => sum4 N (fun a' b' c' d' => G x a' b' c' d')) =
      sum4 N (fun a' b' c' d' => sumRange N (fun x => G x a' b' c' d')) := fun G => s1 G
  change sumRange N (fun a => sumRange N (fun b => sumRange N (fun c =>
    sumRange N (fun d => sum4 N (fun a' b' c' d' => F a b c d a' b' c' d'))))) = _
  have h4 : ∀ a b c, sumRange N (fun d => sum4 N (fun a' b' c' d' => F a b c d a' b' c' d')) =
      sum4 N (fun a' b' c' d' => sumRange N (fun d => F a b c d a' b' c' d')) :=
    fun a b c => pull1 (fun d a' b' c' d' => F a b c d a' b' c' d')
  simp only [h4]
  have h3 : ∀ a b, sumRange N (fun c => sum4 N (fun a' b' c' d' => sumRange N (fun d => F a b c d a' b' c' d'))) =
      sum4 N (fun a' b' c' d' => sumRange N (fun c => sumRange N (fun d => F a b c d a' b' c' d'))) :=
    fun a b => pull1 (fun c a' b' c' d' => sumRange N (fun d => F a b c d a' b' c' d'))
  simp only [h3]
  have h2 : ∀ a, sumRange N (fun b => sum4 N (fun a' b' c' d' => sumRange N (fun c => sumRange N (fun d => F a b c d a' b' c' d')))) =
      sum4 N (fun a' b' c' d' => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d => F a b c d a' b' c' d')))) :=
    fun a => pull1 (fun b a' b' c' d' => sumRange N (fun c => sumRange N (fun d => F a b c d a' b' c' d')))
  simp only [h2]
  exact pull1 (fun a a' b' c' d' => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d => F a b c d a' b' c' d'))))

theorem sum4_single {N a0 b0 c0 d0 : Nat} (ha : a0 < N) (hb : b0 < N) (hc : c0 < N) (hd : d0 < N)
    (val : Int) :
    sum4 N (fun a b c d => if a = a0 ∧ b = b0 ∧ c = c0 ∧ d = d0 then val else 0) = val := by
  unfold sum4
  have h1 : ∀ a b c,
      sumRange N (fun d => if a = a0 ∧ b = b0 ∧ c = c0 ∧ d = d0 then val else 0) =
      if a = a0 ∧ b = b0 ∧ c = c0 then val else 0 := by
    intro a b c
    by_cases h : a = a0 ∧ b = b0 ∧ c = c0
    · rcases h with ⟨rfl, rfl, rfl⟩
      have hs : ∀ d, d < N → (if a = a ∧ b = b ∧ c = c ∧ d = d0 then val else 0) =
          val * (if d = d0 then 1 else 0) := by
        intro d _; split <;> (try simp_all)
      rw [sumRange_congr hs, sumRange_mul_left, sumRange_one hd, Int.mul_one]
      simp
    · rw [sumRange_eq_zero (fun d _ => by
        have : ¬(a = a0 ∧ b = b0 ∧ c = c0 ∧ d = d0) := fun hx => h ⟨hx.1, hx.2.1, hx.2.2.1⟩
        simp [this]), ite_eq_right h]
  simp only [h1]
  have h2 : ∀ a b,
      sumRange N (fun c => if a = a0 ∧ b = b0 ∧ c = c0 then val else 0) =
      if a = a0 ∧ b = b0 then val else 0 := by
    intro a b
    by_cases h : a = a0 ∧ b = b0
    · rcases h with ⟨rfl, rfl⟩
      have hs : ∀ c, c < N → (if a = a ∧ b = b ∧ c = c0 then val else 0) =
          val * (if c = c0 then 1 else 0) := by
        intro c _; split <;> (try simp_all)
      rw [sumRange_congr hs, sumRange_mul_left, sumRange_one hc, Int.mul_one]; simp
    · rw [sumRange_eq_zero (fun c _ => by
        have : ¬(a = a0 ∧ b = b0 ∧ c = c0) := fun hx => h ⟨hx.1, hx.2.1⟩
        simp [this]), ite_eq_right h]
  simp only [h2]
  have h3 : ∀ a,
      sumRange N (fun b => if a = a0 ∧ b = b0 then val else 0) =
      if a = a0 then val else 0 := by
    intro a
    by_cases h : a = a0
    · subst h
      have hs : ∀ b, b < N → (if a = a ∧ b = b0 then val else 0) =
          val * (if b = b0 then 1 else 0) := by
        intro b _; split <;> (try simp_all)
      rw [sumRange_congr hs, sumRange_mul_left, sumRange_one hb, Int.mul_one]; simp
    · rw [sumRange_eq_zero (fun b _ => by
        have : ¬(a = a0 ∧ b = b0) := fun hx => h hx.1
        simp [this]), ite_eq_right h]
  simp only [h3]
  have hs : ∀ a, a < N → (if a = a0 then val else 0) = val * (if a = a0 then 1 else 0) := by
    intro a _; split <;> simp
  rw [sumRange_congr hs, sumRange_mul_left, sumRange_one ha, Int.mul_one]

theorem sum4_bij {N : Nat} (F : Nat → Nat → Nat → Nat → Int)
    (T TInv : Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
    (hT : ∀ a b c d, a < N → b < N → c < N → d < N →
      let r := T a b c d; r.1 < N ∧ r.2.1 < N ∧ r.2.2.1 < N ∧ r.2.2.2 < N)
    (hTInv : ∀ a b c d, a < N → b < N → c < N → d < N →
      let r := TInv a b c d; r.1 < N ∧ r.2.1 < N ∧ r.2.2.1 < N ∧ r.2.2.2 < N)
    (hL : ∀ a b c d, a < N → b < N → c < N → d < N →
      let r := T a b c d; TInv r.1 r.2.1 r.2.2.1 r.2.2.2 = (a, b, c, d))
    (hR : ∀ a b c d, a < N → b < N → c < N → d < N →
      let r := TInv a b c d; T r.1 r.2.1 r.2.2.1 r.2.2.2 = (a, b, c, d)) :
    sum4 N (fun a b c d => let r := T a b c d; F r.1 r.2.1 r.2.2.1 r.2.2.2) = sum4 N F := by
  have step1 : sum4 N (fun a b c d => let r := T a b c d; F r.1 r.2.1 r.2.2.1 r.2.2.2) =
      sum4 N (fun a b c d => sum4 N (fun a' b' c' d' =>
        let r := T a b c d
        if a' = r.1 ∧ b' = r.2.1 ∧ c' = r.2.2.1 ∧ d' = r.2.2.2 then F a' b' c' d' else 0)) := by
    apply sum4_congr; intro a b c d ha hb hc hd
    have hr := hT a b c d ha hb hc hd
    have hc1 : sum4 N (fun a' b' c' d' =>
        let r := T a b c d
        if a' = r.1 ∧ b' = r.2.1 ∧ c' = r.2.2.1 ∧ d' = r.2.2.2 then F a' b' c' d' else 0) =
        sum4 N (fun a' b' c' d' =>
        let r := T a b c d
        if a' = r.1 ∧ b' = r.2.1 ∧ c' = r.2.2.1 ∧ d' = r.2.2.2 then F r.1 r.2.1 r.2.2.1 r.2.2.2 else 0) := by
      apply sum4_congr; intro a' b' c' d' _ _ _ _
      dsimp only
      split
      · next h => rcases h with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
      · rfl
    rw [hc1, sum4_single hr.1 hr.2.1 hr.2.2.1 hr.2.2.2]
  rw [step1, sum4_swap]
  apply sum4_congr; intro a' b' c' d' ha' hb' hc' hd'
  have hr' := hTInv a' b' c' d' ha' hb' hc' hd'
  have hiff : ∀ a b c d, a < N → b < N → c < N → d < N →
      ((let r := T a b c d; a' = r.1 ∧ b' = r.2.1 ∧ c' = r.2.2.1 ∧ d' = r.2.2.2) ↔
       (let s := TInv a' b' c' d'; a = s.1 ∧ b = s.2.1 ∧ c = s.2.2.1 ∧ d = s.2.2.2)) := by
    intro a b c d ha hb hc hd
    constructor
    · intro h
      have hTeq : T a b c d = (a', b', c', d') := by
        cases ht : T a b c d with
        | mk p1 r1 => cases r1 with
          | mk p2 r2 => cases r2 with
            | mk p3 p4 => simp only [ht] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      have h1 := hL a b c d ha hb hc hd
      rw [hTeq] at h1
      simp [h1]
    · intro h
      have hSeq : TInv a' b' c' d' = (a, b, c, d) := by
        cases hs : TInv a' b' c' d' with
        | mk p1 r1 => cases r1 with
          | mk p2 r2 => cases r2 with
            | mk p3 p4 => simp only [hs] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      have h1 := hR a' b' c' d' ha' hb' hc' hd'
      rw [hSeq] at h1
      simp [h1]
  have hcongr : sum4 N (fun a b c d =>
      let r := T a b c d
      if a' = r.1 ∧ b' = r.2.1 ∧ c' = r.2.2.1 ∧ d' = r.2.2.2 then F a' b' c' d' else 0) =
      sum4 N (fun a b c d =>
      let s := TInv a' b' c' d'
      if a = s.1 ∧ b = s.2.1 ∧ c = s.2.2.1 ∧ d = s.2.2.2 then F a' b' c' d' else 0) := by
    apply sum4_congr; intro a b c d ha hb hc hd
    have hi := hiff a b c d ha hb hc hd
    by_cases h1 : (let r := T a b c d; a' = r.1 ∧ b' = r.2.1 ∧ c' = r.2.2.1 ∧ d' = r.2.2.2)
    · rw [ite_eq_left h1, ite_eq_left (hi.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hi.mpr h2))]
  rw [hcongr, sum4_single hr'.1 hr'.2.1 hr'.2.2.1 hr'.2.2.2]

/-- **Averaged `F_3^3` Moment Functional `μBar n μ`:** sums `μ(φ(S))` over EVERY valid
    affine 3-frame `φ = (q0, w1, w2, w3)` in `F_3^n`. -/
def μBar (n : Nat) (μ : List Nat → Int) (S : List Nat) : Int :=
  sum4 (3 ^ n) (fun q0 w1 w2 w3 =>
    if isLinIndep3B n w1 w2 w3 then μ (S.map (embed3 n q0 w1 w2 w3)) else 0)

theorem μBar_canon {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ) (S : List Nat) :
    μBar n μ S = μBar n μ (sortDedup S) := by
  unfold μBar
  apply sum4_congr; intro q0 w1 w2 w3 _ _ _ _
  split
  · rw [h.canon (S.map _), h.canon ((sortDedup S).map _)]
    congr 1; apply sortDedup_eq_of_mem_iff; intro y
    simp only [List.mem_map, mem_sortDedup]
  · rfl

theorem μBar_line_zero {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    (S : List Nat) (hlen : S.length ≤ 6) (hstrict : IsSortedStrict S)
    (h27 : ∀ x ∈ S, x < 27) (hline : hasLine3 S = true) :
    μBar n μ S = 0 := by
  rcases hasLine3_exists_pair hline hstrict with ⟨a, b, hab, haS, hbS, hcS⟩
  have ha27 := h27 a haS
  have hb27 := h27 b hbS
  rw [← sum4_zero (N := 3 ^ n)]
  unfold μBar
  apply sum4_congr; intro q0 w1 w2 w3 _ hw1 hw2 hw3
  split
  · next hind =>
    apply h.line_zero (S.map (embed3 n q0 w1 w2 w3)) (by simp [hlen])
    refine ⟨embed3 n q0 w1 w2 w3 a, embed3 n q0 w1 w2 w3 b,
      embed3_lt n q0 w1 w2 w3 a, embed3_lt n q0 w1 w2 w3 b, ?_,
      List.mem_map.mpr ⟨a, haS, rfl⟩, List.mem_map.mpr ⟨b, hbS, rfl⟩, ?_⟩
    · intro heq
      have := embed3_inj hw1 hw2 hw3 hind ha27 hb27 heq
      omega
    · rw [← embed3_third3 hw1 hw2 hw3]
      exact List.mem_map.mpr ⟨third3 a b, hcS, rfl⟩
  · rfl

theorem μBar_psd {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    (terms : List (Int × List Nat)) (hval : ∀ t ∈ terms, ValidRowL3 27 t.2) :
    0 ≤ quadFormL3 (μBar n μ) terms := by
  have hcomm : ∀ L1 L2 : List (Int × List Nat),
      bilFormL3 (μBar n μ) L1 L2 =
      sum4 (3 ^ n) (fun q0 w1 w2 w3 =>
        if isLinIndep3B n w1 w2 w3 then
          bilFormL3 μ (L1.map (fun t => (t.1, t.2.map (embed3 n q0 w1 w2 w3))))
                      (L2.map (fun t => (t.1, t.2.map (embed3 n q0 w1 w2 w3))))
        else 0) := by
    intro L1 L2
    have hlistSum_sum4 : ∀ {α : Type} (L : List α) (G : α → Nat → Nat → Nat → Nat → Int),
        listSum (L.map (fun x => sum4 (3 ^ n) (G x))) =
        sum4 (3 ^ n) (fun a b c d => listSum (L.map (fun x => G x a b c d))) := by
      intro α L G
      induction L with
      | nil => simp [listSum, sum4_zero]
      | cons x xs ih =>
        simp only [List.map_cons, listSum, ih, sum4_add]
    unfold bilFormL3 μBar
    have hinner : ∀ t1 : Int × List Nat,
        listSum (L2.map (fun t2 => t1.1 * t2.1 *
          sum4 (3 ^ n) (fun q0 w1 w2 w3 =>
            if isLinIndep3B n w1 w2 w3 then μ ((t1.2 ++ t2.2).map (embed3 n q0 w1 w2 w3)) else 0))) =
        sum4 (3 ^ n) (fun q0 w1 w2 w3 =>
          if isLinIndep3B n w1 w2 w3 then
            listSum (L2.map (fun t2 => t1.1 * t2.1 * μ (t1.2.map (embed3 n q0 w1 w2 w3) ++ t2.2.map (embed3 n q0 w1 w2 w3))))
          else 0) := by
      intro t1
      have h1 : ∀ t2 ∈ L2,
          t1.1 * t2.1 * sum4 (3 ^ n) (fun q0 w1 w2 w3 =>
            if isLinIndep3B n w1 w2 w3 then μ ((t1.2 ++ t2.2).map (embed3 n q0 w1 w2 w3)) else 0) =
          sum4 (3 ^ n) (fun q0 w1 w2 w3 =>
            if isLinIndep3B n w1 w2 w3 then
              t1.1 * t2.1 * μ (t1.2.map (embed3 n q0 w1 w2 w3) ++ t2.2.map (embed3 n q0 w1 w2 w3))
            else 0) := by
        intro t2 _
        rw [← sum4_mul_left]
        apply sum4_congr; intro q0 w1 w2 w3 _ _ _ _
        split
        · rw [List.map_append]
        · rw [Int.mul_zero]
      rw [listSum_map_congr h1, hlistSum_sum4]
      apply sum4_congr; intro q0 w1 w2 w3 _ _ _ _
      split
      · rfl
      · exact listSum_map_zero L2
    rw [listSum_map_congr (fun t1 _ => hinner t1), hlistSum_sum4]
    apply sum4_congr; intro q0 w1 w2 w3 _ _ _ _
    split
    · rw [List.map_map]
      apply listSum_map_congr; intro t1 _
      simp only [Function.comp_apply, List.map_map]
      rfl
    · exact listSum_map_zero L1
  unfold quadFormL3
  rw [hcomm terms terms]
  apply sum4_nonneg; intro q0 w1 w2 w3 _ _ _ _
  split
  · apply h.psd
    intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    have hv := hval s hs
    refine ⟨by simp [hv.1], fun y hy => ?_⟩
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact embed3_lt n q0 w1 w2 w3 x
  · exact Int.le_refl 0

/-- **`AGL(3, 3)` Invariance of `μBar`:** for EVERY affine automorphism `(p0, v1, v2, v3)`
    of `F_3^3`, `μBar n μ (S.map (applyAGL3 p0 v1 v2 v3)) = μBar n μ S`! -/
theorem μBar_agl3_inv {n : Nat} {μ : List Nat → Int}
    (p0 v1 v2 v3 : Nat) (hp : p0 < 27) (hind : isLinIndep3F3 v1 v2 v3 = true)
    (S : List Nat) :
    μBar n μ (S.map (applyAGL3 p0 v1 v2 v3)) = μBar n μ S := by
  let inv := invAGL3 p0 v1 v2 v3
  let r0 := inv.1; let u1 := inv.2.1; let u2 := inv.2.2.1; let u3 := inv.2.2.2
  have hinv := invAGL3_left_right hp hind
  have hr0 : r0 < 27 := hinv.1
  have hu1 : u1 < 27 := hinv.2.1
  have hu2 : u2 < 27 := hinv.2.2.1
  have hu3 : u3 < 27 := hinv.2.2.2.1
  have huind : isLinIndep3F3 u1 u2 u3 = true := hinv.2.2.2.2.1
  have hinvL := hinv.2.2.2.2.2.1
  have hinvR := hinv.2.2.2.2.2.2
  have hv1 : v1 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.1
  have hv2 : v2 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.2
  have hv3 : v3 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.2
  let T : Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat := fun q0 w1 w2 w3 =>
    (embed3 n q0 w1 w2 w3 p0, lin3 n w1 w2 w3 v1, lin3 n w1 w2 w3 v2, lin3 n w1 w2 w3 v3)
  let TInv : Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat := fun q0 w1 w2 w3 =>
    (embed3 n q0 w1 w2 w3 r0, lin3 n w1 w2 w3 u1, lin3 n w1 w2 w3 u2, lin3 n w1 w2 w3 u3)
  have hT_lt : ∀ q0 w1 w2 w3, q0 < 3^n → w1 < 3^n → w2 < 3^n → w3 < 3^n →
      let r := T q0 w1 w2 w3; r.1 < 3^n ∧ r.2.1 < 3^n ∧ r.2.2.1 < 3^n ∧ r.2.2.2 < 3^n :=
    fun q0 w1 w2 w3 _ _ _ _ => ⟨embed3_lt n q0 w1 w2 w3 p0, lin3_lt n w1 w2 w3 v1, lin3_lt n w1 w2 w3 v2, lin3_lt n w1 w2 w3 v3⟩
  have hTInv_lt : ∀ q0 w1 w2 w3, q0 < 3^n → w1 < 3^n → w2 < 3^n → w3 < 3^n →
      let r := TInv q0 w1 w2 w3; r.1 < 3^n ∧ r.2.1 < 3^n ∧ r.2.2.1 < 3^n ∧ r.2.2.2 < 3^n :=
    fun q0 w1 w2 w3 _ _ _ _ => ⟨embed3_lt n q0 w1 w2 w3 r0, lin3_lt n w1 w2 w3 u1, lin3_lt n w1 w2 w3 u2, lin3_lt n w1 w2 w3 u3⟩
  have hTL : ∀ q0 w1 w2 w3, q0 < 3^n → w1 < 3^n → w2 < 3^n → w3 < 3^n →
      let r := T q0 w1 w2 w3; TInv r.1 r.2.1 r.2.2.1 r.2.2.2 = (q0, w1, w2, w3) := by
    intro q0 w1 w2 w3 hq0 hw1 hw2 hw3
    dsimp only [T, TInv]
    have hlin : lin3 n (lin3 n w1 w2 w3 v1) (lin3 n w1 w2 w3 v2) (lin3 n w1 w2 w3 v3) u1 = w1 ∧
        lin3 n (lin3 n w1 w2 w3 v1) (lin3 n w1 w2 w3 v2) (lin3 n w1 w2 w3 v3) u2 = w2 ∧
        lin3 n (lin3 n w1 w2 w3 v1) (lin3 n w1 w2 w3 v2) (lin3 n w1 w2 w3 v3) u3 = w3 :=
      lin3_invMat_left hw1 hw2 hw3 hind
    have hq : embed3 n (embed3 n q0 w1 w2 w3 p0)
        (lin3 n w1 w2 w3 v1) (lin3 n w1 w2 w3 v2) (lin3 n w1 w2 w3 v3) r0 = q0 := by
      rw [← embed3_applyAGL3 hw1 hw2 hw3]
      have h0 : applyAGL3 p0 v1 v2 v3 r0 = 0 := by
        have hzero := hinvR 0 (by decide)
        have hrg : applyAGL3 r0 u1 u2 u3 0 = r0 := by
          rw [applyAGL3_eq_embed3 r0 u1 u2 u3 0 hr0 hu1 hu2 hu3, embed3_zero (n := 3) (show r0 < 3 ^ 3 from hr0)]
        rw [hrg] at hzero; exact hzero
      rw [h0, embed3_zero hq0]
    rw [hq, hlin.1, hlin.2.1, hlin.2.2]
  have hTR : ∀ q0 w1 w2 w3, q0 < 3^n → w1 < 3^n → w2 < 3^n → w3 < 3^n →
      let r := TInv q0 w1 w2 w3; T r.1 r.2.1 r.2.2.1 r.2.2.2 = (q0, w1, w2, w3) := by
    intro q0 w1 w2 w3 hq0 hw1 hw2 hw3
    dsimp only [T, TInv]
    have hlin : lin3 n (lin3 n w1 w2 w3 u1) (lin3 n w1 w2 w3 u2) (lin3 n w1 w2 w3 u3) v1 = w1 ∧
        lin3 n (lin3 n w1 w2 w3 u1) (lin3 n w1 w2 w3 u2) (lin3 n w1 w2 w3 u3) v2 = w2 ∧
        lin3 n (lin3 n w1 w2 w3 u1) (lin3 n w1 w2 w3 u2) (lin3 n w1 w2 w3 u3) v3 = w3 :=
      lin3_invMat_right hw1 hw2 hw3 hind
    have hq : embed3 n (embed3 n q0 w1 w2 w3 r0)
        (lin3 n w1 w2 w3 u1) (lin3 n w1 w2 w3 u2) (lin3 n w1 w2 w3 u3) p0 = q0 := by
      rw [← embed3_applyAGL3 hw1 hw2 hw3]
      have h0 : applyAGL3 r0 u1 u2 u3 p0 = 0 := by
        have hzero := hinvL 0 (by decide)
        have hpg : applyAGL3 p0 v1 v2 v3 0 = p0 := by
          rw [applyAGL3_eq_embed3 p0 v1 v2 v3 0 hp hv1 hv2 hv3, embed3_zero (n := 3) (show p0 < 3 ^ 3 from hp)]
        rw [hpg] at hzero; exact hzero
      rw [h0, embed3_zero hq0]
    rw [hq, hlin.1, hlin.2.1, hlin.2.2]
  have hind_pres : ∀ w1 w2 w3, w1 < 3^n → w2 < 3^n → w3 < 3^n →
      isLinIndep3B n (lin3 n w1 w2 w3 v1) (lin3 n w1 w2 w3 v2) (lin3 n w1 w2 w3 v3) =
      isLinIndep3B n w1 w2 w3 := by
    intro w1 w2 w3 hw1 hw2 hw3
    apply Bool.eq_iff_iff.mpr
    rw [isLinIndep3B_iff_ker (lin3_lt n w1 w2 w3 v1) (lin3_lt n w1 w2 w3 v2) (lin3_lt n w1 w2 w3 v3),
        isLinIndep3B_iff_ker hw1 hw2 hw3]
    constructor
    · intro hker' x hx hlin0
      let y := applyAGL3 0 u1 u2 u3 x
      have hy27 : y < 27 := by
        dsimp only [y]; rw [applyAGL3_eq_embed3 0 u1 u2 u3 x (by decide) hu1 hu2 hu3]
        exact embed3_lt 3 0 u1 u2 u3 x
      have hvy : applyAGL3 0 v1 v2 v3 y = x := by
        have h1 := embed3_applyAGL3 (n := 3) (q0 := 0) (w1 := v1) (w2 := v2) (w3 := v3)
          (p0 := 0) (v1 := u1) (v2 := u2) (v3 := u3) (x := x)
          (show v1 < 3 ^ 3 from hv1) (show v2 < 3 ^ 3 from hv2) (show v3 < 3 ^ 3 from hv3)
        rw [applyAGL3_eq_embed3 0 v1 v2 v3 y (by decide) hv1 hv2 hv3]
        dsimp only [y]
        rw [h1]
        have hL : lin3 3 (lin3 3 1 3 9 v1) (lin3 3 1 3 9 v2) (lin3 3 1 3 9 v3) u1 = 1 ∧
            lin3 3 (lin3 3 1 3 9 v1) (lin3 3 1 3 9 v2) (lin3 3 1 3 9 v3) u2 = 3 ∧
            lin3 3 (lin3 3 1 3 9 v1) (lin3 3 1 3 9 v2) (lin3 3 1 3 9 v3) u3 = 9 :=
          lin3_invMat_left (n := 3) (w1 := 1) (w2 := 3) (w3 := 9) (by decide) (by decide) (by decide) hind
        rw [lin3_3_id v1 hv1, lin3_3_id v2 hv2, lin3_3_id v3 hv3] at hL
        rw [embed3_zero (n := 3) (by decide), hL.1, hL.2.1, hL.2.2]
        unfold embed3; rw [f3Zero_add 3 _ (lin3_lt 3 _ _ _ _), lin3_3_id x hx]
      have hly0 : lin3 n (lin3 n w1 w2 w3 v1) (lin3 n w1 w2 w3 v2) (lin3 n w1 w2 w3 v3) y = 0 := by
        have hc := embed3_applyAGL3 (n := n) (q0 := 0) (w1 := w1) (w2 := w2) (w3 := w3)
          (p0 := 0) (v1 := v1) (v2 := v2) (v3 := v3) (x := y) hw1 hw2 hw3
        simp only [embed3, f3Zero_add n _ (lin3_lt n _ _ _ _), lin3_zero, f3Zero_add n 0 (pow3_pos n)] at hc
        rw [← hc, hvy]; exact hlin0
      have hy0 := hker' y hy27 hly0
      rw [← hvy, hy0]
      rw [applyAGL3_eq_embed3 0 v1 v2 v3 0 (by decide) hv1 hv2 hv3, embed3_zero (n := 3) (by decide)]
    · intro hker x hx hlin'
      have hc := embed3_applyAGL3 (n := n) (q0 := 0) (w1 := w1) (w2 := w2) (w3 := w3)
        (p0 := 0) (v1 := v1) (v2 := v2) (v3 := v3) (x := x) hw1 hw2 hw3
      simp only [embed3, f3Zero_add n _ (lin3_lt n _ _ _ _), lin3_zero, f3Zero_add n 0 (pow3_pos n)] at hc
      rw [← hc] at hlin'
      have hvx27 : applyAGL3 0 v1 v2 v3 x < 27 := by
        rw [applyAGL3_eq_embed3 0 v1 v2 v3 x (by decide) hv1 hv2 hv3]
        exact embed3_lt 3 0 v1 v2 v3 x
      have hvx0 := hker (applyAGL3 0 v1 v2 v3 x) hvx27 hlin'
      -- Apply linear inverse u to get x = 0!
      have h1 := embed3_applyAGL3 (n := 3) (q0 := 0) (w1 := u1) (w2 := u2) (w3 := u3)
        (p0 := 0) (v1 := v1) (v2 := v2) (v3 := v3) (x := x)
        (show u1 < 3 ^ 3 from hu1) (show u2 < 3 ^ 3 from hu2) (show u3 < 3 ^ 3 from hu3)
      have hR : lin3 3 (lin3 3 1 3 9 u1) (lin3 3 1 3 9 u2) (lin3 3 1 3 9 u3) v1 = 1 ∧
          lin3 3 (lin3 3 1 3 9 u1) (lin3 3 1 3 9 u2) (lin3 3 1 3 9 u3) v2 = 3 ∧
          lin3 3 (lin3 3 1 3 9 u1) (lin3 3 1 3 9 u2) (lin3 3 1 3 9 u3) v3 = 9 :=
        lin3_invMat_right (n := 3) (w1 := 1) (w2 := 3) (w3 := 9) (by decide) (by decide) (by decide) hind
      rw [lin3_3_id u1 hu1, lin3_3_id u2 hu2, lin3_3_id u3 hu3] at hR
      rw [hvx0, embed3_zero (n := 3) (by decide), hR.1, hR.2.1, hR.2.2] at h1
      unfold embed3 at h1
      rw [f3Zero_add 3 _ (lin3_lt 3 _ _ _ _), lin3_3_id x hx] at h1
      exact h1.symm
  unfold μBar
  have hrew : sum4 (3 ^ n) (fun q0 w1 w2 w3 =>
      if isLinIndep3B n w1 w2 w3 then μ ((S.map (applyAGL3 p0 v1 v2 v3)).map (embed3 n q0 w1 w2 w3)) else 0) =
      sum4 (3 ^ n) (fun q0 w1 w2 w3 =>
        let r := T q0 w1 w2 w3
        if isLinIndep3B n r.2.1 r.2.2.1 r.2.2.2 then μ (S.map (embed3 n r.1 r.2.1 r.2.2.1 r.2.2.2)) else 0) := by
    apply sum4_congr; intro q0 w1 w2 w3 _ hw1 hw2 hw3
    dsimp only [T]
    rw [hind_pres w1 w2 w3 hw1 hw2 hw3]
    split
    · rw [List.map_map]
      congr 1
      apply List.map_congr_left; intro x _
      exact embed3_applyAGL3 hw1 hw2 hw3
    · rfl
  rw [hrew]
  exact sum4_bij (fun q0 w1 w2 w3 => if isLinIndep3B n w1 w2 w3 then μ (S.map (embed3 n q0 w1 w2 w3)) else 0)
    T TInv hT_lt hTInv_lt hTL hTR

/-! ### Exact Frame Counts for `μBar [0]` and `μBar [0, 1]` -/

private theorem sumRange_count_excl3 {N a b c : Nat}
    (ha : a < N) (hb : b < N) (hc : c < N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sumRange N (fun x => if x != a && x != b && x != c then (1 : Int) else 0) = (N : Int) - 3 := by
  have hsplit : ∀ x, x < N →
      (if x != a && x != b && x != c then (1 : Int) else 0) +
      ((if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0)) = 1 := by
    intro x _
    by_cases h1 : x = a
    · subst h1; simp [hab, hac]
    · by_cases h2 : x = b
      · subst h2; simp [h1, hbc]
      · by_cases h3 : x = c
        · subst h3; simp [h1, h2]
        · have b1 : (x != a) = true := bne_iff_ne.mpr h1
          have b2 : (x != b) = true := bne_iff_ne.mpr h2
          have b3 : (x != c) = true := bne_iff_ne.mpr h3
          simp [h1, h2, h3, b1, b2, b3]
  have hsum : sumRange N (fun x => (if x != a && x != b && x != c then (1 : Int) else 0) +
      ((if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0))) = (N : Int) := by
    rw [sumRange_congr hsplit, sumRange_const, Int.mul_one]
  rw [sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_one ha, sumRange_one hb, sumRange_one hc] at hsum
  omega

private theorem sumRange_count_excl9 {n w1 w2 : Nat}
    (hw1 : w1 < 3 ^ n) (hw2 : w2 < 3 ^ n)
    (h1 : w1 ≠ 0) (h2 : w2 ≠ 0) (h21 : w2 ≠ w1) (h2n1 : w2 ≠ f3Neg n w1) :
    sumRange (3 ^ n) (fun w3 =>
      if (List.range 3).all (fun a => (List.range 3).all (fun b =>
          w3 != f3Add n (f3Smul n a w1) (f3Smul n b w2))) then (1 : Int) else 0) =
    ((3 ^ n : Nat) : Int) - 9 := by
  let pt (a b : Nat) : Nat := f3Add n (f3Smul n a w1) (f3Smul n b w2)
  have hlin2 : ∀ a b, a < 3 → b < 3 → pt a b = 0 → a = 0 ∧ b = 0 := by
    intro a b ha hb h0
    dsimp only [pt] at h0
    have hb0 : b = 0 := by
      apply Classical.byContradiction; intro hbn
      have hbc : b = 1 ∨ b = 2 := by omega
      rcases hbc with rfl | rfl
      · have hw2eq : w2 = f3Neg n (f3Smul n a w1) := by
          have hs : f3Smul n 1 w2 = w2 := rfl; rw [hs] at h0
          have h1' := congrArg (f3Add n (f3Neg n (f3Smul n a w1))) h0
          rw [← f3Add_assoc, f3Add_comm n (f3Neg n _) _, f3Add_neg_self,
              f3Zero_add n w2 hw2, f3Add_zero n _ (f3Neg_lt n _)] at h1'
          exact h1'
        match a with
        | 0 => simp [f3Smul, f3Neg_zero] at hw2eq; exact h2 hw2eq
        | 1 => exact h2n1 hw2eq
        | 2 => simp [f3Smul, f3Neg_neg n w1 hw1] at hw2eq; exact h21 hw2eq
        | _ + 3 => omega
      · have hw2eq : w2 = f3Smul n a w1 := by
          have hs : f3Smul n 2 w2 = f3Neg n w2 := rfl; rw [hs] at h0
          exact ((f3Sub_eq_zero_iff (f3Smul_lt hw1) hw2).mp h0).symm
        match a with
        | 0 => simp [f3Smul] at hw2eq; exact h2 hw2eq
        | 1 => exact h21 hw2eq
        | 2 => exact h2n1 hw2eq
        | _ + 3 => omega
    subst hb0
    have h0' : f3Smul n a w1 = 0 := by
      have hz : f3Smul n 0 w2 = 0 := rfl
      rw [hz, f3Add_zero n _ (f3Smul_lt hw1)] at h0; exact h0
    match a with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact absurd h0' h1
    | 2 =>
      have hneg0 : f3Neg n w1 = 0 := h0'
      have := (f3Neg_eq_iff hw1 (pow3_pos n)).mp hneg0
      rw [f3Neg_zero] at this; exact absurd this h1
    | _ + 3 => omega
  have hinj : ∀ a1 b1 a2 b2, a1 < 3 → b1 < 3 → a2 < 3 → b2 < 3 →
      pt a1 b1 = pt a2 b2 → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 heq
    have hdiff : pt ((a1 + 3 - a2) % 3) ((b1 + 3 - b2) % 3) = 0 := by
      dsimp only [pt] at heq ⊢
      have hm1 : f3Smul n ((a1 + 3 - a2) % 3) w1 = f3Add n (f3Smul n a1 w1) (f3Neg n (f3Smul n a2 w1)) := by
        rw [f3Smul_mod]
        have hsub : (a1 + 3 - a2) % 3 = (a1 + 2 * a2) % 3 := by omega
        rw [← f3Smul_mod n (a1 + 3 - a2), hsub, f3Smul_mod, f3Smul_add_scalar hw1, f3Smul_mul_scalar hw1]
        rfl
      have hm2 : f3Smul n ((b1 + 3 - b2) % 3) w2 = f3Add n (f3Smul n b1 w2) (f3Neg n (f3Smul n b2 w2)) := by
        rw [f3Smul_mod]
        have hsub : (b1 + 3 - b2) % 3 = (b1 + 2 * b2) % 3 := by omega
        rw [← f3Smul_mod n (b1 + 3 - b2), hsub, f3Smul_mod, f3Smul_add_scalar hw2, f3Smul_mul_scalar hw2]
        rfl
      rw [hm1, hm2]
      have rearr : f3Add n (f3Add n (f3Smul n a1 w1) (f3Neg n (f3Smul n a2 w1)))
          (f3Add n (f3Smul n b1 w2) (f3Neg n (f3Smul n b2 w2))) =
          f3Add n (f3Add n (f3Smul n a1 w1) (f3Smul n b1 w2))
            (f3Neg n (f3Add n (f3Smul n a2 w1) (f3Smul n b2 w2))) := by
        rw [f3Neg_add]; ac_rfl
      rw [rearr, heq, f3Add_neg_self]
    have ⟨hA, hB⟩ := hlin2 _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hdiff
    omega
  -- Sum the indicator of the 9 distinct points pt a b plus the complement = 3^n!
  have hsum9 : sumRange (3 ^ n) (fun w3 =>
      sumRange 3 (fun a => sumRange 3 (fun b => if w3 = pt a b then (1 : Int) else 0))) = 9 := by
    rw [sumRange_swap]
    have h1 : ∀ a, a < 3 → sumRange (3 ^ n) (fun w3 => sumRange 3 (fun b => if w3 = pt a b then (1 : Int) else 0)) = 3 := by
      intro a _
      rw [sumRange_swap]
      have h2 : ∀ b, b < 3 → sumRange (3 ^ n) (fun w3 => if w3 = pt a b then (1 : Int) else 0) = 1 :=
        fun b _ => sumRange_one (f3Add_lt n _ _)
      rw [sumRange_congr h2, sumRange_const]; rfl
    rw [sumRange_congr h1, sumRange_const]; rfl
  have hpart : ∀ w3, w3 < 3 ^ n →
      (if (List.range 3).all (fun a => (List.range 3).all (fun b => w3 != pt a b)) then (1 : Int) else 0) +
      sumRange 3 (fun a => sumRange 3 (fun b => if w3 = pt a b then (1 : Int) else 0)) = 1 := by
    intro w3 _
    by_cases hex : ∃ a b, a < 3 ∧ b < 3 ∧ w3 = pt a b
    · rcases hex with ⟨a0, b0, ha0, hb0, rfl⟩
      have hallF : (List.range 3).all (fun a => (List.range 3).all (fun b => pt a0 b0 != pt a b)) = false := by
        apply Bool.eq_false_iff.mpr; intro hallT
        have ha := List.all_eq_true.mp hallT a0 (List.mem_range.mpr ha0)
        have hb := List.all_eq_true.mp ha b0 (List.mem_range.mpr hb0)
        exact bne_iff_ne.mp hb rfl
      rw [hallF]; simp only [Bool.false_eq_true, ite_false, Int.zero_add]
      have huniq : ∀ a, a < 3 →
          sumRange 3 (fun b => if pt a0 b0 = pt a b then (1 : Int) else 0) =
          if a = a0 then 1 else 0 := by
        intro a ha
        by_cases hae : a = a0
        · subst hae
          have hb' : ∀ b, b < 3 → (if pt a b0 = pt a b then (1 : Int) else 0) = if b = b0 then 1 else 0 := by
            intro b hb
            by_cases hbe : b = b0
            · subst hbe; simp
            · have hne : pt a b0 ≠ pt a b := fun h => hbe (hinj a b0 a b ha hb0 ha hb h).2.symm
              simp [hne, hbe]
          rw [sumRange_congr hb', sumRange_one hb0, ite_eq_left rfl]
        · rw [ite_eq_right hae]
          apply sumRange_eq_zero; intro b hb
          have hne : pt a0 b0 ≠ pt a b := fun h => hae (hinj a0 b0 a b ha0 hb0 ha hb h).1.symm
          simp [hne]
      rw [sumRange_congr huniq, sumRange_one ha0]
    · have hallT : (List.range 3).all (fun a => (List.range 3).all (fun b => w3 != pt a b)) = true := by
        apply List.all_eq_true.mpr; intro a ha
        apply List.all_eq_true.mpr; intro b hb
        apply bne_iff_ne.mpr; intro heq
        exact hex ⟨a, b, List.mem_range.mp ha, List.mem_range.mp hb, heq⟩
      rw [hallT]; simp only [ite_true]
      have hzero : sumRange 3 (fun a => sumRange 3 (fun b => if w3 = pt a b then (1 : Int) else 0)) = 0 := by
        apply sumRange_eq_zero; intro a ha
        apply sumRange_eq_zero; intro b hb
        have hne : w3 ≠ pt a b := fun h => hex ⟨a, b, ha, hb, h⟩
        simp [hne]
      rw [hzero, Int.add_zero]
  have htot : sumRange (3 ^ n) (fun w3 =>
      (if (List.range 3).all (fun a => (List.range 3).all (fun b => w3 != pt a b)) then (1 : Int) else 0) +
      sumRange 3 (fun a => sumRange 3 (fun b => if w3 = pt a b then (1 : Int) else 0))) = ((3 ^ n : Nat) : Int) := by
    rw [sumRange_congr hpart, sumRange_const, Int.mul_one]
  rw [sumRange_add_fn, hsum9] at htot
  dsimp only [pt] at htot; omega

/-- Exact count of valid `(w2, w3)` completing any nonzero `w1 < 3^n`: `(3^n - 3)(3^n - 9)`. -/
theorem count_w2_w3_valid {n w1 : Nat} (hw1 : w1 < 3 ^ n) (hne : w1 ≠ 0) :
    sumRange (3 ^ n) (fun w2 => sumRange (3 ^ n) (fun w3 =>
      if isLinIndep3B n w1 w2 w3 then (1 : Int) else 0)) =
    (((3 ^ n : Nat) : Int) - 3) * (((3 ^ n : Nat) : Int) - 9) := by
  have hw1b : (w1 != 0) = true := bne_iff_ne.mpr hne
  have hinner : ∀ w2, w2 < 3 ^ n →
      sumRange (3 ^ n) (fun w3 => if isLinIndep3B n w1 w2 w3 then (1 : Int) else 0) =
      (if w2 != 0 && w2 != w1 && w2 != f3Neg n w1 then (1 : Int) else 0) * (((3 ^ n : Nat) : Int) - 9) := by
    intro w2 hw2
    by_cases hcond : (w2 != 0 && w2 != w1 && w2 != f3Neg n w1) = true
    · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      have hrew : ∀ w3, w3 < 3 ^ n →
          (if isLinIndep3B n w1 w2 w3 then (1 : Int) else 0) =
          if (List.range 3).all (fun a => (List.range 3).all (fun b =>
            w3 != f3Add n (f3Smul n a w1) (f3Smul n b w2))) then 1 else 0 := by
        intro w3 _
        unfold isLinIndep3B
        have hc2 : (w2 != 0) = true := bne_iff_ne.mpr hcond.1.1
        have hc3 : (w2 != w1) = true := bne_iff_ne.mpr hcond.1.2
        have hc4 : (w2 != f3Neg n w1) = true := bne_iff_ne.mpr hcond.2
        simp [hw1b, hc2, hc3, hc4]
      rw [sumRange_congr hrew, sumRange_count_excl9 hw1 hw2 hne hcond.1.1 hcond.1.2 hcond.2]
      have hcondT : (w2 != 0 && w2 != w1 && w2 != f3Neg n w1) = true := by
        simp [bne_iff_ne, hcond.1.1, hcond.1.2, hcond.2]
      rw [ite_eq_left hcondT, Int.one_mul]
    · have hcondF : (w2 != 0 && w2 != w1 && w2 != f3Neg n w1) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [ite_eq_right hcond, Int.zero_mul]
      apply sumRange_eq_zero; intro w3 _
      unfold isLinIndep3B
      have hfalse : (w1 != 0 && w2 != 0 && w2 != w1 && w2 != f3Neg n w1) = false := by
        rw [hw1b, Bool.true_and]; exact hcondF
      simp [hfalse]
  rw [sumRange_congr hinner]
  have hmul : sumRange (3 ^ n) (fun w2 =>
      (if w2 != 0 && w2 != w1 && w2 != f3Neg n w1 then (1 : Int) else 0) * (((3 ^ n : Nat) : Int) - 9)) =
      (((3 ^ n : Nat) : Int) - 9) * sumRange (3 ^ n) (fun w2 =>
        if w2 != 0 && w2 != w1 && w2 != f3Neg n w1 then (1 : Int) else 0) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro w2 _; exact Int.mul_comm _ _
  rw [hmul, Int.mul_comm]
  have hneg_ne0 : f3Neg n w1 ≠ 0 := by
    intro h0; have := (f3Neg_eq_iff hw1 (pow3_pos n)).mp h0; rw [f3Neg_zero] at this; exact hne this
  have hneg_new : w1 ≠ f3Neg n w1 := by
    intro h0; exact hne ((f3Neg_eq_self_iff hw1).mp h0.symm)
  rw [sumRange_count_excl3 (pow3_pos n) hw1 (f3Neg_lt n w1) hne.symm hneg_ne0.symm hneg_new]

/-- Exact formula `μBar [0] = (3^n - 1)(3^n - 3)(3^n - 9) * ∑_{x < 3^n} μ [x]`. -/
theorem μBar_point_eq (n : Nat) (μ : List Nat → Int) :
    let N : Int := ((3 ^ n : Nat) : Int)
    μBar n μ [0] = (N - 1) * ((N - 3) * (N - 9)) * sumObjL3 (3 ^ n) μ := by
  intro N
  unfold μBar sum4 sumObjL3
  have h1 : ∀ q0, q0 < 3 ^ n →
      sumRange (3 ^ n) (fun w1 => sumRange (3 ^ n) (fun w2 => sumRange (3 ^ n) (fun w3 =>
        if isLinIndep3B n w1 w2 w3 then μ ([0].map (embed3 n q0 w1 w2 w3)) else 0))) =
      (N - 1) * ((N - 3) * (N - 9)) * μ [q0] := by
    intro q0 hq0
    have hw : ∀ w1, w1 < 3 ^ n →
        sumRange (3 ^ n) (fun w2 => sumRange (3 ^ n) (fun w3 =>
          if isLinIndep3B n w1 w2 w3 then μ ([0].map (embed3 n q0 w1 w2 w3)) else 0)) =
        (if w1 = 0 then (0 : Int) else 1) * (((N - 3) * (N - 9)) * μ [q0]) := by
      intro w1 hw1
      by_cases h0 : w1 = 0
      · subst h0
        simp only [ite_true, Int.zero_mul]
        apply sumRange_eq_zero; intro w2 _
        apply sumRange_eq_zero; intro w3 _
        simp [isLinIndep3B]
      · simp only [h0, ite_false, Int.one_mul]
        have hrew : ∀ w2, w2 < 3 ^ n →
            sumRange (3 ^ n) (fun w3 => if isLinIndep3B n w1 w2 w3 then μ ([0].map (embed3 n q0 w1 w2 w3)) else 0) =
            μ [q0] * sumRange (3 ^ n) (fun w3 => if isLinIndep3B n w1 w2 w3 then (1 : Int) else 0) := by
          intro w2 _
          rw [← sumRange_mul_left]
          apply sumRange_congr; intro w3 _
          simp only [List.map_cons, List.map_nil, embed3_zero hq0]
          split <;> omega
        rw [sumRange_congr hrew, sumRange_mul_left, count_w2_w3_valid hw1 h0, Int.mul_comm]
    rw [sumRange_congr hw]
    have hpull : sumRange (3 ^ n) (fun w1 => (if w1 = 0 then (0 : Int) else 1) * (((N - 3) * (N - 9)) * μ [q0])) =
        (((N - 3) * (N - 9)) * μ [q0]) * sumRange (3 ^ n) (fun w1 => if w1 = 0 then (0 : Int) else 1) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro w1 _; exact Int.mul_comm _ _
    have hcnt : sumRange (3 ^ n) (fun w1 => if w1 = 0 then (0 : Int) else 1) = N - 1 := by
      have hsp : ∀ w1, w1 < 3 ^ n → (if w1 = 0 then (0 : Int) else 1) + (if w1 = 0 then 1 else 0) = 1 := by
        intro w1 _; split <;> omega
      have ht : sumRange (3 ^ n) (fun w1 => (if w1 = 0 then (0 : Int) else 1) + (if w1 = 0 then 1 else 0)) = N := by
        rw [sumRange_congr hsp, sumRange_const, Int.mul_one]
      rw [sumRange_add_fn, sumRange_one (pow3_pos n)] at ht; omega
    rw [hpull, hcnt]; ac_rfl
  rw [sumRange_congr h1, sumRange_mul_left]

/-- Exact formula `μBar [0, 1] = (3^n - 3)(3^n - 9) * ∑_{x ≠ y} μ [x, y]`. -/
theorem μBar_pair_eq (n : Nat) (μ : List Nat → Int) :
    let N : Int := ((3 ^ n : Nat) : Int)
    μBar n μ [0, 1] =
    (N - 3) * (N - 9) * sumRange (3 ^ n) (fun x => sumRange (3 ^ n) (fun y => if x = y then 0 else μ [x, y])) := by
  intro N
  unfold μBar sum4
  have h1 : ∀ q0, q0 < 3 ^ n →
      sumRange (3 ^ n) (fun w1 => sumRange (3 ^ n) (fun w2 => sumRange (3 ^ n) (fun w3 =>
        if isLinIndep3B n w1 w2 w3 then μ ([0, 1].map (embed3 n q0 w1 w2 w3)) else 0))) =
      (N - 3) * (N - 9) * sumRange (3 ^ n) (fun y => if q0 = y then 0 else μ [q0, y]) := by
    intro q0 hq0
    have hw : ∀ w1, w1 < 3 ^ n →
        sumRange (3 ^ n) (fun w2 => sumRange (3 ^ n) (fun w3 =>
          if isLinIndep3B n w1 w2 w3 then μ ([0, 1].map (embed3 n q0 w1 w2 w3)) else 0)) =
        (N - 3) * (N - 9) * (if w1 = 0 then 0 else μ [q0, f3Add n q0 w1]) := by
      intro w1 hw1
      by_cases h0 : w1 = 0
      · subst h0
        simp only [ite_true, Int.mul_zero]
        apply sumRange_eq_zero; intro w2 _
        apply sumRange_eq_zero; intro w3 _
        simp [isLinIndep3B]
      · simp only [h0, ite_false]
        have hrew : ∀ w2, w2 < 3 ^ n →
            sumRange (3 ^ n) (fun w3 => if isLinIndep3B n w1 w2 w3 then μ ([0, 1].map (embed3 n q0 w1 w2 w3)) else 0) =
            μ [q0, f3Add n q0 w1] * sumRange (3 ^ n) (fun w3 => if isLinIndep3B n w1 w2 w3 then (1 : Int) else 0) := by
          intro w2 _
          rw [← sumRange_mul_left]
          apply sumRange_congr; intro w3 _
          have he0 : embed3 n q0 w1 w2 w3 0 = q0 := embed3_zero hq0
          have he1 : embed3 n q0 w1 w2 w3 1 = f3Add n q0 w1 := by
            unfold embed3; rw [lin3_unit1 hw1]
          simp only [List.map_cons, List.map_nil, he0, he1]
          split <;> omega
        rw [sumRange_congr hrew, sumRange_mul_left, count_w2_w3_valid hw1 h0, Int.mul_comm]
    rw [sumRange_congr hw, sumRange_mul_left]
    congr 1
    -- Bijection w1 ↦ y = f3Add n q0 w1 with inverse y ↦ f3Sub n y q0!
    have hbij := sumRange_bij (N := 3 ^ n) (fun y => if q0 = y then 0 else μ [q0, y])
      (fun w1 => f3Add n q0 w1) (fun y => f3Sub n y q0)
      (fun _ _ => f3Add_lt n _ _) (fun _ _ => f3Sub_lt n _ _)
      (fun w1 hw1 => by
        unfold f3Sub
        rw [f3Add_comm n q0 w1, f3Add_assoc, f3Add_neg_self, f3Add_zero n w1 hw1])
      (fun y hy => by
        unfold f3Sub
        rw [f3Add_comm n q0 _, f3Add_assoc, f3Add_comm n (f3Neg n q0) q0, f3Add_neg_self, f3Add_zero n y hy])
    rw [← hbij]
    apply sumRange_congr; intro w1 hw1
    by_cases h0 : w1 = 0
    · subst h0; rw [f3Add_zero n q0 hq0]; simp
    · have hne : q0 ≠ f3Add n q0 w1 := by
        intro heq
        have h1' : f3Add n q0 0 = f3Add n q0 w1 := by rw [f3Add_zero n q0 hq0]; exact heq
        exact h0 (f3Add_cancel_left (pow3_pos n) hw1 h1').symm
      simp [h0, hne]
  rw [sumRange_congr h1, sumRange_mul_left]

/-! ## Section 4. Exact 10-Orbit Classification on `F_3^3` & Dual Sum-of-Squares Assembly -/

def sub3 (a b : Nat) : Nat := add3 a (smul3 2 b)

/-- Explicit basis completion for any nonzero `w1 < 27` (`26` vectors). -/
def completeBasis1 (w1 : Nat) : Nat × Nat :=
  if isLinIndep3F3 w1 1 3 then (1, 3)
  else if isLinIndep3F3 w1 1 9 then (1, 9)
  else if isLinIndep3F3 w1 3 9 then (3, 9)
  else (1, 3)

/-- Explicit basis completion for any linearly independent pair `(w1, w2)` in `F_3^3`. -/
def completeBasis2 (w1 w2 : Nat) : Nat :=
  if isLinIndep3F3 w1 w2 1 then 1
  else if isLinIndep3F3 w1 w2 3 then 3
  else 9

private theorem add3_digits (x y : Nat) :
    add3 x y % 3 = (x % 3 + y % 3) % 3 ∧
    (add3 x y / 3) % 3 = ((x / 3) % 3 + (y / 3) % 3) % 3 ∧
    (add3 x y / 9) % 3 = ((x / 9) % 3 + (y / 9) % 3) % 3 := by
  unfold add3
  exact digit3_pack _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem smul3_2_digits (x : Nat) :
    smul3 2 x % 3 = (3 - x % 3) % 3 ∧
    (smul3 2 x / 3) % 3 = (3 - (x / 3) % 3) % 3 ∧
    (smul3 2 x / 9) % 3 = (3 - (x / 9) % 3) % 3 := by
  unfold smul3
  exact digit3_pack _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem eq_of_digits3 {x y : Nat} (hx : x < 27) (hy : y < 27)
    (h0 : x % 3 = y % 3) (h1 : (x / 3) % 3 = (y / 3) % 3) (h2 : (x / 9) % 3 = (y / 9) % 3) :
    x = y := by omega

private theorem add3_lt (a b : Nat) : add3 a b < 27 := by unfold add3; omega

private theorem smul3_2_lt (a : Nat) : smul3 2 a < 27 := by
  change ((3 - a % 3) % 3) + 3 * ((3 - (a / 3) % 3) % 3) + 9 * ((3 - (a / 9) % 3) % 3) < 27; omega

private theorem sub3_digits (a b : Nat) :
    sub3 b a % 3 = (b % 3 + 3 - a % 3) % 3 ∧
    (sub3 b a / 3) % 3 = ((b / 3) % 3 + 3 - (a / 3) % 3) % 3 ∧
    (sub3 b a / 9) % 3 = ((b / 9) % 3 + 3 - (a / 9) % 3) % 3 := by
  have hm : ∀ u v : Nat, (u % 3 + (3 - v % 3) % 3) % 3 = (u % 3 + 3 - v % 3) % 3 := fun _ _ => by omega
  unfold sub3
  have ha := add3_digits b (smul3 2 a)
  have hs := smul3_2_digits a
  exact ⟨by rw [ha.1, hs.1, hm], by rw [ha.2.1, hs.2.1, hm], by rw [ha.2.2, hs.2.2, hm]⟩

private theorem add3_sub3_self {a b : Nat} (hb : b < 27) :
    add3 a (sub3 b a) = b := by
  have hm : ∀ u v : Nat, (u % 3 + (v % 3 + 3 - u % 3) % 3) % 3 = v % 3 := fun _ _ => by omega
  have ha := add3_digits a (sub3 b a)
  have hs := sub3_digits a b
  exact eq_of_digits3 (add3_lt a _) hb
    (by rw [ha.1, hs.1, hm]) (by rw [ha.2.1, hs.2.1, hm]) (by rw [ha.2.2, hs.2.2, hm])

private theorem sub3_third3_eq_smul3_2 (a b : Nat) :
    sub3 (third3 a b) a = smul3 2 (sub3 b a) := by
  have hm0 : ∀ u v : Nat, ((6 - u % 3 - v % 3) % 3 + 3 - u % 3) % 3 = (3 - (v % 3 + 3 - u % 3) % 3) % 3 := fun _ _ => by omega
  have hd_th : third3 a b % 3 = (6 - a % 3 - b % 3) % 3 ∧
      (third3 a b / 3) % 3 = (6 - (a / 3) % 3 - (b / 3) % 3) % 3 ∧
      (third3 a b / 9) % 3 = (6 - (a / 9) % 3 - (b / 9) % 3) % 3 := by
    unfold third3
    exact digit3_pack _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hs1 := sub3_digits a (third3 a b)
  have hs2 := sub3_digits a b
  have hm := smul3_2_digits (sub3 b a)
  exact eq_of_digits3 (add3_lt _ _) (smul3_2_lt _)
    (by rw [hs1.1, hd_th.1, hm.1, hs2.1, hm0])
    (by rw [hs1.2.1, hd_th.2.1, hm.2.1, hs2.2.1, hm0])
    (by rw [hs1.2.2, hd_th.2.2, hm.2.2, hs2.2.2, hm0])

private theorem applyAGL3_basis {p0 v1 v2 v3 : Nat} (hp : p0 < 27) (hv1 : v1 < 27) (hv2 : v2 < 27) (hv3 : v3 < 27) :
    applyAGL3 p0 v1 v2 v3 0 = p0 ∧
    applyAGL3 p0 v1 v2 v3 1 = add3 p0 v1 ∧
    applyAGL3 p0 v1 v2 v3 3 = add3 p0 v2 ∧
    applyAGL3 p0 v1 v2 v3 9 = add3 p0 v3 := by
  have hadd0L : ∀ x, x < 27 → add3 0 x = x := fun x hx => by unfold add3; omega
  have hadd0R : ∀ x, x < 27 → add3 x 0 = x := fun x hx => by unfold add3; omega
  have hsm0 : ∀ x, smul3 0 x = 0 := fun _ => rfl
  have hsm1 : ∀ x, x < 27 → smul3 1 x = x := fun x hx => by change x % 27 = x; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold applyAGL3; rw [hsm0, hsm0, hsm0, hadd0R 0 (by decide), hadd0R 0 (by decide), hadd0R p0 hp]
  · unfold applyAGL3; simp only [show (1 : Nat) % 3 = 1 by decide, show (1 : Nat) / 3 = 0 by decide,
      Nat.zero_mod, hsm1 v1 hv1, hsm0, hadd0R 0 (by decide), hadd0R v1 hv1]
  · unfold applyAGL3; simp only [show (3 : Nat) % 3 = 0 by decide, show (3 : Nat) / 3 = 1 by decide, show (3 : Nat) / 9 = 0 by decide,
      show (1 : Nat) % 3 = 1 by decide, hsm1 v2 hv2, hsm0, hadd0R v2 hv2, hadd0L v2 hv2]
  · unfold applyAGL3; simp only [show (9 : Nat) % 3 = 0 by decide, show (9 : Nat) / 3 = 3 by decide, show (9 : Nat) / 9 = 1 by decide,
      show (1 : Nat) % 3 = 1 by decide, hsm1 v3 hv3, hsm0, hadd0L v3 hv3]

private theorem completeBasis1_valid :
    (List.range 27).all (fun w1 =>
      if w1 == 0 then true else
      let (w2, w3) := completeBasis1 w1
      isLinIndep3F3 w1 w2 w3) = true := by decide

private theorem completeBasis2_of_indep {w1 w2 : Nat}
    (hw1 : w1 < 27) (hw2 : w2 < 27) (h1 : w1 ≠ 0) (h2 : w2 ≠ 0) (h12 : w2 ≠ w1) (hn12 : w2 ≠ smul3 2 w1) :
    isLinIndep3F3 w1 w2 (completeBasis2 w1 w2) = true := by
  unfold completeBasis2
  by_cases c1 : isLinIndep3F3 w1 w2 1 = true
  · simp [c1]
  · by_cases c3 : isLinIndep3F3 w1 w2 3 = true
    · simp [c1, c3]
    · simp only [c1, c3]
      by_cases c9 : isLinIndep3F3 w1 w2 9 = true
      · exact c9
      · exfalso
        -- All three 2×2 minors of [w1, w2] vanish mod 3!
        have hm : ∀ e : Nat, e < 27 → isLinIndep3F3 w1 w2 e ≠ true → det3F3 w1 w2 e = 0 := by
          intro e he hne
          unfold isLinIndep3F3 at hne; rw [det3Zero_zero_eq_det3F3] at hne
          have h1' : (decide (w1 < 27) && decide (w2 < 27) && decide (e < 27) && !(det3F3 w1 w2 e == 0)) =
              !(det3F3 w1 w2 e == 0) := by
            simp [hw1, hw2, he]
          rw [h1'] at hne
          by_cases hz : det3F3 w1 w2 e = 0
          · exact hz
          · exfalso; apply hne; simp [beq_false_of_ne hz]
        have hde : ∀ e : Nat,
            (det3F3 w1 w2 e : Int) =
            ((((w1 % 3 : Nat) : Int) * ((((w2 / 3) % 3 : Nat) : Int) * (((e / 9) % 3 : Nat) : Int) - (((e / 3) % 3 : Nat) : Int) * (((w2 / 9) % 3 : Nat) : Int)) -
              (((w1 / 3) % 3 : Nat) : Int) * (((w2 % 3 : Nat) : Int) * (((e / 9) % 3 : Nat) : Int) - ((e % 3 : Nat) : Int) * (((w2 / 9) % 3 : Nat) : Int)) +
              (((w1 / 9) % 3 : Nat) : Int) * (((w2 % 3 : Nat) : Int) * (((e / 3) % 3 : Nat) : Int) - ((e % 3 : Nat) : Int) * (((w2 / 3) % 3 : Nat) : Int))) % 3) :=
          fun e => det3_nat_to_int (w1 % 3) ((w1 / 3) % 3) ((w1 / 9) % 3)
            (w2 % 3) ((w2 / 3) % 3) ((w2 / 9) % 3) (e % 3) ((e / 3) % 3) ((e / 9) % 3)
            (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
            (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
            (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        have hzero_d : ∀ (a0 a1 a2 b0 b1 b2 : Int),
            0 ≤ a0 → a0 < 3 → 0 ≤ a1 → a1 < 3 → 0 ≤ a2 → a2 < 3 →
            0 ≤ b0 → b0 < 3 → 0 ≤ b1 → b1 < 3 → 0 ≤ b2 → b2 < 3 →
            (a1 * b2 - a2 * b1) % 3 = 0 →
            (a2 * b0 - a0 * b2) % 3 = 0 →
            (a0 * b1 - a1 * b0) % 3 = 0 →
            (a0 = 0 ∧ a1 = 0 ∧ a2 = 0) ∨ (b0 = 0 ∧ b1 = 0 ∧ b2 = 0) ∨
            (b0 = a0 ∧ b1 = a1 ∧ b2 = a2) ∨
            (b0 = (3 - a0) % 3 ∧ b1 = (3 - a1) % 3 ∧ b2 = (3 - a2) % 3) := by
          intro a0 a1 a2 b0 b1 b2 ha0 ha0' ha1 ha1' ha2 ha2' hb0 hb0' hb1 hb1' hb2 hb2' hm0 hm1 hm2
          have hcase : ∀ x : Int, 0 ≤ x → x < 3 → x = 0 ∨ x = 1 ∨ x = 2 := fun _ _ _ => by omega
          rcases hcase a0 ha0 ha0' with rfl | rfl | rfl
          · rcases hcase a1 ha1 ha1' with rfl | rfl | rfl
            · rcases hcase a2 ha2 ha2' with rfl | rfl | rfl
              · exact Or.inl ⟨rfl, rfl, rfl⟩
              · clear hm2; rcases hcase b2 hb2 hb2' with rfl | rfl | rfl
                · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by decide⟩))
              · clear hm2; rcases hcase b2 hb2 hb2' with rfl | rfl | rfl
                · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
                · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by decide⟩))
                · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
            · clear hm1; rcases hcase b1 hb1 hb1' with rfl | rfl | rfl
              · exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by omega⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨by omega, by decide, by omega⟩))
            · clear hm1; rcases hcase b1 hb1 hb1' with rfl | rfl | rfl
              · exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
              · exact Or.inr (Or.inr (Or.inr ⟨by omega, by decide, by omega⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by omega⟩))
          · clear hm0; rcases hcase b0 hb0 hb0' with rfl | rfl | rfl
            · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by decide, by omega, by omega⟩))
          · clear hm0; rcases hcase b0 hb0 hb0' with rfl | rfl | rfl
            · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨by decide, by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
        have e1 : ((((w1 / 3) % 3 : Nat) : Int) * (((w2 / 9) % 3 : Nat) : Int) - (((w1 / 9) % 3 : Nat) : Int) * (((w2 / 3) % 3 : Nat) : Int)) % 3 = 0 := by
          have h0 : (det3F3 w1 w2 1 : Int) = 0 := by rw [hm 1 (by decide) c1]; rfl
          rw [hde 1] at h0
          have hs : ∀ x0 x1 x2 y0 y1 y2 : Int,
              x0 * (y1 * 0 - 0 * y2) - x1 * (y0 * 0 - 1 * y2) + x2 * (y0 * 0 - 1 * y1) = x1 * y2 - x2 * y1 :=
            fun _ _ _ _ _ _ => by grind
          exact (hs _ _ _ _ _ _) ▸ h0
        have e3 : ((((w1 / 9) % 3 : Nat) : Int) * ((w2 % 3 : Nat) : Int) - ((w1 % 3 : Nat) : Int) * (((w2 / 9) % 3 : Nat) : Int)) % 3 = 0 := by
          have h0 : (det3F3 w1 w2 3 : Int) = 0 := by rw [hm 3 (by decide) c3]; rfl
          rw [hde 3] at h0
          have hs : ∀ x0 x1 x2 y0 y1 y2 : Int,
              x0 * (y1 * 0 - 1 * y2) - x1 * (y0 * 0 - 0 * y2) + x2 * (y0 * 1 - 0 * y1) = x2 * y0 - x0 * y2 :=
            fun _ _ _ _ _ _ => by grind
          exact (hs _ _ _ _ _ _) ▸ h0
        have e9 : (((w1 % 3 : Nat) : Int) * (((w2 / 3) % 3 : Nat) : Int) - (((w1 / 3) % 3 : Nat) : Int) * ((w2 % 3 : Nat) : Int)) % 3 = 0 := by
          have h0 : (det3F3 w1 w2 9 : Int) = 0 := by rw [hm 9 (by decide) c9]; rfl
          rw [hde 9] at h0
          have hs : ∀ x0 x1 x2 y0 y1 y2 : Int,
              x0 * (y1 * 1 - 0 * y2) - x1 * (y0 * 1 - 0 * y2) + x2 * (y0 * 0 - 0 * y1) = x0 * y1 - x1 * y0 :=
            fun _ _ _ _ _ _ => by grind
          exact (hs _ _ _ _ _ _) ▸ h0
        have hres := hzero_d ((w1 % 3 : Nat) : Int) (((w1 / 3) % 3 : Nat) : Int) (((w1 / 9) % 3 : Nat) : Int)
          ((w2 % 3 : Nat) : Int) (((w2 / 3) % 3 : Nat) : Int) (((w2 / 9) % 3 : Nat) : Int)
          (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide)))
          (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide)))
          (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide)))
          (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide)))
          (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide)))
          (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))) e1 e3 e9
        have hsm := smul3_2_digits w1
        have hcast0 : ∀ p : Nat, (p : Int) = 0 → p = 0 := fun _ h => by omega
        have hcastE : ∀ p q : Nat, (p : Int) = (q : Int) → p = q := fun _ _ h => by omega
        have hcastN : ∀ p q : Nat, q < 3 → (p : Int) = (3 - (q : Int)) % 3 → p = (3 - q) % 3 := fun _ _ _ h => by omega
        rcases hres with ⟨h00, h01, h02⟩ | ⟨h00, h01, h02⟩ | ⟨h00, h01, h02⟩ | ⟨h00, h01, h02⟩
        · exact h1 (eq_of_digits3 hw1 (by decide) (hcast0 _ h00) (hcast0 _ h01) (hcast0 _ h02))
        · exact h2 (eq_of_digits3 hw2 (by decide) (hcast0 _ h00) (hcast0 _ h01) (hcast0 _ h02))
        · exact h12 (eq_of_digits3 hw2 hw1 (hcastE _ _ h00) (hcastE _ _ h01) (hcastE _ _ h02))
        · exact hn12 (eq_of_digits3 hw2 (smul3_2_lt w1)
            (by rw [hsm.1]; exact hcastN _ _ (Nat.mod_lt _ (by decide)) h00)
            (by rw [hsm.2.1]; exact hcastN _ _ (Nat.mod_lt _ (by decide)) h01)
            (by rw [hsm.2.2]; exact hcastN _ _ (Nat.mod_lt _ (by decide)) h02))

private theorem completeBasis2_of_noncollinear {a b c : Nat}
    (ha : a < 27) (hb : b < 27) (hc : c < 27) (hab : a < b) (hbc : b < c)
    (hnl : isLine3 a b c = false) :
    let w1 := sub3 b a; let w2 := sub3 c a; let w3 := completeBasis2 w1 w2
    isLinIndep3F3 w1 w2 w3 = true ∧
    applyAGL3 a w1 w2 w3 0 = a ∧ applyAGL3 a w1 w2 w3 1 = b ∧ applyAGL3 a w1 w2 w3 3 = c := by
  intro w1 w2 w3
  have hw1 : w1 < 27 := by unfold w1 sub3 add3; omega
  have hw2 : w2 < 27 := by unfold w2 sub3 add3; omega
  have hw3 : w3 < 27 := by unfold w3 completeBasis2; split; decide; split <;> decide
  have hne1 : w1 ≠ 0 := by
    intro h
    have hb_eq : b = a := by rw [← add3_sub3_self (a := a) hb]; change add3 a w1 = a; rw [h]; unfold add3; omega
    omega
  have hne2 : w2 ≠ 0 := by
    intro h
    have hc_eq : c = a := by rw [← add3_sub3_self (a := a) hc]; change add3 a w2 = a; rw [h]; unfold add3; omega
    omega
  have hne12 : w2 ≠ w1 := by
    intro h
    have hbc_eq : c = b := by rw [← add3_sub3_self (a := a) hc, ← add3_sub3_self (a := a) hb]; change add3 a w2 = add3 a w1; rw [h]
    omega
  have hne_neg : w2 ≠ smul3 2 w1 := by
    intro h
    have hc_eq : c = third3 a b := by
      have hth27 : third3 a b < 27 := by unfold third3; omega
      rw [← add3_sub3_self (a := a) hc, ← add3_sub3_self (a := a) hth27, sub3_third3_eq_smul3_2 a b]
      exact congrArg (add3 a) h
    have hlin : isLine3 a b c = true := by unfold isLine3; exact beq_iff_eq.mpr hc_eq.symm
    rw [hlin] at hnl; exact absurd hnl (by decide)
  have hcb := completeBasis2_of_indep hw1 hw2 hne1 hne2 hne12 hne_neg
  have hbas := applyAGL3_basis ha hw1 hw2 hw3
  exact ⟨hcb, hbas.1, by rw [hbas.2.1]; exact add3_sub3_self hb, by rw [hbas.2.2.1]; exact add3_sub3_self hc⟩

private theorem completeBasis1_of_pair_thm {a b : Nat} (ha : a < 27) (hb : b < 27) (hab : a < b) :
    let w1 := sub3 b a; let w2 := (completeBasis1 w1).1; let w3 := (completeBasis1 w1).2
    isLinIndep3F3 w1 w2 w3 = true ∧ applyAGL3 a w1 w2 w3 0 = a ∧ applyAGL3 a w1 w2 w3 1 = b := by
  intro w1 w2 w3
  have hw1 : w1 < 27 := by unfold w1 sub3 add3; omega
  have hne1 : w1 ≠ 0 := by
    intro h
    have hb_eq : b = a := by rw [← add3_sub3_self (a := a) hb]; change add3 a w1 = a; rw [h]; unfold add3; omega
    omega
  have hcb := List.all_eq_true.mp completeBasis1_valid w1 (List.mem_range.mpr hw1)
  have hne1b : (w1 == 0) = false := beq_false_of_ne hne1
  simp only [hne1b] at hcb
  have hw2 : w2 < 27 := by unfold w2 completeBasis1; split; decide; split; decide; split <;> decide
  have hw3 : w3 < 27 := by unfold w3 completeBasis1; split; decide; split; decide; split <;> decide
  have hbas := applyAGL3_basis ha hw1 hw2 hw3
  exact ⟨hcb, hbas.1, by rw [hbas.2.1]; exact add3_sub3_self hb⟩

private theorem cap4_plane_canon :
    (List.range 9).all (fun d =>
      let S := sortDedup [0, 1, 3, d]
      if S.length == 4 && !hasLine3 S then
        -- Every 4-cap in F_3^2 containing {0,1,3} is one of d ∈ {4,5,7}
        (d == 4 && sortDedup ([0, 1, 3, 4].map (applyAGL3 0 1 3 9)) == S) ||
        (d == 5 && sortDedup ([0, 1, 3, 4].map (applyAGL3 0 1 5 9)) == S) ||
        (d == 7 && sortDedup ([0, 1, 3, 4].map (applyAGL3 0 3 7 9)) == S)
      else true) = true := by decide

private theorem det3Zero_false_gives_frame {a b c d : Nat}
    (ha : a < 27) (hb : b < 27) (hc : c < 27) (hd : d < 27)
    (hnd : det3Zero a b c d = false) :
    let w1 := sub3 b a; let w2 := sub3 c a; let w3 := sub3 d a
    isLinIndep3F3 w1 w2 w3 = true ∧
    applyAGL3 a w1 w2 w3 0 = a ∧ applyAGL3 a w1 w2 w3 1 = b ∧
    applyAGL3 a w1 w2 w3 3 = c ∧ applyAGL3 a w1 w2 w3 9 = d := by
  intro w1 w2 w3
  have hw1 : w1 < 27 := by unfold w1 sub3 add3; omega
  have hw2 : w2 < 27 := by unfold w2 sub3 add3; omega
  have hw3 : w3 < 27 := by unfold w3 sub3 add3; omega
  have hc1 := sub3_digits a b
  have hc2 := sub3_digits a c
  have hc3 := sub3_digits a d
  have h0 : ∀ n : Nat, (n % 3 + 3 - 0) % 3 = n % 3 := fun _ => by omega
  have hdz : det3Zero 0 w1 w2 w3 = false := by
    rw [← hnd]; unfold det3Zero; dsimp only [w1, w2, w3]
    simp only [Nat.zero_mod, Nat.zero_div,
      hc1.1, hc1.2.1, hc1.2.2, hc2.1, hc2.2.1, hc2.2.2, hc3.1, hc3.2.1, hc3.2.2, h0]
  have hbas := applyAGL3_basis ha hw1 hw2 hw3
  refine ⟨?_, hbas.1, by rw [hbas.2.1]; exact add3_sub3_self hb,
          by rw [hbas.2.2.1]; exact add3_sub3_self hc,
          by rw [hbas.2.2.2]; exact add3_sub3_self hd⟩
  unfold isLinIndep3F3
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨⟨⟨hw1, hw2⟩, hw3⟩, hdz⟩

theorem applyAGL3_lt {p0 v1 v2 v3 x : Nat} : applyAGL3 p0 v1 v2 v3 x < 27 :=
  add3_lt _ _

private theorem mod3_neg_sum (u v : Nat) :
    (3 - (u % 3 + v % 3) % 3) % 3 = (6 - u % 3 - v % 3) % 3 := by omega

private theorem pack3_nested (x y z : Nat) :
    x + 3 * (y + 3 * (z + 3 * 0)) = x + 3 * y + 9 * z := by omega

theorem applyAGL3_third3 {p0 v1 v2 v3 x y : Nat}
    (hp : p0 < 27) (hv1 : v1 < 27) (hv2 : v2 < 27) (hv3 : v3 < 27) :
    applyAGL3 p0 v1 v2 v3 (third3 x y) =
    third3 (applyAGL3 p0 v1 v2 v3 x) (applyAGL3 p0 v1 v2 v3 y) := by
  have h3t : ∀ a b, a < 27 → b < 27 → f3Third 3 a b = third3 a b := by
    intro a b ha hb
    have hadd : f3Add 3 a b = add3 a b := by
      change ((a % 3 + b % 3) % 3) + 3 * (((a / 3 % 3 + b / 3 % 3) % 3) + 3 * (((a / 3 / 3 % 3 + b / 3 / 3 % 3) % 3) + 3 * 0)) = add3 a b
      rw [Nat.div_div_eq_div_mul a 3 3, Nat.div_div_eq_div_mul b 3 3]
      exact pack3_nested _ _ _
    unfold f3Third
    rw [hadd, ← smul3_2_eq_f3Neg_3 _ (add3_lt a b)]
    unfold smul3 third3
    have hd := add3_digits a b
    rw [hd.1, hd.2.1, hd.2.2, mod3_neg_sum a b, mod3_neg_sum (a / 3) (b / 3), mod3_neg_sum (a / 9) (b / 9)]
    rfl
  rw [applyAGL3_eq_embed3 p0 v1 v2 v3 (third3 x y) hp hv1 hv2 hv3,
      applyAGL3_eq_embed3 p0 v1 v2 v3 x hp hv1 hv2 hv3,
      applyAGL3_eq_embed3 p0 v1 v2 v3 y hp hv1 hv2 hv3,
      embed3_third3 (n := 3) (show v1 < 3 ^ 3 from hv1) (show v2 < 3 ^ 3 from hv2) (show v3 < 3 ^ 3 from hv3),
      h3t _ _ (embed3_lt 3 p0 v1 v2 v3 x) (embed3_lt 3 p0 v1 v2 v3 y)]

private theorem mod3_mul_sub_digit (v c d : Nat) (hv : v < 3) (hc : c < 3) (hd : d < 3) :
    ((c * v) % 3 + 3 - (d * v) % 3) % 3 = (v * ((c + 3 - d) % 3)) % 3 := by
  have h : (List.range 3).all (fun v => (List.range 3).all (fun c => (List.range 3).all (fun d =>
    ((c * v) % 3 + 3 - (d * v) % 3) % 3 == (v * ((c + 3 - d) % 3)) % 3))) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h
    v (List.mem_range.mpr hv)) c (List.mem_range.mpr hc)) d (List.mem_range.mpr hd))

private theorem smul3_digits (c x : Nat) :
    smul3 c x % 3 = ((c % 3) * (x % 3)) % 3 ∧
    (smul3 c x / 3) % 3 = ((c % 3) * ((x / 3) % 3)) % 3 ∧
    (smul3 c x / 9) % 3 = ((c % 3) * ((x / 9) % 3)) % 3 := by
  have hc' : c % 3 < 3 := Nat.mod_lt _ (by decide)
  cases hcm : c % 3 with
  | zero =>
    have hs : smul3 c x = 0 := by unfold smul3; rw [hcm]; rfl
    rw [hs]; exact ⟨by omega, by omega, by omega⟩
  | succ k =>
    cases k with
    | zero =>
      have hs : smul3 c x = x % 27 := by unfold smul3; rw [hcm]; rfl
      rw [hs]
      have h1 : (x % 27) % 3 = x % 3 := by omega
      have h2 : ((x % 27) / 3) % 3 = (x / 3) % 3 := by omega
      have h3 : ((x % 27) / 9) % 3 = (x / 9) % 3 := by omega
      exact ⟨by rw [h1, Nat.one_mul, Nat.mod_mod], by rw [h2, Nat.one_mul, Nat.mod_mod], by rw [h3, Nat.one_mul, Nat.mod_mod]⟩
    | succ k' =>
      cases k' with
      | zero =>
        have hs : smul3 c x = ((3 - x % 3) % 3) + 3 * ((3 - (x / 3) % 3) % 3) + 9 * ((3 - (x / 9) % 3) % 3) := by
          unfold smul3; rw [hcm]; rfl
        rw [hs]
        have dp := digit3_pack ((3 - x % 3) % 3) ((3 - (x / 3) % 3) % 3) ((3 - (x / 9) % 3) % 3)
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        exact ⟨by rw [dp.1]; omega, by rw [dp.2.1]; omega, by rw [dp.2.2]; omega⟩
      | succ _ => omega

private theorem mod3_sub_shift_to_int (p X Y : Nat) :
    ((((p + X) % 3 + 3 - (p + Y) % 3) % 3 : Nat) : Int) = ((X : Int) - (Y : Int)) % 3 := by omega

private theorem mod3_sub_digit_to_int (x y z : Nat) (h : (x + 3 - y) % 3 = z % 3)
    (hx : x < 3) (hy : y < 3) : ((x : Int) - (y : Int)) % 3 = (z : Int) % 3 := by omega

private theorem mod3_comb_sub (p x1 x2 x3 y1 y2 y3 z1 z2 z3 : Nat)
    (h1 : (x1 + 3 - y1) % 3 = z1 % 3)
    (h2 : (x2 + 3 - y2) % 3 = z2 % 3)
    (h3 : (x3 + 3 - y3) % 3 = z3 % 3)
    (hx1 : x1 < 3) (hx2 : x2 < 3) (hx3 : x3 < 3)
    (hy1 : y1 < 3) (hy2 : y2 < 3) (hy3 : y3 < 3) :
    ((p + (x1 + (x2 + x3) % 3) % 3) % 3 + 3 - (p + (y1 + (y2 + y3) % 3) % 3) % 3) % 3 =
    (z1 + z2 + z3) % 3 := by
  have hr1 : (p + (x1 + (x2 + x3) % 3) % 3) % 3 = (p + (x1 + x2 + x3)) % 3 := by
    rw [Nat.add_mod p, Nat.mod_mod, Nat.add_mod x1, Nat.mod_mod, ← Nat.add_mod x1, ← Nat.add_mod p]; congr 1; omega
  have hr2 : (p + (y1 + (y2 + y3) % 3) % 3) % 3 = (p + (y1 + y2 + y3)) % 3 := by
    rw [Nat.add_mod p, Nat.mod_mod, Nat.add_mod y1, Nat.mod_mod, ← Nat.add_mod y1, ← Nat.add_mod p]; congr 1; omega
  rw [hr1, hr2]
  have hl := mod3_sub_shift_to_int p (x1 + x2 + x3) (y1 + y2 + y3)
  have hsub : ((x1 + x2 + x3 : Nat) : Int) - ((y1 + y2 + y3 : Nat) : Int) =
      ((x1 : Int) - y1) + ((x2 : Int) - y2) + ((x3 : Int) - y3) := by omega
  rw [hsub] at hl
  have he1 := mod3_sub_digit_to_int x1 y1 z1 h1 hx1 hy1
  have he2 := mod3_sub_digit_to_int x2 y2 z2 h2 hx2 hy2
  have he3 := mod3_sub_digit_to_int x3 y3 z3 h3 hx3 hy3
  have hsum : (((x1 : Int) - y1) + ((x2 : Int) - y2) + ((x3 : Int) - y3)) % 3 =
      (((z1 + z2 + z3) % 3 : Nat) : Int) := by
    rw [Int.add_emod, Int.add_emod ((x1 : Int) - y1), he1, he2, he3,
        ← Int.add_emod (z1 : Int), ← Int.add_emod, ← Int.natCast_add, ← Int.natCast_add, ← ofNat_mod3]
  rw [hsum] at hl
  exact Int.ofNat.inj hl

private theorem mod3_mul_zero_iff (M V : Int) (hM : M % 3 = 1 ∨ M % 3 = 2) :
    (M * V) % 3 = 0 ↔ V % 3 = 0 := by
  rw [Int.mul_emod]
  rcases hM with hM | hM <;> rw [hM] <;> omega

/-- `det3Zero` is invariant under ANY `AGL(3, 3)` map `g`. -/
theorem det3Zero_applyAGL3 {p0 v1 v2 v3 a b c d : Nat}
    (_hp : p0 < 27) (hind : isLinIndep3F3 v1 v2 v3 = true)
    (_ha : a < 27) (hb : b < 27) (hc : c < 27) (hd : d < 27) :
    det3Zero (applyAGL3 p0 v1 v2 v3 a) (applyAGL3 p0 v1 v2 v3 b)
             (applyAGL3 p0 v1 v2 v3 c) (applyAGL3 p0 v1 v2 v3 d) = det3Zero a b c d := by
  have hv1 : v1 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.1
  have hv2 : v2 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.2
  have hv3 : v3 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.2
  have hdetM : det3F3 v1 v2 v3 = 1 ∨ det3F3 v1 v2 v3 = 2 := det3F3_ne_zero_of_indep hind
  have hdiff : ∀ u : Nat, u < 27 →
      let gu := applyAGL3 p0 v1 v2 v3 u; let ga := applyAGL3 p0 v1 v2 v3 a
      let du0 := (u % 3 + 3 - a % 3) % 3
      let du1 := ((u / 3) % 3 + 3 - (a / 3) % 3) % 3
      let du2 := ((u / 9) % 3 + 3 - (a / 9) % 3) % 3
      (gu % 3 + 3 - ga % 3) % 3 = ((v1 % 3) * du0 + (v2 % 3) * du1 + (v3 % 3) * du2) % 3 ∧
      ((gu / 3) % 3 + 3 - (ga / 3) % 3) % 3 = (((v1 / 3) % 3) * du0 + ((v2 / 3) % 3) * du1 + ((v3 / 3) % 3) * du2) % 3 ∧
      ((gu / 9) % 3 + 3 - (ga / 9) % 3) % 3 = (((v1 / 9) % 3) * du0 + ((v2 / 9) % 3) * du1 + ((v3 / 9) % 3) * du2) % 3 := by
    intro u _
    have s1u := smul3_digits (u % 3) v1; have s2u := smul3_digits ((u / 3) % 3) v2; have s3u := smul3_digits ((u / 9) % 3) v3
    have s1a := smul3_digits (a % 3) v1; have s2a := smul3_digits ((a / 3) % 3) v2; have s3a := smul3_digits ((a / 9) % 3) v3
    simp only [Nat.mod_mod] at s1u s2u s3u s1a s2a s3a
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [applyAGL3]
      rw [(add3_digits _ _).1, (add3_digits _ _).1, (add3_digits _ _).1,
          (add3_digits _ _).1, (add3_digits _ _).1, (add3_digits _ _).1,
          s1u.1, s2u.1, s3u.1, s1a.1, s2a.1, s3a.1]
      exact mod3_comb_sub _ _ _ _ _ _ _ _ _ _
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    · dsimp only [applyAGL3]
      rw [(add3_digits _ _).2.1, (add3_digits _ _).2.1, (add3_digits _ _).2.1,
          (add3_digits _ _).2.1, (add3_digits _ _).2.1, (add3_digits _ _).2.1,
          s1u.2.1, s2u.2.1, s3u.2.1, s1a.2.1, s2a.2.1, s3a.2.1]
      exact mod3_comb_sub _ _ _ _ _ _ _ _ _ _
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    · dsimp only [applyAGL3]
      rw [(add3_digits _ _).2.2, (add3_digits _ _).2.2, (add3_digits _ _).2.2,
          (add3_digits _ _).2.2, (add3_digits _ _).2.2, (add3_digits _ _).2.2,
          s1u.2.2, s2u.2.2, s3u.2.2, s1a.2.2, s2a.2.2, s3a.2.2]
      exact mod3_comb_sub _ _ _ _ _ _ _ _ _ _
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (mod3_mul_sub_digit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hdb := hdiff b hb; have hdc := hdiff c hc; have hdd := hdiff d hd
  dsimp only at hdb hdc hdd
  let db0 := (b % 3 + 3 - a % 3) % 3; let db1 := ((b / 3) % 3 + 3 - (a / 3) % 3) % 3; let db2 := ((b / 9) % 3 + 3 - (a / 9) % 3) % 3
  let dc0 := (c % 3 + 3 - a % 3) % 3; let dc1 := ((c / 3) % 3 + 3 - (a / 3) % 3) % 3; let dc2 := ((c / 9) % 3 + 3 - (a / 9) % 3) % 3
  let dd0 := (d % 3 + 3 - a % 3) % 3; let dd1 := ((d / 3) % 3 + 3 - (a / 3) % 3) % 3; let dd2 := ((d / 9) % 3 + 3 - (a / 9) % 3) % 3
  let eb0 := ((v1 % 3) * db0 + (v2 % 3) * db1 + (v3 % 3) * db2) % 3
  let eb1 := (((v1 / 3) % 3) * db0 + ((v2 / 3) % 3) * db1 + ((v3 / 3) % 3) * db2) % 3
  let eb2 := (((v1 / 9) % 3) * db0 + ((v2 / 9) % 3) * db1 + ((v3 / 9) % 3) * db2) % 3
  let ec0 := ((v1 % 3) * dc0 + (v2 % 3) * dc1 + (v3 % 3) * dc2) % 3
  let ec1 := (((v1 / 3) % 3) * dc0 + ((v2 / 3) % 3) * dc1 + ((v3 / 3) % 3) * dc2) % 3
  let ec2 := (((v1 / 9) % 3) * dc0 + ((v2 / 9) % 3) * dc1 + ((v3 / 9) % 3) * dc2) % 3
  let ed0 := ((v1 % 3) * dd0 + (v2 % 3) * dd1 + (v3 % 3) * dd2) % 3
  let ed1 := (((v1 / 3) % 3) * dd0 + ((v2 / 3) % 3) * dd1 + ((v3 / 3) % 3) * dd2) % 3
  let ed2 := (((v1 / 9) % 3) * dd0 + ((v2 / 9) % 3) * dd1 + ((v3 / 9) % 3) * dd2) % 3
  have hprod := det3Int_mul
    ((v1 % 3 : Nat) : Int) ((v2 % 3 : Nat) : Int) ((v3 % 3 : Nat) : Int)
    (((v1 / 3) % 3 : Nat) : Int) (((v2 / 3) % 3 : Nat) : Int) (((v3 / 3) % 3 : Nat) : Int)
    (((v1 / 9) % 3 : Nat) : Int) (((v2 / 9) % 3 : Nat) : Int) (((v3 / 9) % 3 : Nat) : Int)
    (db0 : Int) (dc0 : Int) (dd0 : Int)
    (db1 : Int) (dc1 : Int) (dd1 : Int)
    (db2 : Int) (dc2 : Int) (dd2 : Int)
  unfold det3Zero; dsimp only
  rw [hdb.1, hdb.2.1, hdb.2.2, hdc.1, hdc.2.1, hdc.2.2, hdd.1, hdd.2.1, hdd.2.2]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have h1 := det3_nat_to_int eb0 eb1 eb2 ec0 ec1 ec2 ed0 ed1 ed2
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have h2 := det3_nat_to_int db0 db1 db2 dc0 dc1 dc2 dd0 dd1 dd2
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have h3 := det3_nat_to_int (v1 % 3) ((v1 / 3) % 3) ((v1 / 9) % 3)
    (v2 % 3) ((v2 / 3) % 3) ((v2 / 9) % 3) (v3 % 3) ((v3 / 3) % 3) ((v3 / 9) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  dsimp only at hprod
  have hm3 := mod3_det_congr
    (((v1 % 3 : Nat) : Int) * (db0 : Int) + ((v2 % 3 : Nat) : Int) * (db1 : Int) + ((v3 % 3 : Nat) : Int) * (db2 : Int))
    (((v1 % 3 : Nat) : Int) * (dc0 : Int) + ((v2 % 3 : Nat) : Int) * (dc1 : Int) + ((v3 % 3 : Nat) : Int) * (dc2 : Int))
    (((v1 % 3 : Nat) : Int) * (dd0 : Int) + ((v2 % 3 : Nat) : Int) * (dd1 : Int) + ((v3 % 3 : Nat) : Int) * (dd2 : Int))
    ((((v1 / 3) % 3 : Nat) : Int) * (db0 : Int) + (((v2 / 3) % 3 : Nat) : Int) * (db1 : Int) + (((v3 / 3) % 3 : Nat) : Int) * (db2 : Int))
    ((((v1 / 3) % 3 : Nat) : Int) * (dc0 : Int) + (((v2 / 3) % 3 : Nat) : Int) * (dc1 : Int) + (((v3 / 3) % 3 : Nat) : Int) * (dc2 : Int))
    ((((v1 / 3) % 3 : Nat) : Int) * (dd0 : Int) + (((v2 / 3) % 3 : Nat) : Int) * (dd1 : Int) + (((v3 / 3) % 3 : Nat) : Int) * (dd2 : Int))
    ((((v1 / 9) % 3 : Nat) : Int) * (db0 : Int) + (((v2 / 9) % 3 : Nat) : Int) * (db1 : Int) + (((v3 / 9) % 3 : Nat) : Int) * (db2 : Int))
    ((((v1 / 9) % 3 : Nat) : Int) * (dc0 : Int) + (((v2 / 9) % 3 : Nat) : Int) * (dc1 : Int) + (((v3 / 9) % 3 : Nat) : Int) * (dc2 : Int))
    ((((v1 / 9) % 3 : Nat) : Int) * (dd0 : Int) + (((v2 / 9) % 3 : Nat) : Int) * (dd1 : Int) + (((v3 / 9) % 3 : Nat) : Int) * (dd2 : Int))
  rw [hprod] at hm3
  have heb_cast : ∀ p q r x y z : Nat,
      ((((p * x + q * y + r * z) % 3 : Nat) : Int)) =
      ((p : Int) * (x : Int) + (q : Int) * (y : Int) + (r : Int) * (z : Int)) % 3 := by
    intro p q r x y z
    rw [ofNat_mod3, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have h1' : ((((eb0 * ((ec1 * ed2 + 9 - ed1 * ec2) % 3)) % 3 + 3 -
      (eb1 * ((ec0 * ed2 + 9 - ed0 * ec2) % 3)) % 3 +
      (eb2 * ((ec0 * ed1 + 9 - ed0 * ec1) % 3)) % 3) % 3 : Nat) : Int) =
      ((((v1 % 3 : Nat) : Int) * ((((v2 / 3) % 3 : Nat) : Int) * (((v3 / 9) % 3 : Nat) : Int) - (((v3 / 3) % 3 : Nat) : Int) * (((v2 / 9) % 3 : Nat) : Int)) -
        (((v1 / 3) % 3 : Nat) : Int) * (((v2 % 3 : Nat) : Int) * (((v3 / 9) % 3 : Nat) : Int) - ((v3 % 3 : Nat) : Int) * (((v2 / 9) % 3 : Nat) : Int)) +
        (((v1 / 9) % 3 : Nat) : Int) * (((v2 % 3 : Nat) : Int) * (((v3 / 3) % 3 : Nat) : Int) - ((v3 % 3 : Nat) : Int) * (((v2 / 3) % 3 : Nat) : Int))) *
       ((db0 : Int) * ((dc1 : Int) * (dd2 : Int) - (dd1 : Int) * (dc2 : Int)) -
        (db1 : Int) * ((dc0 : Int) * (dd2 : Int) - (dd0 : Int) * (dc2 : Int)) +
        (db2 : Int) * ((dc0 : Int) * (dd1 : Int) - (dd0 : Int) * (dc1 : Int)))) % 3 := by
    rw [h1]
    dsimp only [eb0, eb1, eb2, ec0, ec1, ec2, ed0, ed1, ed2]
    rw [heb_cast, heb_cast, heb_cast, heb_cast, heb_cast, heb_cast, heb_cast, heb_cast, heb_cast]
    exact hm3
  have hM_val : ((((v1 % 3 : Nat) : Int) * ((((v2 / 3) % 3 : Nat) : Int) * (((v3 / 9) % 3 : Nat) : Int) - (((v3 / 3) % 3 : Nat) : Int) * (((v2 / 9) % 3 : Nat) : Int)) -
      (((v1 / 3) % 3 : Nat) : Int) * (((v2 % 3 : Nat) : Int) * (((v3 / 9) % 3 : Nat) : Int) - ((v3 % 3 : Nat) : Int) * (((v2 / 9) % 3 : Nat) : Int)) +
      (((v1 / 9) % 3 : Nat) : Int) * (((v2 % 3 : Nat) : Int) * (((v3 / 3) % 3 : Nat) : Int) - ((v3 % 3 : Nat) : Int) * (((v2 / 3) % 3 : Nat) : Int))) % 3 = 1 ∨
      (((v1 % 3 : Nat) : Int) * ((((v2 / 3) % 3 : Nat) : Int) * (((v3 / 9) % 3 : Nat) : Int) - (((v3 / 3) % 3 : Nat) : Int) * (((v2 / 9) % 3 : Nat) : Int)) -
      (((v1 / 3) % 3 : Nat) : Int) * (((v2 % 3 : Nat) : Int) * (((v3 / 9) % 3 : Nat) : Int) - ((v3 % 3 : Nat) : Int) * (((v2 / 9) % 3 : Nat) : Int)) +
      (((v1 / 9) % 3 : Nat) : Int) * (((v2 % 3 : Nat) : Int) * (((v3 / 3) % 3 : Nat) : Int) - ((v3 % 3 : Nat) : Int) * (((v2 / 3) % 3 : Nat) : Int))) % 3 = 2) := by
    rw [← h3]
    change (det3F3 v1 v2 v3 : Int) = 1 ∨ (det3F3 v1 v2 v3 : Int) = 2
    rcases hdetM with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnat_zero : ∀ x : Nat, x = 0 ↔ (x : Int) = 0 := fun x => Int.ofNat_eq_zero.symm
  change ((eb0 * ((ec1 * ed2 + 9 - ed1 * ec2) % 3)) % 3 + 3 -
      (eb1 * ((ec0 * ed2 + 9 - ed0 * ec2) % 3)) % 3 +
      (eb2 * ((ec0 * ed1 + 9 - ed0 * ec1) % 3)) % 3) % 3 = 0 ↔
    ((db0 * ((dc1 * dd2 + 9 - dd1 * dc2) % 3)) % 3 + 3 -
      (db1 * ((dc0 * dd2 + 9 - dd0 * dc2) % 3)) % 3 +
      (db2 * ((dc0 * dd1 + 9 - dd0 * dc1) % 3)) % 3) % 3 = 0
  rw [hnat_zero, hnat_zero, h1', h2]
  exact mod3_mul_zero_iff _ _ hM_val

/-- `det3Zero` is completely symmetric in its 4 arguments and `true` whenever any two coincide. -/
private theorem det3Zero_symm_all (a b c d : Nat) :
    det3Zero a b c d = det3Zero a b d c ∧
    det3Zero a b c d = det3Zero a c b d ∧
    det3Zero a b c d = det3Zero b a c d ∧
    det3Zero a a b c = true := by
  have hdet_alg : ∀ ax ay az bx by_ bz cx cy cz dx dy dz : Int,
      let D (p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 : Int) :=
        det3C (q1 - p1, q2 - p2, q3 - p3) (r1 - p1, r2 - p2, r3 - p3) (s1 - p1, s2 - p2, s3 - p3)
      D ax ay az bx by_ bz cx cy cz dx dy dz = -D ax ay az bx by_ bz dx dy dz cx cy cz ∧
      D ax ay az bx by_ bz cx cy cz dx dy dz = -D ax ay az cx cy cz bx by_ bz dx dy dz ∧
      D ax ay az bx by_ bz cx cy cz dx dy dz = -D bx by_ bz ax ay az cx cy cz dx dy dz ∧
      D ax ay az ax ay az bx by_ bz cx cy cz = 0 := by
    intro ax ay az bx by_ bz cx cy cz dx dy dz
    dsimp only
    let u := (bx - ax, by_ - ay, bz - az)
    let v := (cx - ax, cy - ay, cz - az)
    let w := (dx - ax, dy - ay, dz - az)
    have hsw23 : ∀ p q r : Int × Int × Int, det3C p q r = -det3C p r q := fun ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨_,_,_⟩ => by unfold det3C; grind
    have hsw12 : ∀ p q r : Int × Int × Int, det3C p q r = -det3C q p r := fun ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨_,_,_⟩ => by unfold det3C; grind
    have hba : (ax - bx, ay - by_, az - bz) = (-u.1, -u.2.1, -u.2.2) := by
      dsimp only [u]; refine Prod.ext (by omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    have hcb : (cx - bx, cy - by_, cz - bz) = (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) := by
      dsimp only [u, v]; refine Prod.ext (by omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    have hdb : (dx - bx, dy - by_, dz - bz) = (w.1 - u.1, w.2.1 - u.2.1, w.2.2 - u.2.2) := by
      dsimp only [u, w]; refine Prod.ext (by omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    have hshift : ∀ p q r : Int × Int × Int,
        det3C (-p.1, -p.2.1, -p.2.2) (q.1 - p.1, q.2.1 - p.2.1, q.2.2 - p.2.2) (r.1 - p.1, r.2.1 - p.2.1, r.2.2 - p.2.2) =
        -det3C p q r := fun ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨_,_,_⟩ => by unfold det3C; grind
    refine ⟨hsw23 u v w, hsw12 u v w, ?_, ?_⟩
    · rw [hba, hcb, hdb, hshift u v w]; change det3C u v w = -(-det3C u v w); omega
    · unfold det3C; simp
  have hneg_zero : ∀ z : Int, ((-z) % 3 = 0) ↔ (z % 3 = 0) := fun z => by omega
  have hdet_char : ∀ p q r s : Nat,
      det3Zero p q r s = true ↔
      det3C (((q % 3 : Nat) : Int) - ((p % 3 : Nat) : Int), (((q / 3) % 3 : Nat) : Int) - (((p / 3) % 3 : Nat) : Int), (((q / 9) % 3 : Nat) : Int) - (((p / 9) % 3 : Nat) : Int))
            (((r % 3 : Nat) : Int) - ((p % 3 : Nat) : Int), (((r / 3) % 3 : Nat) : Int) - (((p / 3) % 3 : Nat) : Int), (((r / 9) % 3 : Nat) : Int) - (((p / 9) % 3 : Nat) : Int))
            (((s % 3 : Nat) : Int) - ((p % 3 : Nat) : Int), (((s / 3) % 3 : Nat) : Int) - (((p / 3) % 3 : Nat) : Int), (((s / 9) % 3 : Nat) : Int) - (((p / 9) % 3 : Nat) : Int)) % 3 = 0 := by
    intro p q r s
    unfold det3Zero det3C
    rw [beq_iff_eq]
    have hd := det3_nat_to_int
      ((q % 3 + 3 - p % 3) % 3) (((q / 3) % 3 + 3 - (p / 3) % 3) % 3) (((q / 9) % 3 + 3 - (p / 9) % 3) % 3)
      ((r % 3 + 3 - p % 3) % 3) (((r / 3) % 3 + 3 - (p / 3) % 3) % 3) (((r / 9) % 3 + 3 - (p / 9) % 3) % 3)
      ((s % 3 + 3 - p % 3) % 3) (((s / 3) % 3 + 3 - (p / 3) % 3) % 3) (((s / 9) % 3 + 3 - (p / 9) % 3) % 3)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have hEq : ∀ x y : Nat, (((x % 3 + 3 - y % 3) % 3 : Nat) : Int) = (((x % 3 : Nat) : Int) - ((y % 3 : Nat) : Int)) % 3 := fun _ _ => by omega
    simp only [hEq] at hd
    rw [mod3_det_congr] at hd
    have hnz : ∀ n : Nat, n = 0 ↔ (n : Int) = 0 := fun _ => Int.ofNat_eq_zero.symm
    dsimp only
    rw [hnz, hd]
  have halg := hdet_alg ((a % 3 : Nat) : Int) (((a / 3) % 3 : Nat) : Int) (((a / 9) % 3 : Nat) : Int)
    ((b % 3 : Nat) : Int) (((b / 3) % 3 : Nat) : Int) (((b / 9) % 3 : Nat) : Int)
    ((c % 3 : Nat) : Int) (((c / 3) % 3 : Nat) : Int) (((c / 9) % 3 : Nat) : Int)
    ((d % 3 : Nat) : Int) (((d / 3) % 3 : Nat) : Int) (((d / 9) % 3 : Nat) : Int)
  dsimp only at halg
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr; rw [hdet_char, hdet_char, halg.1, hneg_zero]
  · apply Bool.eq_iff_iff.mpr; rw [hdet_char, hdet_char, halg.2.1, hneg_zero]
  · apply Bool.eq_iff_iff.mpr; rw [hdet_char, hdet_char, halg.2.2.1, hneg_zero]
  · rw [hdet_char]; rw [halg.2.2.2]; rfl

/-- Ordered 4-tuple coplanarity sum: invariant under BOTH permutations and `AGL(3, 3)`! -/
def detSum4 (S : List Nat) : Int :=
  listSum (S.map (fun w => listSum (S.map (fun x => listSum (S.map (fun y => listSum (S.map (fun z =>
    if det3Zero w x y z then (1 : Int) else 0))))))))

private theorem listSum_map_perm_of_sorted_eq {A B : List Nat}
    (hA : IsSortedStrict A) (hB : IsSortedStrict B) (hiff : ∀ x, x ∈ A ↔ x ∈ B) :
    A = B := by
  rw [← sortDedup_of_strict hA, ← sortDedup_of_strict hB]
  exact sortDedup_eq_of_mem_iff hiff

private theorem listSum_strict_eq_of_bij {A B : List Nat} (g gInv : Nat → Nat)
    (hA : IsSortedStrict A) (hB : IsSortedStrict B)
    (hAB : ∀ x ∈ A, g x ∈ B) (hBA : ∀ y ∈ B, gInv y ∈ A)
    (hL : ∀ x ∈ A, gInv (g x) = x) (hR : ∀ y ∈ B, g (gInv y) = y)
    (f : Nat → Int) :
    listSum (A.map (fun x => f (g x))) = listSum (B.map f) := by
  have nodup : ∀ L : List Nat, IsSortedStrict L → ∀ x ∈ L, listSum (L.map (fun y => if y = x then (1 : Int) else 0)) = 1 := by
    intro L hL'
    induction L with
    | nil => intro _ hx; simp at hx
    | cons a rest ih =>
      have hlt : ∀ y ∈ rest, a < y := by
        clear ih
        induction rest with
        | nil => intro _ hy; simp at hy
        | cons b bs ihb =>
          intro y hy
          simp only [IsSortedStrict] at hL'
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hL'.1
          · exact ihb (by
              cases bs with
              | nil => trivial
              | cons c cs => exact ⟨Nat.lt_trans hL'.1 hL'.2.1, hL'.2.2⟩) y hy'
      have hst : IsSortedStrict rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hL'.2
      intro x hx
      simp only [List.map_cons, listSum]
      rcases List.mem_cons.mp hx with rfl | hxr
      · rw [ite_eq_left rfl]
        have hz : listSum (rest.map (fun y => if y = x then (1 : Int) else 0)) = 0 := by
          rw [listSum_map_congr (g := fun _ => (0 : Int)) (fun y hy => by have := hlt y hy; simp [show y ≠ x by omega]), listSum_map_zero]
        rw [hz, Int.add_zero]
      · have hne : a ≠ x := by have := hlt x hxr; omega
        rw [ite_eq_right hne, Int.zero_add, ih hst x hxr]
  have hswap : ∀ (X Y : List Nat) (H : Nat → Nat → Int),
      listSum (X.map (fun x => listSum (Y.map (fun y => H x y)))) =
      listSum (Y.map (fun y => listSum (X.map (fun x => H x y)))) := by
    intro X Y H
    induction X with
    | nil => simp [listSum, listSum_map_zero]
    | cons x xs ih =>
      simp only [List.map_cons, listSum, ih]
      rw [← listSum_map_add]
  have step1 : listSum (A.map (fun x => f (g x))) =
      listSum (A.map (fun x => listSum (B.map (fun y => if y = g x then f y else 0)))) := by
    apply listSum_map_congr; intro x hx
    have h1 : listSum (B.map (fun y => if y = g x then f y else 0)) =
        f (g x) * listSum (B.map (fun y => if y = g x then (1 : Int) else 0)) := by
      rw [← listSum_map_mul_left]
      apply listSum_map_congr; intro y _
      split
      · next heq => rw [heq, Int.mul_one]
      · rw [Int.mul_zero]
    rw [h1, nodup B hB (g x) (hAB x hx), Int.mul_one]
  rw [step1, hswap]
  apply listSum_map_congr; intro y hy
  have h2 : listSum (A.map (fun x => if y = g x then f y else 0)) =
      f y * listSum (A.map (fun x => if x = gInv y then (1 : Int) else 0)) := by
    rw [← listSum_map_mul_left]
    apply listSum_map_congr; intro x hx
    by_cases h1 : y = g x
    · have hxi : x = gInv y := by rw [h1, hL x hx]
      rw [ite_eq_left h1, ite_eq_left hxi, Int.mul_one]
    · have hxi : x ≠ gInv y := by intro h; apply h1; rw [h, hR y hy]
      rw [ite_eq_right h1, ite_eq_right hxi, Int.mul_zero]
  rw [h2, nodup A hA (gInv y) (hBA y hy), Int.mul_one]

/-- 6-gate sorting network on 4 natural numbers. -/
def sort4 (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let p1 := if a ≤ b then (a, b) else (b, a)
  let p2 := if c ≤ d then (c, d) else (d, c)
  let p3 := if p1.2 ≤ p2.1 then (p1.2, p2.1) else (p2.1, p1.2)
  let p4 := if p1.1 ≤ p3.1 then (p1.1, p3.1) else (p3.1, p1.1)
  let p5 := if p3.2 ≤ p2.2 then (p3.2, p2.2) else (p2.2, p3.2)
  let p6 := if p4.2 ≤ p5.1 then (p4.2, p5.1) else (p5.1, p4.2)
  (p4.1, p6.1, p6.2, p5.2)

private theorem sym4_eq_sort4_clean (f : Nat → Nat → Nat → Nat → Int)
    (h12 : ∀ p q r s, f p q r s = f q p r s)
    (h23 : ∀ p q r s, f p q r s = f p r q s)
    (h34 : ∀ p q r s, f p q r s = f p q s r)
    (a b c d : Nat) :
    let t := sort4 a b c d
    f a b c d = f t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have g12 : ∀ p q r s, f p q r s =
      f (if p ≤ q then (p, q) else (q, p)).1 (if p ≤ q then (p, q) else (q, p)).2 r s :=
    fun p q r s => by by_cases h : p ≤ q <;> simp [h, h12]
  have g23 : ∀ p q r s, f p q r s =
      f p (if q ≤ r then (q, r) else (r, q)).1 (if q ≤ r then (q, r) else (r, q)).2 s :=
    fun p q r s => by by_cases h : q ≤ r <;> simp [h, h23]
  have g34 : ∀ p q r s, f p q r s =
      f p q (if r ≤ s then (r, s) else (s, r)).1 (if r ≤ s then (r, s) else (s, r)).2 :=
    fun p q r s => by by_cases h : r ≤ s <;> simp [h, h34]
  dsimp only [sort4]
  let p1 := if a ≤ b then (a, b) else (b, a)
  let p2 := if c ≤ d then (c, d) else (d, c)
  let p3 := if p1.2 ≤ p2.1 then (p1.2, p2.1) else (p2.1, p1.2)
  let p4 := if p1.1 ≤ p3.1 then (p1.1, p3.1) else (p3.1, p1.1)
  let p5 := if p3.2 ≤ p2.2 then (p3.2, p2.2) else (p2.2, p3.2)
  let p6 := if p4.2 ≤ p5.1 then (p4.2, p5.1) else (p5.1, p4.2)
  change f a b c d = f p4.1 p6.1 p6.2 p5.2
  calc f a b c d
      = f p1.1 p1.2 c d := g12 a b c d
    _ = f p1.1 p1.2 p2.1 p2.2 := g34 p1.1 p1.2 c d
    _ = f p1.1 p3.1 p3.2 p2.2 := g23 p1.1 p1.2 p2.1 p2.2
    _ = f p4.1 p4.2 p3.2 p2.2 := g12 p1.1 p3.1 p3.2 p2.2
    _ = f p4.1 p4.2 p5.1 p5.2 := g34 p4.1 p4.2 p3.2 p2.2
    _ = f p4.1 p6.1 p6.2 p5.2 := g23 p4.1 p4.2 p5.1 p5.2

private def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

private theorem filter_flatMap_length {α β : Type} (L : List α) (f : α → List β) (p : β → Bool) :
    ((L.flatMap f).filter p).length = natSum (L.map fun a => ((f a).filter p).length) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, natSum, ih]

/-- Bucket index of a 4-tuple from `{0..4}`: `0..4` for the 5 distinct 4-subsets, `5` for repeats. -/
private def bucket5 (w x y z : Nat) : Nat :=
  let (p, q, r, s) := sort4 w x y z
  if p == q || q == r || r == s then 5
  else if (p, q, r, s) == (0, 1, 2, 3) then 0
  else if (p, q, r, s) == (0, 1, 2, 4) then 1
  else if (p, q, r, s) == (0, 1, 3, 4) then 2
  else if (p, q, r, s) == (0, 2, 3, 4) then 3
  else if (p, q, r, s) == (1, 2, 3, 4) then 4
  else 5

private def countBucket5 (k : Nat) : Nat :=
  natSum ((List.range 5).map fun w =>
    natSum ((List.range 5).map fun x =>
      natSum ((List.range 5).map fun y =>
        (((List.range 5).map fun z => bucket5 w x y z).filter (· == k)).length)))

private theorem bucket5_counts :
    countBucket5 0 = 24 ∧ countBucket5 1 = 24 ∧ countBucket5 2 = 24 ∧
    countBucket5 3 = 24 ∧ countBucket5 4 = 24 ∧ countBucket5 5 = 505 := by decide

private theorem bucket5_valid :
    (List.range 5).all (fun w => (List.range 5).all (fun x =>
      (List.range 5).all (fun y => (List.range 5).all (fun z =>
        let (p, q, r, s) := sort4 w x y z
        let b := bucket5 w x y z
        if b == 5 then p == q || q == r || r == s
        else if b == 0 then (p, q, r, s) == (0, 1, 2, 3)
        else if b == 1 then (p, q, r, s) == (0, 1, 2, 4)
        else if b == 2 then (p, q, r, s) == (0, 1, 3, 4)
        else if b == 3 then (p, q, r, s) == (0, 2, 3, 4)
        else (p, q, r, s) == (1, 2, 3, 4))))) = true := by decide

/-- Bucket index of a 4-tuple from `{0..5}`: `0..14` for the 15 distinct 4-subsets, `15` for repeats. -/
private def bucket6 (w x y z : Nat) : Nat :=
  let (p, q, r, s) := sort4 w x y z
  if p == q || q == r || r == s then 15
  else match p, q, r, s with
  | 0, 1, 2, 3 => 0  | 0, 1, 2, 4 => 1  | 0, 1, 2, 5 => 2
  | 0, 1, 3, 4 => 3  | 0, 1, 3, 5 => 4  | 0, 1, 4, 5 => 5
  | 0, 2, 3, 4 => 6  | 0, 2, 3, 5 => 7  | 0, 2, 4, 5 => 8
  | 0, 3, 4, 5 => 9  | 1, 2, 3, 4 => 10 | 1, 2, 3, 5 => 11
  | 1, 2, 4, 5 => 12 | 1, 3, 4, 5 => 13 | 2, 3, 4, 5 => 14
  | _, _, _, _ => 15

private def countBucket6 (k : Nat) : Nat :=
  natSum ((List.range 6).map fun w =>
    natSum ((List.range 6).map fun x =>
      natSum ((List.range 6).map fun y =>
        (((List.range 6).map fun z => bucket6 w x y z).filter (· == k)).length)))

private theorem bucket6_counts :
    ((List.range 15).all fun k => countBucket6 k == 24) = true ∧
    countBucket6 15 = 936 := by decide

private theorem bucket6_valid :
    (List.range 6).all (fun w => (List.range 6).all (fun x =>
      (List.range 6).all (fun y => (List.range 6).all (fun z =>
        let (p, q, r, s) := sort4 w x y z
        let b := bucket6 w x y z
        if b == 15 then p == q || q == r || r == s
        else match b with
        | 0 => (p, q, r, s) == (0, 1, 2, 3)  | 1 => (p, q, r, s) == (0, 1, 2, 4)
        | 2 => (p, q, r, s) == (0, 1, 2, 5)  | 3 => (p, q, r, s) == (0, 1, 3, 4)
        | 4 => (p, q, r, s) == (0, 1, 3, 5)  | 5 => (p, q, r, s) == (0, 1, 4, 5)
        | 6 => (p, q, r, s) == (0, 2, 3, 4)  | 7 => (p, q, r, s) == (0, 2, 3, 5)
        | 8 => (p, q, r, s) == (0, 2, 4, 5)  | 9 => (p, q, r, s) == (0, 3, 4, 5)
        | 10 => (p, q, r, s) == (1, 2, 3, 4) | 11 => (p, q, r, s) == (1, 2, 3, 5)
        | 12 => (p, q, r, s) == (1, 2, 4, 5) | 13 => (p, q, r, s) == (1, 3, 4, 5)
        | _ => (p, q, r, s) == (2, 3, 4, 5))))) = true := by decide

private theorem listSum_bucket_decomp {α : Type} (L : List α) (B : α → Nat) (val : Nat → Int)
    (M : Nat) (hB : ∀ x ∈ L, B x < M) :
    listSum (L.map (fun x => val (B x))) =
    sumRange M (fun k => ((L.filter (fun x => B x == k)).length : Int) * val k) := by
  induction L with
  | nil =>
    simp only [List.map_nil, listSum, List.filter_nil, List.length_nil]
    symm
    exact sumRange_eq_zero (fun _ _ => by simp)
  | cons a rest ih =>
    simp only [List.map_cons, listSum, List.filter_cons]
    rw [ih (fun x hx => hB x (by simp [hx]))]
    have haM : B a < M := hB a (by simp)
    have hstep : ∀ k, k < M →
        (((if B a == k then a :: rest.filter (fun x => B x == k) else rest.filter (fun x => B x == k)).length : Int) * val k) =
        ((if k = B a then (1 : Int) else 0) * val (B a)) +
        (((rest.filter (fun x => B x == k)).length : Int) * val k) := by
      intro k _
      by_cases hk : k = B a
      · subst hk; simp [Int.add_mul, Int.add_comm]
      · have hne : (B a == k) = false := beq_false_of_ne (Ne.symm hk)
        simp [hk, hne]
    rw [sumRange_congr hstep, sumRange_add_fn]
    have hsing : sumRange M (fun k => (if k = B a then (1 : Int) else 0) * val (B a)) = val (B a) := by
      have h1 : ∀ k, k < M → (if k = B a then (1 : Int) else 0) * val (B a) = val (B a) * (if k = B a then 1 else 0) :=
        fun _ _ => Int.mul_comm _ _
      rw [sumRange_congr h1, sumRange_mul_left, sumRange_one haM, Int.mul_one]
    rw [hsing]

private theorem bucket5_lt (w x y z : Nat) : bucket5 w x y z < 6 := by
  unfold bucket5; dsimp only
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · split <;> omega

private theorem bucket6_lt (w x y z : Nat) : bucket6 w x y z < 16 := by
  unfold bucket6; dsimp only
  split
  · omega
  · split <;> omega

private theorem detSum4_eq_5 (a b c d e : Nat) :
    detSum4 [a, b, c, d, e] = 505 + 24 * (cop4Count5 a b c d e : Int) := by
  let pt : Nat → Nat := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
  let f (i j k l : Nat) : Int := if det3Zero (pt i) (pt j) (pt k) (pt l) then 1 else 0
  have hf12 : ∀ p q r s, f p q r s = f q p r s := fun p q r s => by
    dsimp only [f]; rw [(det3Zero_symm_all (pt p) (pt q) (pt r) (pt s)).2.2.1]
  have hf23 : ∀ p q r s, f p q r s = f p r q s := fun p q r s => by
    dsimp only [f]; rw [(det3Zero_symm_all (pt p) (pt q) (pt r) (pt s)).2.1]
  have hf34 : ∀ p q r s, f p q r s = f p q s r := fun p q r s => by
    dsimp only [f]; rw [(det3Zero_symm_all (pt p) (pt q) (pt r) (pt s)).1]
  have hfrep : ∀ p q r, f p p q r = 1 := fun p q r => by
    dsimp only [f]; rw [(det3Zero_symm_all (pt p) (pt q) (pt r) 0).2.2.2]; rfl
  let val : Nat → Int := fun k => match k with
    | 0 => f 0 1 2 3 | 1 => f 0 1 2 4 | 2 => f 0 1 3 4 | 3 => f 0 2 3 4 | 4 => f 1 2 3 4 | _ => 1
  have hf_eq : ∀ w x y z, w < 5 → x < 5 → y < 5 → z < 5 → f w x y z = val (bucket5 w x y z) := by
    intro w x y z hw hx hy hz
    rw [sym4_eq_sort4_clean f hf12 hf23 hf34 w x y z]
    have hv := bucket5_valid
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hv
      w (List.mem_range.mpr hw)) x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)) z (List.mem_range.mpr hz)
    dsimp only at h1 ⊢
    generalize ht : sort4 w x y z = t at h1 ⊢
    rcases t with ⟨p, q, r, s⟩
    generalize hb : bucket5 w x y z = b at h1 ⊢
    match b with
    | 0 | 1 | 2 | 3 | 4 =>
      simp at h1; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | 5 =>
      simp at h1
      dsimp only [val]
      rcases h1 with (rfl | rfl) | rfl
      · exact hfrep p r s
      · rw [hf12 p q q s, hf23 q p q s, hf12 q q p s]; exact hfrep q p s
      · rw [hf23 p q r r, hf12 p r q r, hf34 r p q r, hf23 r p r q, hf12 r r p q]; exact hfrep r p q
    | _ + 6 =>
      have := bucket5_lt w x y z; omega
  let all5 := (List.range 5).flatMap fun w => (List.range 5).flatMap fun x =>
              (List.range 5).flatMap fun y => (List.range 5).map fun z => (w, x, y, z)
  have hdet_eq : detSum4 [a, b, c, d, e] = listSum (all5.map fun t => val (bucket5 t.1 t.2.1 t.2.2.1 t.2.2.2)) := by
    have hL : [a, b, c, d, e] = (List.range 5).map pt := rfl
    unfold detSum4
    rw [hL]
    simp only [List.map_map, all5, listSum_flatMap]
    apply listSum_map_congr; intro w hw
    apply listSum_map_congr; intro x hx
    apply listSum_map_congr; intro y hy
    apply listSum_map_congr; intro z hz
    exact hf_eq w x y z (List.mem_range.mp hw) (List.mem_range.mp hx) (List.mem_range.mp hy) (List.mem_range.mp hz)
  rw [hdet_eq]
  have hB_lt : ∀ t ∈ all5, bucket5 t.1 t.2.1 t.2.2.1 t.2.2.2 < 6 := fun t _ => bucket5_lt _ _ _ _
  rw [listSum_bucket_decomp all5 (fun t => bucket5 t.1 t.2.1 t.2.2.1 t.2.2.2) val 6 hB_lt]
  have hfilter_len : ∀ k, (all5.filter (fun t => bucket5 t.1 t.2.1 t.2.2.1 t.2.2.2 == k)).length =
      countBucket5 k := by
    intro k
    have hm : ((List.range 5).flatMap fun w => (List.range 5).flatMap fun x =>
        (List.range 5).flatMap fun y => (List.range 5).map fun z => bucket5 w x y z) =
        all5.map (fun t => bucket5 t.1 t.2.1 t.2.2.1 t.2.2.2) := by
      simp [all5, List.map_flatMap, List.map_map, Function.comp_def]
    have h1 : (((List.range 5).flatMap fun w => (List.range 5).flatMap fun x =>
        (List.range 5).flatMap fun y => (List.range 5).map fun z => bucket5 w x y z).filter (· == k)).length =
        (all5.filter (fun t => bucket5 t.1 t.2.1 t.2.2.1 t.2.2.2 == k)).length := by
      rw [hm, List.filter_map, List.length_map]; rfl
    rw [← h1]
    simp only [filter_flatMap_length, countBucket5]
  simp only [sumRange, hfilter_len]
  have hc := bucket5_counts
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  simp only [val, f, pt, cop4Count5]
  have hcast : ∀ (b : Bool), ((if b then (1 : Nat) else 0 : Nat) : Int) = if b then (1 : Int) else 0 := by
    intro b; cases b <;> rfl
  repeat rw [Int.natCast_add]
  rw [hcast, hcast, hcast, hcast, hcast]
  omega

private theorem detSum4_eq_6 (a b c d e f0 : Nat) :
    detSum4 [a, b, c, d, e, f0] = 936 + 24 * (cop4Count6 a b c d e f0 : Int) := by
  let pt : Nat → Nat := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f0
  let f (i j k l : Nat) : Int := if det3Zero (pt i) (pt j) (pt k) (pt l) then 1 else 0
  have hf12 : ∀ p q r s, f p q r s = f q p r s := fun p q r s => by
    dsimp only [f]; rw [(det3Zero_symm_all (pt p) (pt q) (pt r) (pt s)).2.2.1]
  have hf23 : ∀ p q r s, f p q r s = f p r q s := fun p q r s => by
    dsimp only [f]; rw [(det3Zero_symm_all (pt p) (pt q) (pt r) (pt s)).2.1]
  have hf34 : ∀ p q r s, f p q r s = f p q s r := fun p q r s => by
    dsimp only [f]; rw [(det3Zero_symm_all (pt p) (pt q) (pt r) (pt s)).1]
  have hfrep : ∀ p q r, f p p q r = 1 := fun p q r => by
    dsimp only [f]; rw [(det3Zero_symm_all (pt p) (pt q) (pt r) 0).2.2.2]; rfl
  let val : Nat → Int := fun k => match k with
    | 0 => f 0 1 2 3  | 1 => f 0 1 2 4  | 2 => f 0 1 2 5
    | 3 => f 0 1 3 4  | 4 => f 0 1 3 5  | 5 => f 0 1 4 5
    | 6 => f 0 2 3 4  | 7 => f 0 2 3 5  | 8 => f 0 2 4 5
    | 9 => f 0 3 4 5  | 10 => f 1 2 3 4 | 11 => f 1 2 3 5
    | 12 => f 1 2 4 5 | 13 => f 1 3 4 5 | 14 => f 2 3 4 5 | _ => 1
  have hf_eq : ∀ w x y z, w < 6 → x < 6 → y < 6 → z < 6 → f w x y z = val (bucket6 w x y z) := by
    intro w x y z hw hx hy hz
    rw [sym4_eq_sort4_clean f hf12 hf23 hf34 w x y z]
    have hv := bucket6_valid
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hv
      w (List.mem_range.mpr hw)) x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)) z (List.mem_range.mpr hz)
    dsimp only at h1 ⊢
    generalize ht : sort4 w x y z = t at h1 ⊢
    rcases t with ⟨p, q, r, s⟩
    generalize hb : bucket6 w x y z = b at h1 ⊢
    match b with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp at h1; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | 15 =>
      simp at h1
      dsimp only [val]
      rcases h1 with (rfl | rfl) | rfl
      · exact hfrep p r s
      · rw [hf12 p q q s, hf23 q p q s, hf12 q q p s]; exact hfrep q p s
      · rw [hf23 p q r r, hf12 p r q r, hf34 r p q r, hf23 r p r q, hf12 r r p q]; exact hfrep r p q
    | _ + 16 =>
      have := bucket6_lt w x y z; omega
  let all6 := (List.range 6).flatMap fun w => (List.range 6).flatMap fun x =>
              (List.range 6).flatMap fun y => (List.range 6).map fun z => (w, x, y, z)
  have hdet_eq : detSum4 [a, b, c, d, e, f0] = listSum (all6.map fun t => val (bucket6 t.1 t.2.1 t.2.2.1 t.2.2.2)) := by
    have hL : [a, b, c, d, e, f0] = (List.range 6).map pt := rfl
    unfold detSum4
    rw [hL]
    simp only [List.map_map, all6, listSum_flatMap]
    apply listSum_map_congr; intro w hw
    apply listSum_map_congr; intro x hx
    apply listSum_map_congr; intro y hy
    apply listSum_map_congr; intro z hz
    exact hf_eq w x y z (List.mem_range.mp hw) (List.mem_range.mp hx) (List.mem_range.mp hy) (List.mem_range.mp hz)
  rw [hdet_eq]
  have hB_lt : ∀ t ∈ all6, bucket6 t.1 t.2.1 t.2.2.1 t.2.2.2 < 16 := fun t _ => bucket6_lt _ _ _ _
  rw [listSum_bucket_decomp all6 (fun t => bucket6 t.1 t.2.1 t.2.2.1 t.2.2.2) val 16 hB_lt]
  have hfilter_len : ∀ k, (all6.filter (fun t => bucket6 t.1 t.2.1 t.2.2.1 t.2.2.2 == k)).length =
      countBucket6 k := by
    intro k
    have hm : ((List.range 6).flatMap fun w => (List.range 6).flatMap fun x =>
        (List.range 6).flatMap fun y => (List.range 6).map fun z => bucket6 w x y z) =
        all6.map (fun t => bucket6 t.1 t.2.1 t.2.2.1 t.2.2.2) := by
      simp [all6, List.map_flatMap, List.map_map, Function.comp_def]
    have h1 : (((List.range 6).flatMap fun w => (List.range 6).flatMap fun x =>
        (List.range 6).flatMap fun y => (List.range 6).map fun z => bucket6 w x y z).filter (· == k)).length =
        (all6.filter (fun t => bucket6 t.1 t.2.1 t.2.2.1 t.2.2.2 == k)).length := by
      rw [hm, List.filter_map, List.length_map]; rfl
    rw [← h1]
    simp only [filter_flatMap_length, countBucket6]
  simp only [sumRange, hfilter_len]
  have hc := bucket6_counts
  have h24 : ∀ k, k < 15 → countBucket6 k = 24 := fun k hk =>
    beq_iff_eq.mp (List.all_eq_true.mp hc.1 k (List.mem_range.mpr hk))
  rw [h24 0 (by decide), h24 1 (by decide), h24 2 (by decide), h24 3 (by decide), h24 4 (by decide),
      h24 5 (by decide), h24 6 (by decide), h24 7 (by decide), h24 8 (by decide), h24 9 (by decide),
      h24 10 (by decide), h24 11 (by decide), h24 12 (by decide), h24 13 (by decide), h24 14 (by decide),
      hc.2]
  simp only [val, f, pt, cop4Count6]
  have hcast : ∀ (b : Bool), ((if b then (1 : Nat) else 0 : Nat) : Int) = if b then (1 : Int) else 0 := by
    intro b; cases b <;> rfl
  repeat rw [Int.natCast_add]
  repeat rw [hcast]
  omega

/-- Ordered secant-concurrency count at target `t < 27` for a list `S`. -/
def secantCount (S : List Nat) (t : Nat) : Int :=
  listSum (S.map (fun x => listSum (S.map (fun y => if x ≠ y ∧ third3 x y = t then (1 : Int) else 0))))

private def pairsThird : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (third3 x) ++ pairsThird xs

private theorem third3_comm_aux (x y : Nat) : third3 x y = third3 y x := by
  unfold third3
  have h : ∀ u v : Nat, 6 - u - v = 6 - v - u := fun _ _ => by omega
  rw [h (x % 3) (y % 3), h ((x / 3) % 3) ((y / 3) % 3), h ((x / 9) % 3) ((y / 9) % 3)]

private theorem secantCount_eq_two_pairs (S : List Nat) (t : Nat) (hst : IsSortedStrict S) :
    secantCount S t = 2 * (((pairsThird S).filter (fun u => u == t)).length : Int) := by
  have hsum_eq_filter : ∀ (L : List Nat) (g : Nat → Nat),
      listSum (L.map (fun y => if g y = t then (1 : Int) else 0)) =
      (((L.map g).filter (fun u => u == t)).length : Int) := by
    intro L g
    induction L with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, listSum, List.filter_cons, ih]
      by_cases h : g y = t
      · rw [ite_eq_left h, ite_eq_left (beq_iff_eq.mpr h), List.length_cons, Int.natCast_add]; omega
      · rw [ite_eq_right h, ite_eq_right (by simp [beq_false_of_ne h]), Int.zero_add]
  have hlt_mem : ∀ (x : Nat) (xs : List Nat), IsSortedStrict (x :: xs) → ∀ y ∈ xs, x < y := by
    intro x xs
    induction xs with
    | nil => intro _ _ hy; simp at hy
    | cons z zs ihz =>
      intro hxz y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxz.1
      · exact ihz (by cases zs with | nil => trivial | cons w ws => exact ⟨Nat.lt_trans hxz.1 hxz.2.1, hxz.2.2⟩) y hy'
  induction S with
  | nil => rfl
  | cons x xs ih =>
    have hxs : IsSortedStrict xs := by cases xs with | nil => trivial | cons _ _ => exact hst.2
    have hlt := hlt_mem x xs hst
    unfold secantCount
    simp only [List.map_cons, listSum, pairsThird, List.filter_append, List.length_append, Int.natCast_add]
    have hself : (if x ≠ x ∧ third3 x x = t then (1 : Int) else 0) = 0 := by simp
    have hrow : listSum (xs.map (fun y => if x ≠ y ∧ third3 x y = t then (1 : Int) else 0)) =
        (((xs.map (third3 x)).filter (fun u => u == t)).length : Int) := by
      rw [listSum_map_congr (g := fun y => if third3 x y = t then (1 : Int) else 0)
        (fun y hy => by have := hlt y hy; simp [show x ≠ y by omega]), hsum_eq_filter]
    have hrest : listSum (xs.map (fun y =>
          (if y ≠ x ∧ third3 y x = t then (1 : Int) else 0) +
          listSum (xs.map (fun z => if y ≠ z ∧ third3 y z = t then (1 : Int) else 0)))) =
        (((xs.map (third3 x)).filter (fun u => u == t)).length : Int) + secantCount xs t := by
      rw [listSum_map_add]
      congr 1
      rw [listSum_map_congr (g := fun y => if third3 x y = t then (1 : Int) else 0) (fun y hy => by
        have := hlt y hy
        rw [third3_comm_aux y x]
        simp [show y ≠ x by omega]), hsum_eq_filter]
    rw [hself, Int.zero_add, hrow, hrest, ih hxs]
    omega

private theorem hasTripleConc6_iff_secant (a b c d e f : Nat)
    (hst : IsSortedStrict [a, b, c, d, e, f]) :
    hasTripleConc6 a b c d e f = true ↔ ∃ t, t < 27 ∧ secantCount [a, b, c, d, e, f] t = 6 := by
  let ts : List Nat := [third3 a b, third3 a c, third3 a d, third3 a e, third3 a f,
                        third3 b c, third3 b d, third3 b e, third3 b f,
                        third3 c d, third3 c e, third3 c f,
                        third3 d e, third3 d f, third3 e f]
  have hcnt : ∀ t : Nat, secantCount [a, b, c, d, e, f] t = 2 * ((ts.filter (fun u => u == t)).length : Int) :=
    fun t => secantCount_eq_two_pairs [a, b, c, d, e, f] t hst
  unfold hasTripleConc6
  change ts.any (fun t => (ts.filter (fun u => u == t)).length == 3) = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h3⟩
    have ht27 : t < 27 := by
      have hth : ∀ x y, third3 x y < 27 := fun x y => by unfold third3; omega
      simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hth _ _
    refine ⟨t, ht27, ?_⟩
    rw [hcnt t, beq_iff_eq.mp h3]; rfl
  · rintro ⟨t, _, h6⟩
    rw [hcnt t] at h6
    have hlen3 : (ts.filter (fun u => u == t)).length = 3 := by omega
    have hmem : t ∈ ts := by
      apply Classical.byContradiction; intro hnm
      have hempty : ts.filter (fun u => u == t) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro u hu
        have hne : u ≠ t := fun h => hnm (h ▸ hu)
        simp [beq_false_of_ne hne]
      rw [hempty] at hlen3; simp at hlen3
    exact ⟨t, hmem, beq_iff_eq.mpr hlen3⟩

/-- `sortDedup L` is always strictly sorted. -/
theorem sortDedup_strict (L : List Nat) : IsSortedStrict (sortDedup L) := by
  have hins : ∀ x S, IsSortedStrict S → IsSortedStrict (insS x S) := by
    intro x S
    induction S with
    | nil => intro _; trivial
    | cons y ys ih =>
      intro hst
      unfold insS
      by_cases hxy : x < y
      · rw [ite_eq_left hxy]; exact ⟨hxy, hst⟩
      · rw [ite_eq_right hxy]
        by_cases heq : (x == y) = true
        · rw [ite_eq_left heq]; exact hst
        · rw [ite_eq_right heq]
          have hgt : y < x := by
            have : x ≠ y := fun h => heq (beq_iff_eq.mpr h); omega
          cases ys with
          | nil => exact ⟨hgt, trivial⟩
          | cons z zs =>
            simp only [IsSortedStrict] at hst
            have hrec := ih hst.2
            unfold insS at hrec ⊢
            by_cases hxz : x < z
            · rw [ite_eq_left hxz] at hrec ⊢
              exact ⟨hgt, hrec⟩
            · rw [ite_eq_right hxz] at hrec ⊢
              by_cases hxez : (x == z) = true
              · rw [ite_eq_left hxez] at hrec ⊢
                exact ⟨hst.1, hrec⟩
              · rw [ite_eq_right hxez] at hrec ⊢
                exact ⟨hst.1, hrec⟩
  induction L with
  | nil => trivial
  | cons x xs ih => exact hins x (sortDedup xs) ih

/-- Cardinality of `sortDedup (S.map g)` equals `S.length` when `g` is injective on `S`. -/
private theorem sortDedup_map_length {S : List Nat} {g gInv : Nat → Nat}
    (hS : IsSortedStrict S)
    (hL : ∀ x ∈ S, gInv (g x) = x) :
    (sortDedup (S.map g)).length = S.length := by
  have hcount : ∀ L : List Nat, (L.length : Int) = listSum (L.map (fun _ => (1 : Int))) := by
    intro L
    induction L with
    | nil => rfl
    | cons _ xs ih => simp only [List.length_cons, List.map_cons, listSum, ← ih]; omega
  have hB := sortDedup_strict (S.map g)
  have hAB : ∀ x ∈ S, g x ∈ sortDedup (S.map g) := fun x hx =>
    mem_sortDedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hBA : ∀ y ∈ sortDedup (S.map g), gInv y ∈ S := by
    intro y hy
    rcases List.mem_map.mp (mem_sortDedup.mp hy) with ⟨x, hx, rfl⟩
    rw [hL x hx]; exact hx
  have hR : ∀ y ∈ sortDedup (S.map g), g (gInv y) = y := by
    intro y hy
    rcases List.mem_map.mp (mem_sortDedup.mp hy) with ⟨x, hx, rfl⟩
    rw [hL x hx]
  have heq := listSum_strict_eq_of_bij g gInv hS hB hAB hBA hL hR (fun _ => 1)
  have hl1 := hcount S
  have hl2 := hcount (sortDedup (S.map g))
  omega

private theorem third3_digits (x y : Nat) :
    third3 x y % 3 = (6 - x % 3 - y % 3) % 3 ∧
    (third3 x y / 3) % 3 = (6 - (x / 3) % 3 - (y / 3) % 3) % 3 ∧
    (third3 x y / 9) % 3 = (6 - (x / 9) % 3 - (y / 9) % 3) % 3 := by
  unfold third3
  exact digit3_pack _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem third3_ne_left {a b : Nat} (ha : a < 27) (hb : b < 27) (hab : a ≠ b) :
    third3 a b ≠ a := by
  intro heq
  have hd := third3_digits a b
  have h1 : ∀ u v : Nat, (6 - u % 3 - v % 3) % 3 = u % 3 → u % 3 = v % 3 := fun _ _ h => by omega
  have d0 := h1 a b (by rw [← hd.1, heq])
  have d1 := h1 (a / 3) (b / 3) (by rw [← hd.2.1, heq])
  have d2 := h1 (a / 9) (b / 9) (by rw [← hd.2.2, heq])
  exact hab (eq_of_digits3 ha hb d0 d1 d2)

private theorem third3_inv_left {x y : Nat} (hy : y < 27) : third3 x (third3 x y) = y := by
  have h1 : ∀ u v : Nat, (6 - u % 3 - (6 - u % 3 - v % 3) % 3) % 3 = v % 3 := fun _ _ => by omega
  have d1 := third3_digits x y
  have d2 := third3_digits x (third3 x y)
  have hlt : third3 x (third3 x y) < 27 := by
    unfold third3
    have a0 := Nat.mod_lt (6 - x % 3 - third3 x y % 3) (by decide : 0 < 3)
    have a1 := Nat.mod_lt (6 - (x / 3) % 3 - (third3 x y / 3) % 3) (by decide : 0 < 3)
    have a2 := Nat.mod_lt (6 - (x / 9) % 3 - (third3 x y / 9) % 3) (by decide : 0 < 3)
    omega
  exact eq_of_digits3 hlt hy
    (by rw [d2.1, d1.1, h1])
    (by rw [d2.2.1, d1.2.1, h1])
    (by rw [d2.2.2, d1.2.2, h1])

private theorem hasLine3_iff_exists_distinct {S : List Nat} (hst : IsSortedStrict S) (h27 : ∀ x ∈ S, x < 27) :
    hasLine3 S = true ↔ ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ third3 a b ∈ S := by
  constructor
  · intro h
    rcases hasLine3_exists_pair h hst with ⟨a, b, hab, ha, hb, hc⟩
    exact ⟨a, b, ha, hb, by omega, hc⟩
  · rintro ⟨a, b, ha, hb, hab, hc⟩
    have ha27 := h27 a ha; have hb27 := h27 b hb
    have hca : third3 a b ≠ a := third3_ne_left ha27 hb27 hab
    have hcb : third3 a b ≠ b := by rw [third3_comm_aux]; exact third3_ne_left hb27 ha27 hab.symm
    have hrot : third3 b a = third3 a b ∧ third3 a (third3 a b) = b ∧ third3 (third3 a b) a = b ∧
        third3 b (third3 a b) = a ∧ third3 (third3 a b) b = a := by
      refine ⟨third3_comm_aux b a, third3_inv_left hb27, ?_, ?_, ?_⟩
      · rw [third3_comm_aux]; exact third3_inv_left hb27
      · rw [third3_comm_aux a b]; exact third3_inv_left ha27
      · rw [third3_comm_aux, third3_comm_aux a b]; exact third3_inv_left ha27
    have hmem_order : ∀ p q r, p < q → q < r → p ∈ S → q ∈ S → r ∈ S → third3 p q = r → hasLine3 S = true := by
      intro p q r hpq hqr hp hq hr hlin
      clear a b ha hb hab hc ha27 hb27 hca hcb hrot h27
      induction S with
      | nil => simp at hp
      | cons x xs ih =>
        have hlt : ∀ y ∈ xs, x < y := by
          clear ih hp hq hr
          induction xs with
          | nil => intro _ hy; simp at hy
          | cons z zs ihz =>
            intro y hy; simp only [IsSortedStrict] at hst
            rcases List.mem_cons.mp hy with rfl | hyz
            · exact hst.1
            · exact ihz (by
                cases zs with
                | nil => trivial
                | cons w ws => exact ⟨Nat.lt_trans hst.1 hst.2.1, hst.2.2⟩) y hyz
        have hst' : IsSortedStrict xs := by
          cases xs with | nil => trivial | cons _ _ => exact hst.2
        unfold hasLine3
        rcases List.mem_cons.mp hp with rfl | hpxs
        · have hqxs : q ∈ xs := by rcases List.mem_cons.mp hq with rfl | h; omega; exact h
          have hrxs : r ∈ xs := by rcases List.mem_cons.mp hr with rfl | h; omega; exact h
          have hgo : ∀ ys : List Nat, IsSortedStrict ys → q ∈ ys → r ∈ ys → hasLine3.go2 p ys = true := by
            intro ys
            induction ys with
            | nil => intro _ hq'; simp at hq'
            | cons y ys' ihy =>
              intro hsty hqy hry
              have hlt' : ∀ z ∈ ys', y < z := by
                clear ihy hqy hry
                induction ys' with
                | nil => intro _ hz; simp at hz
                | cons w ws ihw =>
                  intro z hz; simp only [IsSortedStrict] at hsty
                  rcases List.mem_cons.mp hz with rfl | hzw
                  · exact hsty.1
                  · exact ihw (by
                      cases ws with | nil => trivial | cons _ _ => exact ⟨Nat.lt_trans hsty.1 hsty.2.1, hsty.2.2⟩) z hzw
              have hsty' : IsSortedStrict ys' := by
                cases ys' with | nil => trivial | cons _ _ => exact hsty.2
              unfold hasLine3.go2
              rcases List.mem_cons.mp hqy with rfl | hqy'
              · have hrys' : r ∈ ys' := by rcases List.mem_cons.mp hry with rfl | h; omega; exact h
                rw [Bool.or_eq_true]; left
                exact List.any_eq_true.mpr ⟨r, hrys', beq_iff_eq.mpr hlin⟩
              · have hrys' : r ∈ ys' := by
                  rcases List.mem_cons.mp hry with rfl | h
                  · have := hlt' q hqy'; omega
                  · exact h
                rw [Bool.or_eq_true]; right; exact ihy hsty' hqy' hrys'
          rw [hgo xs hst' hqxs hrxs]; rfl
        · have hqxs : q ∈ xs := by
            rcases List.mem_cons.mp hq with rfl | h
            · have := hlt p hpxs; omega
            · exact h
          have hrxs : r ∈ xs := by
            rcases List.mem_cons.mp hr with rfl | h
            · have := hlt p hpxs; omega
            · exact h
          rw [ih hst' hpxs hqxs hrxs, Bool.or_true]
    let c := third3 a b
    by_cases h1 : a < b
    · by_cases h2 : b < c
      · exact hmem_order a b c h1 h2 ha hb hc rfl
      · by_cases h3' : a < c
        · exact hmem_order a c b h3' (by omega) ha hc hb hrot.2.1
        · exact hmem_order c a b (by omega) h1 hc ha hb hrot.2.2.1
    · by_cases h2 : a < c
      · exact hmem_order b a c (by omega) h2 hb ha hc hrot.1
      · by_cases h3' : b < c
        · exact hmem_order b c a h3' (by omega) hb hc ha hrot.2.2.2.1
        · exact hmem_order c b a (by omega) (by omega) hc hb ha hrot.2.2.2.2

private def bucket4 (w x y z : Nat) : Nat :=
  if sort4 w x y z == (0, 1, 2, 3) then 0 else 1

private def countBucket4 (k : Nat) : Nat :=
  natSum ((List.range 4).map fun w =>
    natSum ((List.range 4).map fun x =>
      natSum ((List.range 4).map fun y =>
        (((List.range 4).map fun z => bucket4 w x y z).filter (· == k)).length)))

private theorem bucket4_counts : countBucket4 0 = 24 ∧ countBucket4 1 = 232 := by decide

private theorem bucket4_valid :
    (List.range 4).all (fun w => (List.range 4).all (fun x =>
      (List.range 4).all (fun y => (List.range 4).all (fun z =>
        let (u1, u2, u3, u4) := sort4 w x y z
        if bucket4 w x y z == 0 then (u1, u2, u3, u4) == (0, 1, 2, 3)
        else u1 == u2 || u2 == u3 || u3 == u4)))) = true := by decide

private theorem third3_lt_27 (x y : Nat) : third3 x y < 27 := by unfold third3; omega

/-- **`capOrb10` is `AGL(3, 3)`-invariant** on every strictly sorted subset `S ⊆ [0..26]` of size `1..6`! -/
theorem capOrb10_applyAGL3 {p0 v1 v2 v3 : Nat} (hp : p0 < 27) (hind : isLinIndep3F3 v1 v2 v3 = true)
    {S : List Nat} (hst : IsSortedStrict S) (h27 : ∀ x ∈ S, x < 27) :
    capOrb10 (sortDedup (S.map (applyAGL3 p0 v1 v2 v3))) = capOrb10 S := by
  let g := applyAGL3 p0 v1 v2 v3
  let inv := invAGL3 p0 v1 v2 v3
  let gInv := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2
  have hinv := invAGL3_left_right hp hind
  have hv1 : v1 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.1
  have hv2 : v2 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.2
  have hv3 : v3 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.2
  let S' := sortDedup (S.map g)
  have hst' : IsSortedStrict S' := sortDedup_strict _
  have h27' : ∀ y ∈ S', y < 27 := fun y hy => by
    rcases List.mem_map.mp (mem_sortDedup.mp hy) with ⟨x, _, rfl⟩; exact applyAGL3_lt
  have hlen : S'.length = S.length := sortDedup_map_length hst (fun x hx => hinv.2.2.2.2.2.1 x (h27 x hx))
  have hAB : ∀ x ∈ S, g x ∈ S' := fun x hx => mem_sortDedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hBA : ∀ y ∈ S', gInv y ∈ S := fun y hy => by
    rcases List.mem_map.mp (mem_sortDedup.mp hy) with ⟨x, hx, rfl⟩
    dsimp only [gInv, g]; rw [hinv.2.2.2.2.2.1 x (h27 x hx)]; exact hx
  have hL : ∀ x ∈ S, gInv (g x) = x := fun x hx => hinv.2.2.2.2.2.1 x (h27 x hx)
  have hR : ∀ y ∈ S', g (gInv y) = y := fun y hy => hinv.2.2.2.2.2.2 y (h27' y hy)
  have hline : hasLine3 S' = hasLine3 S := by
    apply Bool.eq_iff_iff.mpr
    rw [hasLine3_iff_exists_distinct hst' h27', hasLine3_iff_exists_distinct hst h27]
    constructor
    · rintro ⟨a', b', ha', hb', hab', hc'⟩
      refine ⟨gInv a', gInv b', hBA a' ha', hBA b' hb', ?_, ?_⟩
      · intro heq; apply hab'; rw [← hR a' ha', ← hR b' hb', heq]
      · have hth := applyAGL3_third3 hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.1 (x := a') (y := b')
        dsimp only [gInv]; rw [← hth]; exact hBA _ hc'
    · rintro ⟨a, b, ha, hb, hab, hc⟩
      refine ⟨g a, g b, hAB a ha, hAB b hb, ?_, ?_⟩
      · intro heq; apply hab; rw [← hL a ha, ← hL b hb, heq]
      · have hth := applyAGL3_third3 hp hv1 hv2 hv3 (x := a) (y := b)
        dsimp only [g]; rw [← hth]; exact hAB _ hc
  have hdet4 : detSum4 S' = detSum4 S := by
    unfold detSum4
    symm
    have h4 : ∀ w x y, w ∈ S → x ∈ S → y ∈ S →
        listSum (S.map fun z => if det3Zero w x y z then (1 : Int) else 0) =
        listSum (S'.map fun z' => if det3Zero (g w) (g x) (g y) z' then (1 : Int) else 0) := by
      intro w x y hw hx hy
      rw [← listSum_strict_eq_of_bij g gInv hst hst' hAB hBA hL hR]
      apply listSum_map_congr; intro z hz
      rw [det3Zero_applyAGL3 hp hind (h27 w hw) (h27 x hx) (h27 y hy) (h27 z hz)]
    have h3 : ∀ w x, w ∈ S → x ∈ S →
        listSum (S.map fun y => listSum (S.map fun z => if det3Zero w x y z then (1 : Int) else 0)) =
        listSum (S'.map fun y' => listSum (S'.map fun z' => if det3Zero (g w) (g x) y' z' then (1 : Int) else 0)) := by
      intro w x hw hx
      rw [← listSum_strict_eq_of_bij g gInv hst hst' hAB hBA hL hR]
      apply listSum_map_congr; intro y hy; exact h4 w x y hw hx hy
    have h2 : ∀ w, w ∈ S →
        listSum (S.map fun x => listSum (S.map fun y => listSum (S.map fun z => if det3Zero w x y z then (1 : Int) else 0))) =
        listSum (S'.map fun x' => listSum (S'.map fun y' => listSum (S'.map fun z' => if det3Zero (g w) x' y' z' then (1 : Int) else 0))) := by
      intro w hw
      rw [← listSum_strict_eq_of_bij g gInv hst hst' hAB hBA hL hR]
      apply listSum_map_congr; intro x hx; exact h3 w x hw hx
    rw [← listSum_strict_eq_of_bij g gInv hst hst' hAB hBA hL hR]
    apply listSum_map_congr; intro w hw; exact h2 w hw
  change capOrb10 S' = capOrb10 S
  unfold capOrb10
  rw [hline]
  cases hasLine3 S with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    generalize hS'_eq_var : S' = S'' at hlen hst' h27' hAB hBA hR hdet4 ⊢
    match S, S'', hlen, hst, hst', h27, h27', hdet4 with
    | [], [], _, _, _, _, _, _ => rfl
    | [_], [_], _, _, _, _, _, _ => rfl
    | [_, _], [_, _], _, _, _, _, _, _ => rfl
    | [_, _, _], [_, _, _], _, _, _, _, _, _ => rfl
    | [a, b, c, d], [a', b', c', d'], _, hst4, hst4', h27_4, h27_4', hdet4 =>
      -- Every 4-element set S has det3Zero invariant!
      have ha' := hBA a' (by simp); have hb' := hBA b' (by simp)
      have hc' := hBA c' (by simp); have hd' := hBA d' (by simp)
      have h4_eq : det3Zero a' b' c' d' = det3Zero a b c d := by
        -- Use detSum4 on 4 elements? Even simpler: det3Zero is invariant under gInv and permutations,
        -- and {gInv a', gInv b', gInv c', gInv d'} = {a, b, c, d} as sets of 4 distinct elements!
        -- Wait: detSum4 [a,b,c,d] = 256 - 24*(1 - det3Zero)! Let's just use det3Zero on {a,b,c,d} via hdet4!
        have h4sum : ∀ p q r s : Nat,
            detSum4 [p, q, r, s] = 232 + 24 * (if det3Zero p q r s then (1 : Int) else 0) := by
          intro p q r s
          -- Same 10-line sort4 reduction on [0,1,2,3]!
          let pt : Nat → Nat := fun i => match i with | 0 => p | 1 => q | 2 => r | _ => s
          let f (i j k l : Nat) : Int := if det3Zero (pt i) (pt j) (pt k) (pt l) then 1 else 0
          have hf12 : ∀ u v w t, f u v w t = f v u w t := fun u v w t => by
            dsimp only [f]; rw [(det3Zero_symm_all (pt u) (pt v) (pt w) (pt t)).2.2.1]
          have hf23 : ∀ u v w t, f u v w t = f u w v t := fun u v w t => by
            dsimp only [f]; rw [(det3Zero_symm_all (pt u) (pt v) (pt w) (pt t)).2.1]
          have hf34 : ∀ u v w t, f u v w t = f u v t w := fun u v w t => by
            dsimp only [f]; rw [(det3Zero_symm_all (pt u) (pt v) (pt w) (pt t)).1]
          have hfrep : ∀ u v w, f u u v w = 1 := fun u v w => by
            dsimp only [f]; rw [(det3Zero_symm_all (pt u) (pt v) (pt w) 0).2.2.2]; rfl
          let val : Nat → Int := fun k => if k = 0 then f 0 1 2 3 else 1
          have hfe : ∀ w x y z, w < 4 → x < 4 → y < 4 → z < 4 → f w x y z = val (bucket4 w x y z) := by
            intro w x y z hw hx hy hz
            rw [sym4_eq_sort4_clean f hf12 hf23 hf34 w x y z]
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp bucket4_valid
              w (List.mem_range.mpr hw)) x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)) z (List.mem_range.mpr hz)
            dsimp only at h1 ⊢
            generalize ht : sort4 w x y z = t at h1 ⊢
            rcases t with ⟨u1, u2, u3, u4⟩
            by_cases h0 : bucket4 w x y z = 0
            · rw [h0]; rw [h0] at h1; simp at h1
              rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
            · have h1' : bucket4 w x y z = 1 := by unfold bucket4 at h0 ⊢; split at h0 <;> simp_all
              rw [h1']; rw [h1'] at h1; simp at h1
              dsimp only [val]; simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
              rcases h1 with (rfl | rfl) | rfl
              · exact hfrep u1 u3 u4
              · rw [hf12 u1 u2 u2 u4, hf23 u2 u1 u2 u4, hf12 u2 u2 u1 u4]; exact hfrep u2 u1 u4
              · rw [hf23 u1 u2 u3 u3, hf12 u1 u3 u2 u3, hf34 u3 u1 u2 u3, hf23 u3 u1 u3 u2, hf12 u3 u3 u1 u2]; exact hfrep u3 u1 u2
          let all4 := (List.range 4).flatMap fun w => (List.range 4).flatMap fun x =>
                      (List.range 4).flatMap fun y => (List.range 4).map fun z => (w, x, y, z)
          have hde : detSum4 [p, q, r, s] = listSum (all4.map fun t => val (bucket4 t.1 t.2.1 t.2.2.1 t.2.2.2)) := by
            have hL : [p, q, r, s] = (List.range 4).map pt := rfl
            unfold detSum4; rw [hL]
            simp only [List.map_map, all4, listSum_flatMap]
            apply listSum_map_congr; intro w hw
            apply listSum_map_congr; intro x hx
            apply listSum_map_congr; intro y hy
            apply listSum_map_congr; intro z hz
            exact hfe w x y z (List.mem_range.mp hw) (List.mem_range.mp hx) (List.mem_range.mp hy) (List.mem_range.mp hz)
          rw [hde, listSum_bucket_decomp all4 (fun t => bucket4 t.1 t.2.1 t.2.2.1 t.2.2.2) val 2 (fun _ _ => by unfold bucket4; split <;> omega)]
          have hfl : ∀ k, (all4.filter (fun t => bucket4 t.1 t.2.1 t.2.2.1 t.2.2.2 == k)).length = countBucket4 k := by
            intro k
            have hm : ((List.range 4).flatMap fun w => (List.range 4).flatMap fun x =>
                (List.range 4).flatMap fun y => (List.range 4).map fun z => bucket4 w x y z) =
                all4.map (fun t => bucket4 t.1 t.2.1 t.2.2.1 t.2.2.2) := by
              simp [all4, List.map_flatMap, List.map_map, Function.comp_def]
            have h1 : (((List.range 4).flatMap fun w => (List.range 4).flatMap fun x =>
                (List.range 4).flatMap fun y => (List.range 4).map fun z => bucket4 w x y z).filter (· == k)).length =
                (all4.filter (fun t => bucket4 t.1 t.2.1 t.2.2.1 t.2.2.2 == k)).length := by
              rw [hm, List.filter_map, List.length_map]; rfl
            rw [← h1]
            simp only [filter_flatMap_length, countBucket4]
          simp only [sumRange, hfl]
          rw [bucket4_counts.1, bucket4_counts.2]
          simp only [val, f, pt, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
          omega
        rw [h4sum a' b' c' d', h4sum a b c d] at hdet4
        cases hd1 : det3Zero a' b' c' d' <;> cases hd2 : det3Zero a b c d <;> simp_all
      dsimp only; rw [h4_eq]
    | [a, b, c, d, e], [a', b', c', d', e'], _, _, _, _, _, hdet4 =>
      rw [detSum4_eq_5 a' b' c' d' e', detSum4_eq_5 a b c d e] at hdet4
      have hc5 : cop4Count5 a' b' c' d' e' = cop4Count5 a b c d e := by omega
      dsimp only; rw [hc5]
    | [a, b, c, d, e, f], [a', b', c', d', e', f'], _, hst6, hst6', h27_6, h27_6', hdet4 =>
      rw [detSum4_eq_6 a' b' c' d' e' f', detSum4_eq_6 a b c d e f] at hdet4
      have hc6 : cop4Count6 a' b' c' d' e' f' = cop4Count6 a b c d e f := by omega
      have htc : hasTripleConc6 a' b' c' d' e' f' = hasTripleConc6 a b c d e f := by
        apply Bool.eq_iff_iff.mpr
        rw [hasTripleConc6_iff_secant a' b' c' d' e' f' hst6', hasTripleConc6_iff_secant a b c d e f hst6]
        have hsec : ∀ t, t < 27 → secantCount [a', b', c', d', e', f'] (g t) = secantCount [a, b, c, d, e, f] t := by
          intro t _
          unfold secantCount
          symm
          rw [← listSum_strict_eq_of_bij g gInv hst6 hst6' hAB hBA hL hR]
          apply listSum_map_congr; intro x hx
          rw [← listSum_strict_eq_of_bij g gInv hst6 hst6' hAB hBA hL hR]
          apply listSum_map_congr; intro y hy
          have hth := applyAGL3_third3 hp hv1 hv2 hv3 (x := x) (y := y)
          have hinj : ∀ u v, u < 27 → v < 27 → (g u = g v ↔ u = v) := by
            intro u v hu hv
            constructor
            · intro h; have h1 := congrArg gInv h; dsimp only [gInv, g] at h1; rw [hinv.2.2.2.2.2.1 u hu, hinv.2.2.2.2.2.1 v hv] at h1; exact h1
            · intro h; rw [h]
          have h1 : (g x ≠ g y ∧ third3 (g x) (g y) = g t) ↔ (x ≠ y ∧ third3 x y = t) := by
            have hth' : g (third3 x y) = third3 (g x) (g y) := hth
            rw [ne_eq, ne_eq, ← hth', hinj x y (h27_6 x hx) (h27_6 y hy), hinj (third3 x y) t (third3_lt_27 x y) (by assumption)]
          by_cases hc' : x ≠ y ∧ third3 x y = t
          · rw [ite_eq_left hc', ite_eq_left (h1.mpr hc')]
          · rw [ite_eq_right hc', ite_eq_right (fun h => hc' (h1.mp h))]
        constructor
        · rintro ⟨t', ht', h6⟩
          refine ⟨gInv t', applyAGL3_lt, ?_⟩
          rw [← hsec (gInv t') applyAGL3_lt, show g (gInv t') = t' from hinv.2.2.2.2.2.2 t' ht']; exact h6
        · rintro ⟨t, ht, h6⟩
          refine ⟨g t, applyAGL3_lt, ?_⟩
          rw [hsec t ht]; exact h6
      dsimp only; rw [hc6, htc]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, _, _, _, _, _ => rfl

/-- Dot product of a `Vec10` with the 10 canonical orbit values `k ↦ val k`. -/
def dot10 (v : Vec10) (val : Nat → Int) : Int :=
  v.c0 * val 0 + v.c1 * val 1 + v.c2 * val 2 + v.c3 * val 3 + v.c4 * val 4 +
  v.c5 * val 5 + v.c6 * val 6 + v.c7 * val 7 + v.c8 * val 8 + v.c9 * val 9

theorem dot10_zero (val : Nat → Int) : dot10 Vec10.zero val = 0 := by
  simp [dot10, Vec10.zero]

theorem dot10_add (u v : Vec10) (val : Nat → Int) :
    dot10 (Vec10.add u v) val = dot10 u val + dot10 v val := by
  unfold dot10 Vec10.add; simp only [Int.add_mul]; omega

theorem dot10_scale (s : Int) (u : Vec10) (val : Nat → Int) :
    dot10 (Vec10.scale s u) val = s * dot10 u val := by
  unfold dot10 Vec10.scale; simp only [Int.mul_add, Int.mul_assoc]

theorem dot10_unit (k : Nat) (val : Nat → Int) :
    dot10 (Vec10.unit k) val = if k < 10 then val k else 0 := by
  match k with
  | 0 => simp [dot10, Vec10.unit]
  | 1 => simp [dot10, Vec10.unit]
  | 2 => simp [dot10, Vec10.unit]
  | 3 => simp [dot10, Vec10.unit]
  | 4 => simp [dot10, Vec10.unit]
  | 5 => simp [dot10, Vec10.unit]
  | 6 => simp [dot10, Vec10.unit]
  | 7 => simp [dot10, Vec10.unit]
  | 8 => simp [dot10, Vec10.unit]
  | 9 => simp [dot10, Vec10.unit]
  | k' + 10 => simp only [dot10, Vec10.unit, Vec10.zero, show ¬(k' + 10 < 10) by omega, ite_false]; omega

theorem dot10_sumVec10 (m : Nat) (f : Nat → Vec10) (val : Nat → Int) :
    dot10 (sumVec10 m f) val = sumRange m (fun i => dot10 (f i) val) := by
  induction m with
  | zero => simp [sumVec10, dot10_zero, sumRange]
  | succ k ih => rw [sumVec10, dot10_add, ih, sumRange_succ]

/-- **Complete 10-Orbit Reduction of `μBar`:** for EVERY nonempty strictly sorted `S ⊆ [0..26]`
    of size `1..6`, `μBar n μ S = dot10 (Vec10.unit (capOrb10 S)) (fun k => μBar n μ (canonRep10 k))`! -/
theorem μBar_eq_orbitVal {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    (S : List Nat) (hge : 1 ≤ S.length) (hle : S.length ≤ 6)
    (hst : IsSortedStrict S) (h27 : ∀ x ∈ S, x < 27) :
    μBar n μ S = dot10 (Vec10.unit (capOrb10 S)) (fun k => μBar n μ (canonRep10 k)) := by
  by_cases hlin : hasLine3 S = true
  · have hzero := μBar_line_zero h S hle hst h27 hlin
    have h99 : capOrb10 S = 99 := by unfold capOrb10; rw [hlin]; rfl
    rw [hzero, h99, dot10_unit]; rfl
  · have hlinF : hasLine3 S = false := Bool.eq_false_iff.mpr hlin
    have hmap_eq : ∀ p0 v1 v2 v3 {S0 : List Nat} (T : List Nat), p0 < 27 → isLinIndep3F3 v1 v2 v3 = true →
        sortDedup (T.map (applyAGL3 p0 v1 v2 v3)) = S0 →
        μBar n μ S0 = μBar n μ T := by
      intro p0 v1 v2 v3 S0 T hp hind heq
      rw [← heq, ← μBar_canon h, μBar_agl3_inv p0 v1 v2 v3 hp hind T]
    have hcoplanar_lt9 : ∀ d', d' < 27 → det3Zero 0 1 3 d' = true → d' < 9 := by
      have hall : (List.range 27).all (fun d' => !det3Zero 0 1 3 d' || decide (d' < 9)) = true := by decide
      intro d' hd' hdz
      have h1 := List.all_eq_true.mp hall d' (List.mem_range.mpr hd')
      simp [hdz] at h1; exact h1
    match S, hge, hle, hst, h27, hlinF with
    | [], hge, _, _, _, _ => simp at hge
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, hle, _, _, _ => simp at hle
    | [a], _, _, _, h27, hlinF =>
      have hcap : capOrb10 [a] = 0 := by unfold capOrb10; rw [hlinF]; rfl
      rw [hcap, dot10_unit]; simp only [show (0 : Nat) < 10 by decide, ite_true, canonRep10]
      apply hmap_eq a 1 3 9 [0] (h27 a (by simp)) (by decide)
      have h0 := (applyAGL3_basis (v1 := 1) (v2 := 3) (v3 := 9) (h27 a (by simp)) (by decide) (by decide) (by decide)).1
      simp [h0, sortDedup, insS]
    | [a, b], _, _, hst, h27, hlinF =>
      have hcap : capOrb10 [a, b] = 1 := by unfold capOrb10; rw [hlinF]; rfl
      rw [hcap, dot10_unit]; simp only [show (1 : Nat) < 10 by decide, ite_true, canonRep10]
      have ha : a < 27 := h27 a (by simp)
      have hb : b < 27 := h27 b (by simp)
      have hab : a < b := hst.1
      have hcb := completeBasis1_of_pair_thm ha hb hab
      apply hmap_eq a (sub3 b a) (completeBasis1 (sub3 b a)).1 (completeBasis1 (sub3 b a)).2 [0, 1] ha hcb.1
      simp only [List.map_cons, List.map_nil, hcb.2.1, hcb.2.2]
      exact sortDedup_of_strict hst
    | [a, b, c], _, _, hst, h27, hlinF =>
      have hcap : capOrb10 [a, b, c] = 2 := by unfold capOrb10; rw [hlinF]; rfl
      rw [hcap, dot10_unit]; simp only [show (2 : Nat) < 10 by decide, ite_true, canonRep10]
      have ha : a < 27 := h27 a (by simp)
      have hb : b < 27 := h27 b (by simp)
      have hc : c < 27 := h27 c (by simp)
      have hab : a < b := hst.1; have hbc : b < c := hst.2.1
      have hnl : isLine3 a b c = false := by
        unfold hasLine3 hasLine3.go2 at hlinF; simp at hlinF; exact hlinF.1.1
      have hcb := completeBasis2_of_noncollinear ha hb hc hab hbc hnl
      apply hmap_eq a (sub3 b a) (sub3 c a) (completeBasis2 (sub3 b a) (sub3 c a)) [0, 1, 3] ha hcb.1
      simp only [List.map_cons, List.map_nil, hcb.2.1, hcb.2.2.1, hcb.2.2.2]
      exact sortDedup_of_strict hst
    | [a, b, c, d], _, _, hst, h27, hlinF =>
      have ha : a < 27 := h27 a (by simp); have hb : b < 27 := h27 b (by simp)
      have hc : c < 27 := h27 c (by simp); have hd : d < 27 := h27 d (by simp)
      have hab : a < b := hst.1; have hbc : b < c := hst.2.1; have hcd : c < d := hst.2.2.1
      cases hdz : det3Zero a b c d with
      | false =>
        have hcap : capOrb10 [a, b, c, d] = 4 := by unfold capOrb10; rw [hlinF]; dsimp only; rw [hdz]; rfl
        rw [hcap, dot10_unit]; simp only [show (4 : Nat) < 10 by decide, ite_true, canonRep10]
        have hf := det3Zero_false_gives_frame ha hb hc hd hdz
        apply hmap_eq a (sub3 b a) (sub3 c a) (sub3 d a) [0, 1, 3, 9] ha hf.1
        simp only [List.map_cons, List.map_nil, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
        exact sortDedup_of_strict hst
      | true =>
        have hcap : capOrb10 [a, b, c, d] = 3 := by unfold capOrb10; rw [hlinF]; dsimp only; rw [hdz]; rfl
        rw [hcap, dot10_unit]; simp only [show (3 : Nat) < 10 by decide, ite_true, canonRep10]
        have hnl : isLine3 a b c = false := by
          cases h : isLine3 a b c with | false => rfl | true => simp [hasLine3, hasLine3.go2, h] at hlinF
        have hcb := completeBasis2_of_noncollinear ha hb hc hab hbc hnl
        let w1 := sub3 b a; let w2 := sub3 c a; let w3 := completeBasis2 w1 w2
        have hinv := invAGL3_left_right ha hcb.1
        let inv := invAGL3 a w1 w2 w3
        let d' := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 d
        have hd'27 : d' < 27 := applyAGL3_lt
        have hgd' : applyAGL3 a w1 w2 w3 d' = d := hinv.2.2.2.2.2.2 d hd
        have hdz' : det3Zero 0 1 3 d' = true := by
          have := det3Zero_applyAGL3 (a := 0) (b := 1) (c := 3) (d := d') ha hcb.1 (by decide) (by decide) (by decide) hd'27
          rw [hcb.2.1, hcb.2.2.1, hcb.2.2.2, hgd', hdz] at this
          exact this.symm
        have hd'9 : d' < 9 := hcoplanar_lt9 d' hd'27 hdz'
        let S' := sortDedup [0, 1, 3, d']
        have hS'_eq : S' = sortDedup ([a, b, c, d].map (applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2)) := by
          have g0 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 a = 0 := by
            rw [← hcb.2.1]; exact hinv.2.2.2.2.2.1 0 (by decide)
          have g1 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 b = 1 := by
            rw [← hcb.2.2.1]; exact hinv.2.2.2.2.2.1 1 (by decide)
          have g3 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 c = 3 := by
            rw [← hcb.2.2.2]; exact hinv.2.2.2.2.2.1 3 (by decide)
          simp only [S', List.map_cons, List.map_nil, g0, g1, g3, d']
        have hlen4 : S'.length = 4 := by
          rw [hS'_eq]
          exact sortDedup_map_length hst (fun x hx => hinv.2.2.2.2.2.2 x (h27 x hx))
        have hlin4 : hasLine3 S' = false := by
          have hco := capOrb10_applyAGL3 hinv.1 hinv.2.2.2.2.1 hst h27
          rw [← hS'_eq] at hco
          cases hl' : hasLine3 S' with
          | false => rfl
          | true =>
            unfold capOrb10 at hco; rw [hl', hlinF] at hco; dsimp only at hco; rw [hdz] at hco; simp at hco
        have hμ_step : μBar n μ [a, b, c, d] = μBar n μ S' := by
          rw [hS'_eq, ← μBar_canon h, μBar_agl3_inv inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 hinv.1 hinv.2.2.2.2.1]
        rw [hμ_step]
        have hcp := List.all_eq_true.mp cap4_plane_canon d' (List.mem_range.mpr hd'9)
        simp [S', hlen4, hlin4] at hcp
        rcases hcp with (⟨_, heq⟩ | ⟨_, heq⟩) | ⟨_, heq⟩
        · exact (hmap_eq 0 1 3 9 [0, 1, 3, 4] (by decide) (by decide) heq)
        · exact (hmap_eq 0 1 5 9 [0, 1, 3, 4] (by decide) (by decide) heq)
        · exact (hmap_eq 0 3 7 9 [0, 1, 3, 4] (by decide) (by decide) heq)
    | [a, b, c, d, e], _, _, hst, h27, hlinF =>
      have ha : a < 27 := h27 a (by simp); have hb : b < 27 := h27 b (by simp)
      have hc : c < 27 := h27 c (by simp); have hd : d < 27 := h27 d (by simp)
      have he : e < 27 := h27 e (by simp)
      have hab : a < b := hst.1; have hbc : b < c := hst.2.1
      have hnl : isLine3 a b c = false := by
        cases h : isLine3 a b c with | false => rfl | true => simp [hasLine3, hasLine3.go2, h] at hlinF
      -- Show at least one of (a,b,c,d) or (a,b,c,e) is non-coplanar (else all 5 lie in a plane, contradicting f3_2_every_5_has_line!)
      have hnoncop : det3Zero a b c d = false ∨ det3Zero a b c e = false := by
        apply Classical.byContradiction; intro hboth
        have hdT : det3Zero a b c d = true := by cases h1 : det3Zero a b c d <;> simp_all
        have heT : det3Zero a b c e = true := by cases h1 : det3Zero a b c e <;> simp_all
        have hcb := completeBasis2_of_noncollinear ha hb hc hab hbc hnl
        let w1 := sub3 b a; let w2 := sub3 c a; let w3 := completeBasis2 w1 w2
        have hinv := invAGL3_left_right ha hcb.1
        let inv := invAGL3 a w1 w2 w3
        let d' := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 d
        let e' := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 e
        have hd'9 : d' < 9 := hcoplanar_lt9 d' applyAGL3_lt (by
          have := det3Zero_applyAGL3 (a := 0) (b := 1) (c := 3) (d := d') ha hcb.1 (by decide) (by decide) (by decide) applyAGL3_lt
          rw [hcb.2.1, hcb.2.2.1, hcb.2.2.2, hinv.2.2.2.2.2.2 d hd, hdT] at this; exact this.symm)
        have he'9 : e' < 9 := hcoplanar_lt9 e' applyAGL3_lt (by
          have := det3Zero_applyAGL3 (a := 0) (b := 1) (c := 3) (d := e') ha hcb.1 (by decide) (by decide) (by decide) applyAGL3_lt
          rw [hcb.2.1, hcb.2.2.1, hcb.2.2.2, hinv.2.2.2.2.2.2 e he, heT] at this; exact this.symm)
        let S' := sortDedup ([a, b, c, d, e].map (applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2))
        have hlen5 : S'.length = 5 := sortDedup_map_length hst (fun x hx => hinv.2.2.2.2.2.2 x (h27 x hx))
        have h9all : ∀ x ∈ S', x < 9 := by
          intro x hx
          have hmem := mem_sortDedup.mp hx
          have g0 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 a = 0 := by rw [← hcb.2.1]; exact hinv.2.2.2.2.2.1 0 (by decide)
          have g1 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 b = 1 := by rw [← hcb.2.2.1]; exact hinv.2.2.2.2.2.1 1 (by decide)
          have g3 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 c = 3 := by rw [← hcb.2.2.2]; exact hinv.2.2.2.2.2.1 3 (by decide)
          simp only [List.map_cons, List.map_nil, g0, g1, g3, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
        have hlinT := f3_2_5subset_hasLine hlen5 (sortDedup_strict _) h9all
        have hco := capOrb10_applyAGL3 hinv.1 hinv.2.2.2.2.1 hst h27
        unfold capOrb10 at hco; rw [hlinT, hlinF] at hco; simp only [ite_true, Bool.false_eq_true, ite_false] at hco; split at hco <;> omega
      have hfinish5 : ∀ x4 x5 : Nat, x4 < 27 → x5 < 27 → det3Zero a b c x4 = false →
          sortDedup [a, b, c, x4, x5] = [a, b, c, d, e] →
          μBar n μ [a, b, c, d, e] = dot10 (Vec10.unit (capOrb10 [a, b, c, d, e])) (fun k => μBar n μ (canonRep10 k)) := by
        intro x4 x5 hx4 hx5 hnd hseq
        have hf := det3Zero_false_gives_frame ha hb hc hx4 hnd
        let w1 := sub3 b a; let w2 := sub3 c a; let w3 := sub3 x4 a
        have hinv := invAGL3_left_right ha hf.1
        let inv := invAGL3 a w1 w2 w3
        let u := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 x5
        have hu27 : u < 27 := applyAGL3_lt
        let S' := sortDedup [0, 1, 3, 9, u]
        have hS'_eq : S' = sortDedup ([a, b, c, d, e].map (applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2)) := by
          have g0 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 a = 0 := by rw [← hf.2.1]; exact hinv.2.2.2.2.2.1 0 (by decide)
          have g1 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 b = 1 := by rw [← hf.2.2.1]; exact hinv.2.2.2.2.2.1 1 (by decide)
          have g3 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 c = 3 := by rw [← hf.2.2.2.1]; exact hinv.2.2.2.2.2.1 3 (by decide)
          have g9 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 x4 = 9 := by rw [← hf.2.2.2.2]; exact hinv.2.2.2.2.2.1 9 (by decide)
          rw [← hseq]
          apply sortDedup_eq_of_mem_iff; intro y
          simp only [List.mem_map, mem_sortDedup, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨a, Or.inl rfl, g0⟩
            · exact ⟨b, Or.inr (Or.inl rfl), g1⟩
            · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), g3⟩
            · exact ⟨x4, Or.inr (Or.inr (Or.inr (Or.inl rfl))), g9⟩
            · exact ⟨x5, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
          · rintro ⟨z, hz, rfl⟩
            rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [g0, g1, g3, g9, u]
        have hlen5 : S'.length = 5 := by rw [hS'_eq]; exact sortDedup_map_length hst (fun x hx => hinv.2.2.2.2.2.2 x (h27 x hx))
        have hco : capOrb10 S' = capOrb10 [a, b, c, d, e] := by rw [hS'_eq]; exact capOrb10_applyAGL3 hinv.1 hinv.2.2.2.2.1 hst h27
        have hlin5 : hasLine3 S' = false := by
          cases hl' : hasLine3 S' with
          | false => rfl
          | true => unfold capOrb10 at hco; rw [hl', hlinF] at hco; simp only [ite_true, Bool.false_eq_true, ite_false] at hco; split at hco <;> omega
        have hwit := List.all_eq_true.mp wit5_all_verified u (List.mem_range.mpr hu27)
        dsimp only at hwit
        simp only [show sortDedup [0, 1, 3, 9, u] = S' from rfl, hlen5, hlin5,
          beq_self_eq_true, Bool.not_false, Bool.and_true, ite_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hwit
        have hμ1 : μBar n μ [a, b, c, d, e] = μBar n μ S' := by
          rw [hS'_eq, ← μBar_canon h, μBar_agl3_inv inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 hinv.1 hinv.2.2.2.2.1]
        have hμ2 : μBar n μ S' = μBar n μ (canonRep10 (capOrb10 S')) :=
          hmap_eq _ _ _ _ (canonRep10 (capOrb10 S')) hwit.1.1 hwit.1.2 hwit.2
        have hlt10 : capOrb10 [a, b, c, d, e] < 10 := by
          unfold capOrb10; rw [hlinF]; simp only [Bool.false_eq_true, ite_false]; split <;> decide
        rw [hμ1, hμ2, hco, dot10_unit, ite_eq_left hlt10]
      rcases hnoncop with hnd | hne
      · exact hfinish5 d e hd he hnd (sortDedup_of_strict hst)
      · refine hfinish5 e d he hd hne ?_
        rw [← sortDedup_of_strict hst]
        exact sortDedup_eq_of_mem_iff (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; grind)
    | [a, b, c, d, e, f], _, _, hst, h27, hlinF =>
      have ha : a < 27 := h27 a (by simp); have hb : b < 27 := h27 b (by simp)
      have hc : c < 27 := h27 c (by simp); have hd : d < 27 := h27 d (by simp)
      have he : e < 27 := h27 e (by simp); have hf0 : f < 27 := h27 f (by simp)
      have hab : a < b := hst.1; have hbc : b < c := hst.2.1
      have hnl : isLine3 a b c = false := by
        cases h : isLine3 a b c with | false => rfl | true => simp [hasLine3, hasLine3.go2, h] at hlinF
      have hnoncop : det3Zero a b c d = false ∨ det3Zero a b c e = false := by
        apply Classical.byContradiction; intro hboth
        have hdT : det3Zero a b c d = true := by cases h1 : det3Zero a b c d <;> simp_all
        have heT : det3Zero a b c e = true := by cases h1 : det3Zero a b c e <;> simp_all
        have hcb := completeBasis2_of_noncollinear ha hb hc hab hbc hnl
        let w1 := sub3 b a; let w2 := sub3 c a; let w3 := completeBasis2 w1 w2
        have hinv := invAGL3_left_right ha hcb.1
        let inv := invAGL3 a w1 w2 w3
        let d' := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 d
        let e' := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 e
        have hd'9 : d' < 9 := hcoplanar_lt9 d' applyAGL3_lt (by
          have := det3Zero_applyAGL3 (a := 0) (b := 1) (c := 3) (d := d') ha hcb.1 (by decide) (by decide) (by decide) applyAGL3_lt
          rw [hcb.2.1, hcb.2.2.1, hcb.2.2.2, hinv.2.2.2.2.2.2 d hd, hdT] at this; exact this.symm)
        have he'9 : e' < 9 := hcoplanar_lt9 e' applyAGL3_lt (by
          have := det3Zero_applyAGL3 (a := 0) (b := 1) (c := 3) (d := e') ha hcb.1 (by decide) (by decide) (by decide) applyAGL3_lt
          rw [hcb.2.1, hcb.2.2.1, hcb.2.2.2, hinv.2.2.2.2.2.2 e he, heT] at this; exact this.symm)
        have hst5 : IsSortedStrict [a, b, c, d, e] := ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, trivial⟩
        have h27_5 : ∀ x ∈ [a, b, c, d, e], x < 27 := fun x hx => h27 x (by simp at hx ⊢; grind)
        let S5' := sortDedup ([a, b, c, d, e].map (applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2))
        have hlen5 : S5'.length = 5 := sortDedup_map_length hst5 (fun x hx => hinv.2.2.2.2.2.2 x (h27_5 x hx))
        have h9all : ∀ x ∈ S5', x < 9 := by
          intro x hx
          have hmem := mem_sortDedup.mp hx
          have g0 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 a = 0 := by rw [← hcb.2.1]; exact hinv.2.2.2.2.2.1 0 (by decide)
          have g1 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 b = 1 := by rw [← hcb.2.2.1]; exact hinv.2.2.2.2.2.1 1 (by decide)
          have g3 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 c = 3 := by rw [← hcb.2.2.2]; exact hinv.2.2.2.2.2.1 3 (by decide)
          simp only [List.map_cons, List.map_nil, g0, g1, g3, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
        have hlinT := f3_2_5subset_hasLine hlen5 (sortDedup_strict _) h9all
        have hlin5_orig : hasLine3 [a, b, c, d, e] = true := by
          have hco := capOrb10_applyAGL3 hinv.1 hinv.2.2.2.2.1 hst5 h27_5
          cases hl5 : hasLine3 [a, b, c, d, e] with
          | true => rfl
          | false => unfold capOrb10 at hco; rw [hlinT, hl5] at hco; simp only [ite_true, Bool.false_eq_true, ite_false] at hco; split at hco <;> omega
        rcases hasLine3_exists_pair hlin5_orig hst5 with ⟨p, q, hpq, hp5, hq5, hr5⟩
        have h6T : hasLine3 [a, b, c, d, e, f] = true :=
          (hasLine3_iff_exists_distinct hst h27).mpr ⟨p, q, by simp at hp5 ⊢; grind, by simp at hq5 ⊢; grind, by omega, by simp at hr5 ⊢; grind⟩
        rw [h6T] at hlinF; exact absurd hlinF (by decide)
      have hfinish6 : ∀ x4 x5 x6 : Nat, x4 < 27 → x5 < 27 → x6 < 27 → x5 ≠ x6 → det3Zero a b c x4 = false →
          sortDedup [a, b, c, x4, x5, x6] = [a, b, c, d, e, f] →
          μBar n μ [a, b, c, d, e, f] = dot10 (Vec10.unit (capOrb10 [a, b, c, d, e, f])) (fun k => μBar n μ (canonRep10 k)) := by
        intro x4 x5 x6 hx4 hx5 hx6 h56 hnd hseq
        have hfr := det3Zero_false_gives_frame ha hb hc hx4 hnd
        let w1 := sub3 b a; let w2 := sub3 c a; let w3 := sub3 x4 a
        have hinv := invAGL3_left_right ha hfr.1
        let inv := invAGL3 a w1 w2 w3
        let u0 := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 x5
        let v0 := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 x6
        have hu0v0 : u0 ≠ v0 := by
          intro heq; apply h56
          have := congrArg (applyAGL3 a w1 w2 w3) heq
          rw [hinv.2.2.2.2.2.2 x5 hx5, hinv.2.2.2.2.2.2 x6 hx6] at this; exact this
        let u := if u0 < v0 then u0 else v0
        let v := if u0 < v0 then v0 else u0
        have huv : u < v := by dsimp only [u, v]; split <;> omega
        have hv27 : v < 27 := by dsimp only [v]; split <;> exact applyAGL3_lt
        let S' := sortDedup [0, 1, 3, 9, u, v]
        have hS'_eq : S' = sortDedup ([a, b, c, d, e, f].map (applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2)) := by
          have g0 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 a = 0 := by rw [← hfr.2.1]; exact hinv.2.2.2.2.2.1 0 (by decide)
          have g1 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 b = 1 := by rw [← hfr.2.2.1]; exact hinv.2.2.2.2.2.1 1 (by decide)
          have g3 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 c = 3 := by rw [← hfr.2.2.2.1]; exact hinv.2.2.2.2.2.1 3 (by decide)
          have g9 : applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 x4 = 9 := by rw [← hfr.2.2.2.2]; exact hinv.2.2.2.2.2.1 9 (by decide)
          rw [← hseq]
          apply sortDedup_eq_of_mem_iff; intro y
          simp only [List.mem_map, mem_sortDedup, List.mem_cons, List.not_mem_nil, or_false]
          have huv_set : (y = u ∨ y = v) ↔ (y = u0 ∨ y = v0) := by dsimp only [u, v]; split <;> grind
          constructor
          · intro hy
            rcases hy with rfl | rfl | rfl | rfl | hyuv
            · exact ⟨a, Or.inl rfl, g0⟩
            · exact ⟨b, Or.inr (Or.inl rfl), g1⟩
            · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), g3⟩
            · exact ⟨x4, Or.inr (Or.inr (Or.inr (Or.inl rfl))), g9⟩
            · rcases huv_set.mp hyuv with rfl | rfl
              · exact ⟨x5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
              · exact ⟨x6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩
          · rintro ⟨z, hz, rfl⟩
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl g0
            · exact Or.inr (Or.inl g1)
            · exact Or.inr (Or.inr (Or.inl g3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl g9)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (huv_set.mpr (Or.inl rfl)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (huv_set.mpr (Or.inr rfl)))))
        have hlen6 : S'.length = 6 := by rw [hS'_eq]; exact sortDedup_map_length hst (fun x hx => hinv.2.2.2.2.2.2 x (h27 x hx))
        have hco : capOrb10 S' = capOrb10 [a, b, c, d, e, f] := by rw [hS'_eq]; exact capOrb10_applyAGL3 hinv.1 hinv.2.2.2.2.1 hst h27
        have hlin6 : hasLine3 S' = false := by
          cases hl' : hasLine3 S' with
          | false => rfl
          | true => unfold capOrb10 at hco; rw [hl', hlinF] at hco; simp only [ite_true, Bool.false_eq_true, ite_false] at hco; split at hco <;> (try split at hco) <;> omega
        have hwit := List.all_eq_true.mp (List.all_eq_true.mp wit6_all_verified v (List.mem_range.mpr hv27)) u (List.mem_range.mpr huv)
        dsimp only at hwit
        simp only [show sortDedup [0, 1, 3, 9, u, v] = S' from rfl, hlen6, hlin6,
          beq_self_eq_true, Bool.not_false, Bool.and_true, ite_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hwit
        have hμ1 : μBar n μ [a, b, c, d, e, f] = μBar n μ S' := by
          rw [hS'_eq, ← μBar_canon h, μBar_agl3_inv inv.1 inv.2.1 inv.2.2.1 inv.2.2.2 hinv.1 hinv.2.2.2.2.1]
        have hμ2 : μBar n μ S' = μBar n μ (canonRep10 (capOrb10 S')) :=
          hmap_eq _ _ _ _ (canonRep10 (capOrb10 S')) hwit.1.1 hwit.1.2 hwit.2
        have hlt10 : capOrb10 [a, b, c, d, e, f] < 10 := by
          unfold capOrb10; rw [hlinF]; simp only [Bool.false_eq_true, ite_false]; split <;> (try split) <;> decide
        rw [hμ1, hμ2, hco, dot10_unit, ite_eq_left hlt10]
      rcases hnoncop with hnd | hne
      · exact hfinish6 d e f hd he hf0 (by have := hst.2.2.2.2.1; omega) hnd (sortDedup_of_strict hst)
      · refine hfinish6 e d f he hd hf0 (by have := hst.2.2.2.1; have := hst.2.2.2.2.1; omega) hne ?_
        rw [← sortDedup_of_strict hst]
        exact sortDedup_eq_of_mem_iff (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; grind)

/-! ### Orbit Row Blocks `rowsO 0..6`, `rowsP 0..2`, & Exact Block-Sum Collapse -/

def rowsO : Nat → List (List Nat)
  | 0 => [[0]]
  | 1 => (rangeList 26).map (fun i => [i + 1])
  | 2 => (rangeList 26).map (fun i => [0, i + 1])
  | 3 => (rangeList 26).flatMap (fun y' => (rangeList y').flatMap (fun x' =>
      if isLine3 0 (x' + 1) (y' + 1) then [[x' + 1, y' + 1]] else []))
  | 4 => (rangeList 26).flatMap (fun y' => (rangeList y').flatMap (fun x' =>
      if !isLine3 0 (x' + 1) (y' + 1) then [[x' + 1, y' + 1]] else []))
  | 5 => (rangeList 26).flatMap (fun y' => (rangeList y').flatMap (fun x' =>
      if !isLine3 0 (x' + 1) (y' + 1) then [[0, x' + 1, y' + 1]] else []))
  | 6 => (rangeList 27).flatMap (fun z => (rangeList z).flatMap (fun y =>
      if y == 0 then [] else (rangeList y).flatMap (fun x =>
        if x == 0 || isLine3 x y z then [] else [[x, y, z]])))
  | _ => []

def rowsP : Nat → List (List Nat)
  | 0 => (rangeList 9).map (fun i => [i])
  | 1 => (rangeList 9).flatMap (fun j => (rangeList j).map (fun i => [i, j]))
  | 2 => (rangeList 9).flatMap (fun k => (rangeList k).flatMap (fun j => (rangeList j).flatMap (fun i =>
      if !isLine3 i j k then [[i, j, k]] else [])))
  | _ => []

private theorem rowsO_valid (a : Nat) : ∀ R ∈ rowsO a, ValidRowL3 27 R ∧ IsSortedStrict R := by
  intro R hR
  match a with
  | 0 =>
    simp only [rowsO, List.mem_singleton] at hR; subst hR
    exact ⟨⟨by decide, fun x hx => by simp at hx; omega⟩, trivial⟩
  | 1 =>
    simp only [rowsO, List.mem_map] at hR; rcases hR with ⟨i, hi, rfl⟩
    have := mem_rangeList.mp hi
    exact ⟨⟨by simp, fun x hx => by simp at hx; omega⟩, trivial⟩
  | 2 =>
    simp only [rowsO, List.mem_map] at hR; rcases hR with ⟨i, hi, rfl⟩
    have := mem_rangeList.mp hi
    exact ⟨⟨by simp, fun x hx => by simp at hx; omega⟩, ⟨by omega, trivial⟩⟩
  | 3 =>
    simp only [rowsO, List.mem_flatMap] at hR
    rcases hR with ⟨y', hy', x', hx', hmem⟩
    have := mem_rangeList.mp hy'; have := mem_rangeList.mp hx'
    split at hmem <;> simp at hmem
    subst hmem; exact ⟨⟨by simp, fun x hx => by simp at hx; omega⟩, ⟨by omega, trivial⟩⟩
  | 4 =>
    simp only [rowsO, List.mem_flatMap] at hR
    rcases hR with ⟨y', hy', x', hx', hmem⟩
    have := mem_rangeList.mp hy'; have := mem_rangeList.mp hx'
    split at hmem <;> simp at hmem
    subst hmem; exact ⟨⟨by simp, fun x hx => by simp at hx; omega⟩, ⟨by omega, trivial⟩⟩
  | 5 =>
    simp only [rowsO, List.mem_flatMap] at hR
    rcases hR with ⟨y', hy', x', hx', hmem⟩
    have := mem_rangeList.mp hy'; have := mem_rangeList.mp hx'
    split at hmem <;> simp at hmem
    subst hmem; exact ⟨⟨by simp, fun x hx => by simp at hx; omega⟩, ⟨by omega, by omega, trivial⟩⟩
  | 6 =>
    simp only [rowsO, List.mem_flatMap] at hR
    rcases hR with ⟨z, hz, y, hy, h1⟩
    have := mem_rangeList.mp hz; have := mem_rangeList.mp hy
    split at h1; · simp at h1
    rcases List.mem_flatMap.mp h1 with ⟨x, hx, h2⟩
    have := mem_rangeList.mp hx
    split at h2; · simp at h2
    simp only [List.mem_singleton] at h2; subst h2
    exact ⟨⟨by simp, fun u hu => by simp at hu; omega⟩, ⟨by omega, by omega, trivial⟩⟩
  | _ + 7 => simp [rowsO] at hR

private theorem rowsP_valid (a : Nat) : ∀ R ∈ rowsP a, ValidRowL3 27 R ∧ IsSortedStrict R ∧ ∀ x ∈ R, x < 9 := by
  intro R hR
  match a with
  | 0 =>
    simp only [rowsP, List.mem_map] at hR; rcases hR with ⟨i, hi, rfl⟩
    have := mem_rangeList.mp hi
    exact ⟨⟨by simp, fun x hx => by simp at hx; omega⟩, trivial, fun x hx => by simp at hx; omega⟩
  | 1 =>
    simp only [rowsP, List.mem_flatMap, List.mem_map] at hR; rcases hR with ⟨j, hj, i, hi, rfl⟩
    have := mem_rangeList.mp hj; have := mem_rangeList.mp hi
    exact ⟨⟨by simp, fun x hx => by simp at hx; omega⟩, ⟨by omega, trivial⟩, fun x hx => by simp at hx; omega⟩
  | 2 =>
    simp only [rowsP, List.mem_flatMap] at hR
    rcases hR with ⟨k, hk, j, hj, i, hi, hmem⟩
    have := mem_rangeList.mp hk; have := mem_rangeList.mp hj; have := mem_rangeList.mp hi
    split at hmem <;> simp at hmem
    subst hmem
    exact ⟨⟨by simp, fun x hx => by simp at hx; omega⟩, ⟨by omega, by omega, trivial⟩, fun x hx => by simp at hx; omega⟩
  | _ + 3 => simp [rowsP] at hR

/-- Ordered-to-unordered `2×` identity on symmetric functions vanishing on the diagonal. -/
private theorem sumRange_pairs_two (M : Nat) (H : Nat → Nat → Int)
    (hsym : ∀ x y, x < M → y < M → H x y = H y x) (hdiag : ∀ x, x < M → H x x = 0) :
    2 * sumRange M (fun y => sumRange y (fun x => H x y)) =
    sumRange M (fun y => sumRange M (fun x => H x y)) := by
  have hsplit : ∀ y, y < M →
      sumRange M (fun x => H x y) =
      sumRange M (fun x => if x < y then H x y else 0) +
      sumRange M (fun x => if y < x then H x y else 0) := by
    intro y hy
    rw [← sumRange_add_fn]
    apply sumRange_congr; intro x hx
    by_cases h1 : x < y
    · have h2 : ¬(y < x) := by omega
      simp [h1, h2]
    · by_cases h2 : y < x
      · simp [h1, h2]
      · have hxy : x = y := by omega
        subst hxy; simp [h1, hdiag x hx]
  have hlow : ∀ y, y < M →
      sumRange M (fun x => if x < y then H x y else 0) = sumRange y (fun x => H x y) := by
    intro y hy
    have hgen : ∀ k, y ≤ k → sumRange k (fun x => if x < y then H x y else 0) = sumRange y (fun x => H x y) := by
      intro k hk
      induction k with
      | zero =>
        have hy0 : y = 0 := by omega
        rw [hy0]; rfl
      | succ m ih =>
        by_cases hmy : y ≤ m
        · rw [sumRange_succ, ite_eq_right (by omega), Int.add_zero, ih hmy]
        · have hy1 : y = m + 1 := by omega
          rw [hy1]
          apply sumRange_congr; intro x hx; rw [ite_eq_left hx]
    exact hgen M (by omega)
  rw [sumRange_congr hsplit, sumRange_add_fn, sumRange_congr hlow]
  have hup : sumRange M (fun y => sumRange M (fun x => if y < x then H x y else 0)) =
      sumRange M (fun y => sumRange y (fun x => H x y)) := by
    rw [sumRange_swap]
    have hc : ∀ x, x < M →
        sumRange M (fun y => if y < x then H x y else 0) =
        sumRange M (fun y => if y < x then H y x else 0) := by
      intro x hx; apply sumRange_congr; intro y hy
      split; exact hsym x y hx hy; rfl
    rw [sumRange_congr hc]
    apply sumRange_congr; intro x hx
    exact hlow x hx
  rw [hup]; omega

/-- Ordered-to-unordered `6×` identity on completely symmetric functions vanishing on diagonals. -/
private theorem sumRange_triples_six (M : Nat) (H : Nat → Nat → Nat → Int)
    (hs12 : ∀ x y z, x < M → y < M → z < M → H x y z = H y x z)
    (hs23 : ∀ x y z, x < M → y < M → z < M → H x y z = H x z y)
    (hd12 : ∀ x z, x < M → z < M → H x x z = 0) :
    6 * sumRange M (fun z => sumRange z (fun y => sumRange y (fun x => H x y z))) =
    sumRange M (fun z => sumRange M (fun y => sumRange M (fun x => H x y z))) := by
  have hd13 : ∀ x y, x < M → y < M → H x y x = 0 := fun x y hx hy => by
    rw [hs23 x y x hx hy hx, hd12 x y hx hy]
  have hd23 : ∀ x y, x < M → y < M → H x y y = 0 := fun x y hx hy => by
    rw [hs12 x y y hx hy hy, hd13 y x hy hx]
  have htri : ∀ z, z < M →
      2 * sumRange z (fun y => sumRange y (fun x => H x y z)) =
      sumRange z (fun y => sumRange z (fun x => H x y z)) := by
    intro z hz
    exact sumRange_pairs_two z (fun x y => H x y z)
      (fun x y hx hy => hs12 x y z (by omega) (by omega) hz)
      (fun x hx => hd12 x z (by omega) hz)
  have hlow : ∀ z, z < M →
      sumRange M (fun y => sumRange M (fun x => if x < z ∧ y < z then H x y z else 0)) =
      sumRange z (fun y => sumRange z (fun x => H x y z)) := by
    intro z hz
    have hclip : ∀ (f : Nat → Int), sumRange M (fun u => if u < z then f u else 0) = sumRange z f := by
      intro f
      have hgen : ∀ k, z ≤ k → sumRange k (fun u => if u < z then f u else 0) = sumRange z f := by
        intro k hk
        induction k with
        | zero =>
          have hz0 : z = 0 := by omega
          rw [hz0]; rfl
        | succ m ih =>
          by_cases hmz : z ≤ m
          · rw [sumRange_succ, ite_eq_right (by omega), Int.add_zero, ih hmz]
          · have hz1 : z = m + 1 := by omega
            rw [hz1]
            apply sumRange_congr; intro u hu; rw [ite_eq_left hu]
      exact hgen M (by omega)
    have h1 : ∀ y, y < M →
        sumRange M (fun x => if x < z ∧ y < z then H x y z else 0) =
        if y < z then sumRange z (fun x => H x y z) else 0 := by
      intro y _
      by_cases hy : y < z
      · simp only [hy, and_true, ite_true]; exact hclip (fun x => H x y z)
      · simp only [hy, and_false, ite_false]; exact sumRange_eq_zero (fun _ _ => rfl)
    rw [sumRange_congr h1, hclip]
  -- Partition ordered triples by max element: z largest, y largest, or x largest (3 equal slices)!
  have hpart : ∀ z, z < M → ∀ y, y < M → ∀ x, x < M →
      H x y z =
      (if x < z ∧ y < z then H x y z else 0) +
      (if x < y ∧ z < y then H x y z else 0) +
      (if y < x ∧ z < x then H x y z else 0) := by
    intro z hz y hy x hx
    by_cases hxy : x = y
    · subst hxy; simp [hd12 x z hx hz]
    by_cases hxz : x = z
    · subst hxz; simp [hd13 x y hx hy]
    by_cases hyz : y = z
    · subst hyz; simp [hd23 x y hx hy]
    by_cases h1 : x < z ∧ y < z
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · by_cases h2 : x < y ∧ z < y
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega)]; omega
      · have h3 : y < x ∧ z < x := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; omega
  let S_max := sumRange M (fun z => sumRange M (fun y => sumRange M (fun x => if x < z ∧ y < z then H x y z else 0)))
  have hslice2 : sumRange M (fun z => sumRange M (fun y => sumRange M (fun x => if x < y ∧ z < y then H x y z else 0))) = S_max := by
    rw [sumRange_swap]
    apply sumRange_congr; intro y hy
    apply sumRange_congr; intro z hz
    apply sumRange_congr; intro x hx
    split; exact hs23 x y z hx hy hz; rfl
  have hslice3 : sumRange M (fun z => sumRange M (fun y => sumRange M (fun x => if y < x ∧ z < x then H x y z else 0))) = S_max := by
    have hsw1 : ∀ z, sumRange M (fun y => sumRange M (fun x => if y < x ∧ z < x then H x y z else 0)) =
        sumRange M (fun x => sumRange M (fun y => if y < x ∧ z < x then H x y z else 0)) :=
      fun _ => by rw [sumRange_swap]
    rw [sumRange_congr (fun z _ => hsw1 z), sumRange_swap]
    apply sumRange_congr; intro x hx
    rw [sumRange_swap]
    apply sumRange_congr; intro y hy
    apply sumRange_congr; intro z hz
    have hiff : (y < x ∧ z < x) ↔ (z < x ∧ y < x) := and_comm
    by_cases h : y < x ∧ z < x
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), hs12 x y z hx hy hz, hs23 y x z hy hx hz, hs12 y z x hy hz hx]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  have htot : sumRange M (fun z => sumRange M (fun y => sumRange M (fun x => H x y z))) = 3 * S_max := by
    have h1 : ∀ z, z < M → sumRange M (fun y => sumRange M (fun x => H x y z)) =
        sumRange M (fun y => sumRange M (fun x => if x < z ∧ y < z then H x y z else 0)) +
        sumRange M (fun y => sumRange M (fun x => if x < y ∧ z < y then H x y z else 0)) +
        sumRange M (fun y => sumRange M (fun x => if y < x ∧ z < x then H x y z else 0)) := by
      intro z hz
      rw [← sumRange_add_fn, ← sumRange_add_fn]
      apply sumRange_congr; intro y hy
      rw [← sumRange_add_fn, ← sumRange_add_fn]
      apply sumRange_congr; intro x hx
      exact hpart z hz y hy x hx
    rw [sumRange_congr h1, sumRange_add_fn, sumRange_add_fn, hslice2, hslice3]
    omega
  have h2S : S_max = 2 * sumRange M (fun z => sumRange z (fun y => sumRange y (fun x => H x y z))) := by
    dsimp only [S_max]
    rw [sumRange_congr hlow, ← sumRange_mul_left]
    exact sumRange_congr (fun z hz => (htri z hz).symm)
  rw [htot, h2S]; omega

private theorem isLine3_symm12 (x y z : Nat) : isLine3 x y z = isLine3 y x z := by
  unfold isLine3; rw [third3_comm_aux]

private theorem isLine3_symm23 {x y z : Nat} (hy : y < 27) (hz : z < 27) : isLine3 x y z = isLine3 x z y := by
  unfold isLine3; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  exact ⟨fun h => by rw [← h, third3_inv_left hy], fun h => by rw [← h, third3_inv_left hz]⟩

/-- `GL(3, 3)` invariance of the row-orbit sum `listSum ((rowsO b).map (fun R2 => μBar (R1 ++ R2)))`! -/
private theorem sum_rowsO_gl3_inv {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    {v1 v2 v3 : Nat} (hind : isLinIndep3F3 v1 v2 v3 = true) (R1 : List Nat) (b : Nat) :
    listSum ((rowsO b).map (fun R2 => μBar n μ (R1.map (applyAGL3 0 v1 v2 v3) ++ R2))) =
    listSum ((rowsO b).map (fun R2 => μBar n μ (R1 ++ R2))) := by
  let g := applyAGL3 0 v1 v2 v3
  let inv := invAGL3 0 v1 v2 v3
  have hinv := invAGL3_left_right (p0 := 0) (by decide) hind
  have hv1 : v1 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.1
  have hv2 : v2 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.1.2
  have hv3 : v3 < 27 := by unfold isLinIndep3F3 at hind; simp at hind; exact hind.1.2
  have hg0 : g 0 = 0 := (applyAGL3_basis (by decide) hv1 hv2 hv3).1
  let gInv := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2
  have hL : ∀ x, x < 27 → gInv (g x) = x := fun x hx => hinv.2.2.2.2.2.1 x hx
  have hR : ∀ y, y < 27 → g (gInv y) = y := fun y hy => hinv.2.2.2.2.2.2 y hy
  have hgInv0 : gInv 0 = 0 := by
    have h0 := hL 0 (by decide); rw [hg0] at h0; exact h0
  have hnz : ∀ x, x < 27 → (g x = 0 ↔ x = 0) := fun x hx =>
    ⟨fun h0 => by rw [← hL x hx, h0, hgInv0], fun h0 => by rw [h0, hg0]⟩
  have hnzI : ∀ y, y < 27 → (gInv y = 0 ↔ y = 0) := fun y hy =>
    ⟨fun h0 => by rw [← hR y hy, h0, hg0], fun h0 => by rw [h0, hgInv0]⟩
  have hμg : ∀ R2, μBar n μ (R1.map g ++ R2.map g) = μBar n μ (R1 ++ R2) := fun R2 => by
    rw [← List.map_append]; exact μBar_agl3_inv 0 v1 v2 v3 (by decide) hind (R1 ++ R2)
  have hlin_pres : ∀ x y z, x < 27 → y < 27 → z < 27 → isLine3 (g x) (g y) (g z) = isLine3 x y z := by
    intro x y z hx hy hz
    unfold isLine3
    rw [← applyAGL3_third3 (by decide) hv1 hv2 hv3]
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    constructor
    · intro heq; have := congrArg gInv heq; rw [hL (third3 x y) (third3_lt_27 x y), hL z hz] at this; exact this
    · intro heq; rw [heq]
  have hlin0_pres : ∀ x y, x < 27 → y < 27 → isLine3 0 (g x) (g y) = isLine3 0 x y := by
    intro x y hx hy
    have := hlin_pres 0 x y (by decide) hx hy
    rw [hg0] at this; exact this
  have hbij26 : ∀ F : Nat → Int,
      sumRange 26 (fun i => F (g (i + 1))) = sumRange 26 (fun i => F (i + 1)) := by
    intro F
    have hshift : ∀ G : Nat → Int, G 0 = 0 → sumRange 26 (fun i => G (i + 1)) = sumRange 27 G := by
      intro G hG0
      have h0 : sumRange 27 G = G 0 + sumRange 26 (fun i => G (i + 1)) := by
        have hgen : ∀ M, sumRange (M + 1) G = G 0 + sumRange M (fun i => G (i + 1)) := by
          intro M; induction M with
          | zero => simp [sumRange]
          | succ k ih => rw [sumRange_succ (k + 1) G, ih, sumRange_succ]; omega
        exact hgen 26
      rw [h0, hG0, Int.zero_add]
    let G (x : Nat) : Int := if x = 0 then 0 else F x
    have h1 : sumRange 26 (fun i => F (g (i + 1))) = sumRange 26 (fun i => G (g (i + 1))) := by
      apply sumRange_congr; intro i hi
      have hne : g (i + 1) ≠ 0 := fun h0 => by have := (hnz (i + 1) (by omega)).mp h0; omega
      simp [G, hne]
    have h2 : sumRange 26 (fun i => F (i + 1)) = sumRange 26 (fun i => G (i + 1)) := by
      apply sumRange_congr; intro i _; simp [G]
    rw [h1, h2, hshift (fun x => G (g x)) (by simp [G, hg0]), hshift G (by simp [G])]
    exact sumRange_bij G g gInv (fun _ _ => applyAGL3_lt) (fun _ _ => applyAGL3_lt) hL hR
  match b with
  | 0 =>
    simp only [rowsO, List.map_cons, List.map_nil, listSum, Int.add_zero]
    have hstep := hμg [0]
    simp only [List.map_cons, List.map_nil, hg0] at hstep
    exact hstep
  | 1 =>
    simp only [rowsO, List.map_map, Function.comp_def, listSum_rangeList]
    change sumRange 26 (fun i => μBar n μ (R1.map g ++ [i + 1])) = sumRange 26 (fun i => μBar n μ (R1 ++ [i + 1]))
    rw [← hbij26 (fun x => μBar n μ (R1.map g ++ [x]))]
    apply sumRange_congr; intro i _
    exact hμg [i + 1]
  | 2 =>
    simp only [rowsO, List.map_map, Function.comp_def, listSum_rangeList]
    change sumRange 26 (fun i => μBar n μ (R1.map g ++ [0, i + 1])) = sumRange 26 (fun i => μBar n μ (R1 ++ [0, i + 1]))
    rw [← hbij26 (fun x => μBar n μ (R1.map g ++ [0, x]))]
    apply sumRange_congr; intro i _
    have : [0, g (i + 1)] = [0, i + 1].map g := by simp [hg0]
    rw [this, hμg [0, i + 1]]
  | 3 =>
    have hto : ∀ P : List Nat,
        listSum ((rowsO 3).map (fun R2 => μBar n μ (P ++ R2))) =
        sumRange 26 (fun y' => sumRange y' (fun x' =>
          if isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [x' + 1, y' + 1]) else 0)) := by
      intro P
      simp only [rowsO, listSum_flatMap]
      rw [listSum_rangeList]; apply sumRange_congr; intro y' _
      rw [listSum_rangeList]; apply sumRange_congr; intro x' _
      split <;> simp [listSum]
    rw [hto (R1.map g), hto R1]
    have hsym_f : ∀ P : List Nat, ∀ x y, x < 26 → y < 26 →
        (if x ≠ y ∧ isLine3 0 (x + 1) (y + 1) then μBar n μ (P ++ [x + 1, y + 1]) else 0) =
        (if y ≠ x ∧ isLine3 0 (y + 1) (x + 1) then μBar n μ (P ++ [y + 1, x + 1]) else 0) := by
      intro P x y hx hy
      have hl : isLine3 0 (x + 1) (y + 1) = isLine3 0 (y + 1) (x + 1) :=
        isLine3_symm23 (by omega) (by omega)
      have hμ : μBar n μ (P ++ [x + 1, y + 1]) = μBar n μ (P ++ [y + 1, x + 1]) := by
        rw [μBar_canon h (P ++ [x + 1, y + 1]), μBar_canon h (P ++ [y + 1, x + 1])]
        congr 1; exact sortDedup_eq_of_mem_iff (fun z => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind)
      by_cases hc : x ≠ y ∧ isLine3 0 (x + 1) (y + 1) = true
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1.symm, hl ▸ hc.2⟩, hμ]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1.symm, hl.symm ▸ h'.2⟩)]
    have h2L := sumRange_pairs_two 26 (fun x y => if x ≠ y ∧ isLine3 0 (x + 1) (y + 1) then μBar n μ (R1.map g ++ [x + 1, y + 1]) else 0)
      (hsym_f (R1.map g)) (fun x _ => by simp)
    have h2R := sumRange_pairs_two 26 (fun x y => if x ≠ y ∧ isLine3 0 (x + 1) (y + 1) then μBar n μ (R1 ++ [x + 1, y + 1]) else 0)
      (hsym_f R1) (fun x _ => by simp)
    have htrim : ∀ P : List Nat,
        sumRange 26 (fun y' => sumRange y' (fun x' => if x' ≠ y' ∧ isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [x' + 1, y' + 1]) else 0)) =
        sumRange 26 (fun y' => sumRange y' (fun x' => if isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [x' + 1, y' + 1]) else 0)) := by
      intro P; apply sumRange_congr; intro y' _; apply sumRange_congr; intro x' hx'
      have hne : x' ≠ y' := by omega
      simp [hne]
    have heq2 : sumRange 26 (fun y' => sumRange 26 (fun x' =>
        if x' ≠ y' ∧ isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [x' + 1, y' + 1]) else 0)) =
        sumRange 26 (fun y' => sumRange 26 (fun x' =>
          if x' ≠ y' ∧ isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1 ++ [x' + 1, y' + 1]) else 0)) := by
      have hshift2 : ∀ F : Nat → Nat → Int,
          sumRange 26 (fun y' => sumRange 26 (fun x' => F (g (x' + 1)) (g (y' + 1)))) =
          sumRange 26 (fun y' => sumRange 26 (fun x' => F (x' + 1) (y' + 1))) := by
        intro F
        rw [hbij26 (fun y => sumRange 26 (fun x' => F (g (x' + 1)) y))]
        apply sumRange_congr; intro y' _
        exact hbij26 (fun x => F x (y' + 1))
      have hpad : sumRange 26 (fun y' => sumRange 26 (fun x' =>
          if x' ≠ y' ∧ isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [x' + 1, y' + 1]) else 0)) =
          sumRange 26 (fun y' => sumRange 26 (fun x' =>
            if x' + 1 ≠ y' + 1 ∧ isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [x' + 1, y' + 1]) else 0)) := by
        apply sumRange_congr; intro y' _; apply sumRange_congr; intro x' _
        simp only [ne_eq, Nat.add_right_cancel_iff]
      rw [hpad, ← hshift2 (fun x y => if x ≠ y ∧ isLine3 0 x y then μBar n μ (R1.map g ++ [x, y]) else 0)]
      apply sumRange_congr; intro y' hy'; apply sumRange_congr; intro x' hx'
      have hne_iff : g (x' + 1) ≠ g (y' + 1) ↔ x' ≠ y' := by
        constructor
        · intro h1 heq; apply h1; rw [heq]
        · intro h1 heq; apply h1
          have := congrArg gInv heq; rw [hL _ (by omega), hL _ (by omega)] at this; omega
      rw [hlin0_pres (x' + 1) (y' + 1) (by omega) (by omega)]
      by_cases hc : x' ≠ y' ∧ isLine3 0 (x' + 1) (y' + 1) = true
      · rw [ite_eq_left ⟨hne_iff.mpr hc.1, hc.2⟩, ite_eq_left hc]; exact hμg [x' + 1, y' + 1]
      · rw [ite_eq_right (fun h' => hc ⟨hne_iff.mp h'.1, h'.2⟩), ite_eq_right hc]
    rw [htrim (R1.map g)] at h2L; rw [htrim R1] at h2R; omega
  | 4 =>
    have hto : ∀ P : List Nat,
        listSum ((rowsO 4).map (fun R2 => μBar n μ (P ++ R2))) =
        sumRange 26 (fun y' => sumRange y' (fun x' =>
          if !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [x' + 1, y' + 1]) else 0)) := by
      intro P
      simp only [rowsO, listSum_flatMap]
      rw [listSum_rangeList]; apply sumRange_congr; intro y' _
      rw [listSum_rangeList]; apply sumRange_congr; intro x' _
      split <;> simp [listSum]
    rw [hto (R1.map g), hto R1]
    have hsym_f : ∀ P : List Nat, ∀ x y, x < 26 → y < 26 →
        (if x ≠ y ∧ !isLine3 0 (x + 1) (y + 1) then μBar n μ (P ++ [x + 1, y + 1]) else 0) =
        (if y ≠ x ∧ !isLine3 0 (y + 1) (x + 1) then μBar n μ (P ++ [y + 1, x + 1]) else 0) := by
      intro P x y hx hy
      have hl : isLine3 0 (x + 1) (y + 1) = isLine3 0 (y + 1) (x + 1) :=
        isLine3_symm23 (by omega) (by omega)
      have hμ : μBar n μ (P ++ [x + 1, y + 1]) = μBar n μ (P ++ [y + 1, x + 1]) := by
        rw [μBar_canon h (P ++ [x + 1, y + 1]), μBar_canon h (P ++ [y + 1, x + 1])]
        congr 1; exact sortDedup_eq_of_mem_iff (fun z => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind)
      by_cases hc : x ≠ y ∧ (!isLine3 0 (x + 1) (y + 1)) = true
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1.symm, hl ▸ hc.2⟩, hμ]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1.symm, hl.symm ▸ h'.2⟩)]
    have h2L := sumRange_pairs_two 26 (fun x y => if x ≠ y ∧ !isLine3 0 (x + 1) (y + 1) then μBar n μ (R1.map g ++ [x + 1, y + 1]) else 0)
      (hsym_f (R1.map g)) (fun x _ => by simp)
    have h2R := sumRange_pairs_two 26 (fun x y => if x ≠ y ∧ !isLine3 0 (x + 1) (y + 1) then μBar n μ (R1 ++ [x + 1, y + 1]) else 0)
      (hsym_f R1) (fun x _ => by simp)
    have heq2 : sumRange 26 (fun y' => sumRange 26 (fun x' =>
        if x' ≠ y' ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [x' + 1, y' + 1]) else 0)) =
        sumRange 26 (fun y' => sumRange 26 (fun x' =>
          if x' ≠ y' ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1 ++ [x' + 1, y' + 1]) else 0)) := by
      have hshift2 : ∀ F : Nat → Nat → Int,
          sumRange 26 (fun y' => sumRange 26 (fun x' => F (g (x' + 1)) (g (y' + 1)))) =
          sumRange 26 (fun y' => sumRange 26 (fun x' => F (x' + 1) (y' + 1))) := by
        intro F
        rw [hbij26 (fun y => sumRange 26 (fun x' => F (g (x' + 1)) y))]
        apply sumRange_congr; intro y' _; exact hbij26 (fun x => F x (y' + 1))
      have hpad : sumRange 26 (fun y' => sumRange 26 (fun x' =>
          if x' ≠ y' ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [x' + 1, y' + 1]) else 0)) =
          sumRange 26 (fun y' => sumRange 26 (fun x' =>
            if x' + 1 ≠ y' + 1 ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [x' + 1, y' + 1]) else 0)) := by
        apply sumRange_congr; intro y' _; apply sumRange_congr; intro x' _
        simp only [ne_eq, Nat.add_right_cancel_iff]
      rw [hpad, ← hshift2 (fun x y => if x ≠ y ∧ !isLine3 0 x y then μBar n μ (R1.map g ++ [x, y]) else 0)]
      apply sumRange_congr; intro y' hy'; apply sumRange_congr; intro x' hx'
      have hne_iff : g (x' + 1) ≠ g (y' + 1) ↔ x' ≠ y' :=
        ⟨fun h1 heq => h1 (by rw [heq]), fun h1 heq => h1 (by have := congrArg gInv heq; rw [hL _ (by omega), hL _ (by omega)] at this; omega)⟩
      rw [hlin0_pres (x' + 1) (y' + 1) (by omega) (by omega)]
      by_cases hc : x' ≠ y' ∧ (!isLine3 0 (x' + 1) (y' + 1)) = true
      · rw [ite_eq_left ⟨hne_iff.mpr hc.1, hc.2⟩, ite_eq_left hc]; exact hμg [x' + 1, y' + 1]
      · rw [ite_eq_right (fun h' => hc ⟨hne_iff.mp h'.1, h'.2⟩), ite_eq_right hc]
    have htrim : ∀ P : List Nat,
        sumRange 26 (fun y' => sumRange y' (fun x' => if x' ≠ y' ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [x' + 1, y' + 1]) else 0)) =
        sumRange 26 (fun y' => sumRange y' (fun x' => if !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [x' + 1, y' + 1]) else 0)) := by
      intro P; apply sumRange_congr; intro y' _; apply sumRange_congr; intro x' hx'
      have hne : x' ≠ y' := by omega
      simp [hne]
    rw [htrim (R1.map g)] at h2L; rw [htrim R1] at h2R; omega
  | 5 =>
    have hto : ∀ P : List Nat,
        listSum ((rowsO 5).map (fun R2 => μBar n μ (P ++ R2))) =
        sumRange 26 (fun y' => sumRange y' (fun x' =>
          if !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [0, x' + 1, y' + 1]) else 0)) := by
      intro P
      simp only [rowsO, listSum_flatMap]
      rw [listSum_rangeList]; apply sumRange_congr; intro y' _
      rw [listSum_rangeList]; apply sumRange_congr; intro x' _
      split <;> simp [listSum]
    rw [hto (R1.map g), hto R1]
    have hsym_f : ∀ P : List Nat, ∀ x y, x < 26 → y < 26 →
        (if x ≠ y ∧ !isLine3 0 (x + 1) (y + 1) then μBar n μ (P ++ [0, x + 1, y + 1]) else 0) =
        (if y ≠ x ∧ !isLine3 0 (y + 1) (x + 1) then μBar n μ (P ++ [0, y + 1, x + 1]) else 0) := by
      intro P x y hx hy
      have hl : isLine3 0 (x + 1) (y + 1) = isLine3 0 (y + 1) (x + 1) :=
        isLine3_symm23 (by omega) (by omega)
      have hμ : μBar n μ (P ++ [0, x + 1, y + 1]) = μBar n μ (P ++ [0, y + 1, x + 1]) := by
        rw [μBar_canon h (P ++ [0, x + 1, y + 1]), μBar_canon h (P ++ [0, y + 1, x + 1])]
        congr 1; exact sortDedup_eq_of_mem_iff (fun z => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind)
      by_cases hc : x ≠ y ∧ (!isLine3 0 (x + 1) (y + 1)) = true
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1.symm, hl ▸ hc.2⟩, hμ]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1.symm, hl.symm ▸ h'.2⟩)]
    have h2L := sumRange_pairs_two 26 (fun x y => if x ≠ y ∧ !isLine3 0 (x + 1) (y + 1) then μBar n μ (R1.map g ++ [0, x + 1, y + 1]) else 0)
      (hsym_f (R1.map g)) (fun x _ => by simp)
    have h2R := sumRange_pairs_two 26 (fun x y => if x ≠ y ∧ !isLine3 0 (x + 1) (y + 1) then μBar n μ (R1 ++ [0, x + 1, y + 1]) else 0)
      (hsym_f R1) (fun x _ => by simp)
    have heq2 : sumRange 26 (fun y' => sumRange 26 (fun x' =>
        if x' ≠ y' ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [0, x' + 1, y' + 1]) else 0)) =
        sumRange 26 (fun y' => sumRange 26 (fun x' =>
          if x' ≠ y' ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1 ++ [0, x' + 1, y' + 1]) else 0)) := by
      have hshift2 : ∀ F : Nat → Nat → Int,
          sumRange 26 (fun y' => sumRange 26 (fun x' => F (g (x' + 1)) (g (y' + 1)))) =
          sumRange 26 (fun y' => sumRange 26 (fun x' => F (x' + 1) (y' + 1))) := by
        intro F
        rw [hbij26 (fun y => sumRange 26 (fun x' => F (g (x' + 1)) y))]
        apply sumRange_congr; intro y' _; exact hbij26 (fun x => F x (y' + 1))
      have hpad : sumRange 26 (fun y' => sumRange 26 (fun x' =>
          if x' ≠ y' ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [0, x' + 1, y' + 1]) else 0)) =
          sumRange 26 (fun y' => sumRange 26 (fun x' =>
            if x' + 1 ≠ y' + 1 ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (R1.map g ++ [0, x' + 1, y' + 1]) else 0)) := by
        apply sumRange_congr; intro y' _; apply sumRange_congr; intro x' _
        simp only [ne_eq, Nat.add_right_cancel_iff]
      rw [hpad, ← hshift2 (fun x y => if x ≠ y ∧ !isLine3 0 x y then μBar n μ (R1.map g ++ [0, x, y]) else 0)]
      apply sumRange_congr; intro y' hy'; apply sumRange_congr; intro x' hx'
      have hne_iff : g (x' + 1) ≠ g (y' + 1) ↔ x' ≠ y' :=
        ⟨fun h1 heq => h1 (by rw [heq]), fun h1 heq => h1 (by have := congrArg gInv heq; rw [hL _ (by omega), hL _ (by omega)] at this; omega)⟩
      rw [hlin0_pres (x' + 1) (y' + 1) (by omega) (by omega)]
      by_cases hc : x' ≠ y' ∧ (!isLine3 0 (x' + 1) (y' + 1)) = true
      · rw [ite_eq_left ⟨hne_iff.mpr hc.1, hc.2⟩, ite_eq_left hc]
        have : [0, g (x' + 1), g (y' + 1)] = [0, x' + 1, y' + 1].map g := by simp [hg0]
        rw [this]; exact hμg [0, x' + 1, y' + 1]
      · rw [ite_eq_right (fun h' => hc ⟨hne_iff.mp h'.1, h'.2⟩), ite_eq_right hc]
    have htrim : ∀ P : List Nat,
        sumRange 26 (fun y' => sumRange y' (fun x' => if x' ≠ y' ∧ !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [0, x' + 1, y' + 1]) else 0)) =
        sumRange 26 (fun y' => sumRange y' (fun x' => if !isLine3 0 (x' + 1) (y' + 1) then μBar n μ (P ++ [0, x' + 1, y' + 1]) else 0)) := by
      intro P; apply sumRange_congr; intro y' _; apply sumRange_congr; intro x' hx'
      have hne : x' ≠ y' := by omega
      simp [hne]
    rw [htrim (R1.map g)] at h2L; rw [htrim R1] at h2R; omega
  | 6 =>
    let H (P : List Nat) (x y z : Nat) : Int :=
      if x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ isLine3 x y z = false
      then μBar n μ (P ++ [x, y, z]) else 0
    have hto : ∀ P : List Nat,
        listSum ((rowsO 6).map (fun R2 => μBar n μ (P ++ R2))) =
        sumRange 27 (fun z => sumRange z (fun y => sumRange y (fun x => H P x y z))) := by
      intro P
      simp only [rowsO, listSum_flatMap]
      rw [listSum_rangeList]; apply sumRange_congr; intro z _
      rw [listSum_rangeList]; apply sumRange_congr; intro y hy
      by_cases hy0 : y = 0
      · subst hy0; simp [listSum, sumRange]
      · have hy0b : (y == 0) = false := beq_false_of_ne hy0
        simp only [hy0b, Bool.false_eq_true, ite_false, listSum_flatMap]
        rw [listSum_rangeList]; apply sumRange_congr; intro x hx
        by_cases hx0 : x = 0
        · subst hx0; simp [H, listSum]
        · have hx0b : (x == 0) = false := beq_false_of_ne hx0
          simp only [hx0b, Bool.false_or]
          cases hlin : isLine3 x y z with
          | true => simp [H, hlin, listSum]
          | false =>
            have hcond : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ isLine3 x y z = false := by
              refine ⟨hx0, hy0, by omega, by omega, by omega, by omega, hlin⟩
            simp [H, hcond, listSum]
    rw [hto (R1.map g), hto R1]
    have hsym12 : ∀ P x y z, x < 27 → y < 27 → z < 27 → H P x y z = H P y x z := by
      intro P x y z _ _ _
      have hl : isLine3 x y z = isLine3 y x z := isLine3_symm12 x y z
      have hμ : μBar n μ (P ++ [x, y, z]) = μBar n μ (P ++ [y, x, z]) := by
        rw [μBar_canon h (P ++ [x, y, z]), μBar_canon h (P ++ [y, x, z])]
        congr 1; exact sortDedup_eq_of_mem_iff (fun u => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind)
      dsimp only [H]
      by_cases hc : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ isLine3 x y z = false
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1.symm, hc.2.2.2.2.2.1, hc.2.2.2.2.1, hl ▸ hc.2.2.2.2.2.2⟩, hμ]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.2.1, h'.1, h'.2.2.1, h'.2.2.2.1.symm, h'.2.2.2.2.2.1, h'.2.2.2.2.1, hl.symm ▸ h'.2.2.2.2.2.2⟩)]
    have hsym23 : ∀ P x y z, x < 27 → y < 27 → z < 27 → H P x y z = H P x z y := by
      intro P x y z _ hy hz
      have hl : isLine3 x y z = isLine3 x z y := isLine3_symm23 hy hz
      have hμ : μBar n μ (P ++ [x, y, z]) = μBar n μ (P ++ [x, z, y]) := by
        rw [μBar_canon h (P ++ [x, y, z]), μBar_canon h (P ++ [x, z, y])]
        congr 1; exact sortDedup_eq_of_mem_iff (fun u => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind)
      dsimp only [H]
      by_cases hc : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ isLine3 x y z = false
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.2.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.1.symm, hl ▸ hc.2.2.2.2.2.2⟩, hμ]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.1.symm, hl.symm ▸ h'.2.2.2.2.2.2⟩)]
    have h6L := sumRange_triples_six 27 (H (R1.map g)) (hsym12 _) (hsym23 _) (fun x z _ _ => by simp [H])
    have h6R := sumRange_triples_six 27 (H R1) (hsym12 _) (hsym23 _) (fun x z _ _ => by simp [H])
    have heq6 : sumRange 27 (fun z => sumRange 27 (fun y => sumRange 27 (fun x => H (R1.map g) x y z))) =
        sumRange 27 (fun z => sumRange 27 (fun y => sumRange 27 (fun x => H R1 x y z))) := by
      rw [← sumRange_bij (fun z => sumRange 27 (fun y => sumRange 27 (fun x => H (R1.map g) x y z)))
            g gInv (fun _ _ => applyAGL3_lt) (fun _ _ => applyAGL3_lt) hL hR]
      apply sumRange_congr; intro z hz
      rw [← sumRange_bij (fun y => sumRange 27 (fun x => H (R1.map g) x y (g z)))
            g gInv (fun _ _ => applyAGL3_lt) (fun _ _ => applyAGL3_lt) hL hR]
      apply sumRange_congr; intro y hy
      rw [← sumRange_bij (fun x => H (R1.map g) x (g y) (g z))
            g gInv (fun _ _ => applyAGL3_lt) (fun _ _ => applyAGL3_lt) hL hR]
      apply sumRange_congr; intro x hx
      dsimp only [H]
      have hinj : ∀ u v, u < 27 → v < 27 → (g u = g v ↔ u = v) := fun u v hu hv =>
        ⟨fun heq => by have := congrArg gInv heq; rw [hL u hu, hL v hv] at this; exact this, fun heq => by rw [heq]⟩
      rw [hlin_pres x y z hx hy hz]
      have hiff : (g x ≠ 0 ∧ g y ≠ 0 ∧ g z ≠ 0 ∧ g x ≠ g y ∧ g x ≠ g z ∧ g y ≠ g z ∧ isLine3 x y z = false) ↔
                  (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ isLine3 x y z = false) := by
        simp only [ne_eq, hnz x hx, hnz y hy, hnz z hz,
          hinj x y hx hy, hinj x z hx hz, hinj y z hy hz]
      by_cases hc : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ isLine3 x y z = false
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; exact hμg [x, y, z]
      · rw [ite_eq_right (fun h' => hc (hiff.mp h')), ite_eq_right hc]
    omega
  | _ + 7 => simp [rowsO, listSum]

/-- `AGL(2, 3)` invariance of the plane-orbit sum `listSum ((rowsP b).map (fun R2 => μBar (R1 ++ R2)))`! -/
private theorem sum_rowsP_agl2_inv {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    {p0 v1 v2 : Nat} (hp : p0 < 9) (hv1 : v1 < 9) (hv2 : v2 < 9)
    (hind : isLinIndep3F3 v1 v2 9 = true) (R1 : List Nat) (b : Nat) :
    listSum ((rowsP b).map (fun R2 => μBar n μ (R1.map (applyAGL3 p0 v1 v2 9) ++ R2))) =
    listSum ((rowsP b).map (fun R2 => μBar n μ (R1 ++ R2))) := by
  let g := applyAGL3 p0 v1 v2 9
  let inv := invAGL3 p0 v1 v2 9
  let gInv := applyAGL3 inv.1 inv.2.1 inv.2.2.1 inv.2.2.2
  have hinv := invAGL3_left_right (p0 := p0) (by omega) hind
  have hsm9 : ∀ c v, v < 9 → smul3 c v < 9 := by
    intro c v hv; unfold smul3
    have hv9 : (v / 9) % 3 = 0 := by omega
    split
    · omega
    · omega
    · rw [hv9]; omega
  have hadd9 : ∀ a b, a < 9 → b < 9 → add3 a b < 9 := fun a b ha hb => by unfold add3; omega
  have hsm0 : ∀ v, smul3 0 v = 0 := fun _ => rfl
  have hg9 : ∀ x, x < 9 → g x < 9 := by
    intro x hx
    have hx9 : (x / 9) % 3 = 0 := by omega
    unfold g applyAGL3; rw [hx9]
    exact hadd9 _ _ hp (hadd9 _ _ (hsm9 _ _ hv1) (hadd9 _ _ (hsm9 _ _ hv2) (by rw [hsm0]; decide)))
  have hinv9 : ∀ y, y < 9 → gInv y < 9 := by
    intro y hy
    have hchk : (List.range 9).all (fun a => (List.range 9).all (fun b =>
        let u := invMat3F3 a b 9; u.1 < 9 && u.2.1 < 9)) = true := by decide
    have hu12 := List.all_eq_true.mp (List.all_eq_true.mp hchk v1 (List.mem_range.mpr hv1)) v2 (List.mem_range.mpr hv2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu12
    have hq0_9 : inv.1 < 9 := by
      dsimp only [inv, invAGL3, applyAGL3]
      have hp9 : (p0 / 9) % 3 = 0 := by omega
      rw [hp9]
      exact hsm9 2 _ (hadd9 _ _ (by decide) (hadd9 _ _ (hsm9 _ _ hu12.1) (hadd9 _ _ (hsm9 _ _ hu12.2) (by rw [hsm0]; decide))))
    have hy9 : (y / 9) % 3 = 0 := by omega
    dsimp only [gInv, applyAGL3]; rw [hy9]
    exact hadd9 _ _ hq0_9 (hadd9 _ _ (hsm9 _ _ hu12.1) (hadd9 _ _ (hsm9 _ _ hu12.2) (by rw [hsm0]; decide)))
  have hL : ∀ x, x < 9 → gInv (g x) = x := fun x hx => hinv.2.2.2.2.2.1 x (by omega)
  have hR : ∀ y, y < 9 → g (gInv y) = y := fun y hy => hinv.2.2.2.2.2.2 y (by omega)
  have hμg : ∀ R2, μBar n μ (R1.map g ++ R2.map g) = μBar n μ (R1 ++ R2) := fun R2 => by
    rw [← List.map_append]; exact μBar_agl3_inv p0 v1 v2 9 (by omega) hind (R1 ++ R2)
  have hlin_pres : ∀ x y z, x < 9 → y < 9 → z < 9 → isLine3 (g x) (g y) (g z) = isLine3 x y z := by
    intro x y z hx hy hz
    unfold isLine3
    rw [← applyAGL3_third3 (by omega) (by omega) (by omega) (by decide)]
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    constructor
    · intro heq; have := congrArg gInv heq
      dsimp only [gInv, g] at this
      rw [hinv.2.2.2.2.2.1 (third3 x y) (third3_lt_27 x y), hinv.2.2.2.2.2.1 z (by omega)] at this; exact this
    · intro heq; rw [heq]
  match b with
  | 0 =>
    simp only [rowsP, List.map_map, Function.comp_def, listSum_rangeList]
    change sumRange 9 (fun x => μBar n μ (R1.map g ++ [x])) = sumRange 9 (fun x => μBar n μ (R1 ++ [x]))
    rw [← sumRange_bij (fun x => μBar n μ (R1.map g ++ [x])) g gInv hg9 hinv9 hL hR]
    apply sumRange_congr; intro x _; exact hμg [x]
  | 1 =>
    have hto : ∀ P : List Nat,
        listSum ((rowsP 1).map (fun R2 => μBar n μ (P ++ R2))) =
        sumRange 9 (fun j => sumRange j (fun i => μBar n μ (P ++ [i, j]))) := by
      intro P
      simp only [rowsP, listSum_flatMap, List.map_map, Function.comp_def, listSum_rangeList]
    rw [hto (R1.map g), hto R1]
    let H (P : List Nat) (i j : Nat) : Int := if i = j then 0 else μBar n μ (P ++ [i, j])
    have hsym : ∀ P i j, i < 9 → j < 9 → H P i j = H P j i := by
      intro P i j _ _
      dsimp only [H]
      by_cases h1 : i = j
      · subst h1; simp
      · have h2 : j ≠ i := Ne.symm h1
        rw [ite_eq_right h1, ite_eq_right h2, μBar_canon h (P ++ [i, j]), μBar_canon h (P ++ [j, i])]
        congr 1; exact sortDedup_eq_of_mem_iff (fun z => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind)
    have h2L := sumRange_pairs_two 9 (H (R1.map g)) (hsym _) (fun x _ => by simp [H])
    have h2R := sumRange_pairs_two 9 (H R1) (hsym _) (fun x _ => by simp [H])
    have htrim : ∀ P, sumRange 9 (fun j => sumRange j (fun i => H P i j)) =
        sumRange 9 (fun j => sumRange j (fun i => μBar n μ (P ++ [i, j]))) := by
      intro P; apply sumRange_congr; intro j _; apply sumRange_congr; intro i hi
      dsimp only [H]; rw [ite_eq_right (by omega)]
    rw [htrim (R1.map g)] at h2L; rw [htrim R1] at h2R
    have heq2 : sumRange 9 (fun j => sumRange 9 (fun i => H (R1.map g) i j)) =
        sumRange 9 (fun j => sumRange 9 (fun i => H R1 i j)) := by
      rw [← sumRange_bij (fun j => sumRange 9 (fun i => H (R1.map g) i j)) g gInv hg9 hinv9 hL hR]
      apply sumRange_congr; intro j hj
      rw [← sumRange_bij (fun i => H (R1.map g) i (g j)) g gInv hg9 hinv9 hL hR]
      apply sumRange_congr; intro i hi
      dsimp only [H]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : g i ≠ g j := fun heq => hij (by have := congrArg gInv heq; rw [hL i hi, hL j hj] at this; exact this)
        rw [ite_eq_right hne, ite_eq_right hij]; exact hμg [i, j]
    omega
  | 2 =>
    let H (P : List Nat) (i j k : Nat) : Int :=
      if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ isLine3 i j k = false then μBar n μ (P ++ [i, j, k]) else 0
    have hto : ∀ P : List Nat,
        listSum ((rowsP 2).map (fun R2 => μBar n μ (P ++ R2))) =
        sumRange 9 (fun k => sumRange k (fun j => sumRange j (fun i => H P i j k))) := by
      intro P
      simp only [rowsP, listSum_flatMap]
      rw [listSum_rangeList]; apply sumRange_congr; intro k _
      rw [listSum_rangeList]; apply sumRange_congr; intro j hj
      rw [listSum_rangeList]; apply sumRange_congr; intro i hi
      cases hlin : isLine3 i j k with
      | true => simp [H, hlin, listSum]
      | false =>
        have hc : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ isLine3 i j k = false := ⟨by omega, by omega, by omega, hlin⟩
        simp [H, hc, listSum]
    rw [hto (R1.map g), hto R1]
    have hs12 : ∀ P i j k, i < 9 → j < 9 → k < 9 → H P i j k = H P j i k := by
      intro P i j k _ _ _
      have hl : isLine3 i j k = isLine3 j i k := isLine3_symm12 i j k
      have hμ : μBar n μ (P ++ [i, j, k]) = μBar n μ (P ++ [j, i, k]) := by
        rw [μBar_canon h (P ++ [i, j, k]), μBar_canon h (P ++ [j, i, k])]
        congr 1; exact sortDedup_eq_of_mem_iff (fun z => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind)
      dsimp only [H]
      by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ isLine3 i j k = false
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1.symm, hc.2.2.1, hc.2.1, hl ▸ hc.2.2.2⟩, hμ]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1.symm, h'.2.2.1, h'.2.1, hl.symm ▸ h'.2.2.2⟩)]
    have hs23 : ∀ P i j k, i < 9 → j < 9 → k < 9 → H P i j k = H P i k j := by
      intro P i j k _ hj hk
      have hl : isLine3 i j k = isLine3 i k j := isLine3_symm23 (by omega) (by omega)
      have hμ : μBar n μ (P ++ [i, j, k]) = μBar n μ (P ++ [i, k, j]) := by
        rw [μBar_canon h (P ++ [i, j, k]), μBar_canon h (P ++ [i, k, j])]
        congr 1; exact sortDedup_eq_of_mem_iff (fun z => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; grind)
      dsimp only [H]
      by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ isLine3 i j k = false
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.2.1, hc.1, hc.2.2.1.symm, hl ▸ hc.2.2.2⟩, hμ]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.2.1, h'.1, h'.2.2.1.symm, hl.symm ▸ h'.2.2.2⟩)]
    have h6L := sumRange_triples_six 9 (H (R1.map g)) (hs12 _) (hs23 _) (fun x z _ _ => by simp [H])
    have h6R := sumRange_triples_six 9 (H R1) (hs12 _) (hs23 _) (fun x z _ _ => by simp [H])
    have heq6 : sumRange 9 (fun k => sumRange 9 (fun j => sumRange 9 (fun i => H (R1.map g) i j k))) =
        sumRange 9 (fun k => sumRange 9 (fun j => sumRange 9 (fun i => H R1 i j k))) := by
      rw [← sumRange_bij (fun k => sumRange 9 (fun j => sumRange 9 (fun i => H (R1.map g) i j k))) g gInv hg9 hinv9 hL hR]
      apply sumRange_congr; intro k hk
      rw [← sumRange_bij (fun j => sumRange 9 (fun i => H (R1.map g) i j (g k))) g gInv hg9 hinv9 hL hR]
      apply sumRange_congr; intro j hj
      rw [← sumRange_bij (fun i => H (R1.map g) i (g j) (g k)) g gInv hg9 hinv9 hL hR]
      apply sumRange_congr; intro i hi
      dsimp only [H]
      have hinj : ∀ u v, u < 9 → v < 9 → (g u = g v ↔ u = v) := fun u v hu hv =>
        ⟨fun heq => by have := congrArg gInv heq; rw [hL u hu, hL v hv] at this; exact this, fun heq => by rw [heq]⟩
      rw [hlin_pres i j k hi hj hk]
      have hiff : (g i ≠ g j ∧ g i ≠ g k ∧ g j ≠ g k ∧ isLine3 i j k = false) ↔
                  (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ isLine3 i j k = false) := by
        simp only [ne_eq, hinj i j hi hj, hinj i k hi hk, hinj j k hj hk]
      by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ isLine3 i j k = false
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; exact hμg [i, j, k]
      · rw [ite_eq_right (fun h' => hc (hiff.mp h')), ite_eq_right hc]
    omega
  | _ + 3 => simp [rowsP, listSum]

/-- Exact `countOrbSmall` / `countOrb6` / `countPlaneOrb` linkage to `listSum ((rowsO b).map ...)`. -/
private theorem sum_rowsO_eq_dot10 {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    (rep : List Nat) (hrep_ne : 1 ≤ rep.length) (hrep_le : rep.length ≤ 3) (hrep_27 : ∀ x ∈ rep, x < 27)
    (b : Nat) :
    listSum ((rowsO b).map (fun R2 => μBar n μ (rep ++ R2))) =
    dot10 (if b < 6 then countOrbSmall rep b else if b = 6 then countOrb6 rep else Vec10.zero)
      (fun k => μBar n μ (canonRep10 k)) := by
  have hterm : ∀ R2 : List Nat, 1 ≤ R2.length → R2.length ≤ 3 → IsSortedStrict R2 → (∀ x ∈ R2, x < 27) →
      μBar n μ (rep ++ R2) = dot10 (Vec10.unit (capOrb10 (unionS rep R2))) (fun k => μBar n μ (canonRep10 k)) := by
    intro R2 h1 h3 hst h27
    have hu : unionS rep R2 = sortDedup (rep ++ R2) := unionS_eq_sortDedup_append rep R2 (sortDedup_of_strict hst)
    rw [μBar_canon h (rep ++ R2), ← hu]
    have hge1 : 1 ≤ (unionS rep R2).length := by
      cases hrep_eq : rep with
      | nil => rw [hrep_eq] at hrep_ne; simp at hrep_ne
      | cons a _ =>
        have hmem : a ∈ unionS rep R2 := by rw [hu, mem_sortDedup, hrep_eq]; simp
        cases hu' : unionS rep R2 with
        | nil => rw [hu'] at hmem; simp at hmem
        | cons _ _ => rw [← hrep_eq, hu']; simp
    have hle6 : (unionS rep R2).length ≤ 6 := by
      rw [hu]; have := sortDedup_length_le (rep ++ R2); simp at this; omega
    have hstU : IsSortedStrict (unionS rep R2) := by rw [hu]; exact sortDedup_strict _
    have h27U : ∀ x ∈ unionS rep R2, x < 27 := by
      intro x hx; rw [hu, mem_sortDedup, List.mem_append] at hx
      rcases hx with h' | h'; exact hrep_27 x h'; exact h27 x h'
    exact μBar_eq_orbitVal h (unionS rep R2) hge1 hle6 hstU h27U
  match b with
  | 0 =>
    simp only [show (0 : Nat) < 6 by decide, ite_true, rowsO, countOrbSmall, List.map_cons, List.map_nil, listSum, Int.add_zero]
    exact hterm [0] (by decide) (by decide) trivial (fun x hx => by simp at hx; omega)
  | 1 =>
    simp only [show (1 : Nat) < 6 by decide, ite_true, rowsO, countOrbSmall, List.map_map,
      listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro i hi
    exact hterm [i + 1] (by simp) (by simp) trivial (fun x hx => by simp at hx; omega)
  | 2 =>
    simp only [show (2 : Nat) < 6 by decide, ite_true, rowsO, countOrbSmall, List.map_map,
      listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro i hi
    exact hterm [0, i + 1] (by simp) (by simp) ⟨by omega, trivial⟩ (fun x hx => by simp at hx; omega)
  | 3 =>
    simp only [show (3 : Nat) < 6 by decide, ite_true, rowsO, countOrbSmall, listSum_flatMap,
      listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro y' hy'; apply sumRange_congr; intro x' hx'
    split
    · simp only [List.map_cons, List.map_nil, listSum, Int.add_zero]
      exact hterm [x' + 1, y' + 1] (by simp) (by simp) ⟨by omega, trivial⟩ (fun x hx => by simp at hx; omega)
    · simp [listSum, dot10_zero]
  | 4 =>
    simp only [show (4 : Nat) < 6 by decide, ite_true, rowsO, countOrbSmall, listSum_flatMap,
      listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro y' hy'; apply sumRange_congr; intro x' hx'
    split
    · simp only [List.map_cons, List.map_nil, listSum, Int.add_zero]
      exact hterm [x' + 1, y' + 1] (by simp) (by simp) ⟨by omega, trivial⟩ (fun x hx => by simp at hx; omega)
    · simp [listSum, dot10_zero]
  | 5 =>
    simp only [show (5 : Nat) < 6 by decide, ite_true, rowsO, countOrbSmall, listSum_flatMap,
      listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro y' hy'; apply sumRange_congr; intro x' hx'
    split
    · simp only [List.map_cons, List.map_nil, listSum, Int.add_zero]
      exact hterm [0, x' + 1, y' + 1] (by simp) (by simp) ⟨by omega, by omega, trivial⟩ (fun x hx => by simp at hx; omega)
    · simp [listSum, dot10_zero]
  | 6 =>
    simp only [show ¬((6 : Nat) < 6) by decide, ite_false, ite_true, rowsO, countOrb6, countOrb6Slice,
      listSum_flatMap, listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro z hz; apply sumRange_congr; intro y hy
    by_cases hy0 : y = 0
    · subst hy0; simp [listSum, dot10_zero]
    · have hy0b : (y == 0) = false := beq_false_of_ne hy0
      simp only [hy0b, Bool.false_eq_true, ite_false, listSum_flatMap, listSum_rangeList, dot10_sumVec10]
      apply sumRange_congr; intro x hx
      by_cases hx0 : (x == 0 || isLine3 x y z) = true
      · simp [hx0, listSum, dot10_zero]
      · have hx0f : (x == 0 || isLine3 x y z) = false := Bool.eq_false_iff.mpr hx0
        simp only [hx0f, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, listSum, Int.add_zero]
        exact hterm [x, y, z] (by simp) (by simp) ⟨by omega, by omega, trivial⟩ (fun u hu => by simp at hu; omega)
  | m + 7 =>
    simp only [show ¬(m + 7 < 6) by omega, show ¬(m + 7 = 6) by omega, ite_false, rowsO, List.map_nil, listSum, dot10_zero]

private theorem sum_rowsP_eq_dot10 {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    (rep : List Nat) (hrep_ne : 1 ≤ rep.length) (hrep_le : rep.length ≤ 3) (hrep_27 : ∀ x ∈ rep, x < 27)
    (b : Nat) :
    listSum ((rowsP b).map (fun R2 => μBar n μ (rep ++ R2))) =
    dot10 (countPlaneOrb rep b) (fun k => μBar n μ (canonRep10 k)) := by
  have hterm : ∀ R2 : List Nat, 1 ≤ R2.length → R2.length ≤ 3 → IsSortedStrict R2 → (∀ x ∈ R2, x < 27) →
      μBar n μ (rep ++ R2) = dot10 (Vec10.unit (capOrb10 (unionS rep R2))) (fun k => μBar n μ (canonRep10 k)) := by
    intro R2 h1 h3 hst h27
    have hu : unionS rep R2 = sortDedup (rep ++ R2) := unionS_eq_sortDedup_append rep R2 (sortDedup_of_strict hst)
    rw [μBar_canon h (rep ++ R2), ← hu]
    have hge1 : 1 ≤ (unionS rep R2).length := by
      cases hrep_eq : rep with
      | nil => rw [hrep_eq] at hrep_ne; simp at hrep_ne
      | cons a _ =>
        have hmem : a ∈ unionS rep R2 := by rw [hu, mem_sortDedup, hrep_eq]; simp
        cases hu' : unionS rep R2 with
        | nil => rw [hu'] at hmem; simp at hmem
        | cons _ _ => rw [← hrep_eq, hu']; simp
    have hle6 : (unionS rep R2).length ≤ 6 := by
      rw [hu]; have := sortDedup_length_le (rep ++ R2); simp at this; omega
    have hstU : IsSortedStrict (unionS rep R2) := by rw [hu]; exact sortDedup_strict _
    have h27U : ∀ x ∈ unionS rep R2, x < 27 := by
      intro x hx; rw [hu, mem_sortDedup, List.mem_append] at hx
      rcases hx with h' | h'; exact hrep_27 x h'; exact h27 x h'
    exact μBar_eq_orbitVal h (unionS rep R2) hge1 hle6 hstU h27U
  match b with
  | 0 =>
    simp only [rowsP, countPlaneOrb, List.map_map, listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro i hi
    exact hterm [i] (by simp) (by simp) trivial (fun x hx => by simp at hx; omega)
  | 1 =>
    simp only [rowsP, countPlaneOrb, listSum_flatMap, List.map_map, listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro j hj; apply sumRange_congr; intro i hi
    exact hterm [i, j] (by simp) (by simp) ⟨by omega, trivial⟩ (fun x hx => by simp at hx; omega)
  | 2 =>
    simp only [rowsP, countPlaneOrb, listSum_flatMap, listSum_rangeList, dot10_sumVec10]
    apply sumRange_congr; intro k hk; apply sumRange_congr; intro j hj; apply sumRange_congr; intro i hi
    split
    · simp only [List.map_cons, List.map_nil, listSum, Int.add_zero]
      exact hterm [i, j, k] (by simp) (by simp) ⟨by omega, by omega, trivial⟩ (fun x hx => by simp at hx; omega)
    · simp [listSum, dot10_zero]
  | _ + 3 => simp [rowsP, countPlaneOrb, listSum, dot10_zero]

/-! ### Explicit `GL(3, 3)` and `AGL(2, 3)` Orbit Canonicalizers for `rowsO` and `rowsP` -/

/-- Sub-orbit classifier for triples `[x, y, z] ∈ rowsO 6`: `0` = lin (`[1,2,3]`), `1` = cop (`[1,3,4]`), `2` = non (`[1,3,9]`). -/
def subOrb6 (x y z : Nat) : Nat :=
  if isLine3 0 x y || isLine3 0 x z || isLine3 0 y z then 0
  else if det3Zero 0 x y z then 1
  else 2

def subOrb6Frame (x y z : Nat) : Nat × Nat × Nat :=
  if isLine3 0 x y then (x, z, completeBasis2 x z)
  else if isLine3 0 x z then (x, y, completeBasis2 x y)
  else if isLine3 0 y z then (y, x, completeBasis2 y x)
  else if det3Zero 0 x y z then
    if add3 x y == z then (x, y, completeBasis2 x y)
    else if add3 x z == y then (x, z, completeBasis2 x z)
    else (y, z, completeBasis2 y z)
  else (x, y, z)

private theorem subOrb6_counts_and_frames :
    let tri := (List.range 27).flatMap fun z => (List.range z).flatMap fun y =>
      if y == 0 then [] else (List.range y).flatMap fun x =>
        if x == 0 || isLine3 x y z then [] else [(x, y, z)]
    (tri.filter fun t => subOrb6 t.1 t.2.1 t.2.2 == 0).length = 312 ∧
    (tri.filter fun t => subOrb6 t.1 t.2.1 t.2.2 == 1).length = 312 ∧
    (tri.filter fun t => subOrb6 t.1 t.2.1 t.2.2 == 2).length = 1872 := by
  have hlen : ∀ s : Nat,
      (((List.range 27).flatMap fun z => (List.range z).flatMap fun y =>
        if y == 0 then [] else (List.range y).flatMap fun x =>
          if x == 0 || isLine3 x y z then [] else [(x, y, z)]).filter fun t => subOrb6 t.1 t.2.1 t.2.2 == s).length =
      natSum ((List.range 27).map fun z => natSum ((List.range z).map fun y =>
        if y == 0 then 0 else natSum ((List.range y).map fun x =>
          if x == 0 || isLine3 x y z then 0 else if subOrb6 x y z == s then 1 else 0))) := by
    intro s
    rw [filter_flatMap_length]
    congr 1; apply List.map_congr_left; intro z _
    rw [filter_flatMap_length]
    congr 1; apply List.map_congr_left; intro y _
    split
    · rfl
    · rw [filter_flatMap_length]
      congr 1; apply List.map_congr_left; intro x _
      split
      · rfl
      · simp only [List.filter_cons, List.filter_nil]
        split <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hlen 0]; decide
  · rw [hlen 1]; decide
  · rw [hlen 2]; decide

private def subOrb6Frame_slice_valid (z : Nat) : Bool :=
  (List.range z).all fun y =>
    if y == 0 then true else
    (List.range y).all fun x =>
      if x == 0 || isLine3 x y z then true else
      let (v1, v2, v3) := subOrb6Frame x y z
      let rep := match subOrb6 x y z with | 0 => [1, 2, 3] | 1 => [1, 3, 4] | _ => [1, 3, 9]
      isLinIndep3F3 v1 v2 v3 && sortDedup (rep.map (applyAGL3 0 v1 v2 v3)) == [x, y, z]

private theorem subOrb6Frame_all_valid :
    (List.range 27).all subOrb6Frame_slice_valid = true := by decide

private theorem rowsO_small_frames_valid :
    -- rowsO 1/2: [1] / [0, 1] → [x] / [0, x]
    (List.range 26).all (fun i =>
      let x := i + 1; let (v2, v3) := completeBasis1 x
      isLinIndep3F3 x v2 v3 && applyAGL3 0 x v2 v3 0 == 0 && applyAGL3 0 x v2 v3 1 == x) = true ∧
    -- rowsO 3: [1, 2] → [x, y] with isLine3 0 x y
    (List.range 26).all (fun y' => (List.range y').all (fun x' =>
      let x := x' + 1; let y := y' + 1
      if isLine3 0 x y then
        let (v2, v3) := completeBasis1 x
        isLinIndep3F3 x v2 v3 && sortDedup ([1, 2].map (applyAGL3 0 x v2 v3)) == [x, y]
      else true)) = true ∧
    -- rowsO 4/5: [1, 3] / [0, 1, 3] → [x, y] / [0, x, y] with !isLine3 0 x y
    (List.range 26).all (fun y' => (List.range y').all (fun x' =>
      let x := x' + 1; let y := y' + 1
      if !isLine3 0 x y then
        let v3 := completeBasis2 x y
        isLinIndep3F3 x y v3 &&
        sortDedup ([1, 3].map (applyAGL3 0 x y v3)) == [x, y] &&
        sortDedup ([0, 1, 3].map (applyAGL3 0 x y v3)) == [0, x, y]
      else true)) = true := by decide

private theorem rowsP_frames_valid :
    -- rowsP 0: [0] → [i]
    (List.range 9).all (fun i => isLinIndep3F3 1 3 9 && applyAGL3 i 1 3 9 0 == i) = true ∧
    -- rowsP 1: [0, 1] → [i, j]
    (List.range 9).all (fun j => (List.range j).all (fun i =>
      let v1 := sub3 j i
      let v2 := if isLinIndep3F3 v1 1 9 then 1 else 3
      v1 < 9 && v2 < 9 && isLinIndep3F3 v1 v2 9 &&
      sortDedup ([0, 1].map (applyAGL3 i v1 v2 9)) == [i, j])) = true ∧
    -- rowsP 2: [0, 1, 3] → [i, j, k]
    (List.range 9).all (fun k => (List.range k).all (fun j => (List.range j).all (fun i =>
      if !isLine3 i j k then
        let v1 := sub3 j i; let v2 := sub3 k i
        v1 < 9 && v2 < 9 && isLinIndep3F3 v1 v2 9 &&
        sortDedup ([0, 1, 3].map (applyAGL3 i v1 v2 9)) == [i, j, k]
      else true))) = true := by decide

private theorem rowsO_lengths :
    (rowsO 0).length = 1 ∧ (rowsO 1).length = 26 ∧ (rowsO 2).length = 26 ∧
    (rowsO 3).length = 13 ∧ (rowsO 4).length = 312 ∧ (rowsO 5).length = 312 := by
  have hrange_eq : ∀ m, rangeList m = List.range m := by
    intro m; induction m with | zero => rfl | succ k ih => rw [rangeList, List.range_succ, ih]
  have hflat_len : ∀ {α β : Type} (L : List α) (f : α → List β),
      (L.flatMap f).length = natSum (L.map fun a => (f a).length) := by
    intro α β L f
    induction L with
    | nil => rfl
    | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, natSum, ih]
  have h45 : (rowsO 4).length = 312 ∧ (rowsO 5).length = 312 := by
    have h4 : (rowsO 4).length = natSum ((List.range 26).map fun y' => natSum ((List.range y').map fun x' =>
        if !isLine3 0 (x' + 1) (y' + 1) then 1 else 0)) := by
      unfold rowsO; simp only [hrange_eq, hflat_len]
      apply congrArg natSum; apply List.map_congr_left; intro y' _
      apply congrArg natSum; apply List.map_congr_left; intro x' _; split <;> rfl
    have h5 : (rowsO 5).length = natSum ((List.range 26).map fun y' => natSum ((List.range y').map fun x' =>
        if !isLine3 0 (x' + 1) (y' + 1) then 1 else 0)) := by
      unfold rowsO; simp only [hrange_eq, hflat_len]
      apply congrArg natSum; apply List.map_congr_left; intro y' _
      apply congrArg natSum; apply List.map_congr_left; intro x' _; split <;> rfl
    rw [h4, h5]; exact ⟨by decide, by decide⟩
  exact ⟨by decide, by decide, by decide, by decide, h45.1, h45.2⟩

private theorem rowsP_lengths :
    (rowsP 0).length = 9 ∧ (rowsP 1).length = 36 ∧ (rowsP 2).length = 72 := by decide

private theorem listSum_const {α : Type} (L : List α) (c : Int) :
    listSum (L.map (fun _ => c)) = (L.length : Int) * c := by
  induction L with
  | nil => simp [listSum]
  | cons _ xs ih => simp only [List.map_cons, listSum, ih, List.length_cons, Int.natCast_add, Int.add_mul]; omega

/-- Block bilinear matrix `M7 a b = ∑_{R1 ∈ rowsO a} ∑_{R2 ∈ rowsO b} μBar (R1 ++ R2)`. -/
def M7 (n : Nat) (μ : List Nat → Int) (a b : Nat) : Int :=
  bilFormL3 (μBar n μ) ((rowsO a).map (fun R => (1, R))) ((rowsO b).map (fun R => (1, R)))

/-- Block bilinear matrix `MF a b = ∑_{R1 ∈ rowsP a} ∑_{R2 ∈ rowsP b} μBar (R1 ++ R2)`. -/
def MF (n : Nat) (μ : List Nat → Int) (a b : Nat) : Int :=
  bilFormL3 (μBar n μ) ((rowsP a).map (fun R => (1, R))) ((rowsP b).map (fun R => (1, R)))

private theorem M7_eq_nested (n : Nat) (μ : List Nat → Int) (a b : Nat) :
    M7 n μ a b = listSum ((rowsO a).map (fun R1 => listSum ((rowsO b).map (fun R2 => μBar n μ (R1 ++ R2))))) := by
  unfold M7 bilFormL3
  rw [List.map_map]
  apply listSum_map_congr; intro R1 _
  simp only [Function.comp_apply, List.map_map]
  apply listSum_map_congr; intro R2 _
  simp only [Function.comp_apply, Int.one_mul]

private theorem MF_eq_nested (n : Nat) (μ : List Nat → Int) (a b : Nat) :
    MF n μ a b = listSum ((rowsP a).map (fun R1 => listSum ((rowsP b).map (fun R2 => μBar n μ (R1 ++ R2))))) := by
  unfold MF bilFormL3
  rw [List.map_map]
  apply listSum_map_congr; intro R1 _
  simp only [Function.comp_apply, List.map_map]
  apply listSum_map_congr; intro R2 _
  simp only [Function.comp_apply, Int.one_mul]

/-- Exact evaluation `MF a b = dot10 (BF3Vec a b) orbitVal` for all `a, b < 3`! -/
theorem MF_eq_BF3 {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    (a b : Nat) (ha : a < 3) (hb : b < 3) :
    MF n μ a b = dot10 (BF3Vec a b) (fun k => μBar n μ (canonRep10 k)) := by
  rw [MF_eq_nested]
  have hrep_step : ∀ rep : List Nat, 1 ≤ rep.length → rep.length ≤ 3 → (∀ x ∈ rep, x < 27) →
      (∀ R1 ∈ rowsP a, ∃ p0 v1 v2, p0 < 9 ∧ v1 < 9 ∧ v2 < 9 ∧ isLinIndep3F3 v1 v2 9 = true ∧
        sortDedup (rep.map (applyAGL3 p0 v1 v2 9)) = R1) →
      listSum ((rowsP a).map (fun R1 => listSum ((rowsP b).map (fun R2 => μBar n μ (R1 ++ R2))))) =
      dot10 (Vec10.scale ((rowsP a).length : Int) (countPlaneOrb rep b)) (fun k => μBar n μ (canonRep10 k)) := by
    intro rep h1 h3 h27 htrans
    have hconst : ∀ R1 ∈ rowsP a,
        listSum ((rowsP b).map (fun R2 => μBar n μ (R1 ++ R2))) =
        listSum ((rowsP b).map (fun R2 => μBar n μ (rep ++ R2))) := by
      intro R1 hR1
      rcases htrans R1 hR1 with ⟨p0, v1, v2, hp, hv1, hv2, hind, heq⟩
      have hcan : listSum ((rowsP b).map (fun R2 => μBar n μ (R1 ++ R2))) =
          listSum ((rowsP b).map (fun R2 => μBar n μ (rep.map (applyAGL3 p0 v1 v2 9) ++ R2))) := by
        apply listSum_map_congr; intro R2 _
        rw [← heq, μBar_canon h (sortDedup _ ++ R2), μBar_canon h (_ ++ R2)]
        congr 1; apply sortDedup_eq_of_mem_iff; intro x
        simp only [List.mem_append, mem_sortDedup]
      rw [hcan, sum_rowsP_agl2_inv h hp hv1 hv2 hind rep b]
    rw [listSum_map_congr hconst, listSum_const, sum_rowsP_eq_dot10 h rep h1 h3 h27 b, dot10_scale]
  have hfr := rowsP_frames_valid
  have hlen := rowsP_lengths
  have hbf := BF3Table_verified
  match a with
  | 0 =>
    rw [hrep_step [0] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
      intro R1 hR1
      simp only [rowsP, List.mem_map] at hR1; rcases hR1 with ⟨i, hi, rfl⟩
      have hi9 := mem_rangeList.mp hi
      have h1 := List.all_eq_true.mp hfr.1 i (List.mem_range.mpr hi9)
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨i, 1, 3, hi9, by decide, by decide, h1.1, by simp [h1.2, sortDedup, insS]⟩)]
    rw [hlen.1, show ((9 : Nat) : Int) = 9 by decide]
    match b with
    | 0 => rw [hbf.1]
    | 1 => rw [hbf.2.1]
    | 2 => rw [hbf.2.2.1]
    | _ + 3 => omega
  | 1 =>
    rw [hrep_step [0, 1] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
      intro R1 hR1
      simp only [rowsP, List.mem_flatMap, List.mem_map] at hR1; rcases hR1 with ⟨j, hj, i, hi, rfl⟩
      have hj9 := mem_rangeList.mp hj; have hij := mem_rangeList.mp hi
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hfr.2.1 j (List.mem_range.mpr hj9)) i (List.mem_range.mpr hij)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      exact ⟨i, sub3 j i, if isLinIndep3F3 (sub3 j i) 1 9 then 1 else 3, by omega, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩)]
    rw [hlen.2.1, show ((36 : Nat) : Int) = 36 by decide]
    match b with
    | 0 => rw [hbf.2.2.2.1]
    | 1 => rw [hbf.2.2.2.2.1]
    | 2 => rw [hbf.2.2.2.2.2.1]
    | _ + 3 => omega
  | 2 =>
    rw [hrep_step [0, 1, 3] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
      intro R1 hR1
      simp only [rowsP, List.mem_flatMap] at hR1; rcases hR1 with ⟨k, hk, j, hj, i, hi, hmem⟩
      have hk9 := mem_rangeList.mp hk; have hjk := mem_rangeList.mp hj; have hij := mem_rangeList.mp hi
      split at hmem <;> simp at hmem
      next hnl =>
        subst hmem
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hfr.2.2
          k (List.mem_range.mpr hk9)) j (List.mem_range.mpr hjk)) i (List.mem_range.mpr hij)
        simp only [hnl, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
        exact ⟨i, sub3 j i, sub3 k i, by omega, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩)]
    rw [hlen.2.2, show ((72 : Nat) : Int) = 72 by decide]
    match b with
    | 0 => rw [hbf.2.2.2.2.2.2.1]
    | 1 => rw [hbf.2.2.2.2.2.2.2.1]
    | 2 => rw [hbf.2.2.2.2.2.2.2.2]
    | _ + 3 => omega
  | _ + 3 => omega

/-- Exact evaluation `M7 a b = dot10 (B7Vec a b) orbitVal` for all `a, b < 7`! -/
theorem M7_eq_B7 {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ)
    (a b : Nat) (ha : a < 7) (hb : b < 7) :
    M7 n μ a b = dot10 (B7Vec a b) (fun k => μBar n μ (canonRep10 k)) := by
  have hsmall_row : ∀ (a0 b0 : Nat), a0 < 7 → b0 < 6 →
      M7 n μ a0 b0 = dot10 (B7Vec a0 b0) (fun k => μBar n μ (canonRep10 k)) := by
    intro a0 b0 ha0 hb0
    rw [M7_eq_nested]
    have hrep_step : ∀ rep : List Nat, 1 ≤ rep.length → rep.length ≤ 3 → (∀ x ∈ rep, x < 27) →
        (∀ R1 ∈ rowsO a0, ∃ v1 v2 v3, isLinIndep3F3 v1 v2 v3 = true ∧
          sortDedup (rep.map (applyAGL3 0 v1 v2 v3)) = R1) →
        listSum ((rowsO a0).map (fun R1 => listSum ((rowsO b0).map (fun R2 => μBar n μ (R1 ++ R2))))) =
        dot10 (Vec10.scale ((rowsO a0).length : Int) (countOrbSmall rep b0)) (fun k => μBar n μ (canonRep10 k)) := by
      intro rep h1 h3 h27 htrans
      have hconst : ∀ R1 ∈ rowsO a0,
          listSum ((rowsO b0).map (fun R2 => μBar n μ (R1 ++ R2))) =
          listSum ((rowsO b0).map (fun R2 => μBar n μ (rep ++ R2))) := by
        intro R1 hR1
        rcases htrans R1 hR1 with ⟨v1, v2, v3, hind, heq⟩
        have hcan : listSum ((rowsO b0).map (fun R2 => μBar n μ (R1 ++ R2))) =
            listSum ((rowsO b0).map (fun R2 => μBar n μ (rep.map (applyAGL3 0 v1 v2 v3) ++ R2))) := by
          apply listSum_map_congr; intro R2 _
          rw [← heq, μBar_canon h (sortDedup _ ++ R2), μBar_canon h (_ ++ R2)]
          congr 1; apply sortDedup_eq_of_mem_iff; intro x
          simp only [List.mem_append, mem_sortDedup]
        rw [hcan, sum_rowsO_gl3_inv h hind rep b0]
      rw [listSum_map_congr hconst, listSum_const, sum_rowsO_eq_dot10 h rep h1 h3 h27 b0, ite_eq_left hb0, dot10_scale]
    have hfr := rowsO_small_frames_valid
    have hlen := rowsO_lengths
    match a0 with
    | 0 =>
      rw [hrep_step [0] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
        intro R1 hR1; simp only [rowsO, List.mem_singleton] at hR1; subst hR1
        exact ⟨1, 3, 9, by decide, by decide⟩)]
      rw [hlen.1, show ((1 : Nat) : Int) = 1 by decide, of_decide_eq_true (List.all_eq_true.mp B7Table_row0_small b0 (List.mem_range.mpr hb0))]
    | 1 =>
      rw [hrep_step [1] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
        intro R1 hR1; simp only [rowsO, List.mem_map] at hR1; rcases hR1 with ⟨i, hi, rfl⟩
        have h1 := List.all_eq_true.mp hfr.1 i (List.mem_range.mpr (mem_rangeList.mp hi))
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨i + 1, (completeBasis1 (i + 1)).1, (completeBasis1 (i + 1)).2, h1.1.1, by simp [h1.2, sortDedup, insS]⟩)]
      rw [hlen.2.1, show ((26 : Nat) : Int) = 26 by decide, of_decide_eq_true (List.all_eq_true.mp B7Table_row1_small b0 (List.mem_range.mpr hb0))]
    | 2 =>
      rw [hrep_step [0, 1] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
        intro R1 hR1; simp only [rowsO, List.mem_map] at hR1; rcases hR1 with ⟨i, hi, rfl⟩
        have h1 := List.all_eq_true.mp hfr.1 i (List.mem_range.mpr (mem_rangeList.mp hi))
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨i + 1, (completeBasis1 (i + 1)).1, (completeBasis1 (i + 1)).2, h1.1.1, by
          simp only [List.map_cons, List.map_nil, h1.1.2, h1.2]
          exact sortDedup_of_strict ⟨by omega, trivial⟩⟩)]
      rw [hlen.2.2.1, show ((26 : Nat) : Int) = 26 by decide, of_decide_eq_true (List.all_eq_true.mp B7Table_row2_small b0 (List.mem_range.mpr hb0))]
    | 3 =>
      rw [hrep_step [1, 2] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
        intro R1 hR1; simp only [rowsO, List.mem_flatMap] at hR1
        rcases hR1 with ⟨y', hy', x', hx', hmem⟩
        split at hmem <;> simp at hmem
        next hlin =>
          subst hmem
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hfr.2.1 y' (List.mem_range.mpr (mem_rangeList.mp hy')))
            x' (List.mem_range.mpr (mem_rangeList.mp hx'))
          simp only [hlin, ite_true, Bool.and_eq_true, beq_iff_eq] at h1
          exact ⟨x' + 1, (completeBasis1 (x' + 1)).1, (completeBasis1 (x' + 1)).2, h1.1, h1.2⟩)]
      rw [hlen.2.2.2.1, show ((13 : Nat) : Int) = 13 by decide, of_decide_eq_true (List.all_eq_true.mp B7Table_row3_small b0 (List.mem_range.mpr hb0))]
    | 4 =>
      rw [hrep_step [1, 3] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
        intro R1 hR1; simp only [rowsO, List.mem_flatMap] at hR1
        rcases hR1 with ⟨y', hy', x', hx', hmem⟩
        split at hmem <;> simp at hmem
        next hnl =>
          subst hmem
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hfr.2.2 y' (List.mem_range.mpr (mem_rangeList.mp hy')))
            x' (List.mem_range.mpr (mem_rangeList.mp hx'))
          simp only [hnl, ite_true, Bool.and_eq_true, beq_iff_eq] at h1
          exact ⟨x' + 1, y' + 1, completeBasis2 (x' + 1) (y' + 1), h1.1.1, h1.1.2⟩)]
      rw [hlen.2.2.2.2.1, show ((312 : Nat) : Int) = 312 by decide, of_decide_eq_true (List.all_eq_true.mp B7Table_row4_small b0 (List.mem_range.mpr hb0))]
    | 5 =>
      rw [hrep_step [0, 1, 3] (by decide) (by decide) (fun x hx => by simp at hx; omega) (by
        intro R1 hR1; simp only [rowsO, List.mem_flatMap] at hR1
        rcases hR1 with ⟨y', hy', x', hx', hmem⟩
        split at hmem <;> simp at hmem
        next hnl =>
          subst hmem
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hfr.2.2 y' (List.mem_range.mpr (mem_rangeList.mp hy')))
            x' (List.mem_range.mpr (mem_rangeList.mp hx'))
          simp only [hnl, ite_true, Bool.and_eq_true, beq_iff_eq] at h1
          exact ⟨x' + 1, y' + 1, completeBasis2 (x' + 1) (y' + 1), h1.1.1, h1.2⟩)]
      rw [hlen.2.2.2.2.2, show ((312 : Nat) : Int) = 312 by decide, of_decide_eq_true (List.all_eq_true.mp B7Table_row5_small b0 (List.mem_range.mpr hb0))]
    | 6 =>
      -- Split rowsO 6 into its 3 GL(3,3) sub-orbits (312 lin, 312 cop, 1872 non)!
      let tri := (rangeList 27).flatMap fun z => (rangeList z).flatMap fun y =>
        if y == 0 then [] else (rangeList y).flatMap fun x =>
          if x == 0 || isLine3 x y z then [] else [(x, y, z)]
      have hrows6 : rowsO 6 = tri.map (fun t => [t.1, t.2.1, t.2.2]) := by
        simp only [rowsO, tri, List.map_flatMap]
        congr 1; funext z
        congr 1; funext y
        split
        · rfl
        · rw [List.map_flatMap]; congr 1; funext x; split <;> rfl
      have hsub_val : ∀ t ∈ tri,
          listSum ((rowsO b0).map (fun R2 => μBar n μ ([t.1, t.2.1, t.2.2] ++ R2))) =
          let rep := match subOrb6 t.1 t.2.1 t.2.2 with | 0 => [1, 2, 3] | 1 => [1, 3, 4] | _ => [1, 3, 9]
          dot10 (countOrbSmall rep b0) (fun k => μBar n μ (canonRep10 k)) := by
        intro t ht
        simp only [tri, List.mem_flatMap] at ht
        rcases ht with ⟨z', hz', y', hy', h1⟩
        split at h1; · simp at h1
        next hy0 =>
          rcases List.mem_flatMap.mp h1 with ⟨x', hx', h2⟩
          split at h2; · simp at h2
          next hx0l =>
            simp only [List.mem_singleton] at h2
            subst h2
            have hfr6 := List.all_eq_true.mp subOrb6Frame_all_valid z' (List.mem_range.mpr (mem_rangeList.mp hz'))
            unfold subOrb6Frame_slice_valid at hfr6
            have hfr6' := List.all_eq_true.mp hfr6 y' (List.mem_range.mpr (mem_rangeList.mp hy'))
            rw [ite_eq_right hy0] at hfr6'
            have hfr6'' := List.all_eq_true.mp hfr6' x' (List.mem_range.mpr (mem_rangeList.mp hx'))
            simp only [hx0l, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hfr6''
            let rep := match subOrb6 x' y' z' with | 0 => [1, 2, 3] | 1 => [1, 3, 4] | _ => [1, 3, 9]
            have hcan : listSum ((rowsO b0).map (fun R2 => μBar n μ ([x', y', z'] ++ R2))) =
                listSum ((rowsO b0).map (fun R2 => μBar n μ (rep.map (applyAGL3 0 (subOrb6Frame x' y' z').1 (subOrb6Frame x' y' z').2.1 (subOrb6Frame x' y' z').2.2) ++ R2))) := by
              apply listSum_map_congr; intro R2 _
              rw [← hfr6''.2, μBar_canon h (sortDedup _ ++ R2), μBar_canon h (_ ++ R2)]
              congr 1; apply sortDedup_eq_of_mem_iff; intro u; simp only [List.mem_append, mem_sortDedup]; exact Iff.rfl
            rw [hcan, sum_rowsO_gl3_inv h hfr6''.1 rep b0,
                sum_rowsO_eq_dot10 h rep (by dsimp only [rep]; split <;> decide)
                  (by dsimp only [rep]; split <;> decide)
                  (by dsimp only [rep]; split <;> (intro u hu; simp at hu; omega)) b0,
                ite_eq_left hb0]
      rw [hrows6, List.map_map]
      let val3 : Nat → Int := fun s =>
        match s with
        | 0 => dot10 (countOrbSmall [1, 2, 3] b0) (fun k => μBar n μ (canonRep10 k))
        | 1 => dot10 (countOrbSmall [1, 3, 4] b0) (fun k => μBar n μ (canonRep10 k))
        | _ => dot10 (countOrbSmall [1, 3, 9] b0) (fun k => μBar n μ (canonRep10 k))
      have hcongr : listSum (tri.map ((fun R1 => listSum ((rowsO b0).map (fun R2 => μBar n μ (R1 ++ R2)))) ∘ fun t => [t.1, t.2.1, t.2.2])) =
          listSum (tri.map (fun t => val3 (subOrb6 t.1 t.2.1 t.2.2))) := by
        apply listSum_map_congr; intro t ht
        simp only [Function.comp_apply, hsub_val t ht, val3]
        cases subOrb6 t.1 t.2.1 t.2.2 with
        | zero => rfl
        | succ k => cases k <;> rfl
      rw [hcongr, listSum_bucket_decomp tri (fun t => subOrb6 t.1 t.2.1 t.2.2) val3 3 (fun _ _ => by unfold subOrb6; split; omega; split <;> omega)]
      have htri_eq : ∀ s, (tri.filter fun t => subOrb6 t.1 t.2.1 t.2.2 == s).length =
          (((List.range 27).flatMap fun z => (List.range z).flatMap fun y =>
            if y == 0 then [] else (List.range y).flatMap fun x =>
              if x == 0 || isLine3 x y z then [] else [(x, y, z)]).filter fun t => subOrb6 t.1 t.2.1 t.2.2 == s).length := by
        intro s
        have hrange_eq : ∀ m, rangeList m = List.range m := by
          intro m; induction m with | zero => rfl | succ k ih => rw [rangeList, List.range_succ, ih]
        simp only [tri, hrange_eq]
      simp only [sumRange, htri_eq]
      have hc := subOrb6_counts_and_frames
      dsimp only at hc
      have hv0 : val3 0 = dot10 (countOrbSmall [1, 2, 3] b0) (fun k => μBar n μ (canonRep10 k)) := rfl
      have hv1 : val3 1 = dot10 (countOrbSmall [1, 3, 4] b0) (fun k => μBar n μ (canonRep10 k)) := rfl
      have hv2 : val3 2 = dot10 (countOrbSmall [1, 3, 9] b0) (fun k => μBar n μ (canonRep10 k)) := rfl
      rw [hc.1, hc.2.1, hc.2.2, show ((312 : Nat) : Int) = 312 by decide, show ((1872 : Nat) : Int) = 1872 by decide,
          hv0, hv1, hv2,
          ← dot10_scale 312, ← dot10_scale 312, ← dot10_scale 1872, Int.zero_add, ← dot10_add, ← dot10_add]
      rw [of_decide_eq_true (List.all_eq_true.mp B7Table_row6_small b0 (List.mem_range.mpr hb0))]
    | _ + 7 => omega
  -- Now handle all (a, b) < 7!
  by_cases hb6 : b < 6
  · exact hsmall_row a b ha hb6
  · have hbe : b = 6 := by omega
    subst hbe
    by_cases ha6 : a < 6
    · -- Use symmetry M7 a 6 = M7 6 a and B7Table_symm!
      have hMsym : M7 n μ a 6 = M7 n μ 6 a := bilFormL3_symm (μBar_canon h) _ _
      have hBsym : B7Vec a 6 = B7Vec 6 a := by
        have hs : ∀ k, k < 10 → B7Table k a 6 = B7Table k 6 a := fun k hk =>
          of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp B7Table_symm
            k (List.mem_range.mpr hk)) a (List.mem_range.mpr ha)) 6 (List.mem_range.mpr (by decide)))
        unfold B7Vec
        rw [hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide),
            hs 5 (by decide), hs 6 (by decide), hs 7 (by decide), hs 8 (by decide), hs 9 (by decide)]
      rw [hMsym, hBsym]
      exact hsmall_row 6 a (by decide) ha6
    · have hae : a = 6 := by omega
      subst hae
      -- Case (6, 6): exact 3-sub-orbit decomposition matching B7Table_66_verified!
      rw [M7_eq_nested]
      let tri := (rangeList 27).flatMap fun z => (rangeList z).flatMap fun y =>
        if y == 0 then [] else (rangeList y).flatMap fun x =>
          if x == 0 || isLine3 x y z then [] else [(x, y, z)]
      have hrows6 : rowsO 6 = tri.map (fun t => [t.1, t.2.1, t.2.2]) := by
        simp only [rowsO, tri, List.map_flatMap]
        congr 1; funext z
        congr 1; funext y
        split
        · rfl
        · rw [List.map_flatMap]; congr 1; funext x; split <;> rfl
      have hsub_val : ∀ t ∈ tri,
          listSum ((rowsO 6).map (fun R2 => μBar n μ ([t.1, t.2.1, t.2.2] ++ R2))) =
          let rep := match subOrb6 t.1 t.2.1 t.2.2 with | 0 => [1, 2, 3] | 1 => [1, 3, 4] | _ => [1, 3, 9]
          dot10 (countOrb6 rep) (fun k => μBar n μ (canonRep10 k)) := by
        intro t ht
        simp only [tri, List.mem_flatMap] at ht
        rcases ht with ⟨z', hz', y', hy', h1⟩
        split at h1; · simp at h1
        next hy0 =>
          rcases List.mem_flatMap.mp h1 with ⟨x', hx', h2⟩
          split at h2; · simp at h2
          next hx0l =>
            simp only [List.mem_singleton] at h2
            subst h2
            have hfr6 := List.all_eq_true.mp subOrb6Frame_all_valid z' (List.mem_range.mpr (mem_rangeList.mp hz'))
            unfold subOrb6Frame_slice_valid at hfr6
            have hfr6' := List.all_eq_true.mp hfr6 y' (List.mem_range.mpr (mem_rangeList.mp hy'))
            rw [ite_eq_right hy0] at hfr6'
            have hfr6'' := List.all_eq_true.mp hfr6' x' (List.mem_range.mpr (mem_rangeList.mp hx'))
            simp only [hx0l, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hfr6''
            let rep := match subOrb6 x' y' z' with | 0 => [1, 2, 3] | 1 => [1, 3, 4] | _ => [1, 3, 9]
            have hcan : listSum ((rowsO 6).map (fun R2 => μBar n μ ([x', y', z'] ++ R2))) =
                listSum ((rowsO 6).map (fun R2 => μBar n μ (rep.map (applyAGL3 0 (subOrb6Frame x' y' z').1 (subOrb6Frame x' y' z').2.1 (subOrb6Frame x' y' z').2.2) ++ R2))) := by
              apply listSum_map_congr; intro R2 _
              rw [← hfr6''.2, μBar_canon h (sortDedup _ ++ R2), μBar_canon h (_ ++ R2)]
              congr 1; apply sortDedup_eq_of_mem_iff; intro u; simp only [List.mem_append, mem_sortDedup]; exact Iff.rfl
            rw [hcan, sum_rowsO_gl3_inv h hfr6''.1 rep 6,
                sum_rowsO_eq_dot10 h rep (by dsimp only [rep]; split <;> decide)
                  (by dsimp only [rep]; split <;> decide)
                  (by dsimp only [rep]; split <;> (intro u hu; simp at hu; omega)) 6]
            simp only [show ¬((6 : Nat) < 6) by decide, ite_false, ite_true]
            rfl
      conv => lhs; arg 1; arg 2; rw [hrows6]
      rw [List.map_map]
      let val3 : Nat → Int := fun s =>
        match s with
        | 0 => dot10 (countOrb6 [1, 2, 3]) (fun k => μBar n μ (canonRep10 k))
        | 1 => dot10 (countOrb6 [1, 3, 4]) (fun k => μBar n μ (canonRep10 k))
        | _ => dot10 (countOrb6 [1, 3, 9]) (fun k => μBar n μ (canonRep10 k))
      have hcongr : listSum (tri.map ((fun R1 => listSum ((rowsO 6).map (fun R2 => μBar n μ (R1 ++ R2)))) ∘ fun t => [t.1, t.2.1, t.2.2])) =
          listSum (tri.map (fun t => val3 (subOrb6 t.1 t.2.1 t.2.2))) := by
        apply listSum_map_congr; intro t ht
        simp only [Function.comp_apply, hsub_val t ht, val3]
        cases subOrb6 t.1 t.2.1 t.2.2 with
        | zero => rfl
        | succ k => cases k <;> rfl
      rw [hcongr, listSum_bucket_decomp tri (fun t => subOrb6 t.1 t.2.1 t.2.2) val3 3 (fun _ _ => by unfold subOrb6; split; omega; split <;> omega)]
      have htri_eq : ∀ s, (tri.filter fun t => subOrb6 t.1 t.2.1 t.2.2 == s).length =
          (((List.range 27).flatMap fun z => (List.range z).flatMap fun y =>
            if y == 0 then [] else (List.range y).flatMap fun x =>
              if x == 0 || isLine3 x y z then [] else [(x, y, z)]).filter fun t => subOrb6 t.1 t.2.1 t.2.2 == s).length := by
        intro s
        have hrange_eq : ∀ m, rangeList m = List.range m := by
          intro m; induction m with | zero => rfl | succ k ih => rw [rangeList, List.range_succ, ih]
        simp only [tri, hrange_eq]
      simp only [sumRange, htri_eq]
      have hc := subOrb6_counts_and_frames
      dsimp only at hc
      have hv0 : val3 0 = dot10 (countOrb6 [1, 2, 3]) (fun k => μBar n μ (canonRep10 k)) := rfl
      have hv1 : val3 1 = dot10 (countOrb6 [1, 3, 4]) (fun k => μBar n μ (canonRep10 k)) := rfl
      have hv2 : val3 2 = dot10 (countOrb6 [1, 3, 9]) (fun k => μBar n μ (canonRep10 k)) := rfl
      rw [hc.1, hc.2.1, hc.2.2, show ((312 : Nat) : Int) = 312 by decide, show ((1872 : Nat) : Int) = 1872 by decide,
          hv0, hv1, hv2,
          countOrb6_lin_eq, countOrb6_cop_eq, countOrb6_non_eq,
          ← dot10_scale 312, ← dot10_scale 312, ← dot10_scale 1872, Int.zero_add,
          ← dot10_add, ← dot10_add, B7Table_66_verified]

/-! ### Applying the 44 Shifted-Cholesky Dual Squares (`Y7`, `YF`) to `μBar` -/

private theorem dual_quad_nonneg (μ_0 : List Nat → Int) (m : Nat) (blocks : Nat → List (Int × List Nat))
    (M : Nat → Nat → Int) (Y : Nat → Nat → Int) (sqs : List (Int × List Int)) (scale : Int)
    (hscale : 0 < scale)
    (hM : ∀ a b, a < m → b < m → M a b = bilFormL3 μ_0 (blocks a) (blocks b))
    (hpsd : ∀ c : List Int, 0 ≤ quadFormL3 μ_0 ((rangeList m).flatMap fun a => scaleTerms (getI c a) (blocks a)))
    (hwt : sqs.all (fun p => decide (0 ≤ p.1)) = true)
    (hsq : (List.range m).all (fun i => (List.range m).all (fun j =>
      decide (sumSqMat sqs i j = scale * Y i j))) = true) :
    0 ≤ sumRange m (fun a => sumRange m (fun b => Y a b * M a b)) := by
  have h1sq : ∀ c : List Int, 0 ≤ sumRange m (fun a => sumRange m (fun b => getI c a * getI c b * M a b)) := by
    intro c
    have hp := hpsd c
    let blkList := (rangeList m).map (fun a => (getI c a, blocks a))
    have hflat : ((rangeList m).flatMap fun a => scaleTerms (getI c a) (blocks a)) =
        blkList.flatMap (fun p => scaleTerms p.1 p.2) := by
      simp [blkList, List.flatMap_map]
    rw [hflat, bilFormL3_cons_concat] at hp
    simp only [blkList, List.map_map, Function.comp_def, listSum_rangeList] at hp
    have hcongr : sumRange m (fun a => sumRange m (fun b => getI c a * getI c b * bilFormL3 μ_0 (blocks a) (blocks b))) =
        sumRange m (fun a => sumRange m (fun b => getI c a * getI c b * M a b)) := by
      apply sumRange_congr; intro a ha; apply sumRange_congr; intro b hb
      rw [hM a b ha hb]
    rw [hcongr] at hp
    exact hp
  have hfold_sum : ∀ L : List (Int × List Int),
      (∀ p ∈ L, 0 ≤ p.1) →
      0 ≤ sumRange m (fun a => sumRange m (fun b => sumSqMat L a b * M a b)) := by
    intro L hL
    have hrec : ∀ (acc : Nat → Nat → Int) (L' : List (Int × List Int)),
        (∀ p ∈ L', 0 ≤ p.1) →
        0 ≤ sumRange m (fun a => sumRange m (fun b => acc a b * M a b)) →
        0 ≤ sumRange m (fun a => sumRange m (fun b =>
          (L'.foldl (fun f p => fun i j => f i j + p.1 * getI p.2 i * getI p.2 j) acc) a b * M a b)) := by
      intro acc L'
      induction L' generalizing acc with
      | nil => intro _ hacc; exact hacc
      | cons p ps ih =>
        intro hps hacc
        simp only [List.foldl_cons]
        apply ih (fun i j => acc i j + p.1 * getI p.2 i * getI p.2 j) (fun q hq => hps q (by simp [hq]))
        have hstep : sumRange m (fun a => sumRange m (fun b => (acc a b + p.1 * getI p.2 a * getI p.2 b) * M a b)) =
            sumRange m (fun a => sumRange m (fun b => acc a b * M a b)) +
            p.1 * sumRange m (fun a => sumRange m (fun b => getI p.2 a * getI p.2 b * M a b)) := by
          have h1 : ∀ a b, (acc a b + p.1 * getI p.2 a * getI p.2 b) * M a b =
              acc a b * M a b + p.1 * (getI p.2 a * getI p.2 b * M a b) := by
            intro a b; rw [Int.add_mul]; congr 1; ac_rfl
          simp only [h1, sumRange_add_fn, sumRange_mul_left]
        rw [hstep]
        have hp_nn : 0 ≤ p.1 := hps p (by simp)
        have hsq_nn := h1sq p.2
        have hmul_nn := Int.mul_nonneg hp_nn hsq_nn
        omega
    have hbridge : ∀ (L' : List (Int × List Int)) (acc : Nat → Nat → Int) (i j : Nat),
        L'.foldl (fun s p => s + p.1 * getI p.2 i * getI p.2 j) (acc i j) =
        (L'.foldl (fun f p => fun u v => f u v + p.1 * getI p.2 u * getI p.2 v) acc) i j := by
      intro L' acc i j
      induction L' generalizing acc with
      | nil => rfl
      | cons p ps ih => simp only [List.foldl_cons]; exact ih (fun u v => acc u v + p.1 * getI p.2 u * getI p.2 v)
    have h0 := hrec (fun _ _ => 0) L hL (by simp [sumRange_eq_zero (fun _ _ => rfl)])
    have hcongr : sumRange m (fun a => sumRange m (fun b => sumSqMat L a b * M a b)) =
        sumRange m (fun a => sumRange m (fun b =>
          (L.foldl (fun f p => fun u v => f u v + p.1 * getI p.2 u * getI p.2 v) (fun _ _ => 0)) a b * M a b)) := by
      apply sumRange_congr; intro a _; apply sumRange_congr; intro b _
      unfold sumSqMat
      rw [hbridge L (fun _ _ => 0) a b]
    rw [hcongr]; exact h0
  have hscaled := hfold_sum sqs (fun p hp => of_decide_eq_true (List.all_eq_true.mp hwt p hp))
  have hY : sumRange m (fun a => sumRange m (fun b => sumSqMat sqs a b * M a b)) =
      scale * sumRange m (fun a => sumRange m (fun b => Y a b * M a b)) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro a ha
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro b hb
    have h1 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hsq
      a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))
    rw [h1, Int.mul_assoc]
  rw [hY] at hscaled
  apply Classical.byContradiction; intro hneg
  have hlt : sumRange m (fun a => sumRange m (fun b => Y a b * M a b)) < 0 := by omega
  have hmlt := Int.mul_neg_of_pos_of_neg hscale hlt
  omega

/-- **Core Certified Dual Inequality on `μBar`:**
    `0 ≤ t1Dual * μBar [0] + t2Dual * μBar [0, 1]` with `t1Dual = 760,267,170`, `t2Dual = -2,339,838,423`,
    and **exact zero cancellation** of all 8 higher `AGL(3, 3)` cap orbits! -/
theorem μBar_dual_ineq {n D : Nat} {μ : List Nat → Int} (h : FeasibleL3F3 n D μ) :
    0 ≤ t1Dual * μBar n μ [0] + t2Dual * μBar n μ [0, 1] := by
  have hY7_nn : 0 ≤ sumRange 7 (fun a => sumRange 7 (fun b => Y7Val a b * M7 n μ a b)) := by
    apply dual_quad_nonneg (μ_0 := μBar n μ) 7 (fun a => (rowsO a).map (fun R => (1, R)))
      (M7 n μ) Y7Val sq7List 65536 (by decide) (fun _ _ _ _ => rfl)
    · intro c
      apply μBar_psd h
      intro t ht
      rcases List.mem_flatMap.mp ht with ⟨a, ha, ht'⟩
      simp only [scaleTerms, List.mem_map] at ht'
      rcases ht' with ⟨⟨_, R⟩, ⟨R', hR', hEq⟩, rfl⟩
      cases hEq; exact (rowsO_valid a R hR').1
    · exact sq7_weights_nonneg
    · exact sq7_eq_Y7
  have hYF_nn : 0 ≤ sumRange 3 (fun a => sumRange 3 (fun b => YFVal a b * MF n μ a b)) := by
    apply dual_quad_nonneg (μ_0 := μBar n μ) 3 (fun a => (rowsP a).map (fun R => (1, R)))
      (MF n μ) YFVal sqFList 256 (by decide) (fun _ _ _ _ => rfl)
    · intro c
      apply μBar_psd h
      intro t ht
      rcases List.mem_flatMap.mp ht with ⟨a, ha, ht'⟩
      simp only [scaleTerms, List.mem_map] at ht'
      rcases ht' with ⟨⟨_, R⟩, ⟨R', hR', hEq⟩, rfl⟩
      cases hEq; exact (rowsP_valid a R hR').1
    · exact sqF_weights_nonneg
    · exact sqF_eq_YF
  let ov : Nat → Int := fun k => μBar n μ (canonRep10 k)
  have hY7_eval : sumRange 7 (fun a => sumRange 7 (fun b => Y7Val a b * M7 n μ a b)) =
      sumRange 10 (fun k => sumRange 7 (fun a => sumRange 7 (fun b => Y7Val a b * B7Table k a b)) * ov k) := by
    have h1 : ∀ a, a < 7 → sumRange 7 (fun b => Y7Val a b * M7 n μ a b) =
        sumRange 10 (fun k => sumRange 7 (fun b => Y7Val a b * B7Table k a b) * ov k) := by
      intro a ha
      have h2 : ∀ b, b < 7 → Y7Val a b * M7 n μ a b =
          sumRange 10 (fun k => (Y7Val a b * B7Table k a b) * ov k) := by
        intro b hb
        rw [M7_eq_B7 h a b ha hb]
        unfold dot10 B7Vec
        dsimp only [ov]
        simp only [sumRange, Int.zero_add, Int.mul_add]
        simp only [← Int.mul_assoc]
      rw [sumRange_congr h2, sumRange_swap]
      apply sumRange_congr; intro k _
      have hpull : ∀ b, b < 7 → Y7Val a b * B7Table k a b * ov k = ov k * (Y7Val a b * B7Table k a b) :=
        fun _ _ => Int.mul_comm _ _
      rw [sumRange_congr hpull, sumRange_mul_left, Int.mul_comm]
    rw [sumRange_congr h1, sumRange_swap]
    apply sumRange_congr; intro k _
    have hpull : ∀ a, a < 7 → sumRange 7 (fun b => Y7Val a b * B7Table k a b) * ov k =
        ov k * sumRange 7 (fun b => Y7Val a b * B7Table k a b) := fun _ _ => Int.mul_comm _ _
    rw [sumRange_congr hpull, sumRange_mul_left, Int.mul_comm]
  have hYF_eval : sumRange 3 (fun a => sumRange 3 (fun b => YFVal a b * MF n μ a b)) =
      sumRange 10 (fun k => sumRange 3 (fun a => sumRange 3 (fun b => YFVal a b * BF3Table k a b)) * ov k) := by
    have h1 : ∀ a, a < 3 → sumRange 3 (fun b => YFVal a b * MF n μ a b) =
        sumRange 10 (fun k => sumRange 3 (fun b => YFVal a b * BF3Table k a b) * ov k) := by
      intro a ha
      have h2 : ∀ b, b < 3 → YFVal a b * MF n μ a b =
          sumRange 10 (fun k => (YFVal a b * BF3Table k a b) * ov k) := by
        intro b hb
        rw [MF_eq_BF3 h a b ha hb]
        unfold dot10 BF3Vec
        dsimp only [ov]
        simp only [sumRange, Int.zero_add, Int.mul_add]
        simp only [← Int.mul_assoc]
      rw [sumRange_congr h2, sumRange_swap]
      apply sumRange_congr; intro k _
      have hpull : ∀ b, b < 3 → YFVal a b * BF3Table k a b * ov k = ov k * (YFVal a b * BF3Table k a b) :=
        fun _ _ => Int.mul_comm _ _
      rw [sumRange_congr hpull, sumRange_mul_left, Int.mul_comm]
    rw [sumRange_congr h1, sumRange_swap]
    apply sumRange_congr; intro k _
    have hpull : ∀ a, a < 3 → sumRange 3 (fun b => YFVal a b * BF3Table k a b) * ov k =
        ov k * sumRange 3 (fun b => YFVal a b * BF3Table k a b) := fun _ _ => Int.mul_comm _ _
    rw [sumRange_congr hpull, sumRange_mul_left, Int.mul_comm]
  have htrace_eq : ∀ k, k < 10 →
      sumRange 7 (fun a => sumRange 7 (fun b => Y7Val a b * B7Table k a b)) +
      sumRange 3 (fun a => sumRange 3 (fun b => YFVal a b * BF3Table k a b)) = dualTrace k := by
    intro k hk
    have hchk : (List.range 10).all (fun j =>
        decide (sumRange 7 (fun a => sumRange 7 (fun b => Y7Val a b * B7Table j a b)) +
                sumRange 3 (fun a => sumRange 3 (fun b => YFVal a b * BF3Table j a b)) = dualTrace j)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hchk k (List.mem_range.mpr hk))
  have hcomb : 0 ≤ sumRange 10 (fun k => dualTrace k * ov k) := by
    have hsum : sumRange 10 (fun k => dualTrace k * ov k) =
        sumRange 7 (fun a => sumRange 7 (fun b => Y7Val a b * M7 n μ a b)) +
        sumRange 3 (fun a => sumRange 3 (fun b => YFVal a b * MF n μ a b)) := by
      rw [hY7_eval, hYF_eval, ← sumRange_add_fn]
      apply sumRange_congr; intro k hk
      rw [← Int.add_mul, htrace_eq k hk]
    rw [hsum]; omega
  have hdt := dualTrace_exact
  have hdz : ∀ i, i < 8 → dualTrace (i + 2) = 0 := fun i hi =>
    of_decide_eq_true (List.all_eq_true.mp hdt.2.2 i (List.mem_range.mpr hi))
  simp only [sumRange, hdt.1, hdt.2.1,
    hdz 0 (by decide), hdz 1 (by decide), hdz 2 (by decide), hdz 3 (by decide),
    hdz 4 (by decide), hdz 5 (by decide), hdz 6 (by decide), hdz 7 (by decide),
    Int.zero_mul, Int.zero_add, Int.add_zero] at hcomb
  exact hcomb

/-! ## Section 5. Headline Theorems: Unconditional All-`n` Degree-6 Upper Bound & Phase Transition -/

private theorem pow3_ge_27 {n : Nat} (hn : 3 ≤ n) : 27 ≤ 3 ^ n := by
  have h : 3 ^ 3 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  exact Nat.le_trans (by decide) h

private theorem pow3_ge_81 {n : Nat} (hn : 4 ≤ n) : 81 ≤ 3 ^ n := by
  have h : 3 ^ 4 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  exact Nat.le_trans (by decide) h

private theorem pow3_ge_243 {n : Nat} (hn : 5 ≤ n) : 243 ≤ 3 ^ n := by
  have h : 3 ^ 5 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  exact Nat.le_trans (by decide) h

/-- **THEOREM 3A (Exact Integer Unconditional Degree-6 Cap-Set Upper Bound, ALL `n ≥ 3`):**
    For EVERY `n ≥ 3`, EVERY `D > 0`, and EVERY unrestricted `FeasibleL3F3 n D μ`
    (NO symmetry, NO nonnegativity, NO localizing):
    ```
      2,339,838,423 · ∑_{x < 3^n} μ [x] ≤ (760,267,170 · (3^n - 1) + 2,339,838,423) · D.
    ``` -/
theorem lasserre3_capset_exact_bound_all_n {n D : Nat} (hn : 3 ≤ n) {μ : List Nat → Int}
    (h : FeasibleL3F3 n D μ) :
    (-t2Dual) * sumObjL3 (3 ^ n) μ ≤
    (t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual)) * (D : Int) := by
  let N : Int := ((3 ^ n : Nat) : Int)
  let S1 : Int := sumObjL3 (3 ^ n) μ
  let S2 : Int := sumRange (3 ^ n) (fun x => sumRange (3 ^ n) (fun y => if x = y then 0 else μ [x, y]))
  change (-t2Dual) * S1 ≤ (t1Dual * (N - 1) + (-t2Dual)) * (D : Int)
  have hN27 : (27 : Int) ≤ N := Int.ofNat_le.mpr (pow3_ge_27 hn)
  have hfac_pos : 0 < (N - 3) * (N - 9) := Int.mul_pos (by omega) (by omega)
  have hdual := μBar_dual_ineq h
  rw [μBar_point_eq n μ, μBar_pair_eq n μ] at hdual
  have hdual_fac : 0 ≤ ((N - 3) * (N - 9)) * (t1Dual * (N - 1) * S1 + t2Dual * S2) := by
    have heq : t1Dual * ((N - 1) * ((N - 3) * (N - 9)) * S1) + t2Dual * ((N - 3) * (N - 9) * S2) =
        ((N - 3) * (N - 9)) * (t1Dual * (N - 1) * S1 + t2Dual * S2) := by
      rw [Int.mul_add]
      have p1 : t1Dual * ((N - 1) * ((N - 3) * (N - 9)) * S1) = (N - 3) * (N - 9) * (t1Dual * (N - 1) * S1) := by ac_rfl
      have p2 : t2Dual * ((N - 3) * (N - 9) * S2) = (N - 3) * (N - 9) * (t2Dual * S2) := by ac_rfl
      rw [p1, p2]
    rw [← heq]; exact hdual
  have hS2_ub : (-t2Dual) * S2 ≤ t1Dual * (N - 1) * S1 := by
    have hnn : 0 ≤ t1Dual * (N - 1) * S1 + t2Dual * S2 := by
      apply Classical.byContradiction; intro hlt
      have hneg : t1Dual * (N - 1) * S1 + t2Dual * S2 < 0 := by omega
      have hmul := Int.mul_neg_of_pos_of_neg hfac_pos hneg
      omega
    have hneg_t2 : (-t2Dual) * S2 = -(t2Dual * S2) := Int.neg_mul t2Dual S2
    omega
  have hcs := feasibleL3F3_cauchy_schwarz h
  have ht2_pos : 0 < -t2Dual := by have := dual_ratio_le_13_40; omega
  have ht1_pos : 0 < t1Dual := dual_ratio_le_13_40.1
  have hD_pos : 0 < (D : Int) := Int.ofNat_lt.mpr h.posD
  by_cases hS1_pos : 0 < S1
  · have h1 : (-t2Dual) * (S1 * S1) ≤ (-t2Dual) * ((D : Int) * (S1 + S2)) :=
      Int.mul_le_mul_of_nonneg_left hcs (by omega)
    have h2 : (-t2Dual) * ((D : Int) * (S1 + S2)) = (D : Int) * ((-t2Dual) * S1 + (-t2Dual) * S2) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]; congr 1 <;> ac_rfl
    have h3 : (D : Int) * ((-t2Dual) * S1 + (-t2Dual) * S2) ≤
        (D : Int) * ((-t2Dual) * S1 + t1Dual * (N - 1) * S1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h4 : (-t2Dual) * (S1 * S1) ≤ (D : Int) * ((-t2Dual) * S1 + t1Dual * (N - 1) * S1) :=
      Int.le_trans h1 (by rw [h2]; exact h3)
    have hfactor : S1 * (((t1Dual * (N - 1) + (-t2Dual)) * (D : Int)) - (-t2Dual) * S1) =
        (D : Int) * ((-t2Dual) * S1 + t1Dual * (N - 1) * S1) - (-t2Dual) * (S1 * S1) := by
      rw [Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : S1 * (t1Dual * (N - 1) * (D : Int)) = (D : Int) * (t1Dual * (N - 1) * S1) := by ac_rfl
      have c2 : S1 * (-t2Dual * (D : Int)) = (D : Int) * (-t2Dual * S1) := by ac_rfl
      have c3 : S1 * (-t2Dual * S1) = -t2Dual * (S1 * S1) := by ac_rfl
      rw [c1, c2, c3]; omega
    have hdiff_nn : 0 ≤ S1 * (((t1Dual * (N - 1) + (-t2Dual)) * (D : Int)) - (-t2Dual) * S1) := by
      rw [hfactor]; omega
    apply Classical.byContradiction; intro hbad
    have hneg : ((t1Dual * (N - 1) + (-t2Dual)) * (D : Int)) - (-t2Dual) * S1 < 0 := by omega
    have hmlt := Int.mul_neg_of_pos_of_neg hS1_pos hneg
    omega
  · have hS1_le : S1 ≤ 0 := by omega
    have hL_le : (-t2Dual) * S1 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hS1_le
    have hR_nn : 0 ≤ (t1Dual * (N - 1) + (-t2Dual)) * (D : Int) :=
      Int.mul_nonneg (by have := Int.mul_nonneg (show 0 ≤ t1Dual by omega) (show 0 ≤ N - 1 by omega); omega) (by omega)
    omega

/-- **THEOREM 3B (Clean Rational Unconditional Degree-6 Cap-Set Upper Bound, ALL `n ≥ 3`):**
    For EVERY `n ≥ 3`, EVERY `D > 0`, and EVERY unrestricted `FeasibleL3F3 n D μ`:
    ```
      40 · ∑_{x < 3^n} μ [x] ≤ (13 · 3^n + 27) · D     (i.e. L_3(H_3(F_3^n)) ≤ 0.325 · 3^n + 0.675).
    ``` -/
theorem lasserre3_capset_upper_all_n {n D : Nat} (hn : 3 ≤ n) {μ : List Nat → Int}
    (h : FeasibleL3F3 n D μ) :
    40 * sumObjL3 (3 ^ n) μ ≤ (13 * ((3 ^ n : Nat) : Int) + 27) * (D : Int) := by
  have hex := lasserre3_capset_exact_bound_all_n hn h
  have hrat := dual_ratio_le_13_40
  have hN27 : (27 : Int) ≤ ((3 ^ n : Nat) : Int) := Int.ofNat_le.mpr (pow3_ge_27 hn)
  have hD_nn : (0 : Int) ≤ (D : Int) := Int.natCast_nonneg D
  have h40_le : 40 * (t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual)) ≤
      (13 * ((3 ^ n : Nat) : Int) + 27) * (-t2Dual) := by
    have h1 : 40 * (t1Dual * (((3 ^ n : Nat) : Int) - 1)) = (40 * t1Dual) * (((3 ^ n : Nat) : Int) - 1) := by ac_rfl
    have h2 : (40 * t1Dual) * (((3 ^ n : Nat) : Int) - 1) ≤ (13 * (-t2Dual)) * (((3 ^ n : Nat) : Int) - 1) :=
      Int.mul_le_mul_of_nonneg_right hrat.2.2 (by omega)
    have h3 : (13 * (-t2Dual)) * (((3 ^ n : Nat) : Int) - 1) + 40 * (-t2Dual) =
        (13 * ((3 ^ n : Nat) : Int) + 27) * (-t2Dual) := by
      rw [Int.mul_sub, Int.add_mul]
      have c1 : 13 * -t2Dual * ((3 ^ n : Nat) : Int) = 13 * ((3 ^ n : Nat) : Int) * -t2Dual := by ac_rfl
      rw [c1]; omega
    rw [Int.mul_add, h1]; omega
  have hmul1 : (-t2Dual) * (40 * sumObjL3 (3 ^ n) μ) ≤
      (-t2Dual) * ((13 * ((3 ^ n : Nat) : Int) + 27) * (D : Int)) := by
    have hL : (-t2Dual) * (40 * sumObjL3 (3 ^ n) μ) = 40 * ((-t2Dual) * sumObjL3 (3 ^ n) μ) := by ac_rfl
    have hR : (-t2Dual) * ((13 * ((3 ^ n : Nat) : Int) + 27) * (D : Int)) =
        ((13 * ((3 ^ n : Nat) : Int) + 27) * (-t2Dual)) * (D : Int) := by ac_rfl
    have hstep1 : 40 * ((-t2Dual) * sumObjL3 (3 ^ n) μ) ≤
        40 * ((t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual)) * (D : Int)) :=
      Int.mul_le_mul_of_nonneg_left hex (by decide)
    have hstep2 : 40 * ((t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual)) * (D : Int)) =
        (40 * (t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual))) * (D : Int) := by ac_rfl
    have hstep3 : (40 * (t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual))) * (D : Int) ≤
        ((13 * ((3 ^ n : Nat) : Int) + 27) * (-t2Dual)) * (D : Int) :=
      Int.mul_le_mul_of_nonneg_right h40_le hD_nn
    rw [hL, hR]; exact Int.le_trans hstep1 (by rw [hstep2]; exact hstep3)
  apply Classical.byContradiction; intro hbad
  have hlt : (13 * ((3 ^ n : Nat) : Int) + 27) * (D : Int) - 40 * sumObjL3 (3 ^ n) μ < 0 := by omega
  have hmlt := Int.mul_neg_of_pos_of_neg (show 0 < -t2Dual by omega) hlt
  rw [Int.mul_sub] at hmlt
  omega

/-- **THEOREM 4 (Unconditional Non-Symmetric Degree-4 vs. Degree-6 Cap-Set Phase Transition, ALL `n ≥ 4`):**
    For EVERY `n ≥ 4` (every dimension where any cap set strictly separates below `3^{n-1}`):
    1. Full localizing nonnegative Order-2 Lasserre (Degree-4 SoS) achieves `L_2^{loc+}(H_3(F_3^n)) ≥ 3^{n-1}`;
    2. Unrestricted Order-3 Lasserre (Degree-6 SoS, NO symmetry/nonnegativity/localization) strictly
       collapses below `3^{n-1}`: `3 · ∑_{x < 3^n} μ [x] < 3^n · D` for EVERY feasible `(D, μ)`!
    3. Moreover, for all `n ≥ 5`, the gap is exponentially large:
       `L_2^{loc+}(H_3(F_3^n)) - L_3(H_3(F_3^n)) ≥ (3^n - 81) / 120 > 0`! -/
theorem capset_degree4_vs_degree6_phase_transition {n : Nat} (hn : 4 ≤ n) :
    (∃ (D2 : Int) (μ2 : Supp4 → Int),
      FeasibleL2LocF3 n D2 μ2 ∧ (∀ S : Supp4, 0 ≤ μ2 S) ∧
      3 * sumObj (3 ^ n) μ2 = ((3 ^ n : Nat) : Int) * D2) ∧
    (∀ (D3 : Nat) (μ3 : List Nat → Int), FeasibleL3F3 n D3 μ3 →
      3 * sumObjL3 (3 ^ n) μ3 < ((3 ^ n : Nat) : Int) * (D3 : Int)) ∧
    (5 ≤ n → ∀ (D3 : Nat) (μ3 : List Nat → Int), FeasibleL3F3 n D3 μ3 →
      120 * sumObjL3 (3 ^ n) μ3 + (((3 ^ n : Nat) : Int) - 81) * (D3 : Int) ≤
      40 * ((3 ^ n : Nat) : Int) * (D3 : Int)) := by
  refine ⟨lasserre2_loc_capset_all_n n, ?_, ?_⟩
  · intro D3 μ3 h3
    have hex := lasserre3_capset_exact_bound_all_n (by omega) h3
    have hN81 : (81 : Int) ≤ ((3 ^ n : Nat) : Int) := Int.ofNat_le.mpr (pow3_ge_81 hn)
    have hD_pos : (0 : Int) < (D3 : Int) := Int.ofNat_lt.mpr h3.posD
    -- Check exact margin at N ≥ 81: 3 * (t1Dual * (N - 1) + (-t2Dual)) < N * (-t2Dual)!
    -- Equivalently: (-t2Dual - 3 * t1Dual) * N > 3 * (-t2Dual - t1Dual).
    -- Here -t2Dual - 3 * t1Dual = 59,036,913; at N = 81: 81 * 59,036,913 = 4,781,989,953 > 4,738,713,759 = 3 * 1,579,571,253!
    have hstrict_coeff : 3 * (t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual)) <
        ((3 ^ n : Nat) : Int) * (-t2Dual) := by
      unfold t1Dual t2Dual; omega
    have hmul_D : 3 * ((t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual)) * (D3 : Int)) <
        (((3 ^ n : Nat) : Int) * (-t2Dual)) * (D3 : Int) := by
      have hL : 3 * ((t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual)) * (D3 : Int)) =
          (3 * (t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual))) * (D3 : Int) := by ac_rfl
      rw [hL]
      exact Int.mul_lt_mul_of_pos_right hstrict_coeff hD_pos
    have hcomb : (-t2Dual) * (3 * sumObjL3 (3 ^ n) μ3) <
        (-t2Dual) * (((3 ^ n : Nat) : Int) * (D3 : Int)) := by
      have hL : (-t2Dual) * (3 * sumObjL3 (3 ^ n) μ3) = 3 * ((-t2Dual) * sumObjL3 (3 ^ n) μ3) := by ac_rfl
      have hR : (-t2Dual) * (((3 ^ n : Nat) : Int) * (D3 : Int)) = (((3 ^ n : Nat) : Int) * (-t2Dual)) * (D3 : Int) := by ac_rfl
      rw [hL, hR]
      exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left hex (by decide)) hmul_D
    apply Classical.byContradiction; intro hge
    have hdiff : 0 ≤ 3 * sumObjL3 (3 ^ n) μ3 - ((3 ^ n : Nat) : Int) * (D3 : Int) := by omega
    have hmul := Int.mul_nonneg (show 0 ≤ -t2Dual by unfold t2Dual; decide) hdiff
    rw [Int.mul_sub] at hmul
    omega
  · intro hn5 D3 μ3 h3
    have hub := lasserre3_capset_upper_all_n (by omega) h3
    have hmul3 : 120 * sumObjL3 (3 ^ n) μ3 ≤ (39 * ((3 ^ n : Nat) : Int) + 81) * (D3 : Int) := by
      have h1 : 120 * sumObjL3 (3 ^ n) μ3 = 3 * (40 * sumObjL3 (3 ^ n) μ3) := by omega
      have h2 : (39 * ((3 ^ n : Nat) : Int) + 81) * (D3 : Int) = 3 * ((13 * ((3 ^ n : Nat) : Int) + 27) * (D3 : Int)) := by
        rw [← Int.mul_assoc]; congr 1; omega
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_left hub (by decide)
    have hrew : (39 * ((3 ^ n : Nat) : Int) + 81) * (D3 : Int) + (((3 ^ n : Nat) : Int) - 81) * (D3 : Int) =
        40 * ((3 ^ n : Nat) : Int) * (D3 : Int) := by
      rw [← Int.add_mul]; congr 1; omega
    omega

/-- Explicit 9-cap paraboloid `{(x, y, x^2 + y^2) : x, y ∈ F_3}` in `F_3^3` for non-vacuity. -/
def paraboloid9 (v : Nat) : Bool :=
  v == 0 || v == 10 || v == 11 || v == 12 || v == 15 || v == 22 || v == 23 || v == 25 || v == 26

private theorem paraboloid9_is_cap :
    ∀ a b : Nat, a < 3 ^ 3 → b < 3 ^ 3 → a ≠ b →
      paraboloid9 a = true → paraboloid9 b = true → paraboloid9 (f3Third 3 a b) = false := by
  have h : (List.range 27).all (fun a => (List.range 27).all (fun b =>
      if a != b && paraboloid9 a && paraboloid9 b then !paraboloid9 (f3Third 3 a b) else true)) = true := by decide
  intro a b ha hb hab hAa hAb
  have ha27 : a < 27 := by simpa using ha
  have hb27 : b < 27 := by simpa using hb
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha27)) b (List.mem_range.mpr hb27)
  have hne : (a != b) = true := bne_iff_ne.mpr hab
  simp only [hne, hAa, hAb, Bool.and_true, ite_true, Bool.not_eq_true'] at h1
  exact h1

/-- **Non-Vacuity Control on `F_3^3`:** The 9-cap paraboloid is feasible for `FeasibleL3F3 3 1`
    with objective `9` (`40 · 9 = 360 ≤ 378 = 13 · 27 + 27`). -/
theorem lasserre3_F3_3_paraboloid_9 :
    FeasibleL3F3 3 1 (indL3 paraboloid9) ∧ sumObjL3 27 (indL3 paraboloid9) = 9 := by
  refine ⟨indicator_feasibleL3F3 3 paraboloid9 paraboloid9_is_cap, ?_⟩
  decide

end Lasserre3CapSetPhase


