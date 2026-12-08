import Lasserre3CapSetPG3Pullback

/-!
# Exact Non-Symmetric Cap-Set Sherali–Adams 5-Tier Tower & Dimension-Jump Phase Transitions (`Link 2`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, STRICTLY CONSTRUCTIVE
Lean 4.35.0 axioms (`[propext, Quot.sound]` — ZERO `Classical.choice`!) formalization of the
complete non-symmetric Sherali–Adams hierarchy on the ternary cap-set hypergraph `H_3(F_3^n)`
for Rounds `r = 1, 2, 3, 4`:

## Main Theorems (ALL Strictly Constructive `[propext, Quot.sound]`, ZERO `Classical.choice`!)
1. **Round 1 (`sa1_capset_exact`):** `∀ n ≥ 2`, exact `SA_1(H_3(F_3^n)) / 3^n = 4 / 7`.
2. **Round 2 (`sa2_capset_exact` & `sa2_capset_strictly_exceeds_integer`):**
   `∀ n ≥ 2`, exact `SA_2(H_3(F_3^n)) / 3^n = 8 / 15`, strictly exceeding integer
   `lim SA_2(H_3(N))/N = 6/13` (`8/15 = 0.5333... > 6/13 = 0.4615...`).
3. **Round 3 4-Simplex Phase Transition (`sa3_capset_n2_exact`, `sa3_capset_ge3_exact`, `sa3_capset_phase_jump`):**
   - At `n = 2`: exact `SA_3(H_3(F_3^2)) / 9 = 8 / 17` (`= 0.470588...`, no 4-simplex in `F_3^2`).
   - For ALL `n ≥ 3`: exact `SA_3(H_3(F_3^n)) / 3^n = 6 / 13` (`= 0.461538... < 8 / 17`).
4. **Round 4 5-Simplex Phase Transition (`sa4_capset_n3_exact`, `sa4_capset_ge4_exact`, `sa4_capset_phase_jump`):**
   - At `n = 3`: exact `SA_4(H_3(F_3^3)) / 27 = 48 / 115` (`= 0.417391...`, no 5-simplex in `F_3^3`).
   - For ALL `n ≥ 4`: exact `SA_4(H_3(F_3^n)) / 3^n = 32 / 77` (`= 0.415584... < 48 / 115`).
5. **5-Tier Strict Separation Tower (`capset_sa_5tier_strict_tower`):**
   `32/77 < 48/115 < 6/13 < 8/17 < 8/15 < 4/7 < 2/3`.
6. **Literal Soundness, Non-Vacuity & Negative Tamper (`indicator_feasibleSA_F3`,
   `nonvacuity_cap4_sa`, `tamper_collinear_not_feasible_sa`).**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000

namespace CapSetSATowerExact

open Lasserre2Cert
open Lasserre2CapSetBarrier
open Lasserre3CapSetPG3Data
open Lasserre3CapSetPG3Greedy
open Lasserre3CapSetPG3Pullback

private theorem checkAllNat_of_forall {N : Nat} {f : Nat → Bool}
    (hf : ∀ i, i < N → f i = true) : checkAllNat N f = true := by
  induction N with
  | zero => rfl
  | succ m ih =>
    unfold checkAllNat
    rw [ih (fun i hi => hf i (by omega)), hf m (by omega)]; rfl

private theorem nodup_filter_gen {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    cases p a
    · exact nodup_filter_gen p hxs
    · refine List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, nodup_filter_gen p hxs⟩

private theorem pow3_le_mono {a b : Nat} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; exact Nat.le_refl 1
  | succ b' ih =>
    if hab : a ≤ b' then
      have := ih hab; rw [Nat.pow_succ]; omega
    else
      have hab1 : a = b' + 1 := by omega
      rw [hab1]; exact Nat.le_refl _

private theorem pow3_mono {a b : Nat} (h : a < b) : 3 ^ a < 3 ^ b := by
  have h1 : 3 ^ a ≤ 3 ^ (b - 1) := pow3_le_mono (by omega)
  have hb : b = (b - 1) + 1 := by omega
  have hp : 0 < 3 ^ (b - 1) := pow3_pos (b - 1)
  rw [hb, Nat.pow_succ]; omega

/-! ## Section 1. Literal Non-Symmetric Sherali–Adams Definition & Soundness on `H_3(F_3^n)` -/

/-- Recursive Boolean lift `booleLift y I J = ∑_{L ⊆ J} (-1)^|L| y(I ∪ L)`. -/
def booleLift (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | x :: xs => booleLift y I xs - booleLift y (x :: I) xs

/-- Affine-line lift `lineLift n y a b I J = (2 - x_a - x_b - x_{-a-b}) ∏_{u∈I} x_u ∏_{v∈J} (1 - x_v)`. -/
def lineLift (n : Nat) (y : List Nat → Int) (a b : Nat) (I J : List Nat) : Int :=
  2 * booleLift y I J
  - booleLift y (a :: I) J
  - booleLift y (b :: I) J
  - booleLift y (f3Third n a b :: I) J

/-- Objective `∑_{x ∈ F_3^n} y({x})`. -/
def sumY1 (n : Nat) (y : List Nat → Int) : Int :=
  sumRange (3 ^ n) (fun x => y [x])

/-- Literal Round-`r` non-symmetric Sherali–Adams feasibility on `H_3(F_3^n)` at denominator `D > 0`.
    No symmetry assumption on `y` whatsoever! -/
def FeasibleSA_F3 (r n : Nat) (D : Int) (y : List Nat → Int) : Prop :=
  0 < D ∧
  y [] = D ∧
  (∀ U V : List Nat, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V) ∧
  (∀ I J : List Nat, (∀ x ∈ I, x < 3 ^ n) → (∀ x ∈ J, x < 3 ^ n) →
    I.length + J.length ≤ r + 1 → 0 ≤ booleLift y I J) ∧
  (∀ a b : Nat, a < 3 ^ n → b < 3 ^ n → a ≠ b →
    ∀ I J : List Nat, (∀ x ∈ I, x < 3 ^ n) → (∀ x ∈ J, x < 3 ^ n) →
      I.length + J.length ≤ r → 0 ≤ lineLift n y a b I J)

/-- Cap-set predicate on `F_3^n`. -/
def IsCapSetF3 (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a b, a < 3 ^ n → b < 3 ^ n → a ≠ b → A a = true → A b = true → A (f3Third n a b) = false

/-- Rank-1 indicator moment vector `1_{U ⊆ A}`. -/
def indMu (A : Nat → Bool) (U : List Nat) : Int :=
  if U.all A then 1 else 0

private theorem bool_ind_step (b1 b2 b3 : Bool) :
    (if (b2 && b3) = true then (1 : Int) else 0) - (if ((b1 && b2) && b3) = true then 1 else 0) =
    if (b2 && (!b1 && b3)) = true then 1 else 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem bool_line_step (bI bJ ba bb bc : Bool) (hnot : !(ba && bb && bc) = true) :
    (0 : Int) ≤
      2 * (if (bI && bJ) = true then 1 else 0)
      - (if ((ba && bI) && bJ) = true then 1 else 0)
      - (if ((bb && bI) && bJ) = true then 1 else 0)
      - (if ((bc && bI) && bJ) = true then 1 else 0) := by
  cases bI <;> cases bJ <;> cases ba <;> cases bb <;> cases bc <;> simp_all <;> decide

private theorem booleLift_indMu (A : Nat → Bool) (I J : List Nat) :
    booleLift (indMu A) I J = if I.all A && J.all (fun x => !A x) then 1 else 0 := by
  induction J generalizing I with
  | nil => simp [booleLift, indMu]
  | cons x xs ih =>
    simp only [booleLift, ih I, ih (x :: I), List.all_cons]
    exact bool_ind_step (A x) (I.all A) (xs.all (fun z => !A z))

/-- **LITERAL SOUNDNESS (STRICTLY CONSTRUCTIVE)**: Every cap set `A ⊆ F_3^n` induces a valid
    `FeasibleSA_F3 r n 1 (indMu A)` for EVERY round `r : Nat`, proving `r_3(F_3^n) ≤ SA_r(H_3(F_3^n))`! -/
theorem indicator_feasibleSA_F3 (r n : Nat) (A : Nat → Bool) (hCap : IsCapSetF3 n A) :
    FeasibleSA_F3 r n 1 (indMu A) ∧
    sumY1 n (indMu A) = sumRange (3 ^ n) (fun x => if A x then 1 else 0) := by
  refine ⟨⟨by decide, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro U V hUV; unfold indMu
    cases h1 : U.all A <;> cases h2 : V.all A
    · rfl
    · exfalso
      have h1' : U.all A = true := List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h2 x ((hUV x).mp hx))
      rw [h1] at h1'; cases h1'
    · exfalso
      have h2' : V.all A = true := List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h1 x ((hUV x).mpr hx))
      rw [h2] at h2'; cases h2'
    · rfl
  · intro I J _ _ _; rw [booleLift_indMu]; split <;> decide
  · intro a b ha hb hab I J _ _ _
    unfold lineLift
    rw [booleLift_indMu, booleLift_indMu, booleLift_indMu, booleLift_indMu]
    simp only [List.all_cons]
    refine bool_line_step (I.all A) (J.all (fun x => !A x)) (A a) (A b) (A (f3Third n a b)) ?_
    cases hAa : A a <;> cases hAb : A b
    · rfl
    · rfl
    · rfl
    · rw [hCap a b ha hb hab hAa hAb]; rfl
  · unfold sumY1; refine sumRange_congr (fun x _ => by simp [indMu])

/-! ### Constructive Lift Algebra -/

private theorem elem_iff_mem_nat {x : Nat} {L : List Nat} : L.elem x = true ↔ x ∈ L := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    simp only [List.elem_cons, List.mem_cons]
    if hxy : x = y then
      subst hxy; simp
    else
      rw [beq_false_of_ne hxy]
      exact ⟨fun h => Or.inr (ih.mp h), fun h => h.elim (fun he => absurd he hxy) ih.mpr⟩

private theorem booleLift_ext_I {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    {I1 I2 : List Nat} (hI : ∀ z, z ∈ I1 ↔ z ∈ I2) (J : List Nat) :
    booleLift y I1 J = booleLift y I2 J := by
  induction J generalizing I1 I2 with
  | nil => exact hy I1 I2 hI
  | cons x xs ih =>
    simp only [booleLift]
    have h1 := ih hI
    have h2 := ih (I1 := x :: I1) (I2 := x :: I2) (fun z => by
      simp only [List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (fun m => Or.inr ((hI z).mp m)),
             fun h => h.elim Or.inl (fun m => Or.inr ((hI z).mpr m))⟩)
    rw [h1, h2]

private theorem booleLift_mem_eq_zero {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    {I J : List Nat} {x : Nat} (hxI : x ∈ I) (hxJ : x ∈ J) :
    booleLift y I J = 0 := by
  induction J generalizing I with
  | nil => cases hxJ
  | cons a as ih =>
    simp only [booleLift]
    cases hxJ with
    | head =>
      have hsame : ∀ z, z ∈ I ↔ z ∈ x :: I := fun z => by
        simp only [List.mem_cons]; exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hxI) id⟩
      rw [booleLift_ext_I hy hsame as]; omega
    | tail _ hxa =>
      rw [ih hxI hxa, ih (List.Mem.tail a hxI) hxa]; omega

private theorem booleLift_cons_cons_J {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    (I J : List Nat) (a b : Nat) :
    booleLift y I (a :: b :: J) = booleLift y I (b :: a :: J) := by
  simp only [booleLift]
  have h1 : booleLift y (b :: a :: I) J = booleLift y (a :: b :: I) J :=
    booleLift_ext_I hy (fun z => by
      simp only [List.mem_cons]
      exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
             fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩) J
  rw [h1]; omega

private theorem booleLift_dup_J {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    (I J : List Nat) (a : Nat) :
    booleLift y I (a :: a :: J) = booleLift y I (a :: J) := by
  simp only [booleLift]
  have h1 : booleLift y (a :: a :: I) J = booleLift y (a :: I) J :=
    booleLift_ext_I hy (fun z => by
      simp only [List.mem_cons]
      exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl h1; exact Or.inl h2; exact Or.inr h3,
             fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)⟩) J
  rw [h1]; omega

private theorem booleLift_ext_J {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    (I : List Nat) {J1 J2 : List Nat} (hJ : ∀ z, z ∈ J1 ↔ z ∈ J2) :
    booleLift y I J1 = booleLift y I J2 := by
  have hcanon : ∀ J : List Nat, ∀ I0, booleLift y I0 J = booleLift y I0 (canonSet J) := by
    intro J; induction J with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro I0
      have hstep : booleLift y I0 (x :: xs) = booleLift y I0 (x :: canonSet xs) := by
        simp only [booleLift, ih I0, ih (x :: I0)]
      rw [hstep]
      change booleLift y I0 (x :: canonSet xs) = booleLift y I0 (insertOrd x (canonSet xs))
      have hins : ∀ (L : List Nat), ∀ I1, booleLift y I1 (x :: L) = booleLift y I1 (insertOrd x L) := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons a as iha =>
          intro I1; unfold insertOrd
          split
          · rfl
          · split
            · rename_i heq; subst heq; exact booleLift_dup_J hy I1 as x
            · rw [booleLift_cons_cons_J hy I1 as x a]
              change booleLift y I1 (x :: as) - booleLift y (a :: I1) (x :: as) =
                     booleLift y I1 (insertOrd x as) - booleLift y (a :: I1) (insertOrd x as)
              rw [iha I1, iha (a :: I1)]
      exact hins (canonSet xs) I0
  rw [hcanon J1 I, hcanon J2 I, canonSet_ext hJ]

private theorem booleLift_scale (c : Int) (y : List Nat → Int) (I J : List Nat) :
    booleLift (fun U => c * y U) I J = c * booleLift y I J := by
  induction J generalizing I with
  | nil => rfl
  | cons x xs ih => simp only [booleLift, ih I, ih (x :: I), Int.mul_sub]

private theorem booleLift_sub (y1 y2 : List Nat → Int) (I J : List Nat) :
    booleLift (fun U => y1 U - y2 U) I J = booleLift y1 I J - booleLift y2 I J := by
  induction J generalizing I with
  | nil => rfl
  | cons x xs ih => simp only [booleLift, ih I, ih (x :: I)]; omega

private theorem booleLift_cons_shift {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V) (z : Nat) (I J : List Nat) :
    booleLift (fun U => y (z :: U)) I J = booleLift y (z :: I) J := by
  induction J generalizing I with
  | nil => rfl
  | cons w ws ih =>
    simp only [booleLift, ih I, ih (w :: I)]
    have hsw : booleLift y (z :: w :: I) ws = booleLift y (w :: z :: I) ws :=
      booleLift_ext_I hy (fun u => by
        simp only [List.mem_cons]
        exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
               fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩) ws
    rw [hsw]

private theorem lineLift_eq_booleLift {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V) (n a b : Nat) (I J : List Nat) :
    lineLift n y a b I J =
    booleLift (fun U => 2 * y U - y (a :: U) - y (b :: U) - y (f3Third n a b :: U)) I J := by
  unfold lineLift
  rw [booleLift_sub, booleLift_sub, booleLift_sub, booleLift_scale,
      booleLift_cons_shift hy, booleLift_cons_shift hy, booleLift_cons_shift hy]

private theorem booleLift_map {y1 y2 : List Nat → Int} {f : Nat → Nat} {r : Nat}
    (heq : ∀ U : List Nat, (∀ x ∈ U, x < r) → y1 (U.map f) = y2 U)
    {I J : List Nat} (hI : ∀ x ∈ I, x < r) (hJ : ∀ x ∈ J, x < r) :
    booleLift y1 (I.map f) (J.map f) = booleLift y2 I J := by
  induction J generalizing I with
  | nil => exact heq I hI
  | cons x xs ih =>
    have hx : x < r := hJ x (List.Mem.head xs)
    have hxs : ∀ z ∈ xs, z < r := fun z hz => hJ z (List.Mem.tail x hz)
    simp only [List.map_cons, booleLift]
    rw [ih hI hxs]
    have hxI : ∀ z ∈ x :: I, z < r := fun z hz => by cases hz with | head => exact hx | tail _ h => exact hI z h
    have h2 := ih hxI hxs
    simp only [List.map_cons] at h2
    rw [h2]

private theorem canonSet_length_le (U : List Nat) : (canonSet U).length ≤ U.length := by
  have hins : ∀ x (L : List Nat), (insertOrd x L).length ≤ L.length + 1 := by
    intro x L; induction L with
    | nil => simp [insertOrd]
    | cons a as ih =>
      unfold insertOrd
      split
      · simp
      · split
        · simp
        · simp only [List.length_cons]; omega
  induction U with
  | nil => simp [canonSet]
  | cons x xs ih =>
    have h1 := hins x (canonSet xs)
    change (insertOrd x (canonSet xs)).length ≤ xs.length + 1; omega

private theorem mem_pairsOf_iff {S : List Nat} {p : Nat × Nat} :
    p ∈ pairsOf S → p.1 ∈ S ∧ p.2 ∈ S ∧ (S.Nodup → p.1 ≠ p.2) := by
  induction S with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h; simp only [pairsOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, heq⟩ | hrest
    · cases heq
      refine ⟨List.Mem.head xs, List.Mem.tail x hy, fun hnd he => ?_⟩
      change x = y at he; subst he; exact (List.nodup_cons.mp hnd).1 hy
    · rcases ih hrest with ⟨h1, h2, hne⟩
      exact ⟨List.Mem.tail x h1, List.Mem.tail x h2, fun hnd => hne (List.nodup_cons.mp hnd).2⟩

/-! ## Section 2. Strictly Constructive `AGL(k, 3)` Ordered Affine `k`-Frame Averaging -/

def allTuples (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range N).flatMap (fun v => (allTuples N k).map (fun B => v :: B))

private theorem mem_allTuples {N k : Nat} {B : List Nat} :
    B ∈ allTuples N k ↔ B.length = k ∧ ∀ v ∈ B, v < N := by
  induction k generalizing B with
  | zero =>
    simp only [allTuples, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => nomatch h⟩
    · rintro ⟨hl, _⟩; cases B with | nil => rfl | cons _ _ => simp at hl
  | succ k ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, B', hB', rfl⟩
      rcases ih.mp hB' with ⟨hl, hlt⟩
      refine ⟨by simp [hl], fun x hx => ?_⟩
      cases hx with | head => exact hv | tail _ hx' => exact hlt x hx'
    · rintro ⟨hl, hlt⟩
      cases B with
      | nil => simp at hl
      | cons v B' =>
        refine ⟨v, hlt v (List.Mem.head B'), B',
          ih.mpr ⟨by simp at hl; exact hl, fun x hx => hlt x (List.Mem.tail v hx)⟩, rfl⟩

private theorem nodup_flatMap_disj {α β : Type} {L : List α} {f : α → List β}
    (hL : L.Nodup) (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp hL
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨hf a (List.Mem.head as),
      ih has (fun x hx => hf x (List.Mem.tail a hx))
        (fun x hx y hy hxy => hdisj x (List.Mem.tail a hx) y (List.Mem.tail a hy) hxy), ?_⟩
    intro y hya z hyas heq; subst heq
    rcases List.mem_flatMap.mp hyas with ⟨b, hb, hyb⟩
    exact hdisj a (List.Mem.head as) b (List.Mem.tail a hb) (fun h => ha (h ▸ hb)) y hya hyb

private theorem nodup_map_inj_gen {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_inj_gen hinj hxs⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact ha (hinj y a hfy ▸ hy)

private theorem nodup_allTuples (N k : Nat) : (allTuples N k).Nodup := by
  induction k with
  | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | succ k ih =>
    unfold allTuples
    refine nodup_flatMap_disj List.nodup_range
      (fun v _ => nodup_map_inj_gen (fun _ _ h => (List.cons.inj h).2) ih) ?_
    intro a _ b _ hab y hya hyb
    rcases List.mem_map.mp hya with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hyb with ⟨_, _, heq⟩
    exact hab (List.cons.inj heq).1.symm

private theorem perm_of_nodup_mem_iff_gen {α : Type} [DecidableEq α] {A B : List α}
    (hA : A.Nodup) (hB : B.Nodup) (hmem : ∀ x, x ∈ A ↔ x ∈ B) : A.Perm B := by
  induction A generalizing B with
  | nil =>
    cases B with | nil => exact List.Perm.nil | cons b bs => exfalso; exact nomatch ((hmem b).mpr (List.Mem.head bs))
  | cons a as ih =>
    have haB : a ∈ B := (hmem a).mp (List.Mem.head as)
    rcases List.append_of_mem haB with ⟨B1, B2, rfl⟩
    have hmove : (B1 ++ a :: B2).Perm (a :: (B1 ++ B2)) := List.perm_middle
    have hB' := hmove.nodup_iff.mp hB
    have hAn := List.nodup_cons.mp hA
    have hBn := List.nodup_cons.mp hB'
    have hsub : as.Perm (B1 ++ B2) := ih hAn.2 hBn.2 (fun z => by
      constructor
      · intro hza
        have hza' : z ≠ a := fun he => hAn.1 (he ▸ hza)
        cases hmove.subset ((hmem z).mp (List.Mem.tail a hza)) with
        | head => exact absurd rfl hza'
        | tail _ hz' => exact hz'
      · intro hzB'
        have hza' : z ≠ a := fun he => hBn.1 (he ▸ hzB')
        cases (hmem z).mpr (hmove.symm.subset (List.Mem.tail a hzB')) with
        | head => exact absurd rfl hza'
        | tail _ hz' => exact hz')
    exact (List.Perm.cons a hsub).trans hmove.symm

private theorem list_sum_perm_int {A B : List Int} (hp : A.Perm B) : A.sum = B.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem list_sum_bij {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (f g : α → α) (h : α → Int)
    (hf : ∀ x ∈ L, f x ∈ L) (hg : ∀ x ∈ L, g x ∈ L)
    (hgf : ∀ x ∈ L, g (f x) = x) (hfg : ∀ x ∈ L, f (g x) = x) :
    (L.map (fun x => h (f x))).sum = (L.map h).sum := by
  have hnd_map : (L.map f).Nodup := by
    have hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := fun x hx y hy he => by
      have := hgf x hx; rw [he, hgf y hy] at this; exact this.symm
    clear hf hg hgf hfg h
    induction L with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨ha, has⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has (fun x hx y hy => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy))⟩
      rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
      exact ha (hinj y (List.Mem.tail a hy) a (List.Mem.head as) hfy ▸ hy)
  have hmem : ∀ y, y ∈ L.map f ↔ y ∈ L := fun y => by
    constructor
    · intro hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hf x hx
    · intro hy; exact List.mem_map.mpr ⟨g y, hg y hy, hfg y hy⟩
  have hperm : (L.map f).Perm L := perm_of_nodup_mem_iff_gen hnd_map hnd hmem
  have hmap : (L.map (fun x => h (f x))) = (L.map f).map h := by rw [List.map_map]; rfl
  rw [hmap]
  exact list_sum_perm_int (hperm.map h)

def isIndepBool (n k : Nat) (B : List Nat) : Bool :=
  checkAllNat (3 ^ k) (fun c => if c == 0 then true else f3LinComb n B c != 0)

def linFrames (n k : Nat) : List (List Nat) :=
  (allTuples (3 ^ n) k).filter (isIndepBool n k)

private theorem isIndepBool_iff {n k : Nat} {B : List Nat} :
    isIndepBool n k B = true ↔ ∀ c, 0 < c → c < 3 ^ k → f3LinComb n B c ≠ 0 := by
  unfold isIndepBool
  constructor
  · intro h c hc0 hck
    have hc := checkAllNat_spec h c hck
    rw [beq_false_of_ne (by omega : c ≠ 0)] at hc
    simpa [bne] using hc
  · intro h
    refine checkAllNat_of_forall (fun c hck => ?_)
    if hc0 : c = 0 then simp [hc0]
    else
      rw [beq_false_of_ne hc0]
      simp [bne, beq_false_of_ne (h c (by omega) hck)]

private theorem f3Indep_of_isIndepBool {n k : Nat} {B : List Nat}
    (hlen : B.length = k) (hB : ∀ v ∈ B, v < 3 ^ n) (hi : isIndepBool n k B = true) :
    F3Indep n B := by
  refine ⟨hB, fun c1 c2 hc1 hc2 heq => ?_⟩
  rw [hlen] at hc1 hc2
  have hsub : f3LinComb n B (f3Sub k c1 c2) = 0 := by
    have hs := f3LinComb_sub n B hB c1 c2
    rw [hlen] at hs; rw [hs, heq]; unfold f3Sub; exact f3Add_neg_self n _
  if h0 : f3Sub k c1 c2 = 0 then
    exact (f3Sub_eq_zero_iff hc1 hc2).mp h0
  else
    exact absurd hsub (isIndepBool_iff.mp hi (f3Sub k c1 c2) (by omega) (f3Sub_lt k c1 c2))

def stdBasisK : Nat → List Nat
  | 0 => []
  | k + 1 => 1 :: (stdBasisK k).map (fun x => 3 * x)

private theorem stdBasisK_length (k : Nat) : (stdBasisK k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [stdBasisK, ih]

private theorem stdBasisK_lt {k n : Nat} (hkn : k ≤ n) : ∀ v ∈ stdBasisK k, v < 3 ^ n := by
  induction k generalizing n with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro v hv; cases n with
    | zero => omega
    | succ n' =>
      simp only [stdBasisK, List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | ⟨x, hx, rfl⟩
      · exact pow3_mono (by omega : 0 < n' + 1)
      · have hxlt := ih (n := n') (by omega) x hx
        rw [Nat.pow_succ, Nat.mul_comm]; omega

private theorem f3LinComb_stdBasisK {k n : Nat} (hkn : k ≤ n) (c : Nat) (hc : c < 3 ^ k) :
    f3LinComb n (stdBasisK k) c = c := by
  induction k generalizing n c with
  | zero => simp [stdBasisK, f3LinComb]; omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n' =>
      have hscale3 : ∀ (m d x : Nat), f3Scale (m + 1) d (3 * x) = 3 * f3Scale m d x := by
        intro m d x; unfold f3Scale
        match d % 3 with
        | 0 => rfl | 1 => rfl
        | _ + 2 =>
          change f3Neg (m + 1) (3 * x) = 3 * f3Neg m x
          simp only [f3Neg, Nat.mul_mod_right, Nat.mul_div_right x (show 0 < 3 by decide)]; omega
      have hlc3 : ∀ (L : List Nat) (x : Nat), f3LinComb (n' + 1) (L.map (fun v => 3 * v)) x = 3 * f3LinComb n' L x := by
        intro L; induction L with
        | nil => intro _; simp [f3LinComb]
        | cons u us ihL =>
          intro x; simp only [List.map_cons, f3LinComb, hscale3, ihL]
          simp only [f3Add, Nat.mul_mod_right,
            Nat.mul_div_right (f3Scale n' (x % 3) u) (show 0 < 3 by decide),
            Nat.mul_div_right (f3LinComb n' us (x / 3)) (show 0 < 3 by decide)]; omega
      simp only [stdBasisK, f3LinComb, hlc3]
      have hcd : c / 3 < 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at hc; omega
      rw [ih (n := n') (by omega) (c / 3) hcd]
      have hs1 : f3Scale (n' + 1) (c % 3) 1 = c % 3 := by
        unfold f3Scale; rw [Nat.mod_mod]
        have hm : c % 3 < 3 := Nat.mod_lt c (by decide)
        match h : c % 3 with
        | 0 => rfl | 1 => rfl
        | 2 => change f3Neg (n' + 1) 1 = 2; simp [f3Neg, f3Neg_zero]
        | _ + 3 => omega
      rw [hs1]; unfold f3Add
      have hm : c % 3 < 3 := Nat.mod_lt c (by decide)
      have hdiv0 : (c % 3) / 3 = 0 := Nat.div_eq_of_lt hm
      rw [Nat.mod_eq_of_lt hm, Nat.mul_mod_right, Nat.add_zero, Nat.mod_eq_of_lt hm,
          hdiv0, Nat.mul_div_right _ (by decide),
          f3Zero_add n' (c / 3) (Nat.lt_of_lt_of_le hcd (pow3_le_mono (by omega : k ≤ n')))]
      have := Nat.div_add_mod c 3; omega

private theorem linFrames_length_pos {k n : Nat} (hkn : k ≤ n) : 0 < (linFrames n k).length := by
  have hmem : stdBasisK k ∈ linFrames n k := by
    unfold linFrames
    refine List.mem_filter.mpr ⟨mem_allTuples.mpr ⟨stdBasisK_length k, stdBasisK_lt hkn⟩, ?_⟩
    refine isIndepBool_iff.mpr (fun c hc0 hck => ?_)
    rw [f3LinComb_stdBasisK hkn c hck]; omega
  exact List.length_pos_of_mem hmem

def applyCols (n : Nat) (B cols : List Nat) : List Nat :=
  cols.map (fun c => f3LinComb n B c)

def isGLK (k : Nat) (cols invCols : List Nat) : Bool :=
  cols.length == k && invCols.length == k &&
  cols.all (fun c => decide (c < 3 ^ k)) && invCols.all (fun c => decide (c < 3 ^ k)) &&
  checkAllNat (3 ^ k) (fun x =>
    f3LinComb k cols (f3LinComb k invCols x) == x &&
    f3LinComb k invCols (f3LinComb k cols x) == x)

private theorem f3LinComb_scale_gen (n : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (d x : Nat) :
    f3LinComb n B (f3Scale B.length d x) = f3Scale n d (f3LinComb n B x) := by
  unfold f3Scale
  match d % 3 with
  | 0 => exact f3LinComb_zero n B
  | 1 => rfl
  | _ + 2 => exact f3LinComb_neg n B hB x

private theorem f3LinComb_applyCols {n k : Nat} {B cols : List Nat}
    (hlen : B.length = k) (hB : ∀ v ∈ B, v < 3 ^ n) (x : Nat) :
    f3LinComb n (applyCols n B cols) x = f3LinComb n B (f3LinComb k cols x) := by
  induction cols generalizing x with
  | nil => simp [applyCols, f3LinComb, f3LinComb_zero]
  | cons c cs ih =>
    change f3Add n (f3Scale n (x % 3) (f3LinComb n B c)) (f3LinComb n (applyCols n B cs) (x / 3)) =
           f3LinComb n B (f3Add k (f3Scale k (x % 3) c) (f3LinComb k cs (x / 3)))
    rw [ih (x / 3), ← hlen, f3LinComb_add n B hB, f3LinComb_scale_gen n B hB]

private theorem applyCols_stdBasisK {n k : Nat} {B : List Nat}
    (hlen : B.length = k) (hB : ∀ v ∈ B, v < 3 ^ n) :
    applyCols n B (stdBasisK k) = B := by
  have hget : ∀ (L : List Nat), (∀ v ∈ L, v < 3 ^ n) → applyCols n L (stdBasisK L.length) = L := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons u us ih =>
      intro hL
      have hu : u < 3 ^ n := hL u (List.Mem.head us)
      have hus : ∀ v ∈ us, v < 3 ^ n := fun v hv => hL v (List.Mem.tail u hv)
      simp only [List.length_cons, applyCols, stdBasisK, List.map_cons, List.map_map]
      congr 1
      · change f3Add n u (f3LinComb n us 0) = u
        rw [f3LinComb_zero, f3Add_zero n u hu]
      · have h3 : ∀ x, f3LinComb n (u :: us) (3 * x) = f3LinComb n us x := fun x => by
          conv => lhs; unfold f3LinComb
          rw [Nat.mul_mod_right, Nat.mul_div_right x (show 0 < 3 by decide)]
          have hs0 : f3Scale n 0 u = 0 := rfl
          rw [hs0]; exact f3Zero_add n _ (f3LinComb_lt n us hus x)
        have hm : (stdBasisK us.length).map (fun x => f3LinComb n (u :: us) (3 * x)) =
                  (stdBasisK us.length).map (fun x => f3LinComb n us x) :=
          List.map_congr_left (fun x _ => h3 x)
        exact hm.trans (ih hus)
  rw [← hlen]; exact hget B hB

private theorem applyCols_compose {n k : Nat} {B c1 c2 : List Nat}
    (hlen : B.length = k) (hB : ∀ v ∈ B, v < 3 ^ n) :
    applyCols n (applyCols n B c1) c2 = applyCols n B (applyCols k c1 c2) := by
  unfold applyCols; rw [List.map_map]
  refine List.map_congr_left (fun x _ => f3LinComb_applyCols hlen hB x)

private theorem isGLK_spec {k : Nat} {cols invCols : List Nat} (hgl : isGLK k cols invCols = true) :
    cols.length = k ∧ invCols.length = k ∧
    (∀ c ∈ cols, c < 3 ^ k) ∧ (∀ c ∈ invCols, c < 3 ^ k) ∧
    (∀ x, x < 3 ^ k → f3LinComb k cols (f3LinComb k invCols x) = x ∧ f3LinComb k invCols (f3LinComb k cols x) = x) := by
  unfold isGLK at hgl
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hgl
  rcases hgl with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨h1, h2, h3, h4, fun x hx => ?_⟩
  have h := checkAllNat_spec h5 x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h

private theorem applyCols_inv_self {n k : Nat} {B cols invCols : List Nat}
    (hlen : B.length = k) (hB : ∀ v ∈ B, v < 3 ^ n) (hgl : isGLK k cols invCols = true) :
    applyCols n (applyCols n B cols) invCols = B ∧ applyCols n (applyCols n B invCols) cols = B := by
  rcases isGLK_spec hgl with ⟨hcL, hiL, hcLt, hiLt, hinv⟩
  have hcomp1 : applyCols k cols invCols = stdBasisK k := by
    have hst : applyCols k invCols (stdBasisK k) = invCols := applyCols_stdBasisK hiL hiLt
    rw [show applyCols k cols invCols = applyCols k cols (applyCols k invCols (stdBasisK k)) by rw [hst]]
    unfold applyCols; rw [List.map_map]
    have hm : (stdBasisK k).map (fun x => f3LinComb k cols (f3LinComb k invCols x)) = (stdBasisK k).map id :=
      List.map_congr_left (fun x hx => (hinv x (stdBasisK_lt (Nat.le_refl k) x hx)).1)
    exact hm.trans (List.map_id _)
  have hcomp2 : applyCols k invCols cols = stdBasisK k := by
    have hst : applyCols k cols (stdBasisK k) = cols := applyCols_stdBasisK hcL hcLt
    rw [show applyCols k invCols cols = applyCols k invCols (applyCols k cols (stdBasisK k)) by rw [hst]]
    unfold applyCols; rw [List.map_map]
    have hm : (stdBasisK k).map (fun x => f3LinComb k invCols (f3LinComb k cols x)) = (stdBasisK k).map id :=
      List.map_congr_left (fun x hx => (hinv x (stdBasisK_lt (Nat.le_refl k) x hx)).2)
    exact hm.trans (List.map_id _)
  constructor
  · rw [applyCols_compose hlen hB, hcomp1, applyCols_stdBasisK hlen hB]
  · rw [applyCols_compose hlen hB, hcomp2, applyCols_stdBasisK hlen hB]

private theorem applyCols_preserves_linFrames {n k : Nat} {B cols invCols : List Nat}
    (hB : B ∈ linFrames n k) (hgl : isGLK k cols invCols = true) :
    applyCols n B cols ∈ linFrames n k := by
  rcases List.mem_filter.mp hB with ⟨hBt, hBi⟩
  rcases mem_allTuples.mp hBt with ⟨hlen, hBlt⟩
  rcases isGLK_spec hgl with ⟨hcL, _, hcLt, _, hinv⟩
  refine List.mem_filter.mpr ⟨mem_allTuples.mpr ⟨by simp [applyCols, hcL], fun v hv => ?_⟩, ?_⟩
  · rcases List.mem_map.mp hv with ⟨c, _, rfl⟩; exact f3LinComb_lt n B hBlt c
  · refine isIndepBool_iff.mpr (fun c hc0 hck heq => ?_)
    rw [f3LinComb_applyCols hlen hBlt c] at heq
    have hf0 : f3LinComb k cols c = 0 := by
      if h : f3LinComb k cols c = 0 then exact h
      else exact absurd heq (isIndepBool_iff.mp hBi _ (by omega) (f3LinComb_lt k cols hcLt c))
    have h0 := (hinv c hck).2
    rw [hf0, f3LinComb_zero] at h0; omega

def frameSum (k n : Nat) (y : List Nat → Int) (U : List Nat) : Int :=
  ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o => y (U.map (f3AffMap n o B))))).sum

private theorem sumRange_add_shift_bij (n s : Nat) (f : Nat → Int) :
    sumRange (3 ^ n) (fun o => f (f3Add n o s)) = sumRange (3 ^ n) f := by
  have hsum_eq : ∀ (N : Nat) (g : Nat → Int), sumRange N g = ((List.range N).map g).sum := by
    intro N g; induction N with
    | zero => rfl
    | succ N ih =>
      rw [sumRange_succ, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, Int.add_zero, ih]
  rw [hsum_eq, hsum_eq]
  refine list_sum_bij List.nodup_range (fun o => f3Add n o s) (fun o => f3Sub n o s) f
    (fun o _ => List.mem_range.mpr (f3Add_lt n o s))
    (fun o _ => List.mem_range.mpr (f3Sub_lt n o s))
    (fun o ho => by
      have holt : o < 3 ^ n := List.mem_range.mp ho
      unfold f3Sub; rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n o holt])
    (fun o ho => by
      have holt : o < 3 ^ n := List.mem_range.mp ho
      unfold f3Sub; rw [f3Add_assoc, f3Add_comm n (f3Neg n s) s, f3Add_neg_self, f3Add_zero n o holt])

private theorem frameSum_affMap_eq {k n : Nat} {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    {U rep : List Nat} {shift : Nat} {cols invCols : List Nat}
    (hgl : isGLK k cols invCols = true)
    (hsame : ∀ z, z ∈ U ↔ z ∈ rep.map (f3AffMap k shift cols)) :
    frameSum k n y U = frameSum k n y rep := by
  have hglInv : isGLK k invCols cols = true := by
    unfold isGLK at hgl ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hgl ⊢
    rcases hgl with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨⟨⟨⟨h2, h1⟩, h4⟩, h3⟩, checkAllNat_of_forall (fun x hx => ?_)⟩
    have h := checkAllNat_spec h5 x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.2, h.1⟩
  have hnd : (linFrames n k).Nodup := nodup_filter_gen _ (nodup_allTuples (3 ^ n) k)
  unfold frameSum
  have hstep1 : ∀ B ∈ linFrames n k,
      sumRange (3 ^ n) (fun o => y (U.map (f3AffMap n o B))) =
      sumRange (3 ^ n) (fun o => y (rep.map (f3AffMap n o (applyCols n B cols)))) := by
    intro B hB
    rcases mem_allTuples.mp (List.mem_filter.mp hB).1 with ⟨hlen, hBlt⟩
    have hcongr : ∀ o, o < 3 ^ n →
        y (U.map (f3AffMap n o B)) =
        y (rep.map (f3AffMap n (f3Add n o (f3LinComb n B shift)) (applyCols n B cols))) := by
      intro o _
      refine hy _ _ (fun z => ?_)
      constructor
      · intro hz
        rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp ((hsame u).mp hu) with ⟨x, hx, rfl⟩
        refine List.mem_map.mpr ⟨x, hx, ?_⟩
        unfold f3AffMap
        rw [f3Add_assoc, f3LinComb_applyCols hlen hBlt x, ← hlen, ← f3LinComb_add n B hBlt, hlen]
      · intro hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        have hu : f3AffMap k shift cols x ∈ U := (hsame _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
        refine List.mem_map.mpr ⟨f3AffMap k shift cols x, hu, ?_⟩
        unfold f3AffMap
        rw [f3Add_assoc, f3LinComb_applyCols hlen hBlt x, ← hlen, ← f3LinComb_add n B hBlt, hlen]
    rw [sumRange_congr hcongr,
        sumRange_add_shift_bij n (f3LinComb n B shift) (fun o => y (rep.map (f3AffMap n o (applyCols n B cols))))]
  rw [List.map_congr_left hstep1]
  exact list_sum_bij hnd
    (fun B => applyCols n B cols) (fun B => applyCols n B invCols)
    (fun B => sumRange (3 ^ n) (fun o => y (rep.map (f3AffMap n o B))))
    (fun B hB => applyCols_preserves_linFrames hB hgl)
    (fun B hB => applyCols_preserves_linFrames hB hglInv)
    (fun B hB => by
      rcases mem_allTuples.mp (List.mem_filter.mp hB).1 with ⟨hlen, hBlt⟩
      exact (applyCols_inv_self hlen hBlt hgl).1)
    (fun B hB => by
      rcases mem_allTuples.mp (List.mem_filter.mp hB).1 with ⟨hlen, hBlt⟩
      exact (applyCols_inv_self hlen hBlt hgl).2)

private theorem list_sum_const {α : Type} (L : List α) (c : Int) :
    (L.map (fun _ => c)).sum = (L.length : Int) * c := by
  induction L with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Int.natCast_add, Int.add_mul, show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul]; omega

private theorem list_sum_nonneg {α : Type} (L : List α) (f : α → Int) (hf : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hf a (List.Mem.head as)
    have h2 := ih (fun x hx => hf x (List.Mem.tail a hx))
    omega

private theorem list_sum_sub {α : Type} (L : List α) (f g : α → Int) :
    (L.map (fun x => f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem sumRange_const_int (N : Nat) (c : Int) :
    sumRange N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    rw [sumRange_succ, ih, Int.natCast_add, Int.add_mul, show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul]

private theorem frameSum_nil (k n : Nat) (y : List Nat → Int) :
    frameSum k n y [] = ((linFrames n k).length : Int) * ((3 ^ n : Nat) : Int) * y [] := by
  unfold frameSum
  simp only [List.map_nil, sumRange_const_int, list_sum_const, Int.mul_assoc]

private theorem frameSum_zero (k n : Nat) (y : List Nat → Int) :
    frameSum k n y [0] = ((linFrames n k).length : Int) * sumY1 n y := by
  unfold frameSum sumY1
  have h1 : ∀ B ∈ linFrames n k,
      sumRange (3 ^ n) (fun o => y ([0].map (f3AffMap n o B))) = sumRange (3 ^ n) (fun o => y [o]) := by
    intro B _; refine sumRange_congr (fun o ho => ?_)
    simp only [List.map_cons, List.map_nil, f3AffMap_zero n o B ho]
  rw [List.map_congr_left h1, list_sum_const]

private theorem frameSum_nonneg {r k n : Nat} {D : Int} {y : List Nat → Int}
    (hF : FeasibleSA_F3 r n D y) {U : List Nat} (hlen : U.length ≤ r + 1) :
    0 ≤ frameSum k n y U := by
  unfold frameSum
  refine list_sum_nonneg _ _ (fun B _ => sumRange_nonneg (fun o _ => ?_))
  have hUlt : ∀ x ∈ U.map (f3AffMap n o B), x < 3 ^ n := fun x hx => by
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact f3AffMap_lt n o B u
  exact hF.2.2.2.1 (U.map (f3AffMap n o B)) [] hUlt (fun _ h => nomatch h) (by simp [hlen])

private theorem frameSum_collinear_zero {r k n : Nat} {D : Int} {y : List Nat → Int}
    (_hr : 2 ≤ r) (hF : FeasibleSA_F3 r n D y) {U : List Nat}
    (hU : ∀ x ∈ U, x < 3 ^ k) (hnd : U.Nodup) (hlen : U.length ≤ r + 1)
    (hline : hasF3LineBool k U = true) :
    frameSum k n y U = 0 := by
  unfold frameSum
  have hz : ∀ B ∈ linFrames n k, sumRange (3 ^ n) (fun o => y (U.map (f3AffMap n o B))) = 0 := by
    intro B hB
    rcases List.mem_filter.mp hB with ⟨hBt, hBi⟩
    rcases mem_allTuples.mp hBt with ⟨hBlen, hBlt⟩
    have hInd := f3Indep_of_isIndepBool hBlen hBlt hBi
    refine sumRange_eq_zero (fun o ho => ?_)
    have hmap_lt : ∀ x ∈ U.map (f3AffMap n o B), x < 3 ^ n := fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact f3AffMap_lt n o B u
    unfold hasF3LineBool thirdsOf at hline
    rcases List.any_eq_true.mp hline with ⟨c, hcT, hcElem⟩
    rcases List.mem_map.mp hcT with ⟨⟨a, b⟩, habP, habEq⟩
    rcases mem_pairsOf_iff habP with ⟨haU, hbU, habNe⟩
    have hab : a ≠ b := habNe hnd
    have hcU : c ∈ U := elem_iff_mem_nat.mp hcElem
    have ha : a < 3 ^ k := hU a haU
    have hb : b < 3 ^ k := hU b hbU
    let Φ := f3AffMap n o B
    have hΦa : Φ a < 3 ^ n := f3AffMap_lt n o B a
    have hΦb : Φ b < 3 ^ n := f3AffMap_lt n o B b
    have hΦab : Φ a ≠ Φ b := fun he => hab (f3AffMap_inj hInd (by rw [hBlen]; exact ha) (by rw [hBlen]; exact hb) he)
    have hΦc : Φ c = f3Third n (Φ a) (Φ b) := by
      rw [← habEq]; dsimp only [Φ]
      have := f3AffMap_third n o B ho hBlt a b
      rw [hBlen] at this; exact this.symm
    let S := canonSet (U.map Φ)
    have hSlt : ∀ x ∈ S, x < 3 ^ n := fun x hx => hmap_lt x ((mem_canonSet x _).mp hx)
    have hSlen : S.length ≤ r + 1 := Nat.le_trans (canonSet_length_le _) (by simp [hlen])
    have haS : Φ a ∈ S := (mem_canonSet _ _).mpr (List.mem_map.mpr ⟨a, haU, rfl⟩)
    have hbS : Φ b ∈ S := (mem_canonSet _ _).mpr (List.mem_map.mpr ⟨b, hbU, rfl⟩)
    have hcS : f3Third n (Φ a) (Φ b) ∈ S := hΦc ▸ (mem_canonSet _ _).mpr (List.mem_map.mpr ⟨c, hcU, rfl⟩)
    have hca : f3Third n (Φ a) (Φ b) ≠ Φ a := by
      intro h
      have h1 := (f3Third_eq_iff hΦa hΦb hΦa).mp h
      rw [f3Add_comm n (Φ a) (Φ b), f3Add_assoc, f3Add_self_eq_neg] at h1
      exact hΦab ((f3Sub_eq_zero_iff hΦb hΦa).mp h1).symm
    have hcb : f3Third n (Φ a) (Φ b) ≠ Φ b := by
      intro h
      have h1 := (f3Third_eq_iff hΦa hΦb hΦb).mp h
      rw [f3Add_assoc, f3Add_self_eq_neg] at h1
      exact hΦab ((f3Sub_eq_zero_iff hΦa hΦb).mp h1)
    let I := S.erase (f3Third n (Φ a) (Φ b))
    have hIlt : ∀ x ∈ I, x < 3 ^ n := fun x hx => hSlt x (List.mem_of_mem_erase hx)
    have hIlen : I.length + ([] : List Nat).length ≤ r := by
      have her : I.length = S.length - 1 := List.length_erase_of_mem hcS
      have hpos : 0 < S.length := List.length_pos_of_mem hcS
      simp only [List.length_nil, Nat.add_zero]; omega
    have haI : Φ a ∈ I := (List.mem_erase_of_ne hca.symm).mpr haS
    have hbI : Φ b ∈ I := (List.mem_erase_of_ne hcb.symm).mpr hbS
    have hlg := hF.2.2.2.2 (Φ a) (Φ b) hΦa hΦb hΦab I [] hIlt (fun _ h => nomatch h) hIlen
    have hbg := hF.2.2.2.1 S [] hSlt (fun _ h => nomatch h) (by simp [hSlen])
    have hyExt := hF.2.2.1
    have hya : y (Φ a :: I) = y I := hyExt _ _ (fun z => by simp only [List.mem_cons]; exact ⟨fun h => h.elim (fun e => e ▸ haI) id, Or.inr⟩)
    have hyb : y (Φ b :: I) = y I := hyExt _ _ (fun z => by simp only [List.mem_cons]; exact ⟨fun h => h.elim (fun e => e ▸ hbI) id, Or.inr⟩)
    have hyc : y (f3Third n (Φ a) (Φ b) :: I) = y S := hyExt _ _ (fun z => by
      simp only [List.mem_cons]
      constructor
      · intro h; rcases h with rfl | hz; exact hcS; exact List.mem_of_mem_erase hz
      · intro hz; if hzc : z = f3Third n (Φ a) (Φ b) then exact Or.inl hzc else exact Or.inr ((List.mem_erase_of_ne hzc).mpr hz))
    have hyUS : y (U.map Φ) = y S := hyExt _ S (fun z => (mem_canonSet z _).symm)
    unfold lineLift booleLift at hlg hbg
    rw [hya, hyb, hyc] at hlg; rw [hyUS]; omega
  rw [List.map_congr_left hz, list_sum_const, Int.mul_zero]

/-! ## Section 3. Generic Certified Non-Symmetric Dual Engine -/

structure DualTerm where
  w : Int
  isLine : Bool
  I : List Nat
  J : List Nat
  deriving Repr, DecidableEq

structure DualOrbMap where
  u : List Nat
  c : Int
  rep : List Nat
  shift : Nat
  cols : List Nat
  invCols : List Nat
  deriving Repr, DecidableEq

def addAssoc (u : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => if c == 0 then [] else [(u, c)]
  | (u0, c0) :: rest =>
    if u == u0 then
      let c' := c0 + c
      if c' == 0 then rest else (u0, c') :: rest
    else (u0, c0) :: addAssoc u c rest

def expandBoole (w : Int) (I : List Nat) : List Nat → List (List Nat × Int) → List (List Nat × Int)
  | [], acc => addAssoc (canonSet I) w acc
  | x :: xs, acc =>
    let acc1 := expandBoole w I xs acc
    expandBoole (-w) (x :: I) xs acc1

def expandLine (w : Int) (I J : List Nat) (acc : List (List Nat × Int)) : List (List Nat × Int) :=
  let a0 := expandBoole (2 * w) I J acc
  let a1 := expandBoole (-w) (0 :: I) J a0
  let a2 := expandBoole (-w) (1 :: I) J a1
  expandBoole (-w) (2 :: I) J a2

def expandDualTerms : List DualTerm → List (List Nat × Int)
  | [] => []
  | t :: ts =>
    let acc := expandDualTerms ts
    if t.isLine then expandLine t.w t.I t.J acc else expandBoole t.w t.I t.J acc

def evalAssoc (k n : Nat) (y : List Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (u, c) :: rest => c * frameSum k n y u + evalAssoc k n y rest

private theorem evalAssoc_addAssoc {k n : Nat} {y : List Nat → Int}
    (u : List Nat) (c : Int) (L : List (List Nat × Int)) :
    evalAssoc k n y (addAssoc u c L) = c * frameSum k n y u + evalAssoc k n y L := by
  induction L with
  | nil =>
    unfold addAssoc
    if hc0 : c = 0 then subst hc0; simp [evalAssoc]
    else rw [beq_false_of_ne hc0]; simp [evalAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨u0, c0⟩
    unfold addAssoc
    if hu : u = u0 then
      subst hu; simp only [beq_self_eq_true, ↓reduceIte]
      if hsum : c0 + c = 0 then
        rw [hsum]; simp only [beq_self_eq_true, ↓reduceIte, evalAssoc]
        have h1 : (c0 + c) * frameSum k n y u = 0 := by rw [hsum, Int.zero_mul]
        rw [Int.add_mul] at h1; omega
      else
        rw [beq_false_of_ne hsum]; simp only [Bool.false_eq_true, ↓reduceIte, evalAssoc, Int.add_mul]; omega
    else
      rw [beq_false_of_ne hu]; simp only [Bool.false_eq_true, ↓reduceIte, evalAssoc, ih]; omega

private theorem frameSum_canonSet {k n : Nat} {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V) (U : List Nat) :
    frameSum k n y (canonSet U) = frameSum k n y U := by
  unfold frameSum
  congr 1; refine List.map_congr_left (fun B _ => sumRange_congr (fun o _ => hy _ _ (fun z => ?_)))
  simp only [List.mem_map, mem_canonSet]

private theorem evalAssoc_expandBoole {k n : Nat} {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    (w : Int) (I J : List Nat) (acc : List (List Nat × Int)) :
    evalAssoc k n y (expandBoole w I J acc) =
    w * ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o => booleLift y (I.map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum
    + evalAssoc k n y acc := by
  induction J generalizing I w acc with
  | nil =>
    simp only [expandBoole, evalAssoc_addAssoc, frameSum_canonSet hy, List.map_nil, booleLift]; rfl
  | cons x xs ih =>
    simp only [expandBoole, ih (-w) (x :: I), ih w I, List.map_cons, booleLift]
    have hsub :
        ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o =>
          booleLift y (I.map (f3AffMap n o B)) (xs.map (f3AffMap n o B)) -
          booleLift y (f3AffMap n o B x :: I.map (f3AffMap n o B)) (xs.map (f3AffMap n o B))))).sum =
        ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o =>
          booleLift y (I.map (f3AffMap n o B)) (xs.map (f3AffMap n o B))))).sum -
        ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o =>
          booleLift y ((x :: I).map (f3AffMap n o B)) (xs.map (f3AffMap n o B))))).sum := by
      rw [← list_sum_sub]
      congr 1; refine List.map_congr_left (fun B _ => ?_)
      have hsr : ∀ (N : Nat) (f g : Nat → Int), sumRange N (fun o => f o - g o) = sumRange N f - sumRange N g := by
        intro N f g; induction N with | zero => rfl | succ N ihN => rw [sumRange_succ, sumRange_succ, sumRange_succ, ihN]; omega
      rw [hsr]; rfl
    simp only [List.map_cons] at hsub
    rw [hsub, Int.mul_sub, Int.neg_mul]; omega

private theorem f3Third_0_1 (k : Nat) (hk : 1 ≤ k) : f3Third k 0 1 = 2 := by
  cases k with
  | zero => omega
  | succ k' =>
    have h00 : f3Add k' 0 0 = 0 := f3Zero_add k' 0 (pow3_pos k')
    simp only [f3Third, f3Add, f3Neg, h00, Nat.zero_mod, Nat.zero_div]
    rw [show (1 + 3 * 0) / 3 = 0 from rfl, show (1 + 3 * 0) % 3 = 1 from rfl, f3Neg_zero]

private theorem evalAssoc_expandLine {k n : Nat} {y : List Nat → Int}
    (hk : 1 ≤ k) (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    (w : Int) (I J : List Nat) (acc : List (List Nat × Int)) :
    evalAssoc k n y (expandLine w I J acc) =
    w * ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o =>
      lineLift n y (f3AffMap n o B 0) (f3AffMap n o B 1) (I.map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum
    + evalAssoc k n y acc := by
  unfold expandLine
  rw [evalAssoc_expandBoole hy (-w) (2 :: I) J,
      evalAssoc_expandBoole hy (-w) (1 :: I) J,
      evalAssoc_expandBoole hy (-w) (0 :: I) J,
      evalAssoc_expandBoole hy (2 * w) I J]
  have h2_third : ∀ B ∈ linFrames n k, ∀ o, o < 3 ^ n →
      f3AffMap n o B 2 = f3Third n (f3AffMap n o B 0) (f3AffMap n o B 1) := by
    intro B hB o ho
    rcases mem_allTuples.mp (List.mem_filter.mp hB).1 with ⟨hBlen, hBlt⟩
    have hth := f3AffMap_third n o B ho hBlt 0 1
    have ht01 : f3Third B.length 0 1 = 2 := by
      rw [hBlen]; exact f3Third_0_1 k hk
    rw [ht01] at hth; exact hth.symm
  have hcomb :
      ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o =>
        lineLift n y (f3AffMap n o B 0) (f3AffMap n o B 1) (I.map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum =
      2 * ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o => booleLift y (I.map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum
      - ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o => booleLift y ((0 :: I).map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum
      - ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o => booleLift y ((1 :: I).map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum
      - ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o => booleLift y ((2 :: I).map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum := by
    rw [← list_sum_mul_left, ← list_sum_sub, ← list_sum_sub, ← list_sum_sub]
    congr 1; refine List.map_congr_left (fun B hB => ?_)
    have hsr_sub : ∀ (N : Nat) (f g : Nat → Int), sumRange N (fun o => f o - g o) = sumRange N f - sumRange N g := by
      intro N f g; induction N with | zero => rfl | succ N ihN => rw [sumRange_succ, sumRange_succ, sumRange_succ, ihN]; omega
    rw [← sumRange_mul_left, ← hsr_sub, ← hsr_sub, ← hsr_sub]
    refine sumRange_congr (fun o ho => ?_)
    unfold lineLift; rw [← h2_third B hB o ho]; rfl
  rw [hcomb]
  have h1 : (2 * w) * ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o => booleLift y (I.map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum =
      w * (2 * ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o => booleLift y (I.map (f3AffMap n o B)) (J.map (f3AffMap n o B))))).sum) := by
    rw [Int.mul_comm 2 w, Int.mul_assoc]
  rw [h1, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul]; omega

def validDualTerm (r k : Nat) (t : DualTerm) : Bool :=
  decide (0 ≤ t.w) &&
  t.I.all (fun x => decide (x < 3 ^ k)) &&
  t.J.all (fun x => decide (x < 3 ^ k)) &&
  decide (t.I.length + t.J.length ≤ if t.isLine then r else r + 1)

private theorem evalAssoc_expandDualTerms_nonneg {r k n : Nat} {D : Int} {y : List Nat → Int}
    (hk : 1 ≤ k) (hF : FeasibleSA_F3 r n D y) (terms : List DualTerm)
    (hvalid : terms.all (validDualTerm r k) = true) :
    0 ≤ evalAssoc k n y (expandDualTerms terms) := by
  induction terms with
  | nil => simp [expandDualTerms, evalAssoc]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    have hts := ih hvalid.2
    have hvt := hvalid.1
    unfold validDualTerm at hvt
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvt
    rcases hvt with ⟨⟨⟨hw, _⟩, _⟩, hlen⟩
    unfold expandDualTerms
    cases hisL : t.isLine
    · rw [hisL] at hlen; simp only [Bool.false_eq_true, ↓reduceIte] at hlen ⊢
      rw [evalAssoc_expandBoole hF.2.2.1]
      have hterm : 0 ≤ ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o =>
          booleLift y (t.I.map (f3AffMap n o B)) (t.J.map (f3AffMap n o B))))).sum :=
        list_sum_nonneg _ _ (fun B _ => sumRange_nonneg (fun o _ =>
          hF.2.2.2.1 _ _
            (fun x hx => by rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact f3AffMap_lt n o B u)
            (fun x hx => by rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact f3AffMap_lt n o B u)
            (by simp only [List.length_map]; exact hlen)))
      have hmul := Int.mul_nonneg hw hterm; omega
    · rw [hisL] at hlen; simp only [↓reduceIte] at hlen ⊢
      rw [evalAssoc_expandLine hk hF.2.2.1]
      have hterm : 0 ≤ ((linFrames n k).map (fun B => sumRange (3 ^ n) (fun o =>
          lineLift n y (f3AffMap n o B 0) (f3AffMap n o B 1) (t.I.map (f3AffMap n o B)) (t.J.map (f3AffMap n o B))))).sum := by
        refine list_sum_nonneg _ _ (fun B hB => sumRange_nonneg (fun o _ => ?_))
        rcases List.mem_filter.mp hB with ⟨hBt, hBi⟩
        rcases mem_allTuples.mp hBt with ⟨hBlen, hBlt⟩
        have hInd := f3Indep_of_isIndepBool hBlen hBlt hBi
        have h01 : f3AffMap n o B 0 ≠ f3AffMap n o B 1 := fun he => by
          have h1lt : 1 < 3 ^ B.length := by rw [hBlen]; exact pow3_mono (by omega : 0 < k)
          have := f3AffMap_inj hInd (pow3_pos B.length) h1lt he; omega
        exact hF.2.2.2.2 _ _ (f3AffMap_lt n o B 0) (f3AffMap_lt n o B 1) h01 _ _
          (fun x hx => by rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact f3AffMap_lt n o B u)
          (fun x hx => by rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact f3AffMap_lt n o B u)
          (by simp only [List.length_map]; exact hlen)
      have hmul := Int.mul_nonneg hw hterm; omega

def sameElemsBool (A B : List Nat) : Bool :=
  A.all (fun x => B.elem x) && B.all (fun x => A.elem x)

private theorem sameElemsBool_iff {A B : List Nat} :
    sameElemsBool A B = true ↔ ∀ z, z ∈ A ↔ z ∈ B := by
  unfold sameElemsBool
  simp only [Bool.and_eq_true, List.all_eq_true, elem_iff_mem_nat]
  exact ⟨fun ⟨h1, h2⟩ z => ⟨h1 z, h2 z⟩, fun h => ⟨fun z hz => (h z).mp hz, fun z hz => (h z).mpr hz⟩⟩

def filterRemaining (r k : Nat) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (u, c) :: rest =>
    if (decide (2 ≤ r) && decide (u.length ≤ r + 1) && u.all (fun x => decide (x < 3 ^ k)) && hasF3LineBool k u)
       || (decide (c ≤ 0) && decide (u.length == 5) && decide (u.length ≤ r + 1)) then
      filterRemaining r k rest
    else (u, c) :: filterRemaining r k rest

private theorem evalAssoc_le_filterRemaining {r k n : Nat} {D : Int} {y : List Nat → Int}
    (hF : FeasibleSA_F3 r n D y) (L : List (List Nat × Int)) (hnd : ∀ p ∈ L, p.1.Nodup) :
    evalAssoc k n y L ≤ evalAssoc k n y (filterRemaining r k L) := by
  induction L with
  | nil => simp [filterRemaining, evalAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    have hnd_u : u.Nodup := hnd (u, c) (List.Mem.head tl)
    have htl := ih (fun p hp => hnd p (List.Mem.tail _ hp))
    unfold filterRemaining
    split
    · rename_i hdrop
      simp only [evalAssoc]
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdrop
      rcases hdrop with ⟨⟨⟨hr2, hlen⟩, hult⟩, hline⟩ | ⟨⟨hc0, _⟩, hlen⟩
      · rw [frameSum_collinear_zero hr2 hF hult hnd_u hlen hline, Int.mul_zero, Int.zero_add]; exact htl
      · have hfs : 0 ≤ frameSum k n y u := frameSum_nonneg hF hlen
        have hmul : c * frameSum k n y u ≤ 0 := by
          have := Int.mul_nonneg (show 0 ≤ -c by omega) hfs
          rw [Int.neg_mul] at this; omega
        omega
    · simp only [evalAssoc]; omega

private theorem expandDualTerms_nodup (terms : List DualTerm) :
    ∀ p ∈ expandDualTerms terms, p.1.Nodup := by
  have hadd : ∀ u c L, u.Nodup → (∀ p ∈ L, p.1.Nodup) → ∀ p ∈ addAssoc u c L, p.1.Nodup := by
    intro u c L hu hL; induction L with
    | nil =>
      unfold addAssoc; split
      · intro _ h; cases h
      · intro p hp; simp at hp; subst hp; exact hu
    | cons hd tl ih =>
      rcases hd with ⟨u0, c0⟩
      unfold addAssoc; dsimp only; split
      · split
        · intro p hp; exact hL p (List.Mem.tail _ hp)
        · intro p hp; cases hp with
          | head => exact hL (u0, c0) (List.Mem.head tl)
          | tail _ hp' => exact hL p (List.Mem.tail _ hp')
      · intro p hp; cases hp with
        | head => exact hL (u0, c0) (List.Mem.head tl)
        | tail _ hp' => exact ih (fun q hq => hL q (List.Mem.tail _ hq)) p hp'
  have hboole : ∀ w I J acc, (∀ p ∈ acc, p.1.Nodup) → ∀ p ∈ expandBoole w I J acc, p.1.Nodup := by
    intro w I J; induction J generalizing w I with
    | nil => intro acc hacc; exact hadd (canonSet I) w acc (canonSet_nodup I) hacc
    | cons x xs ih => intro acc hacc; exact ih (-w) (x :: I) _ (ih w I acc hacc)
  have hline : ∀ w I J acc, (∀ p ∈ acc, p.1.Nodup) → ∀ p ∈ expandLine w I J acc, p.1.Nodup := by
    intro w I J acc hacc
    exact hboole (-w) (2 :: I) J _ (hboole (-w) (1 :: I) J _ (hboole (-w) (0 :: I) J _ (hboole (2 * w) I J acc hacc)))
  induction terms with
  | nil => intro _ h; cases h
  | cons t ts ih =>
    unfold expandDualTerms; split
    · exact hline _ _ _ _ ih
    · exact hboole _ _ _ _ ih

def foldOrbReps : List DualOrbMap → List (List Nat × Int)
  | [] => []
  | m :: ms => addAssoc m.rep m.c (foldOrbReps ms)

private theorem evalAssoc_maps_eq {k n : Nat} {y : List Nat → Int}
    (hy : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V)
    (maps : List DualOrbMap)
    (hmaps : maps.all (fun m => isGLK k m.cols m.invCols &&
      sameElemsBool m.u (m.rep.map (f3AffMap k m.shift m.cols))) = true) :
    evalAssoc k n y (maps.map (fun m => (m.u, m.c))) = evalAssoc k n y (foldOrbReps maps) := by
  induction maps with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hmaps
    rcases hmaps with ⟨⟨hgl, hsame⟩, hms⟩
    simp only [List.map_cons, evalAssoc, foldOrbReps, evalAssoc_addAssoc]
    rw [frameSum_affMap_eq hy hgl (sameElemsBool_iff.mp hsame), ih hms]

def assocMem (p : List Nat × Int) (L : List (List Nat × Int)) : Bool :=
  L.any (fun q => decide (p = q))

private theorem assocMem_iff {p : List Nat × Int} {L : List (List Nat × Int)} :
    assocMem p L = true ↔ p ∈ L := by
  unfold assocMem; rw [List.any_eq_true]
  exact ⟨fun ⟨q, hq, he⟩ => (of_decide_eq_true he) ▸ hq, fun hp => ⟨p, hp, decide_eq_true rfl⟩⟩

def assocEqAsSet (A B : List (List Nat × Int)) : Bool :=
  A.length == B.length && A.all (fun p => assocMem p B) && B.all (fun p => assocMem p A)

private theorem nodup_keys_of_addAssoc :
    ∀ u c L, (L.map Prod.fst).Nodup → ((addAssoc u c L).map Prod.fst).Nodup := by
  intro u c L; induction L with
  | nil =>
    intro _; unfold addAssoc; split
    · exact List.nodup_nil
    · exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons hd tl ih =>
    rcases hd with ⟨u0, c0⟩
    intro hnd
    have ⟨hu0, htl⟩ := List.nodup_cons.mp hnd
    unfold addAssoc; dsimp only
    if hu : u = u0 then
      subst hu; simp only [beq_self_eq_true, ↓reduceIte]
      split
      · exact htl
      · exact List.nodup_cons.mpr ⟨hu0, htl⟩
    else
      rw [beq_false_of_ne hu]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih htl⟩
      have hsub : ∀ v (M : List (List Nat × Int)), v ∈ (addAssoc u c M).map Prod.fst → v = u ∨ v ∈ M.map Prod.fst := by
        intro v M; induction M with
        | nil =>
          unfold addAssoc; split
          · intro h; cases h
          · intro h; simp at h; exact Or.inl h
        | cons x xs ihM =>
          rcases x with ⟨x0, d0⟩
          unfold addAssoc; dsimp only; split
          · split
            · intro h; exact Or.inr (List.Mem.tail x0 h)
            · intro h; simp only [List.map_cons, List.mem_cons] at h ⊢; exact Or.inr h
          · intro h; simp only [List.map_cons, List.mem_cons] at h ⊢
            rcases h with rfl | h'
            · exact Or.inr (Or.inl rfl)
            · rcases ihM h' with rfl | h2; exact Or.inl rfl; exact Or.inr (Or.inr h2)
      rcases hsub u0 tl hmem with h | h
      · exact hu h.symm
      · exact hu0 h

private theorem nodup_expandDualTerms (terms : List DualTerm) :
    ((expandDualTerms terms).map Prod.fst).Nodup := by
  have hboole : ∀ w I J acc, (acc.map Prod.fst).Nodup → ((expandBoole w I J acc).map Prod.fst).Nodup := by
    intro w I J; induction J generalizing w I with
    | nil => intro acc hacc; exact nodup_keys_of_addAssoc (canonSet I) w acc hacc
    | cons x xs ih => intro acc hacc; exact ih (-w) (x :: I) _ (ih w I acc hacc)
  have hline : ∀ w I J acc, (acc.map Prod.fst).Nodup → ((expandLine w I J acc).map Prod.fst).Nodup := by
    intro w I J acc hacc
    exact hboole (-w) (2 :: I) J _ (hboole (-w) (1 :: I) J _ (hboole (-w) (0 :: I) J _ (hboole (2 * w) I J acc hacc)))
  induction terms with
  | nil => exact List.nodup_nil
  | cons t ts ih =>
    unfold expandDualTerms; split
    · exact hline _ _ _ _ ih
    · exact hboole _ _ _ _ ih

private theorem nodup_of_map_fst_nodup {α β : Type} {L : List (α × β)} (h : (L.map Prod.fst).Nodup) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_map.mpr ⟨x, hm, rfl⟩), ih hxs⟩

private theorem nodup_filterRemaining (r k : Nat) (L : List (List Nat × Int)) (h : L.Nodup) :
    (filterRemaining r k L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases x with ⟨u, c⟩
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    unfold filterRemaining; split
    · exact ih hxs
    · refine List.nodup_cons.mpr ⟨fun hm => hx ?_, ih hxs⟩
      have hsub : ∀ M p, p ∈ filterRemaining r k M → p ∈ M := by
        intro M; induction M with
        | nil => intro _ h; cases h
        | cons y ys ihM =>
          rcases y with ⟨u0, c0⟩; intro p hp; unfold filterRemaining at hp; split at hp
          · exact List.Mem.tail _ (ihM p hp)
          · cases hp with | head => exact List.Mem.head _ | tail _ h' => exact List.Mem.tail _ (ihM p h')
      exact hsub xs (u, c) hm

private theorem evalAssoc_perm {k n : Nat} {y : List Nat → Int} {A B : List (List Nat × Int)}
    (hp : A.Perm B) : evalAssoc k n y A = evalAssoc k n y B := by
  induction hp with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨u, c⟩; simp only [evalAssoc, ih]
  | swap p q _ => rcases p with ⟨u1, c1⟩; rcases q with ⟨u2, c2⟩; simp only [evalAssoc]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def assocNodupBool : List (List Nat × Int) → Bool
  | [] => true
  | x :: xs => !(assocMem x xs) && assocNodupBool xs

private theorem assocNodupBool_spec {L : List (List Nat × Int)} (h : assocNodupBool L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [assocNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2⟩
    have := assocMem_iff.mpr hm; rw [h.1] at this; cases this

def checkDualCert (r k : Nat) (c0 c1 : Int) (terms : List DualTerm) (maps : List DualOrbMap) : Bool :=
  let rem := filterRemaining r k (expandDualTerms terms)
  let mPairs := maps.map (fun m => (m.u, m.c))
  decide (1 ≤ k) &&
  terms.all (validDualTerm r k) &&
  assocNodupBool mPairs &&
  assocEqAsSet rem mPairs &&
  maps.all (fun m => isGLK k m.cols m.invCols &&
    sameElemsBool m.u (m.rep.map (f3AffMap k m.shift m.cols))) &&
  (foldOrbReps maps == [([], c0), ([0], -c1)] || foldOrbReps maps == [([0], -c1), ([], c0)])

/-- **MASTER NON-SYMMETRIC DUAL THEOREM (STRICTLY CONSTRUCTIVE `[propext, Quot.sound]`)**:
    Any dual passing `checkDualCert r k c0 c1 terms maps = true` unconditionally proves
    `c1 * sumY1 n y ≤ c0 * 3^n * D` for EVERY `n ≥ k` and EVERY (non-symmetric!) `FeasibleSA_F3 r n D y`! -/
private theorem certified_sa_dual_upper (r k : Nat) (c0 c1 : Int)
    (terms : List DualTerm) (maps : List DualOrbMap)
    (hchk : checkDualCert r k c0 c1 terms maps = true) :
    ∀ n : Nat, k ≤ n → ∀ (D : Int) (y : List Nat → Int),
      FeasibleSA_F3 r n D y → c1 * sumY1 n y ≤ c0 * ((3 ^ n : Nat) : Int) * D := by
  unfold checkDualCert at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hk, hvalid⟩, hndM⟩, hset⟩, hmaps⟩, hreps⟩
  have hndRem : (filterRemaining r k (expandDualTerms terms)).Nodup :=
    nodup_filterRemaining r k _ (nodup_of_map_fst_nodup (nodup_expandDualTerms terms))
  have hndMP : (maps.map (fun m => (m.u, m.c))).Nodup := assocNodupBool_spec hndM
  unfold assocEqAsSet at hset
  simp only [Bool.and_eq_true, List.all_eq_true, assocMem_iff] at hset
  have hperm : (filterRemaining r k (expandDualTerms terms)).Perm (maps.map (fun m => (m.u, m.c))) :=
    perm_of_nodup_mem_iff_gen hndRem hndMP (fun p => ⟨hset.1.2 p, hset.2 p⟩)
  intro n hkn D y hF
  have h0 : 0 ≤ evalAssoc k n y (expandDualTerms terms) :=
    evalAssoc_expandDualTerms_nonneg hk hF terms hvalid
  have h1 : evalAssoc k n y (expandDualTerms terms) ≤ evalAssoc k n y (filterRemaining r k (expandDualTerms terms)) :=
    evalAssoc_le_filterRemaining hF _ (expandDualTerms_nodup terms)
  rw [evalAssoc_perm hperm, evalAssoc_maps_eq hF.2.2.1 maps hmaps] at h1
  have hfinal : 0 ≤ c0 * frameSum k n y [] - c1 * frameSum k n y [0] := by
    rcases hreps with hr1 | hr2
    · rw [hr1] at h1; simp only [evalAssoc, Int.add_zero, Int.neg_mul] at h1; omega
    · rw [hr2] at h1; simp only [evalAssoc, Int.add_zero, Int.neg_mul] at h1; omega
  rw [frameSum_nil, frameSum_zero, hF.2.1] at hfinal
  have hpos : (0 : Int) < ((linFrames n k).length : Int) := by
    have := linFrames_length_pos hkn; omega
  have hfact : ((linFrames n k).length : Int) * (c1 * sumY1 n y) ≤
               ((linFrames n k).length : Int) * (c0 * ((3 ^ n : Nat) : Int) * D) := by
    have hL1 : ((linFrames n k).length : Int) * (c1 * sumY1 n y) =
               c1 * (((linFrames n k).length : Int) * sumY1 n y) := by
      rw [← Int.mul_assoc, Int.mul_comm ((linFrames n k).length : Int) c1, Int.mul_assoc]
    have hL2 : ((linFrames n k).length : Int) * (c0 * ((3 ^ n : Nat) : Int) * D) =
               c0 * (((linFrames n k).length : Int) * ((3 ^ n : Nat) : Int) * D) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm ((linFrames n k).length : Int) c0,
          Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [hL1, hL2]; omega
  if hle : c1 * sumY1 n y ≤ c0 * ((3 ^ n : Nat) : Int) * D then
    exact hle
  else
    have hgt : c0 * ((3 ^ n : Nat) : Int) * D < c1 * sumY1 n y := by omega
    have hmul := Int.mul_lt_mul_of_pos_left hgt hpos
    omega

/-! ## Section 4. All Six Certified Non-Symmetric Dual Upper Bounds -/

def terms_SA1 : List DualTerm := [
  ⟨3, true, [0], []⟩,
  ⟨2, true, [], [3]⟩
]

def maps_SA1 : List DualOrbMap := [
  ⟨[], 4, [], 0, [1, 3], [1, 3]⟩,
  ⟨[0], 1, [0], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 1], -3, [0, 1], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 2], -3, [0, 1], 0, [2, 3], [2, 3]⟩,
  ⟨[0, 3], 2, [0, 1], 0, [3, 1], [3, 1]⟩,
  ⟨[1], -2, [0], 1, [1, 3], [1, 3]⟩,
  ⟨[1, 3], 2, [0, 1], 1, [5, 1], [3, 4]⟩,
  ⟨[2], -2, [0], 2, [1, 3], [1, 3]⟩,
  ⟨[2, 3], 2, [0, 1], 2, [4, 1], [3, 7]⟩,
  ⟨[3], -4, [0], 3, [1, 3], [1, 3]⟩
]

private theorem chk_SA1_dual : checkDualCert 1 2 4 7 terms_SA1 maps_SA1 = true := by decide

def terms_SA2 : List DualTerm := [
  ⟨7, false, [0], [1, 2]⟩,
  ⟨6, true, [0], [3]⟩,
  ⟨4, true, [], [3, 4]⟩
]

def maps_SA2 : List DualOrbMap := [
  ⟨[], 8, [], 0, [1, 3], [1, 3]⟩,
  ⟨[0], 9, [0], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 1], -13, [0, 1], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 1, 3], 6, [0, 1, 3], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 2], -13, [0, 1], 0, [2, 3], [2, 3]⟩,
  ⟨[0, 2, 3], 6, [0, 1, 3], 0, [2, 3], [2, 3]⟩,
  ⟨[0, 3], -2, [0, 1], 0, [3, 1], [3, 1]⟩,
  ⟨[0, 3, 4], -4, [0, 1, 3], 0, [3, 4], [5, 1]⟩,
  ⟨[0, 4], 4, [0, 1], 0, [4, 1], [3, 7]⟩,
  ⟨[1], -4, [0], 1, [1, 3], [1, 3]⟩,
  ⟨[1, 3], 4, [0, 1], 1, [5, 1], [3, 4]⟩,
  ⟨[1, 3, 4], -4, [0, 1, 3], 1, [5, 3], [5, 3]⟩,
  ⟨[1, 4], 4, [0, 1], 1, [3, 1], [3, 1]⟩,
  ⟨[2], -4, [0], 2, [1, 3], [1, 3]⟩,
  ⟨[2, 3], 4, [0, 1], 2, [4, 1], [3, 7]⟩,
  ⟨[2, 3, 4], -4, [0, 1, 3], 2, [4, 5], [5, 8]⟩,
  ⟨[2, 4], 4, [0, 1], 2, [5, 1], [3, 4]⟩,
  ⟨[3], -8, [0], 3, [1, 3], [1, 3]⟩,
  ⟨[3, 4], 8, [0, 1], 3, [1, 3], [1, 3]⟩,
  ⟨[4], -8, [0], 4, [1, 3], [1, 3]⟩
]

private theorem chk_SA2_dual : checkDualCert 2 2 8 15 terms_SA2 maps_SA2 = true := by decide

def terms_SA3_n2 : List DualTerm := [
  ⟨8, true, [0], [3, 4]⟩,
  ⟨11, true, [0], [3, 6]⟩,
  ⟨16, true, [0, 3], [7]⟩,
  ⟨4, true, [], [3, 4, 5]⟩
]

def maps_SA3_n2 : List DualOrbMap := [
  ⟨[], 8, [], 0, [1, 3], [1, 3]⟩,
  ⟨[0], 15, [0], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 1], -19, [0, 1], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 1, 3], 3, [0, 1, 3], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 1, 3, 4], -8, [0, 1, 3, 4], 0, [1, 3], [1, 3]⟩,
  ⟨[0, 1, 3, 7], 16, [0, 1, 3, 4], 0, [3, 7], [4, 1]⟩,
  ⟨[0, 1, 4], 8, [0, 1, 3], 0, [1, 4], [1, 5]⟩,
  ⟨[0, 1, 6], 11, [0, 1, 3], 0, [1, 6], [1, 6]⟩,
  ⟨[0, 2], -19, [0, 1], 0, [2, 3], [2, 3]⟩,
  ⟨[0, 2, 3], 3, [0, 1, 3], 0, [2, 3], [2, 3]⟩,
  ⟨[0, 2, 3, 4], -8, [0, 1, 3, 4], 0, [2, 4], [2, 4]⟩,
  ⟨[0, 2, 4], 8, [0, 1, 3], 0, [2, 4], [2, 4]⟩,
  ⟨[0, 2, 6], 11, [0, 1, 3], 0, [2, 6], [2, 6]⟩,
  ⟨[0, 3], 1, [0, 1], 0, [3, 1], [3, 1]⟩,
  ⟨[0, 3, 4], 4, [0, 1, 3], 0, [3, 4], [5, 1]⟩,
  ⟨[0, 3, 5], -4, [0, 1, 3], 0, [3, 5], [7, 1]⟩,
  ⟨[0, 3, 7], -16, [0, 1, 3], 0, [3, 7], [4, 1]⟩,
  ⟨[0, 4], -4, [0, 1], 0, [4, 1], [3, 7]⟩,
  ⟨[0, 4, 5], -4, [0, 1, 3], 0, [4, 5], [5, 8]⟩,
  ⟨[0, 5], 4, [0, 1], 0, [5, 1], [3, 4]⟩,
  ⟨[0, 6], -11, [0, 1], 0, [6, 1], [3, 2]⟩,
  ⟨[1], -4, [0], 1, [1, 3], [1, 3]⟩,
  ⟨[1, 3], 4, [0, 1], 1, [5, 1], [3, 4]⟩,
  ⟨[1, 3, 4], -4, [0, 1, 3], 1, [5, 3], [5, 3]⟩,
  ⟨[1, 3, 5], -4, [0, 1, 3], 1, [5, 4], [7, 8]⟩,
  ⟨[1, 4], 4, [0, 1], 1, [3, 1], [3, 1]⟩,
  ⟨[1, 4, 5], -4, [0, 1, 3], 1, [3, 4], [5, 1]⟩,
  ⟨[1, 5], 4, [0, 1], 1, [4, 1], [3, 7]⟩,
  ⟨[2], -4, [0], 2, [1, 3], [1, 3]⟩,
  ⟨[2, 3], 4, [0, 1], 2, [4, 1], [3, 7]⟩,
  ⟨[2, 3, 4], -4, [0, 1, 3], 2, [4, 5], [5, 8]⟩,
  ⟨[2, 3, 5], -4, [0, 1, 3], 2, [4, 3], [7, 3]⟩,
  ⟨[2, 4], 4, [0, 1], 2, [5, 1], [3, 4]⟩,
  ⟨[2, 4, 5], -4, [0, 1, 3], 2, [5, 3], [5, 3]⟩,
  ⟨[2, 5], 4, [0, 1], 2, [3, 1], [3, 1]⟩,
  ⟨[3], -8, [0], 3, [1, 3], [1, 3]⟩,
  ⟨[3, 4], 8, [0, 1], 3, [1, 3], [1, 3]⟩,
  ⟨[3, 5], 8, [0, 1], 3, [2, 3], [2, 3]⟩,
  ⟨[4], -8, [0], 4, [1, 3], [1, 3]⟩,
  ⟨[4, 5], 8, [0, 1], 4, [1, 3], [1, 3]⟩,
  ⟨[5], -8, [0], 5, [1, 3], [1, 3]⟩
]

private theorem chk_SA3_n2_dual : checkDualCert 3 2 8 17 terms_SA3_n2 maps_SA3_n2 = true := by decide

def terms_SA3_ge3 : List DualTerm := [
  ⟨4, true, [0, 3], [7]⟩,
  ⟨3, true, [0, 3, 9], []⟩,
  ⟨7, true, [6], [3, 4]⟩,
  ⟨3, true, [], [3, 9, 12]⟩
]

def maps_SA3_ge3 : List DualOrbMap := [
  ⟨[], 6, [], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0], -3, [0], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0, 1, 3], -4, [0, 1, 3], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0, 1, 3, 7], 4, [0, 1, 3, 4], 0, [3, 7, 9], [4, 1, 9]⟩,
  ⟨[0, 1, 3, 9], -3, [0, 1, 3, 9], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0, 2, 3], -4, [0, 1, 3], 0, [2, 3, 9], [2, 3, 9]⟩,
  ⟨[0, 2, 3, 9], -3, [0, 1, 3, 9], 0, [2, 3, 9], [2, 3, 9]⟩,
  ⟨[0, 3], 7, [0, 1], 0, [3, 1, 9], [3, 1, 9]⟩,
  ⟨[0, 3, 7], -4, [0, 1, 3], 0, [3, 7, 9], [4, 1, 9]⟩,
  ⟨[0, 3, 9, 12], 3, [0, 1, 3, 4], 0, [3, 9, 1], [9, 1, 3]⟩,
  ⟨[0, 3, 12], -3, [0, 1, 3], 0, [3, 12, 1], [9, 1, 5]⟩,
  ⟨[0, 4, 6], 7, [0, 1, 3], 0, [4, 6, 9], [4, 6, 9]⟩,
  ⟨[0, 6], -7, [0, 1], 0, [6, 1, 9], [3, 2, 9]⟩,
  ⟨[0, 9], 3, [0, 1], 0, [9, 1, 3], [3, 9, 1]⟩,
  ⟨[0, 9, 12], -3, [0, 1, 3], 0, [9, 12, 1], [9, 5, 1]⟩,
  ⟨[0, 12], 3, [0, 1], 0, [12, 1, 3], [3, 9, 19]⟩,
  ⟨[1], -3, [0], 1, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[1, 3], 3, [0, 1], 1, [5, 1, 9], [3, 4, 9]⟩,
  ⟨[1, 3, 4, 6], -7, [0, 1, 3, 4], 1, [5, 3, 9], [5, 3, 9]⟩,
  ⟨[1, 3, 6], 7, [0, 1, 3], 1, [5, 8, 9], [4, 5, 9]⟩,
  ⟨[1, 3, 9], -3, [0, 1, 3], 1, [5, 11, 1], [9, 10, 12]⟩,
  ⟨[1, 3, 9, 12], 3, [0, 1, 3, 9], 1, [5, 11, 14], [17, 15, 11]⟩,
  ⟨[1, 3, 12], -3, [0, 1, 3], 1, [5, 14, 1], [9, 10, 5]⟩,
  ⟨[1, 4, 6], 7, [0, 1, 3], 1, [3, 8, 9], [8, 1, 9]⟩,
  ⟨[1, 6], -7, [0, 1], 1, [8, 1, 9], [3, 8, 9]⟩,
  ⟨[1, 9], 3, [0, 1], 1, [11, 1, 3], [3, 9, 4]⟩,
  ⟨[1, 9, 12], -3, [0, 1, 3], 1, [11, 14, 1], [9, 5, 10]⟩,
  ⟨[1, 12], 3, [0, 1], 1, [14, 1, 3], [3, 9, 22]⟩,
  ⟨[2], -3, [0], 2, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[2, 3], 3, [0, 1], 2, [4, 1, 9], [3, 7, 9]⟩,
  ⟨[2, 3, 6], 7, [0, 1, 3], 2, [4, 7, 9], [8, 5, 9]⟩,
  ⟨[2, 3, 9], -3, [0, 1, 3], 2, [4, 10, 1], [9, 19, 21]⟩,
  ⟨[2, 3, 9, 12], 3, [0, 1, 3, 9], 2, [4, 10, 13], [22, 15, 11]⟩,
  ⟨[2, 3, 12], -3, [0, 1, 3], 2, [4, 13, 1], [9, 19, 5]⟩,
  ⟨[2, 6], -7, [0, 1], 2, [7, 1, 9], [3, 5, 9]⟩,
  ⟨[2, 9], 3, [0, 1], 2, [10, 1, 3], [3, 9, 7]⟩,
  ⟨[2, 9, 12], -3, [0, 1, 3], 2, [10, 13, 1], [9, 5, 19]⟩,
  ⟨[2, 12], 3, [0, 1], 2, [13, 1, 3], [3, 9, 25]⟩,
  ⟨[3], -6, [0], 3, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[3, 4, 6], 14, [0, 1, 3], 3, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[3, 6], -14, [0, 1], 3, [3, 1, 9], [3, 1, 9]⟩,
  ⟨[3, 9], 6, [0, 1], 3, [15, 1, 3], [3, 9, 10]⟩,
  ⟨[3, 9, 12], -6, [0, 1, 3], 3, [15, 9, 1], [9, 5, 3]⟩,
  ⟨[3, 12], 6, [0, 1], 3, [9, 1, 3], [3, 9, 1]⟩,
  ⟨[4, 6], -14, [0, 1], 4, [5, 1, 9], [3, 4, 9]⟩,
  ⟨[6], 14, [0], 6, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[9], -6, [0], 9, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[9, 12], 6, [0, 1], 9, [3, 1, 9], [3, 1, 9]⟩,
  ⟨[12], -6, [0], 12, [1, 3, 9], [1, 3, 9]⟩
]

private theorem chk_SA3_ge3_dual : checkDualCert 3 3 6 13 terms_SA3_ge3 maps_SA3_ge3 = true := by decide

def terms_SA4_n3 : List DualTerm := [
  ⟨77, false, [0], [1, 2, 3, 6]⟩,
  ⟨92, true, [0, 4], [3, 6]⟩,
  ⟨108, true, [0, 3, 4], [7]⟩,
  ⟨72, true, [0], [3, 6, 9]⟩,
  ⟨24, true, [], [3, 4, 9, 12]⟩
]

def maps_SA4_n3 : List DualOrbMap := [
  ⟨[], 48, [], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0], 125, [0], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0, 1], -149, [0, 1], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0, 1, 3], 149, [0, 1, 3], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0, 1, 3, 4], -16, [0, 1, 3, 4], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0, 1, 3, 9], -72, [0, 1, 3, 9], 0, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[0, 1, 4], -92, [0, 1, 3], 0, [1, 4, 9], [1, 5, 9]⟩,
  ⟨[0, 1, 4, 6], 92, [0, 1, 3, 4], 0, [4, 6, 9], [4, 6, 9]⟩,
  ⟨[0, 1, 6], 149, [0, 1, 3], 0, [1, 6, 9], [1, 6, 9]⟩,
  ⟨[0, 1, 6, 9], -72, [0, 1, 3, 9], 0, [1, 6, 9], [1, 6, 9]⟩,
  ⟨[0, 1, 9], 72, [0, 1, 3], 0, [1, 9, 3], [1, 9, 3]⟩,
  ⟨[0, 2], -149, [0, 1], 0, [2, 3, 9], [2, 3, 9]⟩,
  ⟨[0, 2, 3], 149, [0, 1, 3], 0, [2, 3, 9], [2, 3, 9]⟩,
  ⟨[0, 2, 3, 4], -16, [0, 1, 3, 4], 0, [2, 4, 9], [2, 4, 9]⟩,
  ⟨[0, 2, 3, 9], -72, [0, 1, 3, 9], 0, [2, 3, 9], [2, 3, 9]⟩,
  ⟨[0, 2, 4], -92, [0, 1, 3], 0, [2, 4, 9], [2, 4, 9]⟩,
  ⟨[0, 2, 6], 149, [0, 1, 3], 0, [2, 6, 9], [2, 6, 9]⟩,
  ⟨[0, 2, 6, 9], -72, [0, 1, 3, 9], 0, [2, 6, 9], [2, 6, 9]⟩,
  ⟨[0, 2, 9], 72, [0, 1, 3], 0, [2, 9, 3], [2, 9, 3]⟩,
  ⟨[0, 3], -125, [0, 1], 0, [3, 1, 9], [3, 1, 9]⟩,
  ⟨[0, 3, 4], -8, [0, 1, 3], 0, [3, 4, 9], [5, 1, 9]⟩,
  ⟨[0, 3, 4, 7], -108, [0, 1, 3, 4], 0, [3, 4, 9], [5, 1, 9]⟩,
  ⟨[0, 3, 4, 9], 24, [0, 1, 3, 9], 0, [3, 4, 9], [5, 1, 9]⟩,
  ⟨[0, 3, 4, 12], 24, [0, 1, 3, 9], 0, [3, 4, 12], [5, 1, 11]⟩,
  ⟨[0, 3, 9], 48, [0, 1, 3], 0, [3, 9, 1], [9, 1, 3]⟩,
  ⟨[0, 3, 9, 12], 24, [0, 1, 3, 4], 0, [3, 9, 1], [9, 1, 3]⟩,
  ⟨[0, 3, 12], -24, [0, 1, 3], 0, [3, 12, 1], [9, 1, 5]⟩,
  ⟨[0, 4], 116, [0, 1], 0, [4, 1, 9], [3, 7, 9]⟩,
  ⟨[0, 4, 6], -92, [0, 1, 3], 0, [4, 6, 9], [4, 6, 9]⟩,
  ⟨[0, 4, 9], -24, [0, 1, 3], 0, [4, 9, 1], [9, 19, 3]⟩,
  ⟨[0, 4, 9, 12], 24, [0, 1, 3, 9], 0, [4, 9, 12], [22, 15, 3]⟩,
  ⟨[0, 4, 12], -24, [0, 1, 3], 0, [4, 12, 1], [9, 19, 14]⟩,
  ⟨[0, 6], -149, [0, 1], 0, [6, 1, 9], [3, 2, 9]⟩,
  ⟨[0, 6, 9], 72, [0, 1, 3], 0, [6, 9, 1], [9, 2, 3]⟩,
  ⟨[0, 9], -48, [0, 1], 0, [9, 1, 3], [3, 9, 1]⟩,
  ⟨[0, 9, 12], -24, [0, 1, 3], 0, [9, 12, 1], [9, 5, 1]⟩,
  ⟨[0, 12], 24, [0, 1], 0, [12, 1, 3], [3, 9, 19]⟩,
  ⟨[1], -24, [0], 1, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[1, 3], 24, [0, 1], 1, [5, 1, 9], [3, 4, 9]⟩,
  ⟨[1, 3, 4], -24, [0, 1, 3], 1, [5, 3, 9], [5, 3, 9]⟩,
  ⟨[1, 3, 4, 9], 24, [0, 1, 3, 9], 1, [5, 3, 11], [5, 3, 14]⟩,
  ⟨[1, 3, 4, 12], 24, [0, 1, 3, 9], 1, [5, 3, 14], [5, 3, 11]⟩,
  ⟨[1, 3, 9], -24, [0, 1, 3], 1, [5, 11, 1], [9, 10, 12]⟩,
  ⟨[1, 3, 9, 12], 24, [0, 1, 3, 9], 1, [5, 11, 14], [17, 15, 11]⟩,
  ⟨[1, 3, 12], -24, [0, 1, 3], 1, [5, 14, 1], [9, 10, 5]⟩,
  ⟨[1, 4], 24, [0, 1], 1, [3, 1, 9], [3, 1, 9]⟩,
  ⟨[1, 4, 9], -24, [0, 1, 3], 1, [3, 11, 1], [9, 1, 12]⟩,
  ⟨[1, 4, 9, 12], 24, [0, 1, 3, 4], 1, [3, 11, 1], [9, 1, 12]⟩,
  ⟨[1, 4, 12], -24, [0, 1, 3], 1, [3, 14, 1], [9, 1, 14]⟩,
  ⟨[1, 9], 24, [0, 1], 1, [11, 1, 3], [3, 9, 4]⟩,
  ⟨[1, 9, 12], -24, [0, 1, 3], 1, [11, 14, 1], [9, 5, 10]⟩,
  ⟨[1, 12], 24, [0, 1], 1, [14, 1, 3], [3, 9, 22]⟩,
  ⟨[2], -24, [0], 2, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[2, 3], 24, [0, 1], 2, [4, 1, 9], [3, 7, 9]⟩,
  ⟨[2, 3, 4], -24, [0, 1, 3], 2, [4, 5, 9], [5, 8, 9]⟩,
  ⟨[2, 3, 4, 9], 24, [0, 1, 3, 9], 2, [4, 5, 10], [5, 8, 16]⟩,
  ⟨[2, 3, 4, 12], 24, [0, 1, 3, 9], 2, [4, 5, 13], [5, 8, 11]⟩,
  ⟨[2, 3, 9], -24, [0, 1, 3], 2, [4, 10, 1], [9, 19, 21]⟩,
  ⟨[2, 3, 9, 12], 24, [0, 1, 3, 9], 2, [4, 10, 13], [22, 15, 11]⟩,
  ⟨[2, 3, 12], -24, [0, 1, 3], 2, [4, 13, 1], [9, 19, 5]⟩,
  ⟨[2, 4], 24, [0, 1], 2, [5, 1, 9], [3, 4, 9]⟩,
  ⟨[2, 4, 9], -24, [0, 1, 3], 2, [5, 10, 1], [9, 10, 21]⟩,
  ⟨[2, 4, 9, 12], 24, [0, 1, 3, 9], 2, [5, 10, 13], [17, 15, 25]⟩,
  ⟨[2, 4, 12], -24, [0, 1, 3], 2, [5, 13, 1], [9, 10, 14]⟩,
  ⟨[2, 9], 24, [0, 1], 2, [10, 1, 3], [3, 9, 7]⟩,
  ⟨[2, 9, 12], -24, [0, 1, 3], 2, [10, 13, 1], [9, 5, 19]⟩,
  ⟨[2, 12], 24, [0, 1], 2, [13, 1, 3], [3, 9, 25]⟩,
  ⟨[3], -48, [0], 3, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[3, 4], 48, [0, 1], 3, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[3, 4, 9], -48, [0, 1, 3], 3, [1, 15, 3], [1, 9, 12]⟩,
  ⟨[3, 4, 9, 12], 48, [0, 1, 3, 9], 3, [1, 15, 9], [1, 15, 9]⟩,
  ⟨[3, 4, 12], -48, [0, 1, 3], 3, [1, 9, 3], [1, 9, 3]⟩,
  ⟨[3, 9], 48, [0, 1], 3, [15, 1, 3], [3, 9, 10]⟩,
  ⟨[3, 9, 12], -48, [0, 1, 3], 3, [15, 9, 1], [9, 5, 3]⟩,
  ⟨[3, 12], 48, [0, 1], 3, [9, 1, 3], [3, 9, 1]⟩,
  ⟨[4], -48, [0], 4, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[4, 9], 48, [0, 1], 4, [17, 1, 3], [3, 9, 13]⟩,
  ⟨[4, 9, 12], -48, [0, 1, 3], 4, [17, 11, 1], [9, 5, 12]⟩,
  ⟨[4, 12], 48, [0, 1], 4, [11, 1, 3], [3, 9, 4]⟩,
  ⟨[9], -48, [0], 9, [1, 3, 9], [1, 3, 9]⟩,
  ⟨[9, 12], 48, [0, 1], 9, [3, 1, 9], [3, 1, 9]⟩,
  ⟨[12], -48, [0], 12, [1, 3, 9], [1, 3, 9]⟩
]

private theorem chk_SA4_n3_dual : checkDualCert 4 3 48 115 terms_SA4_n3 maps_SA4_n3 = true := by decide

def terms_SA4_ge4 : List DualTerm := [
  ⟨43, false, [0], [1, 2, 3, 6]⟩,
  ⟨68, true, [0, 4], [3, 6]⟩,
  ⟨68, true, [0, 3, 4], [7]⟩,
  ⟨56, true, [0], [3, 6, 9]⟩,
  ⟨16, true, [], [3, 12, 30, 36]⟩
]

def maps_SA4_ge4 : List DualOrbMap := [
  ⟨[], 32, [], 0, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[0], 83, [0], 0, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[0, 1], -99, [0, 1], 0, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[0, 1, 3], 99, [0, 1, 3], 0, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[0, 1, 3, 9], -56, [0, 1, 3, 9], 0, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[0, 1, 4], -68, [0, 1, 3], 0, [1, 4, 9, 27], [1, 5, 9, 27]⟩,
  ⟨[0, 1, 4, 6], 68, [0, 1, 3, 4], 0, [4, 6, 9, 27], [4, 6, 9, 27]⟩,
  ⟨[0, 1, 6], 99, [0, 1, 3], 0, [1, 6, 9, 27], [1, 6, 9, 27]⟩,
  ⟨[0, 1, 6, 9], -56, [0, 1, 3, 9], 0, [1, 6, 9, 27], [1, 6, 9, 27]⟩,
  ⟨[0, 1, 9], 56, [0, 1, 3], 0, [1, 9, 3, 27], [1, 9, 3, 27]⟩,
  ⟨[0, 2], -99, [0, 1], 0, [2, 3, 9, 27], [2, 3, 9, 27]⟩,
  ⟨[0, 2, 3], 99, [0, 1, 3], 0, [2, 3, 9, 27], [2, 3, 9, 27]⟩,
  ⟨[0, 2, 3, 9], -56, [0, 1, 3, 9], 0, [2, 3, 9, 27], [2, 3, 9, 27]⟩,
  ⟨[0, 2, 4], -68, [0, 1, 3], 0, [2, 4, 9, 27], [2, 4, 9, 27]⟩,
  ⟨[0, 2, 6], 99, [0, 1, 3], 0, [2, 6, 9, 27], [2, 6, 9, 27]⟩,
  ⟨[0, 2, 6, 9], -56, [0, 1, 3, 9], 0, [2, 6, 9, 27], [2, 6, 9, 27]⟩,
  ⟨[0, 2, 9], 56, [0, 1, 3], 0, [2, 9, 3, 27], [2, 9, 3, 27]⟩,
  ⟨[0, 3], -83, [0, 1], 0, [3, 1, 9, 27], [3, 1, 9, 27]⟩,
  ⟨[0, 3, 4, 7], -68, [0, 1, 3, 4], 0, [3, 4, 9, 27], [5, 1, 9, 27]⟩,
  ⟨[0, 3, 9], 56, [0, 1, 3], 0, [3, 9, 1, 27], [9, 1, 3, 27]⟩,
  ⟨[0, 3, 12], -16, [0, 1, 3], 0, [3, 12, 1, 27], [9, 1, 5, 27]⟩,
  ⟨[0, 3, 12, 30], 16, [0, 1, 3, 9], 0, [3, 12, 30, 1], [27, 1, 5, 11]⟩,
  ⟨[0, 3, 12, 36], 16, [0, 1, 3, 9], 0, [3, 12, 36, 1], [27, 1, 5, 16]⟩,
  ⟨[0, 3, 30], -16, [0, 1, 3], 0, [3, 30, 1, 9], [9, 1, 27, 5]⟩,
  ⟨[0, 3, 30, 36], 16, [0, 1, 3, 9], 0, [3, 30, 36, 1], [27, 1, 16, 5]⟩,
  ⟨[0, 3, 36], -16, [0, 1, 3], 0, [3, 36, 1, 9], [9, 1, 27, 57]⟩,
  ⟨[0, 4], 68, [0, 1], 0, [4, 1, 9, 27], [3, 7, 9, 27]⟩,
  ⟨[0, 4, 6], -68, [0, 1, 3], 0, [4, 6, 9, 27], [4, 6, 9, 27]⟩,
  ⟨[0, 6], -99, [0, 1], 0, [6, 1, 9, 27], [3, 2, 9, 27]⟩,
  ⟨[0, 6, 9], 56, [0, 1, 3], 0, [6, 9, 1, 27], [9, 2, 3, 27]⟩,
  ⟨[0, 9], -56, [0, 1], 0, [9, 1, 3, 27], [3, 9, 1, 27]⟩,
  ⟨[0, 12], 16, [0, 1], 0, [12, 1, 3, 27], [3, 9, 19, 27]⟩,
  ⟨[0, 12, 30], -16, [0, 1, 3], 0, [12, 30, 1, 3], [9, 27, 55, 57]⟩,
  ⟨[0, 12, 30, 36], 16, [0, 1, 3, 9], 0, [12, 30, 36, 1], [27, 17, 23, 25]⟩,
  ⟨[0, 12, 36], -16, [0, 1, 3], 0, [12, 36, 1, 3], [9, 27, 55, 32]⟩,
  ⟨[0, 30], 16, [0, 1], 0, [30, 1, 3, 9], [3, 9, 27, 19]⟩,
  ⟨[0, 30, 36], -16, [0, 1, 3], 0, [30, 36, 1, 3], [9, 27, 32, 55]⟩,
  ⟨[0, 36], 16, [0, 1], 0, [36, 1, 3, 9], [3, 9, 27, 55]⟩,
  ⟨[1], -16, [0], 1, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[1, 3], 16, [0, 1], 1, [5, 1, 9, 27], [3, 4, 9, 27]⟩,
  ⟨[1, 3, 12], -16, [0, 1, 3], 1, [5, 14, 1, 27], [9, 10, 5, 27]⟩,
  ⟨[1, 3, 12, 30], 16, [0, 1, 3, 9], 1, [5, 14, 32, 1], [27, 28, 5, 11]⟩,
  ⟨[1, 3, 12, 36], 16, [0, 1, 3, 9], 1, [5, 14, 38, 1], [27, 28, 5, 43]⟩,
  ⟨[1, 3, 30], -16, [0, 1, 3], 1, [5, 32, 1, 9], [9, 10, 27, 5]⟩,
  ⟨[1, 3, 30, 36], 16, [0, 1, 3, 9], 1, [5, 32, 38, 1], [27, 28, 43, 5]⟩,
  ⟨[1, 3, 36], -16, [0, 1, 3], 1, [5, 38, 1, 9], [9, 10, 27, 66]⟩,
  ⟨[1, 12], 16, [0, 1], 1, [14, 1, 3, 27], [3, 9, 22, 27]⟩,
  ⟨[1, 12, 30], -16, [0, 1, 3], 1, [14, 32, 1, 3], [9, 27, 64, 66]⟩,
  ⟨[1, 12, 30, 36], 16, [0, 1, 3, 9], 1, [14, 32, 38, 1], [27, 71, 77, 79]⟩,
  ⟨[1, 12, 36], -16, [0, 1, 3], 1, [14, 38, 1, 3], [9, 27, 64, 32]⟩,
  ⟨[1, 30], 16, [0, 1], 1, [32, 1, 3, 9], [3, 9, 27, 22]⟩,
  ⟨[1, 30, 36], -16, [0, 1, 3], 1, [32, 38, 1, 3], [9, 27, 32, 64]⟩,
  ⟨[1, 36], 16, [0, 1], 1, [38, 1, 3, 9], [3, 9, 27, 58]⟩,
  ⟨[2], -16, [0], 2, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[2, 3], 16, [0, 1], 2, [4, 1, 9, 27], [3, 7, 9, 27]⟩,
  ⟨[2, 3, 12], -16, [0, 1, 3], 2, [4, 13, 1, 27], [9, 19, 5, 27]⟩,
  ⟨[2, 3, 12, 30], 16, [0, 1, 3, 9], 2, [4, 13, 31, 1], [27, 55, 5, 11]⟩,
  ⟨[2, 3, 12, 36], 16, [0, 1, 3, 9], 2, [4, 13, 37, 1], [27, 55, 5, 70]⟩,
  ⟨[2, 3, 30], -16, [0, 1, 3], 2, [4, 31, 1, 9], [9, 19, 27, 5]⟩,
  ⟨[2, 3, 30, 36], 16, [0, 1, 3, 9], 2, [4, 31, 37, 1], [27, 55, 70, 5]⟩,
  ⟨[2, 3, 36], -16, [0, 1, 3], 2, [4, 37, 1, 9], [9, 19, 27, 75]⟩,
  ⟨[2, 12], 16, [0, 1], 2, [13, 1, 3, 27], [3, 9, 25, 27]⟩,
  ⟨[2, 12, 30], -16, [0, 1, 3], 2, [13, 31, 1, 3], [9, 27, 73, 75]⟩,
  ⟨[2, 12, 30, 36], 16, [0, 1, 3, 9], 2, [13, 31, 37, 1], [27, 44, 50, 52]⟩,
  ⟨[2, 12, 36], -16, [0, 1, 3], 2, [13, 37, 1, 3], [9, 27, 73, 32]⟩,
  ⟨[2, 30], 16, [0, 1], 2, [31, 1, 3, 9], [3, 9, 27, 25]⟩,
  ⟨[2, 30, 36], -16, [0, 1, 3], 2, [31, 37, 1, 3], [9, 27, 32, 73]⟩,
  ⟨[2, 36], 16, [0, 1], 2, [37, 1, 3, 9], [3, 9, 27, 61]⟩,
  ⟨[3], -32, [0], 3, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[3, 12], 32, [0, 1], 3, [9, 1, 3, 27], [3, 9, 1, 27]⟩,
  ⟨[3, 12, 30], -32, [0, 1, 3], 3, [9, 27, 1, 3], [9, 27, 1, 3]⟩,
  ⟨[3, 12, 30, 36], 32, [0, 1, 3, 9], 3, [9, 27, 42, 1], [27, 22, 1, 3]⟩,
  ⟨[3, 12, 36], -32, [0, 1, 3], 3, [9, 42, 1, 3], [9, 27, 1, 32]⟩,
  ⟨[3, 30], 32, [0, 1], 3, [27, 1, 3, 9], [3, 9, 27, 1]⟩,
  ⟨[3, 30, 36], -32, [0, 1, 3], 3, [27, 42, 1, 3], [9, 27, 32, 1]⟩,
  ⟨[3, 36], 32, [0, 1], 3, [42, 1, 3, 9], [3, 9, 27, 64]⟩,
  ⟨[12], -32, [0], 12, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[12, 30], 32, [0, 1], 12, [45, 1, 3, 9], [3, 9, 27, 28]⟩,
  ⟨[12, 30, 36], -32, [0, 1, 3], 12, [45, 33, 1, 3], [9, 27, 32, 30]⟩,
  ⟨[12, 36], 32, [0, 1], 12, [33, 1, 3, 9], [3, 9, 27, 10]⟩,
  ⟨[30], -32, [0], 30, [1, 3, 9, 27], [1, 3, 9, 27]⟩,
  ⟨[30, 36], 32, [0, 1], 30, [15, 1, 3, 27], [3, 9, 10, 27]⟩,
  ⟨[36], -32, [0], 36, [1, 3, 9, 27], [1, 3, 9, 27]⟩
]

set_option maxHeartbeats 1200000 in
private theorem chk_SA4_ge4_dual : checkDualCert 4 4 32 77 terms_SA4_ge4 maps_SA4_ge4 = true := by decide

/-! ## Section 5. Strictly Constructive Primal Engine (`yPrimal`, Möbius Inversion & Greedy Pullback) -/

def yPrimalSpec (d0 d1 d2 d3 d4c d4s : Int) (n : Nat) (S : List Nat) : Int :=
  if hasF3LineBool n S then 0
  else match S.length with
    | 0 => d0
    | 1 => d1
    | 2 => d2
    | 3 => d3
    | 4 => if 0 < dupPairs (thirdsOf n S) then d4c else d4s
    | _ => 0

def yPrimal (d0 d1 d2 d3 d4c d4s : Int) (n : Nat) (U : List Nat) : Int :=
  yPrimalSpec d0 d1 d2 d3 d4c d4s n (canonSet U)

def yPrimalFast (d0 d1 d2 d3 d4c d4s : Int) (k : Nat) : List Nat → Int
  | [] => d0
  | [_] => d1
  | [_, _] => d2
  | [a, b, c] => if f3Third k a b == c then 0 else d3
  | [a, b, c, d] =>
    let t01 := f3Third k a b
    let t02 := f3Third k a c
    let t03 := f3Third k a d
    let t12 := f3Third k b c
    let t13 := f3Third k b d
    let t23 := f3Third k c d
    if t01 == c || t01 == d || t02 == d || t12 == d then 0
    else if t01 == t23 || t02 == t13 || t03 == t12 then d4c else d4s
  | _ => 0

private theorem yPrimal_ext (d0 d1 d2 d3 d4c d4s : Int) (n : Nat) {U V : List Nat}
    (h : ∀ z, z ∈ U ↔ z ∈ V) :
    yPrimal d0 d1 d2 d3 d4c d4s n U = yPrimal d0 d1 d2 d3 d4c d4s n V := by
  unfold yPrimal; rw [canonSet_ext h]

private theorem yPrimal_sumY1 (d0 d1 d2 d3 d4c d4s : Int) (n : Nat) :
    sumY1 n (yPrimal d0 d1 d2 d3 d4c d4s n) = ((3 ^ n : Nat) : Int) * d1 := by
  unfold sumY1
  have h1 : ∀ x, x < 3 ^ n → yPrimal d0 d1 d2 d3 d4c d4s n [x] = d1 := fun _ _ => rfl
  rw [sumRange_congr h1, sumRange_const_int]

private theorem yPrimalSpec_perm (d0 d1 d2 d3 d4c d4s : Int) (n : Nat) {S1 S2 : List Nat} (hp : S1.Perm S2) :
    yPrimalSpec d0 d1 d2 d3 d4c d4s n S1 = yPrimalSpec d0 d1 d2 d3 d4c d4s n S2 := by
  unfold yPrimalSpec
  rw [hasF3LineBool_perm n hp, hp.length_eq, dupPairs_perm (thirdsOf_perm n hp)]

private theorem yPrimal_eq_spec_of_nodup (d0 d1 d2 d3 d4c d4s : Int) (n : Nat) {S : List Nat} (hnd : S.Nodup) :
    yPrimal d0 d1 d2 d3 d4c d4s n S = yPrimalSpec d0 d1 d2 d3 d4c d4s n S := by
  unfold yPrimal
  exact yPrimalSpec_perm d0 d1 d2 d3 d4c d4s n (perm_of_nodup_mem_iff (canonSet_nodup S) hnd (fun z => mem_canonSet z S))

private theorem f3Third_comm_gen (k a b : Nat) : f3Third k a b = f3Third k b a := by
  unfold f3Third; rw [f3Add_comm]

private theorem f3Third_ne_left {k a b : Nat} (ha : a < 3 ^ k) (hb : b < 3 ^ k) (hab : a ≠ b) :
    f3Third k a b ≠ a := by
  intro h
  have h1 := (f3Third_eq_iff ha hb ha).mp h
  rw [f3Add_comm k a b, f3Add_assoc, f3Add_self_eq_neg] at h1
  exact hab ((f3Sub_eq_zero_iff hb ha).mp h1).symm

private theorem f3Third_ne_right {k a b : Nat} (ha : a < 3 ^ k) (hb : b < 3 ^ k) (hab : a ≠ b) :
    f3Third k a b ≠ b := by
  intro h
  have h1 := (f3Third_eq_iff ha hb hb).mp h
  rw [f3Add_assoc, f3Add_self_eq_neg] at h1
  exact hab ((f3Sub_eq_zero_iff ha hb).mp h1)

private theorem f3Third_eq_symm_nat {k a b c : Nat} (ha : a < 3 ^ k) (hb : b < 3 ^ k) (hc : c < 3 ^ k) :
    f3Third k a b = c ↔ f3Third k a c = b := by
  rw [f3Third_eq_iff ha hb hc, f3Third_eq_iff ha hc hb, f3Add_assoc, f3Add_comm k b c, ← f3Add_assoc]

private theorem f3Third_eq_symm_bc {k a b c : Nat} (ha : a < 3 ^ k) (hb : b < 3 ^ k) (hc : c < 3 ^ k) :
    f3Third k a b = c ↔ f3Third k b c = a := by
  rw [f3Third_eq_iff ha hb hc, f3Third_eq_iff hb hc ha, f3Add_assoc, f3Add_comm k a (f3Add k b c)]

private theorem f3Third_inj_right {k a b c : Nat} (hb : b < 3 ^ k) (hc : c < 3 ^ k)
    (heq : f3Third k a b = f3Third k a c) : b = c := by
  unfold f3Third at heq
  have h1 := congrArg (f3Neg k) heq
  rw [f3Neg_neg k _ (f3Add_lt k a b), f3Neg_neg k _ (f3Add_lt k a c)] at h1
  exact f3Add_cancel_left hb hc h1

private theorem f3Third_inj_left {k a b c : Nat} (ha : a < 3 ^ k) (hb : b < 3 ^ k)
    (heq : f3Third k a c = f3Third k b c) : a = b := by
  unfold f3Third at heq; rw [f3Add_comm k a c, f3Add_comm k b c] at heq
  exact f3Third_inj_right ha hb heq

private theorem elem2_eq (x y z : Nat) : [y, z].elem x = (x == y || x == z) := by
  simp only [List.elem_cons, List.elem_nil]; cases x == y <;> cases x == z <;> rfl

private theorem elem3_eq (x y z w : Nat) : [y, z, w].elem x = (x == y || x == z || x == w) := by
  simp only [List.elem_cons, List.elem_nil]; cases x == y <;> cases x == z <;> cases x == w <;> rfl

private theorem elem4_eq (x y z w u : Nat) : [y, z, w, u].elem x = (x == y || x == z || x == w || x == u) := by
  simp only [List.elem_cons, List.elem_nil]; cases x == y <;> cases x == z <;> cases x == w <;> cases x == u <;> rfl

private theorem dupPairs_6_bool (x1 x2 x3 x4 x5 x6 : Nat)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h26 : x2 ≠ x6)
    (h35 : x3 ≠ x5) (h36 : x3 ≠ x6)
    (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h56 : x5 ≠ x6) :
    decide (0 < dupPairs [x1, x2, x3, x4, x5, x6]) = (x1 == x6 || x2 == x5 || x3 == x4) := by
  have hb : ∀ a b : Nat, a ≠ b → (b == a) = false := fun a b h => beq_false_of_ne h.symm
  simp only [dupPairs, countEq,
    hb _ _ h12, hb _ _ h13, hb _ _ h14, hb _ _ h15,
    hb _ _ h23, hb _ _ h24, hb _ _ h26,
    hb _ _ h35, hb _ _ h36, hb _ _ h45, hb _ _ h46, hb _ _ h56]
  have s1 : (x6 == x1) = (x1 == x6) := Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; exact eq_comm)
  have s2 : (x5 == x2) = (x2 == x5) := Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; exact eq_comm)
  have s3 : (x4 == x3) = (x3 == x4) := Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; exact eq_comm)
  rw [s1, s2, s3]
  cases x1 == x6 <;> cases x2 == x5 <;> cases x3 == x4 <;> decide

private theorem yPrimalFast_eq_spec (d0 d1 d2 d3 d4c d4s : Int) (k : Nat) {S : List Nat}
    (hS : ∀ x ∈ S, x < 3 ^ k) (hnd : S.Nodup) :
    yPrimalFast d0 d1 d2 d3 d4c d4s k S = yPrimalSpec d0 d1 d2 d3 d4c d4s k S := by
  match S with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
    have ha := hS a (by simp); have hb := hS b (by simp)
    have hab : a ≠ b := fun h => by subst h; simp at hnd
    have hnl : hasF3LineBool k [a, b] = false := by
      simp only [hasF3LineBool, thirdsOf, pairsOf, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.any_cons, elem2_eq]
      rw [beq_false_of_ne (f3Third_ne_left ha hb hab), beq_false_of_ne (f3Third_ne_right ha hb hab)]; rfl
    unfold yPrimalFast yPrimalSpec; rw [hnl]; rfl
  | [a, b, c] =>
    have ha := hS a (by simp); have hb := hS b (by simp); have hc := hS c (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hab, hac⟩, ⟨hbc, _⟩⟩
    have hhl : hasF3LineBool k [a, b, c] = (f3Third k a b == c) := by
      simp only [hasF3LineBool, thirdsOf, pairsOf, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.any_cons, elem3_eq]
      rw [beq_false_of_ne (f3Third_ne_left ha hb hab), beq_false_of_ne (f3Third_ne_right ha hb hab),
          beq_false_of_ne (f3Third_ne_left ha hc hac), beq_false_of_ne (f3Third_ne_right ha hc hac),
          beq_false_of_ne (f3Third_ne_left hb hc hbc), beq_false_of_ne (f3Third_ne_right hb hc hbc)]
      have e1 : (f3Third k a c == b) = (f3Third k a b == c) :=
        Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (f3Third_eq_symm_nat ha hb hc).symm)
      have e2 : (f3Third k b c == a) = (f3Third k a b == c) :=
        Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (f3Third_eq_symm_bc ha hb hc).symm)
      rw [e1, e2]; cases f3Third k a b == c <;> rfl
    unfold yPrimalFast yPrimalSpec; rw [hhl]; rfl
  | [a, b, c, d] =>
    have ha := hS a (by simp); have hb := hS b (by simp); have hc := hS c (by simp); have hd := hS d (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, ⟨hcd, _⟩⟩
    have hhl : hasF3LineBool k [a, b, c, d] =
        (f3Third k a b == c || f3Third k a b == d || f3Third k a c == d || f3Third k b c == d) := by
      simp only [hasF3LineBool, thirdsOf, pairsOf, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.any_cons, elem4_eq]
      rw [beq_false_of_ne (f3Third_ne_left ha hb hab), beq_false_of_ne (f3Third_ne_right ha hb hab),
          beq_false_of_ne (f3Third_ne_left ha hc hac), beq_false_of_ne (f3Third_ne_right ha hc hac),
          beq_false_of_ne (f3Third_ne_left ha hd had), beq_false_of_ne (f3Third_ne_right ha hd had),
          beq_false_of_ne (f3Third_ne_left hb hc hbc), beq_false_of_ne (f3Third_ne_right hb hc hbc),
          beq_false_of_ne (f3Third_ne_left hb hd hbd), beq_false_of_ne (f3Third_ne_right hb hd hbd),
          beq_false_of_ne (f3Third_ne_left hc hd hcd), beq_false_of_ne (f3Third_ne_right hc hd hcd)]
      have e_acb : (f3Third k a c == b) = (f3Third k a b == c) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; exact (f3Third_eq_symm_nat ha hb hc).symm)
      have e_adb : (f3Third k a d == b) = (f3Third k a b == d) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; exact (f3Third_eq_symm_nat ha hb hd).symm)
      have e_adc : (f3Third k a d == c) = (f3Third k a c == d) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; exact (f3Third_eq_symm_nat ha hc hd).symm)
      have e_bca : (f3Third k b c == a) = (f3Third k a b == c) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; exact (f3Third_eq_symm_bc ha hb hc).symm)
      have e_bda : (f3Third k b d == a) = (f3Third k a b == d) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; exact (f3Third_eq_symm_bc ha hb hd).symm)
      have e_bdc : (f3Third k b d == c) = (f3Third k b c == d) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; exact (f3Third_eq_symm_nat hb hc hd).symm)
      have e_cda : (f3Third k c d == a) = (f3Third k a c == d) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; exact (f3Third_eq_symm_bc ha hc hd).symm)
      have e_cdb : (f3Third k c d == b) = (f3Third k b c == d) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; exact (f3Third_eq_symm_bc hb hc hd).symm)
      rw [e_acb, e_adb, e_adc, e_bca, e_bda, e_bdc, e_cda, e_cdb]
      cases f3Third k a b == c <;> cases f3Third k a b == d <;> cases f3Third k a c == d <;> cases f3Third k b c == d <;> rfl
    have hdup : decide (0 < dupPairs (thirdsOf k [a, b, c, d])) =
        (f3Third k a b == f3Third k c d || f3Third k a c == f3Third k b d || f3Third k a d == f3Third k b c) := by
      have hth4 : thirdsOf k [a, b, c, d] =
          [f3Third k a b, f3Third k a c, f3Third k a d, f3Third k b c, f3Third k b d, f3Third k c d] := rfl
      rw [hth4]
      exact dupPairs_6_bool _ _ _ _ _ _
        (fun h => hbc (f3Third_inj_right hb hc h))
        (fun h => hbd (f3Third_inj_right hb hd h))
        (fun h => hac (f3Third_inj_left ha hc (by rw [f3Third_comm_gen k c b]; exact h)))
        (fun h => had (f3Third_inj_left ha hd (by rw [f3Third_comm_gen k d b]; exact h)))
        (fun h => hcd (f3Third_inj_right hc hd h))
        (fun h => hab (f3Third_inj_left ha hb h))
        (fun h => had (f3Third_inj_left ha hd (by rw [f3Third_comm_gen k d c]; exact h)))
        (fun h => hab (f3Third_inj_left ha hb h))
        (fun h => hac (f3Third_inj_left ha hc h))
        (fun h => hcd (f3Third_inj_right hc hd h))
        (fun h => hbd (f3Third_inj_left hb hd (by rw [f3Third_comm_gen k d c]; exact h)))
        (fun h => hbc (f3Third_inj_left hb hc h))
    unfold yPrimalFast yPrimalSpec; rw [hhl]; dsimp only
    split
    · rfl
    · have hcond : (0 < dupPairs (thirdsOf k [a, b, c, d])) ↔
          ((f3Third k a b == f3Third k c d || f3Third k a c == f3Third k b d || f3Third k a d == f3Third k b c) = true) := by
        rw [← hdup, decide_eq_true_eq]
      if hc4 : 0 < dupPairs (thirdsOf k [a, b, c, d]) then
        rw [ite_eq_left hc4, ite_eq_left (hcond.mp hc4)]; rfl
      else
        rw [ite_eq_right hc4, ite_eq_right (fun h => hc4 (hcond.mpr h))]; rfl
  | _::_::_::_::_::_ =>
    simp only [yPrimalFast, yPrimalSpec, List.length_cons]
    cases hasF3LineBool k _ <;> rfl

private theorem nodup_map_inj_on {α β : Type} {f : α → β} :
    ∀ {L : List α}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hinj => by
    have ⟨ha, has⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_inj_on has
      (fun x hx y hy => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy))⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact ha (hinj y (List.Mem.tail a hy) a (List.Mem.head as) hfy ▸ hy)

private theorem yPrimal_pullback (d0 d1 d2 d3 d4c d4s : Int) {n p0 : Nat} {B : List Nat}
    (hp0 : p0 < 3 ^ n) (hI : F3Indep n B) (U : List Nat) (hU : ∀ x ∈ U, x < 3 ^ B.length) :
    yPrimal d0 d1 d2 d3 d4c d4s n (U.map (f3AffMap n p0 B)) = yPrimal d0 d1 d2 d3 d4c d4s B.length U := by
  let Φ := f3AffMap n p0 B
  let S := canonSet U
  have hSnd : S.Nodup := canonSet_nodup U
  have hSlt : ∀ x ∈ S, x < 3 ^ B.length := fun x hx => hU x ((mem_canonSet x U).mp hx)
  have hΦnd : (S.map Φ).Nodup :=
    nodup_map_inj_on hSnd (fun x hx y hy he => f3AffMap_inj hI (hSlt x hx) (hSlt y hy) he)
  have hsame : ∀ z, z ∈ U.map Φ ↔ z ∈ S.map Φ := fun z => by
    simp only [List.mem_map]
    exact ⟨fun ⟨x, hx, he⟩ => ⟨x, (mem_canonSet x U).mpr hx, he⟩,
           fun ⟨x, hx, he⟩ => ⟨x, (mem_canonSet x U).mp hx, he⟩⟩
  rw [yPrimal_ext d0 d1 d2 d3 d4c d4s n hsame,
      yPrimal_ext d0 d1 d2 d3 d4c d4s B.length (fun z => (mem_canonSet z U).symm),
      yPrimal_eq_spec_of_nodup d0 d1 d2 d3 d4c d4s n hΦnd,
      yPrimal_eq_spec_of_nodup d0 d1 d2 d3 d4c d4s B.length hSnd,
      ← yPrimalFast_eq_spec d0 d1 d2 d3 d4c d4s n (fun x hx => by rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact f3AffMap_lt n p0 B u) hΦnd,
      ← yPrimalFast_eq_spec d0 d1 d2 d3 d4c d4s B.length hSlt hSnd]
  have hΦeq : ∀ x y, x < 3 ^ B.length → y < 3 ^ B.length → (Φ x == Φ y) = (x == y) := by
    intro x y hx hy
    if h : x = y then subst h; simp
    else rw [beq_false_of_ne (fun he => h (f3AffMap_inj hI hx hy he)), beq_false_of_ne h]
  have hΦth : ∀ x y, f3Third n (Φ x) (Φ y) = Φ (f3Third B.length x y) := fun x y =>
    f3AffMap_third n p0 B hp0 hI.1 x y
  match S with
  | [] | [_] | [_, _] => rfl
  | [a, b, c] =>
    have hc := hSlt c (by simp)
    simp only [List.map_cons, List.map_nil, yPrimalFast, hΦth, hΦeq _ _ (f3Third_lt B.length a b) hc]
  | [a, b, c, d] =>
    have hc := hSlt c (by simp); have hd := hSlt d (by simp)
    simp only [List.map_cons, List.map_nil, yPrimalFast, hΦth,
      hΦeq _ _ (f3Third_lt B.length a b) hc, hΦeq _ _ (f3Third_lt B.length a b) hd,
      hΦeq _ _ (f3Third_lt B.length a c) hd, hΦeq _ _ (f3Third_lt B.length b c) hd,
      hΦeq _ _ (f3Third_lt B.length a b) (f3Third_lt B.length c d),
      hΦeq _ _ (f3Third_lt B.length a c) (f3Third_lt B.length b d),
      hΦeq _ _ (f3Third_lt B.length a d) (f3Third_lt B.length b c)]
  | _::_::_::_::_::_ => simp [yPrimalFast]

private theorem nodup_length_le_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x, x ∈ A → x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hA, hAB => by
    have ⟨ha, has⟩ := List.nodup_cons.mp hA
    have haB : a ∈ B := hAB a (List.Mem.head as)
    have hrec := nodup_length_le_subset as (B.erase a) has (fun x hx => by
      have hne : x ≠ a := fun he => ha (he ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hAB x (List.Mem.tail a hx)))
    have her := List.length_erase_of_mem haB
    have hpos := List.length_pos_of_mem haB
    simp only [List.length_cons]; omega

private theorem f3Indep_length_le {n : Nat} {B : List Nat} (hI : F3Indep n B) : B.length ≤ n := by
  have hnd : ((List.range (3 ^ B.length)).map (f3LinComb n B)).Nodup := by
    have hgen : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < 3 ^ B.length) → (L.map (f3LinComb n B)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a as ih =>
        intro hL hLlt
        have ⟨ha, has⟩ := List.nodup_cons.mp hL
        rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has (fun x hx => hLlt x (List.Mem.tail a hx))⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
        exact ha (hI.2 y a (hLlt y (List.Mem.tail a hy)) (hLlt a (List.Mem.head as)) hfy ▸ hy)
    exact hgen (List.range (3 ^ B.length)) List.nodup_range (fun x hx => List.mem_range.mp hx)
  have hsub : ∀ z, z ∈ (List.range (3 ^ B.length)).map (f3LinComb n B) → z ∈ List.range (3 ^ n) := by
    intro z hz; rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
    exact List.mem_range.mpr (f3LinComb_lt n B hI.1 c)
  have hle := nodup_length_le_subset _ _ hnd hsub
  simp only [List.length_map, List.length_range] at hle
  if h : B.length ≤ n then exact h
  else have hlt := pow3_mono (by omega : n < B.length); omega

/-! ### Constructive Möbius Transform & `basis + sorted` Enumeration -/

def evalSubsets (g : List Nat → Int) : List Nat → List Int
  | [] => [g []]
  | x :: xs => evalSubsets g xs ++ evalSubsets (fun U => g (x :: U)) xs

def mobiusNonneg : Nat → List Int → Bool
  | 0, [v] => decide (0 ≤ v)
  | 0, _ => false
  | m + 1, xs =>
    let half := 2 ^ m
    let lo := xs.take half
    let hi := xs.drop half
    mobiusNonneg m hi && mobiusNonneg m (List.zipWith (· - ·) lo hi)

private theorem evalSubsets_length (g : List Nat → Int) (S : List Nat) :
    (evalSubsets g S).length = 2 ^ S.length := by
  induction S generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalSubsets, List.length_append, List.length_cons, ih, Nat.pow_succ]; omega

private theorem evalSubsets_congr {g1 g2 : List Nat → Int} :
    ∀ (S : List Nat), (∀ U : List Nat, U.Nodup → (∀ x ∈ U, x ∈ S) → g1 U = g2 U) →
      S.Nodup → evalSubsets g1 S = evalSubsets g2 S
  | [], h, _ => by simp only [evalSubsets, h [] List.nodup_nil (fun _ hx => nomatch hx)]
  | x :: xs, h, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [evalSubsets]
    congr 1
    · exact evalSubsets_congr xs (fun U hUnd hU => h U hUnd (fun z hz => List.Mem.tail x (hU z hz))) hxs
    · refine evalSubsets_congr xs (fun U hUnd hU => ?_) hxs
      have hxU : x ∉ U := fun hm => hx (hU x hm)
      exact h (x :: U) (List.nodup_cons.mpr ⟨hxU, hUnd⟩)
        (fun z hz => by cases hz with | head => exact List.Mem.head xs | tail _ hz' => exact List.Mem.tail x (hU z hz'))

private theorem zipWith_sub_evalSubsets (g1 g2 : List Nat → Int) (S : List Nat) :
    List.zipWith (· - ·) (evalSubsets g1 S) (evalSubsets g2 S) =
    evalSubsets (fun U => g1 U - g2 U) S := by
  induction S generalizing g1 g2 with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalSubsets]
    have hlen : (evalSubsets g1 xs).length = (evalSubsets g2 xs).length := by
      rw [evalSubsets_length, evalSubsets_length]
    have hzw : ∀ (a1 b1 a2 b2 : List Int), a1.length = a2.length →
        List.zipWith (· - ·) (a1 ++ b1) (a2 ++ b2) = List.zipWith (· - ·) a1 a2 ++ List.zipWith (· - ·) b1 b2 := by
      intro a1 b1 a2 b2 hl; induction a1 generalizing a2 with
      | nil => cases a2 with | nil => rfl | cons _ _ => simp at hl
      | cons u us ihz => cases a2 with | nil => simp at hl | cons v vs => simp only [List.cons_append, List.zipWith_cons_cons, ihz vs (by simp at hl; exact hl)]
    rw [hzw _ _ _ _ hlen, ih g1 g2, ih (fun U => g1 (x :: U)) (fun U => g2 (x :: U))]

private theorem mobiusNonneg_spec {g : List Nat → Int}
    (hg : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → g U = g V) :
    ∀ (S : List Nat), S.Nodup → mobiusNonneg S.length (evalSubsets g S) = true →
      ∀ (I J : List Nat), (∀ x, x ∈ S → x ∈ I ∨ x ∈ J) →
        (∀ x ∈ I, x ∈ S) → (∀ x ∈ J, x ∈ S) → (∀ x, x ∈ I → x ∉ J) →
        0 ≤ booleLift g I J := by
  intro S
  induction S generalizing g with
  | nil =>
    intro _ hmob I J _ hIS hJS _
    have hI0 : I = [] := by cases I with | nil => rfl | cons a _ => cases hIS a (List.Mem.head _)
    have hJ0 : J = [] := by cases J with | nil => rfl | cons a _ => cases hJS a (List.Mem.head _)
    subst hI0 hJ0; simpa [mobiusNonneg, evalSubsets, booleLift] using hmob
  | cons x xs ih =>
    intro hnd hmob I J hcov hIS hJS hdisj
    have ⟨hxNotXs, hxsNd⟩ := List.nodup_cons.mp hnd
    simp only [List.length_cons, mobiusNonneg, evalSubsets, Bool.and_eq_true] at hmob
    have hlen_lo : (evalSubsets g xs).length = 2 ^ xs.length := evalSubsets_length g xs
    rw [List.take_left' hlen_lo, List.drop_left' hlen_lo, zipWith_sub_evalSubsets] at hmob
    rcases hmob with ⟨hhi, hdiff⟩
    have hxs_ext1 : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → g (x :: U) = g (x :: V) := fun U V h =>
      hg (x :: U) (x :: V) (fun z => by simp only [List.mem_cons, h])
    have hxs_ext2 : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → g U - g (x :: U) = g V - g (x :: V) := fun U V h => by
      rw [hg U V h, hxs_ext1 U V h]
    rcases hcov x (List.Mem.head xs) with hxI | hxJ
    · have hxNotJ : x ∉ J := hdisj x hxI
      let I' := I.filter (· != x)
      have hIeq : ∀ z, z ∈ I ↔ z ∈ x :: I' := fun z => by
        simp only [I', List.mem_cons, List.mem_filter, bne_iff_ne]
        constructor
        · intro hz; if hzx : z = x then exact Or.inl hzx else exact Or.inr ⟨hz, hzx⟩
        · intro h; rcases h with rfl | ⟨hz, _⟩; exact hxI; exact hz
      rw [booleLift_ext_I hg hIeq J, ← booleLift_cons_shift hg x I' J]
      refine ih hxs_ext1 hxsNd hhi I' J ?_ ?_ ?_ ?_
      · intro z hz
        have hzx : z ≠ x := fun he => hxNotXs (he ▸ hz)
        rcases hcov z (List.Mem.tail x hz) with hzI | hzJ
        · exact Or.inl (List.mem_filter.mpr ⟨hzI, by simp [bne, beq_false_of_ne hzx]⟩)
        · exact Or.inr hzJ
      · intro z hz; rcases List.mem_filter.mp hz with ⟨hzI, hne⟩
        cases hIS z hzI with | head => simp at hne | tail _ hz' => exact hz'
      · intro z hz; cases hJS z hz with | head => exact absurd hz hxNotJ | tail _ hz' => exact hz'
      · intro z hz; exact hdisj z (List.mem_filter.mp hz).1
    · have hxNotI : x ∉ I := fun h => hdisj x h hxJ
      let J' := J.filter (· != x)
      have hJeq : ∀ z, z ∈ J ↔ z ∈ x :: J' := fun z => by
        simp only [J', List.mem_cons, List.mem_filter, bne_iff_ne]
        constructor
        · intro hz; if hzx : z = x then exact Or.inl hzx else exact Or.inr ⟨hz, hzx⟩
        · intro h; rcases h with rfl | ⟨hz, _⟩; exact hxJ; exact hz
      rw [booleLift_ext_J hg I hJeq]
      simp only [booleLift]
      rw [← booleLift_cons_shift hg x I J', ← booleLift_sub]
      refine ih hxs_ext2 hxsNd hdiff I J' ?_ ?_ ?_ ?_
      · intro z hz
        have hzx : z ≠ x := fun he => hxNotXs (he ▸ hz)
        rcases hcov z (List.Mem.tail x hz) with hzI | hzJ
        · exact Or.inl hzI
        · exact Or.inr (List.mem_filter.mpr ⟨hzJ, by simp [bne, beq_false_of_ne hzx]⟩)
      · intro z hz; cases hIS z hz with | head => exact absurd hz hxNotI | tail _ hz' => exact hz'
      · intro z hz; rcases List.mem_filter.mp hz with ⟨hzJ, hne⟩
        cases hJS z hzJ with | head => simp at hne | tail _ hz' => exact hz'
      · intro z hzI hzJ'; exact hdisj z hzI (List.mem_filter.mp hzJ').1

/-- `consNodup x U` inserts `x` into `U` only if not already present (preserves `Nodup`). -/
def consNodup (x : Nat) (U : List Nat) : List Nat :=
  if U.elem x then U else x :: U

private theorem consNodup_nodup {x : Nat} {U : List Nat} (h : U.Nodup) : (consNodup x U).Nodup := by
  unfold consNodup; split
  · exact h
  · rename_i hne; refine List.nodup_cons.mpr ⟨fun hm => ?_, h⟩
    have := elem_iff_mem_nat.mpr hm; rw [this] at hne; exact hne rfl

private theorem consNodup_mem {x : Nat} {U : List Nat} :
    ∀ z, z ∈ consNodup x U ↔ z ∈ x :: U := by
  intro z; unfold consNodup; split
  · rename_i hel; have hxU := elem_iff_mem_nat.mp hel
    simp only [List.mem_cons]; exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hxU) id⟩
  · exact Iff.rfl

/-- Check `f` on every strictly sorted sublist of `pool` of length `rem` (with prefix `acc.reverse`). -/
def checkAllCombs (pool : List Nat) (rem : Nat) (acc : List Nat) (f : List Nat → Bool) : Bool :=
  match rem with
  | 0 => f acc.reverse
  | r + 1 =>
    match pool with
    | [] => true
    | x :: xs => checkAllCombs xs r (x :: acc) f && checkAllCombs xs (r + 1) acc f

private theorem range_succ_cons (m : Nat) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m' ihm' =>
    conv => lhs; rw [List.range_succ, ihm']
    conv => rhs; rw [List.range_succ, List.map_append]
    simp

private theorem isStrictSorted_range (N : Nat) : isStrictSorted (List.range N) := by
  have hgen : ∀ a m, isStrictSorted ((List.range m).map (· + a)) := by
    intro a m; induction m generalizing a with
    | zero => trivial
    | succ m ih =>
      rw [range_succ_cons m, List.map_cons, List.map_map]
      have hm : (List.range m).map ((· + a) ∘ (· + 1)) = (List.range m).map (· + (a + 1)) := by
        refine List.map_congr_left (fun x _ => by simp; omega)
      rw [hm]
      cases m with
      | zero => trivial
      | succ m' =>
        have hnext := ih (a + 1)
        rw [range_succ_cons m', List.map_cons] at hnext ⊢
        exact ⟨by omega, hnext⟩
  have := hgen 0 N
  have hid : (List.range N).map (· + 0) = List.range N := by
    have : (fun x : Nat => x + 0) = id := funext (fun _ => Nat.add_zero _)
    rw [this, List.map_id]
  rw [hid] at this; exact this

private theorem isStrictSorted_filter (p : Nat → Bool) {L : List Nat} (h : isStrictSorted L) :
    isStrictSorted (L.filter p) := by
  induction L with
  | nil => trivial
  | cons a as ih =>
    have has : isStrictSorted as := by cases as with | nil => trivial | cons _ _ => exact h.2
    rw [List.filter_cons]
    cases p a
    · exact ih has
    · have hrec := ih has
      cases hf : as.filter p with
      | nil => trivial
      | cons b bs =>
        rw [hf] at hrec
        have hb : b ∈ as := (List.mem_filter.mp (hf ▸ List.Mem.head bs)).1
        exact ⟨lt_of_isStrictSorted_cons h hb, hrec⟩

private theorem checkAllCombs_spec (f : List Nat → Bool) :
    ∀ (pool : List Nat) (rem : Nat) (acc : List Nat),
      isStrictSorted pool → checkAllCombs pool rem acc f = true →
      ∀ (L : List Nat), L.length = rem → isStrictSorted L → (∀ z ∈ L, z ∈ pool) →
        f (acc.reverse ++ L) = true := by
  intro pool; induction pool with
  | nil =>
    intro rem acc _ hck L hlen _ hsub
    cases L with
    | nil => subst hlen; simpa [checkAllCombs] using hck
    | cons a _ => cases hsub a (List.Mem.head _)
  | cons x xs ih =>
    intro rem acc hps hck L hlen hLs hsub
    have hxs : isStrictSorted xs := by cases xs with | nil => trivial | cons _ _ => exact hps.2
    cases L with
    | nil =>
      subst hlen; simpa [checkAllCombs] using hck
    | cons a as =>
      cases rem with
      | zero => simp at hlen
      | succ r =>
        simp only [checkAllCombs, Bool.and_eq_true] at hck
        have hasS : isStrictSorted as := by cases as with | nil => trivial | cons _ _ => exact hLs.2
        have haM : a ∈ x :: xs := hsub a (List.Mem.head as)
        cases haM with
        | head =>
          have hsub' : ∀ z ∈ as, z ∈ xs := fun z hz => by
            have hzx : x < z := lt_of_isStrictSorted_cons hLs hz
            cases hsub z (List.Mem.tail x hz) with
            | head => omega
            | tail _ h => exact h
          have h1 := ih r (x :: acc) hxs hck.1 as (by simp at hlen; exact hlen) hasS hsub'
          simpa [List.reverse_cons, List.append_assoc] using h1
        | tail _ hax =>
          have hxa : x < a := lt_of_isStrictSorted_cons hps hax
          have hsub' : ∀ z ∈ a :: as, z ∈ xs := fun z hz => by
            cases hz with
            | head => exact hax
            | tail _ hza =>
              have haz : a < z := lt_of_isStrictSorted_cons hLs hza
              cases hsub z (List.Mem.tail a hza) with
              | head => omega
              | tail _ h => exact h
          exact ih (r + 1) acc hxs hck.2 (a :: as) hlen hLs hsub'

/-- Powers `[3^d0, 3^(d0+1), ..., 3^(d0+e-1)]`. -/
def pow3Range (d0 : Nat) : Nat → List Nat
  | 0 => []
  | e + 1 => pow3Range d0 e ++ [3 ^ (d0 + e)]

private theorem pow3Range_length (d0 e : Nat) : (pow3Range d0 e).length = e := by
  induction e with | zero => rfl | succ e ih => simp [pow3Range, ih]

private theorem pow3Range_nodup (d0 e : Nat) : (pow3Range d0 e).Nodup := by
  induction e with
  | zero => exact List.nodup_nil
  | succ e ih =>
    unfold pow3Range
    refine List.nodup_append.mpr ⟨ih, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro x hx y hy heq; subst heq; simp at hy; subst hy
    have hlt : ∀ z ∈ pow3Range d0 e, z < 3 ^ (d0 + e) := by
      clear ih hx
      induction e with
      | zero => intro _ h; cases h
      | succ e' ihe =>
        intro z hz; simp only [pow3Range, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with h | rfl
        · exact Nat.lt_trans (ihe z h) (pow3_mono (by omega : d0 + e' < d0 + (e' + 1)))
        · exact pow3_mono (by omega : d0 + e' < d0 + (e' + 1))
    have := hlt _ hx; omega

private theorem pow3Range_lt (d0 e : Nat) : ∀ x ∈ pow3Range d0 e, x < 3 ^ (d0 + e) := by
  induction e with
  | zero => intro _ h; cases h
  | succ e ih =>
    intro x hx; simp only [pow3Range, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | rfl
    · exact Nat.lt_trans (ih x h) (pow3_mono (by omega : d0 + e < d0 + (e + 1)))
    · exact pow3_mono (by omega : d0 + e < d0 + (e + 1))

/-- Computable checker for `booleLift` across all canonical `basis + sorted` sets of size `≤ r + 1`
    and dimension `≤ maxDim`. -/
def checkPrimalBoole (d0 d1 d2 d3 d4c d4s : Int) (r maxDim : Nat) : Bool :=
  decide (0 ≤ d0) &&
  checkAllNat (r + 1) (fun m0 =>
    let m := m0 + 1
    checkAllNat (min (m - 1) maxDim + 1) (fun e =>
      let bpts := pow3Range 0 e
      let pool := (List.range (3 ^ e)).filter (fun x => x != 0 && !(bpts.elem x))
      checkAllCombs pool (m - 1 - e) [] (fun rem =>
        let S := 0 :: (bpts ++ rem)
        mobiusNonneg S.length (evalSubsets (yPrimalFast d0 d1 d2 d3 d4c d4s e) S))))

/-- Computable checker for `lineLift` across all canonical `basis + sorted` sets of size `≤ r`
    and dimension `1 ≤ d ≤ maxDim`. -/
def checkPrimalLine (d0 d1 d2 d3 d4c d4s : Int) (r maxDim : Nat) : Bool :=
  checkAllNat (r + 1) (fun m =>
    checkAllNat (min m (maxDim - 1) + 1) (fun e =>
      let d := 1 + e
      let bpts := pow3Range 1 e
      let pool := (List.range (3 ^ d)).filter (fun x => !(bpts.elem x))
      let gFast (U : List Nat) : Int :=
        2 * yPrimalFast d0 d1 d2 d3 d4c d4s d U
        - yPrimalFast d0 d1 d2 d3 d4c d4s d (consNodup 0 U)
        - yPrimalFast d0 d1 d2 d3 d4c d4s d (consNodup 1 U)
        - yPrimalFast d0 d1 d2 d3 d4c d4s d (consNodup 2 U)
      checkAllCombs pool (m - e) [] (fun rem =>
        let S := bpts ++ rem
        mobiusNonneg S.length (evalSubsets gFast S))))

/-- Constructive greedy `basis + sorted` extension of any `Nodup` list `T` from `(p0, B0)`! -/
private theorem greedy_basis_sorted {n p0 : Nat} (hp0 : p0 < 3 ^ n) :
    ∀ (T : List Nat) (B0 : List Nat),
      F3Indep n B0 → T.Nodup → (∀ x ∈ T, x < 3 ^ n) →
      (∀ x ∈ T, x ≠ p0 ∨ 0 < B0.length) →
      ∃ (Bext : List Nat) (rem : List Nat),
        let B := B0 ++ Bext
        let d0 := B0.length
        let e := Bext.length
        F3Indep n B ∧
        isStrictSorted rem ∧
        (∀ c ∈ rem, c < 3 ^ (d0 + e)) ∧
        (∀ c ∈ rem, c ∉ pow3Range d0 e) ∧
        (d0 = 0 → ∀ c ∈ rem, c ≠ 0) ∧
        e + rem.length = T.length ∧
        (∀ z, z ∈ T ↔ z ∈ (pow3Range d0 e ++ rem).map (f3AffMap n p0 B)) := by
  intro T
  induction T with
  | nil =>
    intro B0 hI0 _ _ _
    refine ⟨[], [], (by simpa using hI0), trivial, (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ _ h => nomatch h), (by simp), (fun z => by simp [pow3Range])⟩
  | cons x xs ih =>
    intro B0 hI0 hnd hTlt hne0
    have ⟨hxNotXs, hxsNd⟩ := List.nodup_cons.mp hnd
    have hxlt : x < 3 ^ n := hTlt x (List.Mem.head xs)
    have hxsl : ∀ y ∈ xs, y < 3 ^ n := fun y hy => hTlt y (List.Mem.tail x hy)
    have hxsne0 : ∀ y ∈ xs, y ≠ p0 ∨ 0 < B0.length := fun y hy => hne0 y (List.Mem.tail x hy)
    -- Step 1: Extend `(B0, x)` via `greedy_step`!
    rcases greedy_step hp0 hI0 hxlt with ⟨B', c, hI1, (⟨hBeq0, hc_lt⟩ | ⟨hBeq1, hceq1⟩), hx_eq, _⟩
    · rw [hBeq0] at hx_eq
      -- `x` lies in `aff(p0, B0)` at coordinate `c < 3^{B0.length}`!
      rcases ih B0 hI0 hxsNd hxsl hxsne0 with ⟨Bext, rem, hIB, hremS, hremLt, hremDisj, hremNe0, hlen, hmem⟩
      -- Note: `x ∉ xs`, so `c ∉ pow3Range d0 e` AND `c ∉ rem`!
      have hc_ltB : c < 3 ^ (B0 ++ Bext).length := by
        simp only [List.length_append]; exact Nat.lt_of_lt_of_le hc_lt (pow3_le_mono (by omega : B0.length ≤ B0.length + Bext.length))
      have hx_eqB : f3AffMap n p0 (B0 ++ Bext) c = x := by
        have hlift2 : ∀ (B1 B2 : List Nat) (v : Nat), v < 3 ^ B1.length →
            f3LinComb n (B1 ++ B2) v = f3LinComb n B1 v := by
          intro B1; induction B1 with
          | nil => intro B2 v hv; simp at hv; subst hv; exact f3LinComb_zero n B2
          | cons u us ih1 =>
            intro B2 v hv; simp only [List.cons_append, f3LinComb]
            have hvd : v / 3 < 3 ^ us.length := by simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm] at hv; omega
            rw [ih1 B2 (v / 3) hvd]
        unfold f3AffMap at hx_eq ⊢
        rw [hlift2 B0 Bext c hc_lt]; exact hx_eq
      have hc_not_pow : c ∉ pow3Range B0.length Bext.length := fun hm => by
        have hmx : x ∈ xs := (hmem x).mpr (List.mem_map.mpr ⟨c, List.mem_append_left _ hm, hx_eqB⟩)
        exact hxNotXs hmx
      have hc_not_rem : c ∉ rem := fun hm => by
        have hmx : x ∈ xs := (hmem x).mpr (List.mem_map.mpr ⟨c, List.mem_append_right _ hm, hx_eqB⟩)
        exact hxNotXs hmx
      let rem' := insertOrd c rem
      have hrem'S : isStrictSorted rem' := insertOrd_sorted c rem hremS
      have hrem'Mem : ∀ z, z ∈ rem' ↔ z = c ∨ z ∈ rem := fun z => mem_insertOrd c z rem
      have hrem'Len : rem'.length = rem.length + 1 := by
        have hins_len : ∀ a L, a ∉ L → (insertOrd a L).length = L.length + 1 := by
          intro a L; induction L with
          | nil => intro _; rfl
          | cons b bs ihL =>
            intro hna; unfold insertOrd; split
            · rfl
            · split
              · rename_i he; subst he; exact absurd (List.Mem.head bs) hna
              · simp only [List.length_cons]; rw [ihL (fun hm => hna (List.Mem.tail b hm))]
        exact hins_len c rem hc_not_rem
      refine ⟨Bext, rem', hIB, hrem'S, ?_, ?_, ?_, by simp only [List.length_cons]; omega, ?_⟩
      · intro z hz; rcases (hrem'Mem z).mp hz with rfl | hzr
        · simp only [List.length_append] at hc_ltB; exact hc_ltB
        · exact hremLt z hzr
      · intro z hz; rcases (hrem'Mem z).mp hz with rfl | hzr
        · exact hc_not_pow
        · exact hremDisj z hzr
      · intro hd0 z hz; rcases (hrem'Mem z).mp hz with rfl | hzr
        · intro hc0; subst hc0
          rw [f3AffMap_zero n p0 B0 hp0] at hx_eq
          rcases hne0 x (List.Mem.head xs) with hne | hpos
          · exact hne hx_eq.symm
          · omega
        · exact hremNe0 hd0 z hzr
      · intro z; simp only [List.mem_cons, List.mem_map, List.mem_append, hrem'Mem]
        constructor
        · intro hz; rcases hz with rfl | hzs
          · exact ⟨c, Or.inr (Or.inl rfl), hx_eqB⟩
          · rcases List.mem_map.mp ((hmem z).mp hzs) with ⟨u, hu, rfl⟩
            rcases List.mem_append.mp hu with h1 | h2
            · exact ⟨u, Or.inl h1, rfl⟩
            · exact ⟨u, Or.inr (Or.inr h2), rfl⟩
        · rintro ⟨u, hu, rfl⟩
          rcases hu with h1 | (rfl | h2)
          · exact Or.inr ((hmem _).mpr (List.mem_map.mpr ⟨u, List.mem_append_left _ h1, rfl⟩))
          · exact Or.inl hx_eqB
          · exact Or.inr ((hmem _).mpr (List.mem_map.mpr ⟨u, List.mem_append_right _ h2, rfl⟩))
    · rw [hBeq1, hceq1] at hx_eq; rw [hBeq1] at hI1
      -- `x` extends `B0` to `B1 = B0 ++ [f3Sub n x p0]` at coordinate `3^{B0.length}`!
      let w := f3Sub n x p0
      let B1 := B0 ++ [w]
      have hB1len : B1.length = B0.length + 1 := by simp [B1]
      have hxsne1 : ∀ y ∈ xs, y ≠ p0 ∨ 0 < B1.length := fun _ _ => Or.inr (by omega)
      rcases ih B1 hI1 hxsNd hxsl hxsne1 with ⟨Bext', rem, hIB, hremS, hremLt, hremDisj, _, hlen, hmem⟩
      let Bext := w :: Bext'
      have hBeq : B0 ++ Bext = B1 ++ Bext' := by simp [Bext, B1]
      have hIB' : F3Indep n (B0 ++ Bext) := hBeq ▸ hIB
      -- Show `pow3Range B0.length (1 + Bext'.length) = 3^{B0.length} :: pow3Range (B0.length + 1) Bext'.length`!
      have hpow_cons : ∀ d0 m, pow3Range d0 (m + 1) = 3 ^ d0 :: pow3Range (d0 + 1) m := by
        intro d0 m; induction m with
        | zero => simp [pow3Range]
        | succ m' ihm' =>
          have hadd : d0 + (m' + 1) = d0 + 1 + m' := by omega
          conv => lhs; unfold pow3Range
          rw [ihm', List.cons_append, hadd]; rfl
      have hlen_add : B0.length + Bext.length = B1.length + Bext'.length := by simp [Bext, B1]; omega
      have hx_eqB : f3AffMap n p0 (B0 ++ Bext) (3 ^ B0.length) = x := by
        have hlift2 : ∀ (L1 L2 : List Nat) (v : Nat), v < 3 ^ L1.length →
            f3LinComb n (L1 ++ L2) v = f3LinComb n L1 v := by
          intro L1; induction L1 with
          | nil => intro L2 v hv; simp at hv; subst hv; exact f3LinComb_zero n L2
          | cons u us ih1 =>
            intro L2 v hv; simp only [List.cons_append, f3LinComb]
            have hvd : v / 3 < 3 ^ us.length := by simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm] at hv; omega
            rw [ih1 L2 (v / 3) hvd]
        rw [hBeq]; unfold f3AffMap at hx_eq ⊢
        rw [hlift2 B1 Bext' (3 ^ B0.length) (by rw [hB1len]; exact pow3_mono (by omega : B0.length < B0.length + 1))]
        exact hx_eq
      have hrem_ne_p0 : ∀ c ∈ rem, c ≠ 3 ^ B0.length := fun c hc he => by
        subst he
        have hmx : x ∈ xs := (hmem x).mpr (List.mem_map.mpr ⟨3 ^ B0.length, List.mem_append_right _ hc, by rw [← hBeq]; exact hx_eqB⟩)
        exact hxNotXs hmx
      refine ⟨Bext, rem, hIB', hremS, ?_, ?_, ?_, by simp only [Bext, List.length_cons] at hlen ⊢; omega, ?_⟩
      · intro c hc; rw [hlen_add]; exact hremLt c hc
      · intro c hc hm
        have hpc : pow3Range B0.length Bext.length = 3 ^ B0.length :: pow3Range (B0.length + 1) Bext'.length :=
          hpow_cons B0.length Bext'.length
        rw [hpc] at hm
        cases hm with
        | head => exact hrem_ne_p0 (3 ^ B0.length) hc rfl
        | tail _ hm' => exact hremDisj c hc (hB1len ▸ hm')
      · intro hd0 c hc hc0; subst hc0
        have h0in : p0 ∈ xs := (hmem p0).mpr (List.mem_map.mpr ⟨0, List.mem_append_right _ hc, f3AffMap_zero n p0 (B1 ++ Bext') hp0⟩)
        rcases hne0 p0 (List.Mem.tail x h0in) with hne | hpos
        · exact hne rfl
        · omega
      · intro z
        have hpc : pow3Range B0.length Bext.length = 3 ^ B0.length :: pow3Range (B0.length + 1) Bext'.length :=
          hpow_cons B0.length Bext'.length
        rw [hpc, List.cons_append, List.map_cons, hx_eqB]
        simp only [List.mem_cons]
        have hmem' : z ∈ xs ↔ z ∈ (pow3Range (B0.length + 1) Bext'.length ++ rem).map (f3AffMap n p0 (B0 ++ Bext)) := by
          rw [hBeq, ← hB1len]; exact hmem z
        rw [hmem']

/-- **MASTER CONSTRUCTIVE PRIMAL THEOREM (`[propext, Quot.sound]`, ZERO `Classical.choice`!)**:
    If `checkPrimalBoole ... r maxDim = true` and `checkPrimalLine ... r maxDim = true`, then
    for EVERY `n` with `min (r + 1) n ≤ maxDim` (in particular ANY `n` if `r + 1 ≤ maxDim`, or
    `n ≤ maxDim` for fixed-dimension transitions!), `yPrimal d0 d1 d2 d3 d4c d4s n` is feasible for
    `FeasibleSA_F3 r n d0` with objective `3^n * d1`! -/
private theorem certified_sa_primal (d0 d1 d2 d3 d4c d4s : Int) (r maxDimB maxDimL : Nat)
    (hd0 : 0 < d0)
    (hBchk : checkPrimalBoole d0 d1 d2 d3 d4c d4s r maxDimB = true)
    (hLchk : checkPrimalLine d0 d1 d2 d3 d4c d4s r maxDimL = true)
    (n : Nat) (hdimB : min r n ≤ maxDimB) (hdimL : min (r + 1) n ≤ maxDimL) :
    FeasibleSA_F3 r n d0 (yPrimal d0 d1 d2 d3 d4c d4s n) ∧
    sumY1 n (yPrimal d0 d1 d2 d3 d4c d4s n) = ((3 ^ n : Nat) : Int) * d1 := by
  let y := yPrimal d0 d1 d2 d3 d4c d4s n
  have hyExt : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → y U = y V := fun _ _ h => yPrimal_ext d0 d1 d2 d3 d4c d4s n h
  refine ⟨⟨hd0, rfl, hyExt, ?_, ?_⟩, yPrimal_sumY1 d0 d1 d2 d3 d4c d4s n⟩
  · -- Part 1: `booleLift y I J ≥ 0` for all `I, J ⊆ [0, 3^n)` with `|I| + |J| ≤ r + 1`!
    intro I J hIlt hJlt hlen
    let I' := canonSet I; let J' := canonSet J
    have hI'lt : ∀ x ∈ I', x < 3 ^ n := fun x hx => hIlt x ((mem_canonSet x I).mp hx)
    have hJ'lt : ∀ x ∈ J', x < 3 ^ n := fun x hx => hJlt x ((mem_canonSet x J).mp hx)
    have hI'J'len : I'.length + J'.length ≤ r + 1 :=
      Nat.le_trans (Nat.add_le_add (canonSet_length_le I) (canonSet_length_le J)) hlen
    rw [booleLift_ext_I hyExt (fun z => (mem_canonSet z I).symm) J,
        booleLift_ext_J hyExt I' (fun z => (mem_canonSet z J).symm)]
    -- If `I' ∩ J' ≠ ∅`, `booleLift = 0 ≥ 0`!
    if hov : I'.any (fun x => J'.elem x) = true then
      rcases List.any_eq_true.mp hov with ⟨x, hxI', hxJ'⟩
      rw [booleLift_mem_eq_zero hyExt hxI' (elem_iff_mem_nat.mp hxJ')]; decide
    else
      have hdisj : ∀ x, x ∈ I' → x ∉ J' := fun x hxI' hxJ' => by
        have : I'.any (fun z => J'.elem z) = true := List.any_eq_true.mpr ⟨x, hxI', elem_iff_mem_nat.mpr hxJ'⟩
        rw [this] at hov; exact hov rfl
      let U := I' ++ J'
      have hUnd : U.Nodup := List.nodup_append.mpr ⟨canonSet_nodup I, canonSet_nodup J,
        fun x hx y hy heq => hdisj x hx (heq ▸ hy)⟩
      have hUlt : ∀ x ∈ U, x < 3 ^ n := fun x hx => by
        rcases List.mem_append.mp hx with h | h; exact hI'lt x h; exact hJ'lt x h
      have hUlen : U.length ≤ r + 1 := by simp only [U, List.length_append]; exact hI'J'len
      match hUeq : U with
      | [] =>
        have hI0 : I' = [] := by cases h : I' with | nil => rfl | cons _ _ => simp [U, h] at hUeq
        have hJ0 : J' = [] := by cases h : J' with | nil => rfl | cons _ _ => simp [U, hI0, h] at hUeq
        change 0 ≤ booleLift y I' J'
        rw [hI0, hJ0]; unfold booleLift; exact Int.le_of_lt hd0
      | p0 :: rest =>
        have hp0 : p0 < 3 ^ n := hUlt p0 (List.Mem.head rest)
        have ⟨hp0NotRest, hrestNd⟩ := List.nodup_cons.mp hUnd
        have hrestLt : ∀ x ∈ rest, x < 3 ^ n := fun x hx => hUlt x (List.Mem.tail p0 hx)
        have hrestNe0 : ∀ x ∈ rest, x ≠ p0 ∨ 0 < ([] : List Nat).length := fun x hx =>
          Or.inl (fun he => hp0NotRest (he ▸ hx))
        rcases greedy_basis_sorted hp0 rest [] (f3Indep_nil n) hrestNd hrestLt hrestNe0 with
          ⟨B, rem, hIB, hremS, hremLt, hremDisj, hremNe0, hremLen, hremMem⟩
        simp only [List.nil_append, List.length_nil, Nat.zero_add] at hIB hremLt hremDisj hremNe0 hremMem
        let e := B.length
        let bpts := pow3Range 0 e
        let S0 := 0 :: (bpts ++ rem)
        have hrestLen_le : rest.length ≤ r := by
          simp only [List.length_cons] at hUlen; omega
        have he_le_m : e ≤ rest.length := by omega
        have he_le_n : e ≤ n := f3Indep_length_le hIB
        have he_le_max : e ≤ maxDimB := by omega
        -- Extract `mobiusNonneg` check for `(rest.length + 1, e, rem)` from `hBchk`!
        unfold checkPrimalBoole at hBchk
        simp only [Bool.and_eq_true] at hBchk
        have hchk_m := checkAllNat_spec hBchk.2 rest.length (by omega)
        have hchk_e := checkAllNat_spec hchk_m e (by omega)
        let pool := (List.range (3 ^ e)).filter (fun x => x != 0 && !(bpts.elem x))
        have hpoolS : isStrictSorted pool := isStrictSorted_filter _ (isStrictSorted_range (3 ^ e))
        have hrem_in_pool : ∀ z ∈ rem, z ∈ pool := fun z hz => by
          refine List.mem_filter.mpr ⟨List.mem_range.mpr (hremLt z hz), ?_⟩
          have hz0 : z ≠ 0 := hremNe0 trivial z hz
          have hzB : bpts.elem z = false := by
            cases hb : bpts.elem z with
            | false => rfl
            | true => exact absurd (elem_iff_mem_nat.mp hb) (hremDisj z hz)
          rw [bne, beq_false_of_ne hz0, hzB]; rfl
        have hmobFast : mobiusNonneg S0.length (evalSubsets (yPrimalFast d0 d1 d2 d3 d4c d4s e) S0) = true := by
          have h := checkAllCombs_spec _ pool (rest.length + 1 - 1 - e) [] hpoolS hchk_e rem (by omega) hremS hrem_in_pool
          simpa [S0, bpts] using h
        have hS0nd : S0.Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨pow3Range_nodup 0 e, nodup_of_isStrictSorted hremS,
            fun x hx y hy heq => hremDisj y hy (heq ▸ hx)⟩⟩
          rcases List.mem_append.mp hm with h1 | h2
          · have hgt : ∀ z ∈ pow3Range 0 e, 0 < z := by
              clear hmobFast hchk_e hchk_m hremDisj hrem_in_pool
              induction e with
              | zero => intro _ h; cases h
              | succ e' ihe =>
                intro z hz; simp only [pow3Range, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with h | rfl; exact ihe z h; exact pow3_pos _
            have := hgt 0 h1; omega
          · exact hremNe0 trivial 0 h2 rfl
        have hS0lt : ∀ z ∈ S0, z < 3 ^ e := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact pow3_pos e
          · rcases List.mem_append.mp hz' with h1 | h2
            · simpa using pow3Range_lt 0 e z h1
            · exact hremLt z h2
        -- Bridge `evalSubsets (yPrimalFast ... e) S0 = evalSubsets (yPrimal ... e) S0`!
        have hevEq : evalSubsets (yPrimalFast d0 d1 d2 d3 d4c d4s e) S0 = evalSubsets (yPrimal d0 d1 d2 d3 d4c d4s e) S0 := by
          refine evalSubsets_congr S0 (fun W hWnd hWS => ?_) hS0nd
          rw [yPrimal_eq_spec_of_nodup d0 d1 d2 d3 d4c d4s e hWnd,
              yPrimalFast_eq_spec d0 d1 d2 d3 d4c d4s e (fun z hz => hS0lt z (hWS z hz)) hWnd]
        rw [hevEq] at hmobFast
        -- Partition `S0` into `I0 = S0.filter (fun c => I'.elem (Φ c))` and `J0 = S0.filter (fun c => J'.elem (Φ c))`!
        let Φ := f3AffMap n p0 B
        have hS0memU : ∀ z, z ∈ U ↔ z ∈ S0.map Φ := fun z => by
          rw [hUeq]; dsimp only [S0, Φ]
          simp only [List.map_cons, f3AffMap_zero n p0 B hp0, List.mem_cons]
          exact ⟨fun h => h.elim Or.inl (fun hr => Or.inr ((hremMem z).mp hr)),
                 fun h => h.elim Or.inl (fun hr => Or.inr ((hremMem z).mpr hr))⟩
        let I0 := S0.filter (fun c => I'.elem (Φ c))
        let J0 := S0.filter (fun c => J'.elem (Φ c))
        have hI0eq : ∀ z, z ∈ I' ↔ z ∈ I0.map Φ := fun z => by
          constructor
          · intro hz
            have hzU : z ∈ U := List.mem_append_left J' hz
            rcases List.mem_map.mp ((hS0memU z).mp hzU) with ⟨c, hcS, rfl⟩
            exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcS, elem_iff_mem_nat.mpr hz⟩, rfl⟩
          · intro hz; rcases List.mem_map.mp hz with ⟨c, hcI, rfl⟩
            exact elem_iff_mem_nat.mp (List.mem_filter.mp hcI).2
        have hJ0eq : ∀ z, z ∈ J' ↔ z ∈ J0.map Φ := fun z => by
          constructor
          · intro hz
            have hzU : z ∈ U := List.mem_append_right I' hz
            rcases List.mem_map.mp ((hS0memU z).mp hzU) with ⟨c, hcS, rfl⟩
            exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcS, elem_iff_mem_nat.mpr hz⟩, rfl⟩
          · intro hz; rcases List.mem_map.mp hz with ⟨c, hcJ, rfl⟩
            exact elem_iff_mem_nat.mp (List.mem_filter.mp hcJ).2
        rw [booleLift_ext_I hyExt hI0eq J', booleLift_ext_J hyExt (I0.map Φ) hJ0eq,
            booleLift_map (fun W hW => yPrimal_pullback d0 d1 d2 d3 d4c d4s hp0 hIB W hW)
              (fun c hc => hS0lt c (List.mem_filter.mp hc).1)
              (fun c hc => hS0lt c (List.mem_filter.mp hc).1)]
        refine mobiusNonneg_spec (fun _ _ h => yPrimal_ext d0 d1 d2 d3 d4c d4s e h) S0 hS0nd hmobFast I0 J0 ?_ ?_ ?_ ?_
        · intro c hcS
          have hΦU : Φ c ∈ U := (hS0memU (Φ c)).mpr (List.mem_map.mpr ⟨c, hcS, rfl⟩)
          rcases List.mem_append.mp hΦU with hI | hJ
          · exact Or.inl (List.mem_filter.mpr ⟨hcS, elem_iff_mem_nat.mpr hI⟩)
          · exact Or.inr (List.mem_filter.mpr ⟨hcS, elem_iff_mem_nat.mpr hJ⟩)
        · intro c hc; exact (List.mem_filter.mp hc).1
        · intro c hc; exact (List.mem_filter.mp hc).1
        · intro c hcI hcJ
          exact hdisj (Φ c) (elem_iff_mem_nat.mp (List.mem_filter.mp hcI).2) (elem_iff_mem_nat.mp (List.mem_filter.mp hcJ).2)
  · -- Part 2: `lineLift n y a b I J ≥ 0` for all distinct `a, b < 3^n` and `|I| + |J| ≤ r`!
    intro a b ha hb hab I J hIlt hJlt hlen
    let I' := canonSet I; let J' := canonSet J
    have hI'lt : ∀ x ∈ I', x < 3 ^ n := fun x hx => hIlt x ((mem_canonSet x I).mp hx)
    have hJ'lt : ∀ x ∈ J', x < 3 ^ n := fun x hx => hJlt x ((mem_canonSet x J).mp hx)
    have hI'J'len : I'.length + J'.length ≤ r :=
      Nat.le_trans (Nat.add_le_add (canonSet_length_le I) (canonSet_length_le J)) hlen
    rw [lineLift_eq_booleLift hyExt n a b I J]
    let gLine (U : List Nat) : Int := 2 * y U - y (a :: U) - y (b :: U) - y (f3Third n a b :: U)
    have hgExt : ∀ U V, (∀ z, z ∈ U ↔ z ∈ V) → gLine U = gLine V := fun U V h => by
      dsimp only [gLine]
      rw [hyExt U V h,
          hyExt (a :: U) (a :: V) (fun z => by simp only [List.mem_cons, h]),
          hyExt (b :: U) (b :: V) (fun z => by simp only [List.mem_cons, h]),
          hyExt (f3Third n a b :: U) (f3Third n a b :: V) (fun z => by simp only [List.mem_cons, h])]
    rw [booleLift_ext_I hgExt (fun z => (mem_canonSet z I).symm) J,
        booleLift_ext_J hgExt I' (fun z => (mem_canonSet z J).symm)]
    if hov : I'.any (fun x => J'.elem x) = true then
      rcases List.any_eq_true.mp hov with ⟨x, hxI', hxJ'⟩
      rw [booleLift_mem_eq_zero hgExt hxI' (elem_iff_mem_nat.mp hxJ')]; decide
    else
      have hdisj : ∀ x, x ∈ I' → x ∉ J' := fun x hxI' hxJ' => by
        have : I'.any (fun z => J'.elem z) = true := List.any_eq_true.mpr ⟨x, hxI', elem_iff_mem_nat.mpr hxJ'⟩
        rw [this] at hov; exact hov rfl
      let U := I' ++ J'
      have hUnd : U.Nodup := List.nodup_append.mpr ⟨canonSet_nodup I, canonSet_nodup J,
        fun x hx y hy heq => hdisj x hx (heq ▸ hy)⟩
      have hUlt : ∀ x ∈ U, x < 3 ^ n := fun x hx => by
        rcases List.mem_append.mp hx with h | h; exact hI'lt x h; exact hJ'lt x h
      have hUlen : U.length ≤ r := by simp only [U, List.length_append]; exact hI'J'len
      -- Initial 1-basis `B0 = [f3Sub n b a]` with origin `a`!
      have hba_ne : f3Sub n b a ≠ 0 := fun h => hab ((f3Sub_eq_zero_iff hb ha).mp h).symm
      have hI0 : F3Indep n [f3Sub n b a] := f3Indep_extend (f3Indep_nil n) (f3Sub_lt n b a) (fun c hc => by
        simp at hc; subst hc; simp only [f3LinComb]; exact hba_ne.symm)
      rcases greedy_basis_sorted ha U [f3Sub n b a] hI0 hUnd hUlt (fun _ _ => Or.inr (by simp)) with
        ⟨Bext, rem, hIB, hremS, hremLt, hremDisj, _, hremLen, hremMem⟩
      let B := [f3Sub n b a] ++ Bext
      let e := Bext.length
      let d := 1 + e
      have hBlen : B.length = d := by simp [B, d, e]; omega
      have hd_le_n : d ≤ n := hBlen ▸ f3Indep_length_le hIB
      have he_le_U : e ≤ U.length := by omega
      have he_le_max : e ≤ maxDimL - 1 := by omega
      -- Extract `mobiusNonneg` check for `(U.length, e, rem)` from `hLchk`!
      unfold checkPrimalLine at hLchk
      have hchk_m := checkAllNat_spec hLchk U.length (by omega)
      have hchk_e := checkAllNat_spec hchk_m e (by omega)
      let bpts := pow3Range 1 e
      let pool := (List.range (3 ^ d)).filter (fun x => !(bpts.elem x))
      have hpoolS : isStrictSorted pool := isStrictSorted_filter _ (isStrictSorted_range (3 ^ d))
      have hrem_in_pool : ∀ z ∈ rem, z ∈ pool := fun z hz => by
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (hremLt z hz), ?_⟩
        cases hb' : bpts.elem z with
        | false => rfl
        | true => exact absurd (elem_iff_mem_nat.mp hb') (hremDisj z hz)
      let S0 := bpts ++ rem
      let gFast (W : List Nat) : Int :=
        2 * yPrimalFast d0 d1 d2 d3 d4c d4s d W
        - yPrimalFast d0 d1 d2 d3 d4c d4s d (consNodup 0 W)
        - yPrimalFast d0 d1 d2 d3 d4c d4s d (consNodup 1 W)
        - yPrimalFast d0 d1 d2 d3 d4c d4s d (consNodup 2 W)
      have hmobFast : mobiusNonneg S0.length (evalSubsets gFast S0) = true := by
        have h := checkAllCombs_spec _ pool (U.length - e) [] hpoolS hchk_e rem (by omega) hremS hrem_in_pool
        simpa [S0, bpts, gFast, d] using h
      have hS0nd : S0.Nodup :=
        List.nodup_append.mpr ⟨pow3Range_nodup 1 e, nodup_of_isStrictSorted hremS,
          fun x hx y hy heq => hremDisj y hy (heq ▸ hx)⟩
      have hS0lt : ∀ z ∈ S0, z < 3 ^ d := fun z hz => by
        rcases List.mem_append.mp hz with h1 | h2
        · exact pow3Range_lt 1 e z h1
        · exact hremLt z h2
      let yd := yPrimal d0 d1 d2 d3 d4c d4s d
      let gLineD (W : List Nat) : Int := 2 * yd W - yd (0 :: W) - yd (1 :: W) - yd (2 :: W)
      have hgLineD_ext : ∀ W1 W2, (∀ z, z ∈ W1 ↔ z ∈ W2) → gLineD W1 = gLineD W2 := fun W1 W2 h => by
        dsimp only [gLineD, yd]
        have hc : ∀ c : Nat, ∀ z, z ∈ c :: W1 ↔ z ∈ c :: W2 := fun c z => by
          simp only [List.mem_cons]
          exact ⟨fun m => m.elim Or.inl (fun t => Or.inr ((h z).mp t)),
                 fun m => m.elim Or.inl (fun t => Or.inr ((h z).mpr t))⟩
        rw [yPrimal_ext d0 d1 d2 d3 d4c d4s d h,
            yPrimal_ext d0 d1 d2 d3 d4c d4s d (hc 0),
            yPrimal_ext d0 d1 d2 d3 d4c d4s d (hc 1),
            yPrimal_ext d0 d1 d2 d3 d4c d4s d (hc 2)]
      have hevEq : evalSubsets gFast S0 = evalSubsets gLineD S0 := by
        refine evalSubsets_congr S0 (fun W hWnd hWS => ?_) hS0nd
        have hWlt : ∀ z ∈ W, z < 3 ^ d := fun z hz => hS0lt z (hWS z hz)
        have h0lt : 0 < 3 ^ d := pow3_pos d
        have h1lt : 1 < 3 ^ d := pow3_mono (by omega : 0 < d)
        have h2lt : 2 < 3 ^ d := by have : 3 ^ 1 ≤ 3 ^ d := pow3_le_mono (by omega : 1 ≤ d); omega
        have hcn : ∀ c, c < 3 ^ d → yPrimalFast d0 d1 d2 d3 d4c d4s d (consNodup c W) = yd (c :: W) := fun c hc => by
          rw [yPrimalFast_eq_spec d0 d1 d2 d3 d4c d4s d (fun z hz => by
            cases (consNodup_mem z).mp hz with | head => exact hc | tail _ hw => exact hWlt z hw) (consNodup_nodup hWnd),
            ← yPrimal_eq_spec_of_nodup d0 d1 d2 d3 d4c d4s d (consNodup_nodup hWnd)]
          exact yPrimal_ext d0 d1 d2 d3 d4c d4s d (consNodup_mem)
        dsimp only [gFast, gLineD]
        rw [yPrimalFast_eq_spec d0 d1 d2 d3 d4c d4s d hWlt hWnd,
            ← yPrimal_eq_spec_of_nodup d0 d1 d2 d3 d4c d4s d hWnd,
            hcn 0 h0lt, hcn 1 h1lt, hcn 2 h2lt]
      rw [hevEq] at hmobFast
      -- Check `Φ 0 = a`, `Φ 1 = b`, `Φ 2 = f3Third n a b`!
      let Φ := f3AffMap n a B
      have hΦ0 : Φ 0 = a := f3AffMap_zero n a B ha
      have hΦ1 : Φ 1 = b := by
        dsimp only [Φ]; unfold f3AffMap
        change f3Add n a (f3LinComb n (f3Sub n b a :: Bext) 1) = b
        unfold f3LinComb
        change f3Add n a (f3Add n (f3Sub n b a) (f3LinComb n Bext 0)) = b
        rw [f3LinComb_zero, f3Add_zero n _ (f3Sub_lt n b a)]
        unfold f3Sub; rw [f3Add_comm n b (f3Neg n a), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n b hb]
      have hΦ2 : Φ 2 = f3Third n a b := by
        have hth : f3Third n (Φ 0) (Φ 1) = Φ (f3Third B.length 0 1) := f3AffMap_third n a B ha hIB.1 0 1
        have ht01 : f3Third B.length 0 1 = 2 := by
          rw [hBlen]; exact f3Third_0_1 d (by omega)
        rw [hΦ0, hΦ1, ht01] at hth; exact hth.symm
      -- Pull back `booleLift gLine` along `Φ`!
      have hgPull : ∀ W : List Nat, (∀ z ∈ W, z < 3 ^ d) → gLine (W.map Φ) = gLineD W := fun W hW => by
        have hW' : ∀ z ∈ W, z < 3 ^ B.length := by rw [hBlen]; exact hW
        have h0lt : 0 < 3 ^ B.length := pow3_pos B.length
        have h1lt : 1 < 3 ^ B.length := pow3_mono (by omega : 0 < B.length)
        have h2lt : 2 < 3 ^ B.length := by have : 3 ^ 1 ≤ 3 ^ B.length := pow3_le_mono (by omega : 1 ≤ B.length); omega
        dsimp only [gLine, gLineD, y, yd]
        rw [← hΦ2, ← hΦ0, ← hΦ1,
            show Φ 0 :: W.map Φ = (0 :: W).map Φ from rfl,
            show Φ 1 :: W.map Φ = (1 :: W).map Φ from rfl,
            show Φ 2 :: W.map Φ = (2 :: W).map Φ from rfl,
            yPrimal_pullback d0 d1 d2 d3 d4c d4s ha hIB W hW',
            yPrimal_pullback d0 d1 d2 d3 d4c d4s ha hIB (0 :: W) (fun z hz => by cases hz with | head => exact h0lt | tail _ h => exact hW' z h),
            yPrimal_pullback d0 d1 d2 d3 d4c d4s ha hIB (1 :: W) (fun z hz => by cases hz with | head => exact h1lt | tail _ h => exact hW' z h),
            yPrimal_pullback d0 d1 d2 d3 d4c d4s ha hIB (2 :: W) (fun z hz => by cases hz with | head => exact h2lt | tail _ h => exact hW' z h),
            hBlen]
      let I0 := S0.filter (fun c => I'.elem (Φ c))
      let J0 := S0.filter (fun c => J'.elem (Φ c))
      have hI0eq : ∀ z, z ∈ I' ↔ z ∈ I0.map Φ := fun z => by
        constructor
        · intro hz
          rcases List.mem_map.mp ((hremMem z).mp (List.mem_append_left J' hz)) with ⟨c, hcS, rfl⟩
          exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcS, elem_iff_mem_nat.mpr hz⟩, rfl⟩
        · intro hz; rcases List.mem_map.mp hz with ⟨c, hcI, rfl⟩
          exact elem_iff_mem_nat.mp (List.mem_filter.mp hcI).2
      have hJ0eq : ∀ z, z ∈ J' ↔ z ∈ J0.map Φ := fun z => by
        constructor
        · intro hz
          rcases List.mem_map.mp ((hremMem z).mp (List.mem_append_right I' hz)) with ⟨c, hcS, rfl⟩
          exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcS, elem_iff_mem_nat.mpr hz⟩, rfl⟩
        · intro hz; rcases List.mem_map.mp hz with ⟨c, hcJ, rfl⟩
          exact elem_iff_mem_nat.mp (List.mem_filter.mp hcJ).2
      rw [booleLift_ext_I hgExt hI0eq J', booleLift_ext_J hgExt (I0.map Φ) hJ0eq,
          booleLift_map hgPull
            (fun c hc => hS0lt c (List.mem_filter.mp hc).1)
            (fun c hc => hS0lt c (List.mem_filter.mp hc).1)]
      refine mobiusNonneg_spec hgLineD_ext S0 hS0nd hmobFast I0 J0 ?_ ?_ ?_ ?_
      · intro c hcS
        have hΦU : Φ c ∈ U := (hremMem (Φ c)).mpr (List.mem_map.mpr ⟨c, hcS, rfl⟩)
        rcases List.mem_append.mp hΦU with hI | hJ
        · exact Or.inl (List.mem_filter.mpr ⟨hcS, elem_iff_mem_nat.mpr hI⟩)
        · exact Or.inr (List.mem_filter.mpr ⟨hcS, elem_iff_mem_nat.mpr hJ⟩)
      · intro c hc; exact (List.mem_filter.mp hc).1
      · intro c hc; exact (List.mem_filter.mp hc).1
      · intro c hcI hcJ
        exact hdisj (Φ c) (elem_iff_mem_nat.mp (List.mem_filter.mp hcI).2) (elem_iff_mem_nat.mp (List.mem_filter.mp hcJ).2)

/-! ### All Six Certified Primal Feasibility Checks (`by decide`) -/

private theorem chk_SA1_primalB     : checkPrimalBoole 7 4 2 0 0 0 1 1 = true := by decide
private theorem chk_SA1_primalL     : checkPrimalLine  7 4 2 0 0 0 1 2 = true := by decide
private theorem chk_SA2_primalB     : checkPrimalBoole 15 8 4 2 0 0 2 2 = true := by decide
private theorem chk_SA2_primalL     : checkPrimalLine  15 8 4 2 0 0 2 3 = true := by decide
private theorem chk_SA3_n2_primalB  : checkPrimalBoole 51 24 10 4 2 2 3 2 = true := by decide
private theorem chk_SA3_n2_primalL  : checkPrimalLine  51 24 10 4 2 2 3 2 = true := by decide
private theorem chk_SA3_ge3_primalB : checkPrimalBoole 26 12 5 2 1 1 3 3 = true := by decide
private theorem chk_SA3_ge3_primalL : checkPrimalLine  26 12 5 2 1 1 3 4 = true := by decide
private theorem chk_SA4_n3_primalB  : checkPrimalBoole 230 96 36 12 4 3 4 3 = true := by decide
private theorem chk_SA4_n3_primalL  : checkPrimalLine  230 96 36 12 4 3 4 3 = true := by decide
private theorem chk_SA4_ge4_primalB : checkPrimalBoole 231 96 36 12 4 3 4 4 = true := by decide
private theorem chk_SA4_ge4_primalL : checkPrimalLine  231 96 36 12 4 3 4 5 = true := by decide

/-! ## Section 6. Headline Theorems (ALL Strictly Constructive `[propext, Quot.sound]`, ZERO `Classical.choice`!) -/

/-- **THEOREM 2.1 (EXACT ROUND-1 CAP-SET SHERALI–ADAMS `SA_1(H_3(F_3^n)) / 3^n = 4 / 7`, `∀ n ≥ 2`)**. -/
theorem sa1_capset_exact (n : Nat) (hn : 2 ≤ n) :
    (∃ y, FeasibleSA_F3 1 n 7 y ∧ sumY1 n y = ((3 ^ n : Nat) : Int) * 4) ∧
    (∀ (D : Int) (y : List Nat → Int), FeasibleSA_F3 1 n D y → 7 * sumY1 n y ≤ 4 * ((3 ^ n : Nat) : Int) * D) :=
  ⟨⟨yPrimal 7 4 2 0 0 0 n, certified_sa_primal 7 4 2 0 0 0 1 1 2 (by decide) chk_SA1_primalB chk_SA1_primalL n (by omega) (by omega)⟩,
   certified_sa_dual_upper 1 2 4 7 terms_SA1 maps_SA1 chk_SA1_dual n hn⟩

/-- **THEOREM 2.2 (EXACT ROUND-2 CAP-SET SHERALI–ADAMS `SA_2(H_3(F_3^n)) / 3^n = 8 / 15`, `∀ n ≥ 2`)**. -/
theorem sa2_capset_exact (n : Nat) (hn : 2 ≤ n) :
    (∃ y, FeasibleSA_F3 2 n 15 y ∧ sumY1 n y = ((3 ^ n : Nat) : Int) * 8) ∧
    (∀ (D : Int) (y : List Nat → Int), FeasibleSA_F3 2 n D y → 15 * sumY1 n y ≤ 8 * ((3 ^ n : Nat) : Int) * D) :=
  ⟨⟨yPrimal 15 8 4 2 0 0 n, certified_sa_primal 15 8 4 2 0 0 2 2 3 (by decide) chk_SA2_primalB chk_SA2_primalL n (by omega) (by omega)⟩,
   certified_sa_dual_upper 2 2 8 15 terms_SA2 maps_SA2 chk_SA2_dual n hn⟩

/-- **STRICT SEPARATION FROM INTEGER `H_3(N)`**: `SA_2(H_3(F_3^n))/3^n = 8/15 > 6/13 = lim SA_2(H_3(N))/N`! -/
theorem sa2_capset_strictly_exceeds_integer : (6 : Int) * 15 < 8 * 13 := by decide

/-- **THEOREM 2.3a (EXACT ROUND-3 AT `n = 2`: `SA_3(H_3(F_3^2)) / 9 = 8 / 17`)**:
    On `F_3^2` (no 4-simplex exists), `SA_3` strictly exceeds the higher-dimensional value `6/13`! -/
theorem sa3_capset_n2_exact :
    (∃ y, FeasibleSA_F3 3 2 51 y ∧ sumY1 2 y = 9 * 24) ∧
    (∀ (D : Int) (y : List Nat → Int), FeasibleSA_F3 3 2 D y → 17 * sumY1 2 y ≤ 8 * 9 * D) := by
  refine ⟨⟨yPrimal 51 24 10 4 2 2 2, ?_⟩, ?_⟩
  · simpa using certified_sa_primal 51 24 10 4 2 2 3 2 2 (by decide) chk_SA3_n2_primalB chk_SA3_n2_primalL 2 (by decide) (by decide)
  · simpa using certified_sa_dual_upper 3 2 8 17 terms_SA3_n2 maps_SA3_n2 chk_SA3_n2_dual 2 (by decide)

/-- **THEOREM 2.3b (EXACT ROUND-3 FOR ALL `n ≥ 3`: `SA_3(H_3(F_3^n)) / 3^n = 6 / 13`)**:
    As soon as `n ≥ 3` (first 4-simplex appears!), `SA_3` drops sharply from `8/17` to `6/13`! -/
theorem sa3_capset_ge3_exact (n : Nat) (hn : 3 ≤ n) :
    (∃ y, FeasibleSA_F3 3 n 26 y ∧ sumY1 n y = ((3 ^ n : Nat) : Int) * 12) ∧
    (∀ (D : Int) (y : List Nat → Int), FeasibleSA_F3 3 n D y → 13 * sumY1 n y ≤ 6 * ((3 ^ n : Nat) : Int) * D) :=
  ⟨⟨yPrimal 26 12 5 2 1 1 n, certified_sa_primal 26 12 5 2 1 1 3 3 4 (by decide) chk_SA3_ge3_primalB chk_SA3_ge3_primalL n (by omega) (by omega)⟩,
   certified_sa_dual_upper 3 3 6 13 terms_SA3_ge3 maps_SA3_ge3 chk_SA3_ge3_dual n hn⟩

/-- **4-SIMPLEX DIMENSION-JUMP PHASE TRANSITION**: `6 / 13 < 8 / 17` (`102 < 104`). -/
theorem sa3_capset_phase_jump : (6 : Int) * 17 < 8 * 13 := by decide

/-- **THEOREM 2.4a (EXACT ROUND-4 AT `n = 3`: `SA_4(H_3(F_3^3)) / 27 = 48 / 115`)**:
    On `F_3^3` (no 5-simplex exists), `SA_4` strictly exceeds the higher-dimensional value `32/77`! -/
theorem sa4_capset_n3_exact :
    (∃ y, FeasibleSA_F3 4 3 230 y ∧ sumY1 3 y = 27 * 96) ∧
    (∀ (D : Int) (y : List Nat → Int), FeasibleSA_F3 4 3 D y → 115 * sumY1 3 y ≤ 48 * 27 * D) := by
  refine ⟨⟨yPrimal 230 96 36 12 4 3 3, ?_⟩, ?_⟩
  · simpa using certified_sa_primal 230 96 36 12 4 3 4 3 3 (by decide) chk_SA4_n3_primalB chk_SA4_n3_primalL 3 (by decide) (by decide)
  · simpa using certified_sa_dual_upper 4 3 48 115 terms_SA4_n3 maps_SA4_n3 chk_SA4_n3_dual 3 (by decide)

/-- **THEOREM 2.4b (EXACT ROUND-4 FOR ALL `n ≥ 4`: `SA_4(H_3(F_3^n)) / 3^n = 32 / 77`)**:
    As soon as `n ≥ 4` (first 5-simplex appears!), `SA_4` drops sharply from `48/115` to `32/77`! -/
theorem sa4_capset_ge4_exact (n : Nat) (hn : 4 ≤ n) :
    (∃ y, FeasibleSA_F3 4 n 231 y ∧ sumY1 n y = ((3 ^ n : Nat) : Int) * 96) ∧
    (∀ (D : Int) (y : List Nat → Int), FeasibleSA_F3 4 n D y → 77 * sumY1 n y ≤ 32 * ((3 ^ n : Nat) : Int) * D) :=
  ⟨⟨yPrimal 231 96 36 12 4 3 n, certified_sa_primal 231 96 36 12 4 3 4 4 5 (by decide) chk_SA4_ge4_primalB chk_SA4_ge4_primalL n (by omega) (by omega)⟩,
   certified_sa_dual_upper 4 4 32 77 terms_SA4_ge4 maps_SA4_ge4 chk_SA4_ge4_dual n hn⟩

/-- **5-SIMPLEX DIMENSION-JUMP PHASE TRANSITION**: `32 / 77 < 48 / 115` (`3680 < 3696`). -/
theorem sa4_capset_phase_jump : (32 : Int) * 115 < 48 * 77 := by decide

/-- **THEOREM 2.5 (5-TIER STRICT SEPARATION TOWER ON `H_3(F_3^n)`)**:
    `32/77 < 48/115 < 6/13 < 8/17 < 8/15 < 4/7 < 2/3`! -/
theorem capset_sa_5tier_strict_tower :
    (32 : Int) * 115 < 48 * 77 ∧
    (48 : Int) * 13 < 6 * 115 ∧
    (6 : Int) * 17 < 8 * 13 ∧
    (8 : Int) * 15 < 8 * 17 ∧
    (8 : Int) * 7 < 4 * 15 ∧
    (4 : Int) * 3 < 2 * 7 := by decide

/-! ### Concrete Non-Vacuity & Negative Tamper Control -/

/-- Concrete 4-cap `{0, 1, 3, 4}` in `F_3^2` satisfies `FeasibleSA_F3 r 2 1` for EVERY round `r`,
    achieving exact objective `4` (below `SA_3(F_3^2) = 72/17 ≈ 4.235`). -/
theorem nonvacuity_cap4_sa (r : Nat) :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3 || x == 4
    FeasibleSA_F3 r 2 1 (indMu A) ∧ sumY1 2 (indMu A) = 4 := by
  intro A
  have hCap : IsCapSetF3 2 A := by
    have hck : checkAllNat 9 (fun a => checkAllNat 9 (fun b =>
        if a == b || !(A a && A b) then true else !A (f3Third 2 a b))) = true := by decide
    intro a b ha hb hab hAa hAb
    have h := checkAllNat_spec (checkAllNat_spec hck a ha) b hb
    rw [beq_false_of_ne hab, hAa, hAb] at h; simpa using h
  have h := indicator_feasibleSA_F3 r 2 A hCap
  exact ⟨h.1, by rw [h.2]; decide⟩

/-- Negative tamper control: constant `y ≡ 1` violates the affine-line constraint `lineLift 1 y 0 1 [] [] = -1 < 0`! -/
theorem tamper_collinear_not_feasible_sa (r : Nat) : ¬ FeasibleSA_F3 r 1 1 (fun _ => 1) := by
  intro hF
  have hl := hF.2.2.2.2 0 1 (by decide) (by decide) (by decide) [] [] (fun _ h => nomatch h) (fun _ h => nomatch h) (by simp)
  simp [lineLift, booleLift] at hl

end CapSetSATowerExact
