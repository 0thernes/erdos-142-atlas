-- SPDX-License-Identifier: Apache-2.0
import IntervalLaws

/-!
# Behrend digit transfer: from `ℤ^n`-progression-free digit blocks to `r_3(N)` lower bounds

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib Lean 4.35.0. No proof placeholders, no `native_decide`, no new axioms.
Audited axioms: a subset of `[propext, Classical.choice, Quot.sound]` (see
`VerifyBehrendTransferAxioms.lean`).

This module formalizes the *integer-digit half* of the transfer used by Behrend (1946),
by Elsholtz–Hunter–Proske–Sauermann (2024, arXiv:2406.12290, Prop. 2.1) and by
Elsholtz–Roth (2026, arXiv:2611.40206v1, Prop. 6.2, first paragraph), in a fully
discrete, explicit-constant form. All statements are about the atlas's own exact
extremal function `Erdos142Patched.r 3 N` (largest 3-AP-free subset of `[0, N)`).

## Main results
1. `enc_mid_of_eq` (no-carry digit embedding): for digit vectors with entries `< m`
   and base `B = 2m - 1`, `enc x + enc z = 2 * enc y` forces `x_i + z_i = 2 y_i`
   in every coordinate.
2. `digit_transfer`: a duplicate-free family `S` of length-`n` digit vectors with
   entries `< m` and no nontrivial coordinatewise 3-AP (`x + z = 2y ⇒ x = z`)
   maps to a 3-AP-free subset of `[0, (2m-1)^n)`; hence `|S| ≤ r 3 ((2m-1)^n)`.
3. `potential_digit_transfer` (discrete EHPS/Elsholtz–Roth potential lemma without
   wrap-around): if `S` carries a strictly convex integer potential `h ≤ K`, then
   `|S| ≤ (K + 1) * r 3 ((2m-1)^n)`.
4. `behrend_explicit` / `behrend_explicit_N` (Behrend 1946, explicit form):
   `m ^ n ≤ (n * (m-1)^2 + 1) * r 3 N` for every `N ≥ (2m-1)^n`.

## What is NOT in this module
The wrap-around (torus, `x + z ≡ 2y mod 1`) half of the transfer, i.e. the
Green–Wolf random-dilation step of Elsholtz–Roth Prop. 6.2, is proved separately in
finite form in `GreenWolfFiniteTransfer.lean` (with potential windows in
`PotentialWindowTransfer.lean`). The lattice-point count of the reducible-tower floors
is *not* proved; it is the hypothesis shape `GridPotentialFamily` in
`BehrendTransferHypotheses.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BehrendDigitTransfer

open Erdos142Patched

/-! ## Section 1. Little-endian base-`B` encoding and the coordinatewise midpoint relation -/

/-- Little-endian base-`B` value of a digit list. -/
def enc (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => a + B * enc B xs

/-- Coordinatewise `x_i + z_i = 2 y_i` for three digit vectors of equal length. -/
def MidRel : List Nat → List Nat → List Nat → Prop
  | [], [], [] => True
  | a :: xs, b :: ys, c :: zs => a + c = 2 * b ∧ MidRel xs ys zs
  | _, _, _ => False

/-- All digits are `< m`. -/
def DigitsLt (m : Nat) (x : List Nat) : Prop := ∀ a ∈ x, a < m

/-- No nontrivial coordinatewise 3-AP inside a family of digit vectors. -/
def ZAPFree (S : List (List Nat)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, MidRel x y z → x = z

/-- Unique base-`B` splitting of a number into a low digit and a high part. -/
theorem split_unique {B u v s t : Nat} (hu : u < B) (hv : v < B)
    (h : u + B * s = v + B * t) : u = v ∧ s = t := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
  have hmod : (u + B * s) % B = (v + B * t) % B := by rw [h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
    Nat.mod_eq_of_lt hv] at hmod
  have hdiv : (u + B * s) / B = (v + B * t) / B := by rw [h]
  rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hu,
    Nat.div_eq_of_lt hv] at hdiv
  exact ⟨hmod, by omega⟩

/-- **No-carry digit embedding.** With digits `< m` and base `2m - 1`, an integer
    3-AP among the encodings is a coordinatewise 3-AP among the digit vectors. -/
theorem enc_mid_of_eq {m : Nat} (hm : 1 ≤ m) :
    ∀ (y x z : List Nat), x.length = y.length → z.length = y.length →
      DigitsLt m x → DigitsLt m y → DigitsLt m z →
      enc (2 * m - 1) x + enc (2 * m - 1) z = 2 * enc (2 * m - 1) y → MidRel x y z := by
  intro y
  induction y with
  | nil =>
    intro x z hx hz _ _ _ _
    cases x with
    | cons _ _ => simp at hx
    | nil =>
      cases z with
      | cons _ _ => simp at hz
      | nil => exact True.intro
  | cons b ys ih =>
    intro x z hx hz dx dy dz h
    cases x with
    | nil => simp at hx
    | cons a xs =>
      cases z with
      | nil => simp at hz
      | cons c zs =>
        have ha : a < m := dx a (List.mem_cons_self ..)
        have hb : b < m := dy b (List.mem_cons_self ..)
        have hc : c < m := dz c (List.mem_cons_self ..)
        simp only [enc] at h
        have h' : (a + c) + (2 * m - 1) * (enc (2 * m - 1) xs + enc (2 * m - 1) zs) =
            (2 * b) + (2 * m - 1) * (2 * enc (2 * m - 1) ys) := by
          rw [Nat.mul_add, Nat.mul_left_comm (2 * m - 1) 2]
          omega
        obtain ⟨h1, h2⟩ := split_unique (by omega) (by omega) h'
        refine ⟨h1, ih xs zs ?_ ?_ ?_ ?_ ?_ h2⟩
        · simpa using hx
        · simpa using hz
        · exact fun u hu => dx u (List.mem_cons_of_mem a hu)
        · exact fun u hu => dy u (List.mem_cons_of_mem b hu)
        · exact fun u hu => dz u (List.mem_cons_of_mem c hu)

/-- `x + x = 2y` coordinatewise forces `x = y`. -/
theorem midRel_self_eq : ∀ (x y : List Nat), MidRel x y x → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons a xs ih =>
    intro y h
    cases y with
    | nil => exact False.elim h
    | cons b ys =>
      have hab : a = b := by have := h.1; omega
      rw [hab, ih ys h.2]

/-- The encoding is injective on equal-length digit vectors with digits `< m`. -/
theorem enc_inj {m : Nat} (hm : 1 ≤ m) {x y : List Nat} (hl : x.length = y.length)
    (dx : DigitsLt m x) (dy : DigitsLt m y)
    (h : enc (2 * m - 1) x = enc (2 * m - 1) y) : x = y :=
  midRel_self_eq x y (enc_mid_of_eq hm y x x hl hl dx dy dx (by omega))

/-- Encodings of length-`n` digit vectors (digits `< m`) lie in `[0, (2m-1)^n)`. -/
theorem enc_lt {m : Nat} (hm : 1 ≤ m) :
    ∀ x : List Nat, DigitsLt m x → enc (2 * m - 1) x < (2 * m - 1) ^ x.length := by
  intro x
  induction x with
  | nil => intro _; simp [enc]
  | cons a xs ih =>
    intro dx
    have ha : a < m := dx a (List.mem_cons_self ..)
    have hx := ih (fun u hu => dx u (List.mem_cons_of_mem a hu))
    simp only [enc, List.length_cons, Nat.pow_succ]
    have hle : (2 * m - 1) * (enc (2 * m - 1) xs + 1) ≤ (2 * m - 1) * (2 * m - 1) ^ xs.length :=
      Nat.mul_le_mul_left _ hx
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * m - 1) ((2 * m - 1) ^ xs.length)] at hle
    omega

/-! ## Section 2. List helpers (duplicate-freeness) -/

theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; exact List.nodup_nil
  | cons a t ih =>
    intro hl hinj
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y
      (List.mem_cons_of_mem a hy))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    exact hl.1 (this ▸ hb)

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

/-! ## Section 3. The digit transfer theorem -/

/-- **THEOREM (`digit_transfer`).** A duplicate-free family of length-`n` digit
    vectors with digits `< m` (`m ≥ 1`) and no nontrivial coordinatewise 3-AP is
    sent by `enc (2m-1)` onto a 3-AP-free subset of `[0, (2m-1)^n)`. -/
theorem digit_transfer {m n : Nat} (hm : 1 ≤ m) (S : List (List Nat)) (hnd : S.Nodup)
    (hlen : ∀ x ∈ S, x.length = n) (hdig : ∀ x ∈ S, DigitsLt m x) (hfree : ZAPFree S) :
    IntervalAdmissible 3 ((2 * m - 1) ^ n) (S.map (enc (2 * m - 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact nodup_map_of_inj _ S hnd (fun x hx y hy h =>
      enc_inj hm (by rw [hlen x hx, hlen y hy]) (hdig x hx) (hdig y hy) h)
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    have := enc_lt hm x (hdig x hx)
    rwa [hlen x hx] at this
  · intro a d hd hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp h0
    obtain ⟨y, hy, ey⟩ := List.mem_map.mp h1
    obtain ⟨z, hz, ez⟩ := List.mem_map.mp h2
    have hmid : MidRel x y z :=
      enc_mid_of_eq hm y x z (by rw [hlen x hx, hlen y hy]) (by rw [hlen z hz, hlen y hy])
        (hdig x hx) (hdig y hy) (hdig z hz) (by omega)
    have hxz := hfree x hx y hy z hz hmid
    subst hxz
    omega

/-- Cardinality form of `digit_transfer`. -/
theorem digit_transfer_card {m n : Nat} (hm : 1 ≤ m) (S : List (List Nat)) (hnd : S.Nodup)
    (hlen : ∀ x ∈ S, x.length = n) (hdig : ∀ x ∈ S, DigitsLt m x) (hfree : ZAPFree S) :
    S.length ≤ r 3 ((2 * m - 1) ^ n) := by
  have h := interval_length_le_r 3 _ _ (digit_transfer hm S hnd hlen hdig hfree)
  rwa [List.length_map] at h

/-! ## Section 4. Pigeonhole on potential levels -/

theorem sum_map_const {α : Type} (c : Nat) : ∀ (l : List α), (l.map (fun _ => c)).sum = l.length * c := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

theorem sum_range_indicator (a : Nat) : ∀ (n : Nat), a < n →
    ((List.range n).map (fun j => if a = j then 1 else 0)).sum = 1 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases han : a = n
    · subst han
      have hz : ((List.range a).map (fun j => if a = j then 1 else 0)).sum = 0 := by
        have : ∀ (l : List Nat), (∀ j ∈ l, j < a) →
            (l.map (fun j => if a = j then 1 else 0)).sum = 0 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons j t iht =>
            intro hj
            have hj0 := hj j (List.mem_cons_self ..)
            have hne : ¬ a = j := by omega
            rw [List.map_cons, List.sum_cons, iht (fun u hu => hj u (List.mem_cons_of_mem j hu))]
            simp [hne]
        exact this _ (fun j hj => List.mem_range.mp hj)
      simp [hz]
    · have := ih (by omega)
      simp [this, han]

/-- Every element is counted in exactly one level `j ≤ K`. -/
theorem length_eq_sum_levels {α : Type} (h : α → Nat) (K : Nat) :
    ∀ (S : List α), (∀ x ∈ S, h x ≤ K) →
      S.length = ((List.range (K + 1)).map (fun j => (S.filter (fun x => h x == j)).length)).sum := by
  intro S
  induction S with
  | nil => intro _; simp only [List.filter_nil, List.length_nil]; rw [sum_map_const]; simp
  | cons x t ih =>
    intro hS
    have hrec := ih (fun u hu => hS u (List.mem_cons_of_mem x hu))
    have hx : h x < K + 1 := Nat.lt_succ_of_le (hS x (List.mem_cons_self ..))
    have hpt : ∀ j : Nat, ((x :: t).filter (fun u => h u == j)).length =
        (if h x = j then 1 else 0) + (t.filter (fun u => h u == j)).length := by
      intro j
      by_cases hj : h x = j
      · simp [hj]; omega
      · simp [hj]
    have hsplit : ∀ (l : List Nat),
        (l.map (fun j => ((x :: t).filter (fun u => h u == j)).length)).sum =
        (l.map (fun j => if h x = j then 1 else 0)).sum +
        (l.map (fun j => (t.filter (fun u => h u == j)).length)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons j l ihl =>
        simp only [List.map_cons, List.sum_cons]
        rw [hpt j, ihl]
        omega
    rw [hsplit, sum_range_indicator (h x) (K + 1) hx, List.length_cons, hrec]
    omega

theorem exists_ge_avg : ∀ (L : List Nat), L ≠ [] → ∃ e ∈ L, L.sum ≤ L.length * e := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _
    by_cases ht : t = []
    · subst ht; exact ⟨a, List.mem_cons_self .., by simp⟩
    · obtain ⟨e, he, hsum⟩ := ih ht
      by_cases hae : a ≤ e
      · refine ⟨e, List.mem_cons_of_mem a he, ?_⟩
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        have hm : t.length * e ≤ t.length * a := Nat.mul_le_mul_left _ (by omega)
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        omega

/-- **Pigeonhole on levels.** If `h ≤ K` on `S`, some level set has at least `|S|/(K+1)` elements. -/
theorem exists_large_level {α : Type} (h : α → Nat) (K : Nat) (S : List α)
    (hS : ∀ x ∈ S, h x ≤ K) :
    ∃ j, j ≤ K ∧ S.length ≤ (K + 1) * (S.filter (fun x => h x == j)).length := by
  have hsum := length_eq_sum_levels h K S hS
  have hne : (List.range (K + 1)).map (fun j => (S.filter (fun x => h x == j)).length) ≠ [] := by
    simp [List.range_succ]
  obtain ⟨e, he, hle⟩ := exists_ge_avg _ hne
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  refine ⟨j, Nat.le_of_lt_succ (List.mem_range.mp hj), ?_⟩
  rw [List.length_map, List.length_range] at hle
  omega

/-! ## Section 5. Potential transfer (no wrap-around) -/

/-- **THEOREM (`potential_digit_transfer`).** Discrete, wrap-around-free form of
    EHPS Prop. 2.1 / Elsholtz–Roth Prop. 6.2 (first paragraph): if a duplicate-free
    family `S` of length-`n` digit vectors (digits `< m`) carries an integer potential
    `h ≤ K` that is strictly midpoint-convex along coordinatewise 3-APs, then
    `|S| ≤ (K + 1) * r 3 ((2m-1)^n)`. -/
theorem potential_digit_transfer {m n K : Nat} (hm : 1 ≤ m) (S : List (List Nat))
    (hnd : S.Nodup) (hlen : ∀ x ∈ S, x.length = n) (hdig : ∀ x ∈ S, DigitsLt m x)
    (h : List Nat → Nat) (hK : ∀ x ∈ S, h x ≤ K)
    (hconv : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, MidRel x y z → x ≠ z → 2 * h y < h x + h z) :
    S.length ≤ (K + 1) * r 3 ((2 * m - 1) ^ n) := by
  obtain ⟨j, _, hj⟩ := exists_large_level h K S hK
  let L := S.filter (fun x => h x == j)
  have memL : ∀ {x}, x ∈ L → x ∈ S ∧ h x = j := by
    intro x hx
    have := List.mem_filter.mp hx
    exact ⟨this.1, by simpa using this.2⟩
  have hL : L.length ≤ r 3 ((2 * m - 1) ^ n) := by
    refine digit_transfer_card hm L (nodup_filter _ hnd)
      (fun x hx => hlen x (memL hx).1) (fun x hx => hdig x (memL hx).1) ?_
    intro x hx y hy z hz hmid
    apply Classical.byContradiction
    intro hne
    have := hconv x (memL hx).1 y (memL hy).1 z (memL hz).1 hmid hne
    rw [(memL hx).2, (memL hy).2, (memL hz).2] at this
    omega
  exact Nat.le_trans hj (Nat.mul_le_mul_left _ hL)

/-! ## Section 6. Behrend's construction with explicit constants -/

/-- Sum of squares of the digits. -/
def sumSq : List Nat → Nat
  | [] => 0
  | a :: xs => a * a + sumSq xs

/-- Coordinatewise convexity: `a + c = 2b` gives `2 b^2 ≤ a^2 + c^2`, strictly when `a ≠ c`. -/
theorem coord_convex {a b c : Nat} (h : a + c = 2 * b) :
    2 * (b * b) ≤ a * a + c * c ∧ (a ≠ c → 2 * (b * b) < a * a + c * c) := by
  rcases Nat.le_total a c with hac | hca
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hac
    have ht : t % 2 = 0 := by omega
    obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
    have hb : b = a + s := by omega
    subst hb
    have key : a * a + (a + 2 * s) * (a + 2 * s) = 2 * ((a + s) * (a + s)) + 2 * (s * s) := by
      grind
    refine ⟨by omega, fun hne => ?_⟩
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; exact absurd (by omega) hne
      · exact h0
    have : 0 < s * s := Nat.mul_pos hs hs
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hca
    have ht : t % 2 = 0 := by omega
    obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
    have hb : b = c + s := by omega
    subst hb
    have key : (c + 2 * s) * (c + 2 * s) + c * c = 2 * ((c + s) * (c + s)) + 2 * (s * s) := by
      grind
    refine ⟨by omega, fun hne => ?_⟩
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; exact absurd (by omega) hne
      · exact h0
    have : 0 < s * s := Nat.mul_pos hs hs
    omega

/-- Strict midpoint convexity of `sumSq` along coordinatewise 3-APs. -/
theorem sumSq_convex : ∀ (y x z : List Nat), MidRel x y z →
    2 * sumSq y ≤ sumSq x + sumSq z ∧ (x ≠ z → 2 * sumSq y < sumSq x + sumSq z) := by
  intro y
  induction y with
  | nil =>
    intro x z h
    cases x with
    | cons _ _ => cases z <;> exact False.elim h
    | nil =>
      cases z with
      | cons _ _ => exact False.elim h
      | nil => exact ⟨by simp [sumSq], fun hne => absurd rfl hne⟩
  | cons b ys ih =>
    intro x z h
    cases x with
    | nil => cases z <;> exact False.elim h
    | cons a xs =>
      cases z with
      | nil => exact False.elim h
      | cons c zs =>
        obtain ⟨h1, h2⟩ := h
        have hc := coord_convex h1
        have hr := ih xs zs h2
        simp only [sumSq]
        refine ⟨by omega, fun hne => ?_⟩
        by_cases hac : a = c
        · have hxz : xs ≠ zs := fun e => hne (by rw [hac, e])
          have := hr.2 hxz
          omega
        · have := hc.2 hac
          omega

theorem sumSq_le {m : Nat} : ∀ x : List Nat, DigitsLt m x → sumSq x ≤ x.length * ((m - 1) * (m - 1)) := by
  intro x
  induction x with
  | nil => intro _; simp [sumSq]
  | cons a xs ih =>
    intro dx
    have ha : a ≤ m - 1 := by have := dx a (List.mem_cons_self ..); omega
    have hsq : a * a ≤ (m - 1) * (m - 1) := Nat.mul_le_mul ha ha
    have hr := ih (fun u hu => dx u (List.mem_cons_of_mem a hu))
    simp only [sumSq, List.length_cons, Nat.succ_mul]
    omega

/-- All length-`n` vectors with digits `< m`. -/
def allVecs (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range m).flatMap (fun a => (allVecs m n).map (List.cons a))

theorem mem_allVecs {m : Nat} : ∀ (n : Nat) (x : List Nat), x ∈ allVecs m n →
    x.length = n ∧ DigitsLt m x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [allVecs, List.mem_singleton] at hx
    subst hx
    exact ⟨rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | succ n ih =>
    intro x hx
    simp only [allVecs, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨a, ha, v, hv, rfl⟩ := hx
    have := ih v hv
    refine ⟨by simp [this.1], ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact List.mem_range.mp ha
    · exact this.2 u hu'

theorem nodup_flatMap_cons (V : List (List Nat)) (hV : V.Nodup) :
    ∀ (L : List Nat), L.Nodup → (L.flatMap (fun a => V.map (List.cons a))).Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
    intro hL
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_of_inj _ V hV (fun x _ y _ h => List.cons.inj h |>.2), ih hL.2, ?_⟩
    intro u hu w hw heq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp hw'
    have := (List.cons.inj heq).1
    subst this
    exact hL.1 hb

theorem nodup_range' : ∀ (m : Nat), (List.range m).Nodup := by
  intro m
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb hab
    have := List.mem_range.mp ha
    simp at hb
    omega

theorem nodup_allVecs (m : Nat) : ∀ n : Nat, (allVecs m n).Nodup := by
  intro n
  induction n with
  | zero => simp [allVecs]
  | succ n ih => exact nodup_flatMap_cons _ ih _ (nodup_range' m)

theorem length_allVecs (m : Nat) : ∀ n : Nat, (allVecs m n).length = m ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allVecs, List.length_flatMap, List.length_map, ih]
    rw [sum_map_const, List.length_range, Nat.pow_succ, Nat.mul_comm]

/-- **THEOREM (`behrend_explicit`, Behrend 1946 with explicit constants).**
    For all `m ≥ 1` and `n`: `m ^ n ≤ (n * (m-1)^2 + 1) * r 3 ((2m-1)^n)`. -/
theorem behrend_explicit (m n : Nat) (hm : 1 ≤ m) :
    m ^ n ≤ (n * ((m - 1) * (m - 1)) + 1) * r 3 ((2 * m - 1) ^ n) := by
  have h := potential_digit_transfer (n := n) (K := n * ((m - 1) * (m - 1))) hm (allVecs m n)
    (nodup_allVecs m n) (fun x hx => (mem_allVecs n x hx).1) (fun x hx => (mem_allVecs n x hx).2)
    sumSq
    (fun x hx => by
      have := sumSq_le x (mem_allVecs n x hx).2
      rwa [(mem_allVecs n x hx).1] at this)
    (fun x _ y _ z _ hmid hne => (sumSq_convex y x z hmid).2 hne)
  rwa [length_allVecs] at h

/-- **THEOREM (`behrend_explicit_N`).** Explicit `N`-indexed lower bound:
    if `(2m-1)^n ≤ N` (and `m ≥ 1`) then `m ^ n ≤ (n * (m-1)^2 + 1) * r 3 N`. -/
theorem behrend_explicit_N {m n N : Nat} (hm : 1 ≤ m) (hN : (2 * m - 1) ^ n ≤ N) :
    m ^ n ≤ (n * ((m - 1) * (m - 1)) + 1) * r 3 N :=
  Nat.le_trans (behrend_explicit m n hm)
    (Nat.mul_le_mul_left _ (interval_r_mono (by decide) hN))

/-- Non-vacuity: concrete instances (`r 3 3 = 2` forces `2 ≤ 2 * 2`; `m = 3, n = 2`). -/
theorem behrend_explicit_instance : 3 ^ 2 ≤ (2 * (2 * 2) + 1) * r 3 25 :=
  behrend_explicit_N (m := 3) (n := 2) (by decide) (by decide)

end BehrendDigitTransfer

#print axioms BehrendDigitTransfer.enc_mid_of_eq
#print axioms BehrendDigitTransfer.digit_transfer
#print axioms BehrendDigitTransfer.digit_transfer_card
#print axioms BehrendDigitTransfer.potential_digit_transfer
#print axioms BehrendDigitTransfer.behrend_explicit
#print axioms BehrendDigitTransfer.behrend_explicit_N
