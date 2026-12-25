/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Wave8Crowns.RationalFourier

/-!
# Exact-Rational Discrete Fourier Analysis, Parseval, & All-Prime Quadratic Gauss Sums

Built on top of `RationalFourier.RatRootOfUnity`, this module proves (with ZERO `Real`,
ZERO `Complex`, ZERO trigonometry, and ZERO Mathlib):
1. `gSum` and `rSum` linearity, conjugation, Fubini swap, and modular bijection reindexing.
2. Exact periodic character `χ ω P n := ω.pow (n % P)` with exact unit norm and
   `O(1/E)` homomorphism/conjugation defect (`χ_add_approx`, `χ_conj_approx`, `χ_mul_approx`).
3. Exact geometric sum identity (`geom_sum_identity`), universal partial-sum bound
   (`geom_sum_χ_partial_sharp`), and full-period cancellation (`geom_sum_χ_full_bound`).
4. Approximate-to-arbitrary-precision Discrete Fourier Parseval (`dft_parseval_approx`)
   for EVERY modulus `P ≥ 3` and every bounded function `f : Nat → GaussRat`.
5. Exact-to-arbitrary-precision All-Odd-Prime Quadratic Gauss Sum Bound
   (`fp_quadratic_gauss_sum_bound`): for EVERY odd prime `p ≥ 3`, `1 ≤ r < p`, `b : Nat`,
   `|∑_{y < p} χ(r y² + b y)|² = p ± O(p^5 · 5^p / E)`!
-/

namespace Wave8Crowns.RationalDFT

open Wave8Crowns
open Wave8Crowns.RationalFourier

/-! ### Section 1: Exact Rational Finite Sums `rSum` & `gSum` Algebra -/

def rSum {α : Type} (l : List α) (f : α → QRat) : QRat :=
  match l with
  | [] => QRat.zero
  | x :: xs => f x + rSum xs f

theorem rSum_eqv_congr {α : Type} (l : List α) {f g : α → QRat}
    (h : ∀ x ∈ l, f x ≈q g x) : rSum l f ≈q rSum l g := by
  induction l with
  | nil => exact QRat.eqv_refl _
  | cons x xs ih =>
    simp only [rSum]
    exact QRat.eqv_add_congr (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem rSum_le_rSum {α : Type} (l : List α) {f g : α → QRat}
    (h : ∀ x ∈ l, f x ≤ g x) : rSum l f ≤ rSum l g := by
  induction l with
  | nil => exact QRat.le_refl _
  | cons x xs ih =>
    simp only [rSum]
    exact QRat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem rSum_add {α : Type} (l : List α) (f g : α → QRat) :
    rSum l (fun x => f x + g x) ≈q rSum l f + rSum l g := by
  induction l with
  | nil => exact QRat.eqv_symm (QRat.add_zero_eqv _)
  | cons x xs ih =>
    simp only [rSum]
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih)
      (qrat_add4_swap (f x) (g x) (rSum xs f) (rSum xs g))

theorem rSum_sub {α : Type} (l : List α) (f g : α → QRat) :
    rSum l (fun x => f x - g x) ≈q rSum l f - rSum l g := by
  induction l with
  | nil => exact QRat.eqv_symm (QRat.sub_zero_eqv _)
  | cons x xs ih =>
    simp only [rSum]
    have h1 := QRat.eqv_add_congr (QRat.eqv_refl (f x - g x)) ih
    have h2 : (f x - g x) + (rSum xs f - rSum xs g) ≈q (f x + rSum xs f) - (g x + rSum xs g) := by
      let a := f x; let b := g x; let c := rSum xs f; let d := rSum xs g
      unfold QRat.eqv
      change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int) +
          (c.num * (d.den : Int) - d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)) *
          (((a.den * c.den) * (b.den * d.den) : Nat) : Int) =
        ((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) -
          (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)) *
          (((a.den * b.den) * (c.den * d.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans h1 h2

theorem rSum_mul_left {α : Type} (l : List α) (c : QRat) (f : α → QRat) :
    rSum l (fun x => c * f x) ≈q c * rSum l f := by
  induction l with
  | nil =>
    simp only [rSum]; unfold QRat.eqv QRat.zero
    change 0 * ((c.den * 1 : Nat) : Int) = (c.num * 0) * 1; grind
  | cons x xs ih =>
    simp only [rSum]
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih)
      (QRat.eqv_symm (QRat.mul_add_eqv c (f x) (rSum xs f)))

theorem rSum_const {α : Type} (l : List α) (c : QRat) :
    rSum l (fun _ => c) ≈q QRat.ofNat l.length * c := by
  induction l with
  | nil =>
    simp only [rSum, List.length_nil]; unfold QRat.eqv QRat.zero QRat.ofNat
    change 0 * ((1 * c.den : Nat) : Int) = (0 * c.num) * 1; grind
  | cons _ xs ih =>
    simp only [rSum, List.length_cons]
    have h1 := QRat.eqv_add_congr (QRat.eqv_refl c) ih
    have h2 : c + QRat.ofNat xs.length * c ≈q QRat.ofNat (xs.length + 1) * c := by
      unfold QRat.eqv QRat.ofNat
      change (c.num * ((1 * c.den : Nat) : Int) + ((xs.length : Int) * c.num) * (c.den : Int)) * ((1 * c.den : Nat) : Int) =
        (((xs.length + 1 : Nat) : Int) * c.num) * ((c.den * (1 * c.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact QRat.eqv_trans h1 h2

theorem rSum_append {α : Type} (l1 l2 : List α) (f : α → QRat) :
    rSum (l1 ++ l2) f ≈q rSum l1 f + rSum l2 f := by
  induction l1 with
  | nil => exact QRat.eqv_symm (QRat.zero_add_eqv _)
  | cons x xs ih =>
    simp only [List.cons_append, rSum]
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih)
      (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))

theorem rSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → QRat) :
    rSum la (fun a => rSum lb (fun b => f a b)) ≈q
    rSum lb (fun b => rSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [rSum]
    induction lb with
    | nil => exact QRat.eqv_refl _
    | cons b bs ihb =>
      simp only [rSum]
      exact QRat.eqv_trans ihb (QRat.eqv_symm (QRat.zero_add_eqv _))
  | cons a as iha =>
    simp only [rSum]
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) iha)
      (QRat.eqv_symm (rSum_add lb (fun b => f a b) (fun b => rSum as (fun a' => f a' b))))

theorem rSum_nonneg {α : Type} (l : List α) {f : α → QRat} (h : ∀ x ∈ l, QRat.zero ≤ f x) :
    QRat.zero ≤ rSum l f := by
  have h1 := rSum_le_rSum l h
  have h0 : QRat.zero ≈q rSum l (fun _ => QRat.zero) := by
    have := rSum_const l QRat.zero
    have hz : QRat.ofNat l.length * QRat.zero ≈q QRat.zero := by
      unfold QRat.eqv QRat.ofNat QRat.zero; change ((l.length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
    exact QRat.eqv_symm (QRat.eqv_trans this hz)
  exact QRat.le_of_eqv_left h0 h1

theorem rSum_le_of_le_const {α : Type} (l : List α) {f : α → QRat} {M : QRat}
    (h : ∀ x ∈ l, f x ≤ M) : rSum l f ≤ QRat.ofNat l.length * M :=
  QRat.le_of_eqv_right (rSum_le_rSum l h) (rSum_const l M)

/-- Exact `gSum` congruence, linearity, conjugation, and normSq expansion. -/
theorem gSum_eqv_congr {α : Type} (l : List α) {f g : α → GaussRat}
    (h : ∀ x ∈ l, f x ≈g g x) : gSum l f ≈g gSum l g := by
  induction l with
  | nil => exact GaussRat.eqv_refl _
  | cons x xs ih =>
    simp only [gSum]
    exact GaussRat.eqv_add_congr (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem gSum_add {α : Type} (l : List α) (f g : α → GaussRat) :
    gSum l (fun x => f x + g x) ≈g gSum l f + gSum l g := by
  induction l with
  | nil => exact GaussRat.eqv_symm (GaussRat.add_zero_eqv _)
  | cons x xs ih =>
    simp only [gSum]
    have h1 := GaussRat.eqv_add_congr (GaussRat.eqv_refl (f x + g x)) ih
    have hswap : ∀ a b c d : GaussRat, (a + b) + (c + d) ≈g (a + c) + (b + d) := fun a b c d =>
      ⟨qrat_add4_swap a.re b.re c.re d.re, qrat_add4_swap a.im b.im c.im d.im⟩
    exact GaussRat.eqv_trans h1 (hswap (f x) (g x) (gSum xs f) (gSum xs g))

theorem gSum_sub {α : Type} (l : List α) (f g : α → GaussRat) :
    gSum l (fun x => f x - g x) ≈g gSum l f - gSum l g := by
  induction l with
  | nil =>
    simp only [gSum]
    exact ⟨QRat.eqv_symm (QRat.sub_zero_eqv _), QRat.eqv_symm (QRat.sub_zero_eqv _)⟩
  | cons x xs ih =>
    simp only [gSum]
    have hq : ∀ a b c d : QRat, (a - b) + (c - d) ≈q (a + c) - (b + d) := by
      intro a b c d; unfold QRat.eqv
      change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int) +
          (c.num * (d.den : Int) - d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)) *
          (((a.den * c.den) * (b.den * d.den) : Nat) : Int) =
        ((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) -
          (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)) *
          (((a.den * b.den) * (c.den * d.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have h1 := GaussRat.eqv_add_congr (GaussRat.eqv_refl (f x - g x)) ih
    exact GaussRat.eqv_trans h1 ⟨hq (f x).re (g x).re (gSum xs f).re (gSum xs g).re,
                                 hq (f x).im (g x).im (gSum xs f).im (gSum xs g).im⟩

theorem gSum_mul_left {α : Type} (l : List α) (c : GaussRat) (f : α → GaussRat) :
    gSum l (fun x => c * f x) ≈g c * gSum l f := by
  induction l with
  | nil =>
    simp only [gSum]
    constructor
    · unfold QRat.eqv GaussRat.zero QRat.zero
      change 0 * (((c.re.den * 1) * (c.im.den * 1) : Nat) : Int) =
        ((c.re.num * 0) * ((c.im.den * 1 : Nat) : Int) - (c.im.num * 0) * ((c.re.den * 1 : Nat) : Int)) * 1
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    · unfold QRat.eqv GaussRat.zero QRat.zero
      change 0 * (((c.re.den * 1) * (c.im.den * 1) : Nat) : Int) =
        ((c.re.num * 0) * ((c.im.den * 1 : Nat) : Int) + (c.im.num * 0) * ((c.re.den * 1 : Nat) : Int)) * 1
      simp only [Int.natCast_mul, Int.natCast_one]; grind
  | cons x xs ih =>
    simp only [gSum]
    exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih)
      (GaussRat.eqv_symm (GaussRat.mul_add_eqv c (f x) (gSum xs f)))

theorem gSum_mul_right {α : Type} (l : List α) (f : α → GaussRat) (c : GaussRat) :
    gSum l (fun x => f x * c) ≈g gSum l f * c :=
  GaussRat.eqv_trans (gSum_eqv_congr l fun x _ => GaussRat.mul_comm_eqv (f x) c)
    (GaussRat.eqv_trans (gSum_mul_left l c f) (GaussRat.mul_comm_eqv c (gSum l f)))

theorem gSum_conj {α : Type} (l : List α) (f : α → GaussRat) :
    (gSum l f).conj ≈g gSum l (fun x => (f x).conj) := by
  induction l with
  | nil =>
    simp only [gSum]; constructor <;> (unfold GaussRat.conj GaussRat.zero QRat.eqv QRat.zero; decide)
  | cons x xs ih =>
    simp only [gSum]
    exact GaussRat.eqv_trans (GaussRat.conj_add_eqv (f x) (gSum xs f))
      (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih)

theorem gSum_append {α : Type} (l1 l2 : List α) (f : α → GaussRat) :
    gSum (l1 ++ l2) f ≈g gSum l1 f + gSum l2 f := by
  induction l1 with
  | nil => exact GaussRat.eqv_symm (GaussRat.zero_add_eqv _)
  | cons x xs ih =>
    simp only [List.cons_append, gSum]
    exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih)
      (GaussRat.eqv_symm (GaussRat.add_assoc_eqv _ _ _))

theorem gSum_range_succ (n : Nat) (f : Nat → GaussRat) :
    gSum (List.range (n + 1)) f ≈g gSum (List.range n) f + f n := by
  rw [List.range_succ]
  exact GaussRat.eqv_trans (gSum_append (List.range n) [n] f)
    (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.add_zero_eqv _))

theorem gSum_re_eqv {α : Type} (l : List α) (f : α → GaussRat) :
    (gSum l f).re ≈q rSum l (fun x => (f x).re) := by
  induction l with
  | nil => exact QRat.eqv_refl _
  | cons x xs ih => simp only [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih

theorem normSq_gSum_expand {α : Type} (l : List α) (f : α → GaussRat) :
    (gSum l f).normSq ≈q rSum l (fun x => rSum l (fun y => (f x * (f y).conj).re)) := by
  have h1 : (gSum l f).normSq ≈q (gSum l f * (gSum l f).conj).re :=
    QRat.eqv_symm (GaussRat.mul_conj_eqv (gSum l f)).1
  have h2 : gSum l f * (gSum l f).conj ≈g gSum l (fun x => gSum l (fun y => f x * (f y).conj)) := by
    have s1 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (gSum l f)) (gSum_conj l f)
    have s2 := GaussRat.eqv_symm (gSum_mul_right l f (gSum l (fun y => (f y).conj)))
    have s3 := gSum_eqv_congr l fun x _ => GaussRat.eqv_symm (gSum_mul_left l (f x) (fun y => (f y).conj))
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
  have h3 := gSum_re_eqv l (fun x => gSum l (fun y => f x * (f y).conj))
  have h4 := rSum_eqv_congr l fun x _ => gSum_re_eqv l (fun y => f x * (f y).conj)
  exact QRat.eqv_trans h1 (QRat.eqv_trans h2.1 (QRat.eqv_trans h3 h4))

theorem foldl_normSq_eqv_rSum {α : Type} (l : List α) (f : α → GaussRat) :
    l.foldl (fun acc x => acc + (f x).normSq) QRat.zero ≈q rSum l (fun x => (f x).normSq) := by
  have hgen : ∀ (xs : List α) (init : QRat),
      xs.foldl (fun acc x => acc + (f x).normSq) init ≈q init + rSum xs (fun x => (f x).normSq) := by
    intro xs; induction xs with
    | nil => intro init; simp only [List.foldl, rSum]; exact QRat.eqv_symm (QRat.add_zero_eqv init)
    | cons x ys ih =>
      intro init; simp only [List.foldl, rSum]
      exact QRat.eqv_trans (ih (init + (f x).normSq)) (QRat.add_assoc_eqv _ _ _)
  exact QRat.eqv_trans (hgen l QRat.zero) (QRat.zero_add_eqv _)

theorem normSq_gSum_le_rSum {α : Type} (l : List α) (f : α → GaussRat) :
    (gSum l f).normSq ≤ QRat.ofNat l.length * rSum l (fun x => (f x).normSq) :=
  QRat.le_of_eqv_right (normSq_gSum_le l f)
    (QRat.eqv_mul_congr (QRat.eqv_refl _) (foldl_normSq_eqv_rSum l f))

/-- Exact reindexing of `rSum` under a bijection on `List.range P` (e.g., cyclic shift). -/
theorem rSum_perm_eqv {α : Type} {l1 l2 : List α} (hperm : l1.Perm l2) (f : α → QRat) :
    rSum l1 f ≈q rSum l2 f := by
  induction hperm with
  | nil => exact QRat.eqv_refl _
  | cons x _ ih => simp only [rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
  | swap x y xs =>
    simp only [rSum]
    exact QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
      (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv _ _) (QRat.eqv_refl _))
        (QRat.add_assoc_eqv _ _ _))
  | trans _ _ ih1 ih2 => exact QRat.eqv_trans ih1 ih2

theorem rSum_map {α β : Type} (l : List α) (σ : α → β) (f : β → QRat) :
    rSum (l.map σ) f = rSum l (fun x => f (σ x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, rSum, ih]

theorem qrat_ofNat_nonneg (n : Nat) : QRat.zero ≤ QRat.ofNat n := by
  unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ (n : Int) * 1; omega

theorem rSum_reindex_range (P : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ x, x < P → σ x < P) (hτ : ∀ y, y < P → τ y < P)
    (hστ : ∀ x, x < P → τ (σ x) = x) (hτσ : ∀ y, y < P → σ (τ y) = y)
    (f : Nat → QRat) :
    rSum (List.range P) (fun x => f (σ x)) ≈q rSum (List.range P) f := by
  rw [← rSum_map]
  apply rSum_perm_eqv
  have hnd1 : ((List.range P).map σ).Nodup := by
    have hmap : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < P) → (l.map σ).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd hlt
        rw [List.map_cons, List.nodup_cons]
        have hxlt : x < P := hlt x (by simp)
        have hxsl : ∀ y ∈ xs, y < P := fun y hy => hlt y (by simp [hy])
        constructor
        · intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨y, hy, hyx⟩
          have h1 := congrArg τ hyx
          rw [hστ y (hxsl y hy), hστ x hxlt] at h1
          subst h1; exact (List.nodup_cons.mp hnd).1 hy
        · exact ih (List.nodup_cons.mp hnd).2 hxsl
    exact hmap (List.range P) List.nodup_range (fun x hx => by rw [List.mem_range] at hx; exact hx)
  have hnd2 : (List.range P).Nodup := List.nodup_range
  exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun y => by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hσ x hx
    · intro hy; exact ⟨τ y, hτ y hy, hτσ y hy⟩

/-! ### Section 2: Periodic Character `χ ω P n := ω.pow (n % P)` & Defect Bounds -/

def χ (ω : GaussRat) (P n : Nat) : GaussRat := ω.pow (n % P)

theorem χ_normSq {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) (P n : Nat) :
    (χ ω P n).normSq ≈q QRat.one :=
  normSq_pow_eq_one hunit (n % P)

theorem χ_mod (ω : GaussRat) (P n : Nat) : χ ω P (n % P) = χ ω P n := by
  unfold χ; rw [Nat.mod_mod]

theorem χ_add_approx {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) (P : Nat) (hP : 1 ≤ P) (a b : Nat) :
    (χ ω P (a + b) - χ ω P a * χ ω P b).normSq ≤ (ω.pow P - GaussRat.one).normSq := by
  unfold χ
  have hmul : ω.pow (a % P) * ω.pow (b % P) ≈g ω.pow (a % P + b % P) :=
    GaussRat.eqv_symm (GaussRat.pow_add_eqv ω (a % P) (b % P))
  have ha : a % P < P := Nat.mod_lt a (by omega)
  have hb : b % P < P := Nat.mod_lt b (by omega)
  by_cases hsum : a % P + b % P < P
  · have hmod : (a + b) % P = a % P + b % P := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hsum]
    rw [hmod]
    have hz : ω.pow (a % P + b % P) - ω.pow (a % P) * ω.pow (b % P) ≈g GaussRat.zero :=
      GaussRat.eqv_trans (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) hmul) (GaussRat.sub_self_eqv _)
    have h0 : (ω.pow (a % P + b % P) - ω.pow (a % P) * ω.pow (b % P)).normSq ≈q QRat.zero :=
      QRat.eqv_trans (GaussRat.normSq_eqv_congr hz) (by decide)
    exact QRat.le_of_eqv_left h0 (GaussRat.normSq_nonneg _)
  · have hmod : a % P + b % P = (a + b) % P + P := by
      have h1 : (a + b) % P = (a % P + b % P) % P := Nat.add_mod a b P
      have h2 : a % P + b % P - P < P := by omega
      have h3 : (a % P + b % P) % P = a % P + b % P - P := by
        have hsub : a % P + b % P = (a % P + b % P - P) + P := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      omega
    have hfac : ω.pow ((a + b) % P) - ω.pow (a % P) * ω.pow (b % P) ≈g
        ω.pow ((a + b) % P) * (GaussRat.one - ω.pow P) := by
      have h1 : ω.pow (a % P) * ω.pow (b % P) ≈g ω.pow ((a + b) % P) * ω.pow P := by
        have e1 := GaussRat.eqv_symm (GaussRat.pow_add_eqv ω (a % P) (b % P))
        rw [hmod] at e1
        exact GaussRat.eqv_trans e1 (GaussRat.pow_add_eqv ω ((a + b) % P) P)
      exact GaussRat.eqv_trans
        (GaussRat.eqv_sub_congr (GaussRat.eqv_symm (GaussRat.mul_one_eqv _)) h1)
        (GaussRat.eqv_symm (GaussRat.mul_sub_eqv _ _ _))
    have hns : (ω.pow ((a + b) % P) - ω.pow (a % P) * ω.pow (b % P)).normSq ≈q
        (ω.pow P - GaussRat.one).normSq := by
      have s1 := GaussRat.normSq_eqv_congr hfac
      have s2 := normSq_mul (ω.pow ((a + b) % P)) (GaussRat.one - ω.pow P)
      have s3 := QRat.eqv_mul_congr (normSq_pow_eq_one hunit ((a + b) % P)) (QRat.eqv_refl (GaussRat.one - ω.pow P).normSq)
      have s4 := QRat.one_mul_eqv (GaussRat.one - ω.pow P).normSq
      have s5 : (GaussRat.one - ω.pow P).normSq ≈q (ω.pow P - GaussRat.one).normSq := by
        let x := (GaussRat.one - ω.pow P); let y := (ω.pow P - GaussRat.one)
        have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
          intro u v; unfold QRat.eqv
          change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
              (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
            ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
              (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 (QRat.eqv_trans s4 s5)))
    exact QRat.le_of_eqv hns

theorem χ_conj_approx {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) (P : Nat) (hP : 1 ≤ P) (a : Nat) :
    (χ ω P ((P - a % P) % P) - (χ ω P a).conj).normSq ≤ (ω.pow P - GaussRat.one).normSq := by
  unfold χ
  by_cases ha0 : a % P = 0
  · rw [ha0]
    have h0 : (P - 0) % P = 0 := by rw [Nat.sub_zero, Nat.mod_self]
    rw [h0]
    have heq : (ω.pow 0 - (ω.pow 0).conj).normSq ≈q QRat.zero := by
      simp only [GaussRat.pow]; decide
    exact QRat.le_of_eqv_left heq (GaussRat.normSq_nonneg _)
  · have ha_lt : a % P < P := Nat.mod_lt a (by omega)
    have hsub_lt : P - a % P < P := by omega
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hsub_lt]
    -- ω^(P - a%P) - conj(ω^(a%P)) = conj(ω^(a%P)) * (ω^P - 1) since conj(ω^(a%P)) * ω^(a%P) = 1!
    have hc_mul : (ω.pow (a % P)).conj * ω.pow (a % P) ≈g GaussRat.one := by
      have h1 := GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (GaussRat.mul_conj_eqv (ω.pow (a % P)))
      exact GaussRat.eqv_trans h1 ⟨normSq_pow_eq_one hunit (a % P), QRat.eqv_refl _⟩
    have hfac : ω.pow (P - a % P) - (ω.pow (a % P)).conj ≈g
        (ω.pow (a % P)).conj * (ω.pow P - GaussRat.one) := by
      have hadd : a % P + (P - a % P) = P := by omega
      have h1 : (ω.pow (a % P)).conj * ω.pow P ≈g ω.pow (P - a % P) := by
        have e1 : ω.pow P ≈g ω.pow (a % P) * ω.pow (P - a % P) := by
          have hp := GaussRat.pow_add_eqv ω (a % P) (P - a % P)
          rwa [hadd] at hp
        have e2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (ω.pow (a % P)).conj) e1
        have e3 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (ω.pow (a % P)).conj (ω.pow (a % P)) (ω.pow (P - a % P)))
        have e4 := GaussRat.eqv_mul_congr hc_mul (GaussRat.eqv_refl (ω.pow (P - a % P)))
        exact GaussRat.eqv_trans e2 (GaussRat.eqv_trans e3 (GaussRat.eqv_trans e4 (GaussRat.one_mul_eqv _)))
      exact GaussRat.eqv_trans
        (GaussRat.eqv_sub_congr (GaussRat.eqv_symm h1) (GaussRat.eqv_symm (GaussRat.mul_one_eqv _)))
        (GaussRat.eqv_symm (GaussRat.mul_sub_eqv _ _ _))
    have hc_norm : (ω.pow (a % P)).conj.normSq ≈q QRat.one := by
      have h1 : (ω.pow (a % P)).conj.normSq ≈q (ω.pow (a % P)).normSq := by
        unfold GaussRat.conj GaussRat.normSq
        have hneg : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
          intro q; unfold QRat.eqv
          change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)
      exact QRat.eqv_trans h1 (normSq_pow_eq_one hunit (a % P))
    have hns := QRat.eqv_trans (GaussRat.normSq_eqv_congr hfac)
      (QRat.eqv_trans (normSq_mul _ _)
        (QRat.eqv_trans (QRat.eqv_mul_congr hc_norm (QRat.eqv_refl _)) (QRat.one_mul_eqv _)))
    exact QRat.le_of_eqv hns

/-- Exact geometric sum telescoping identity for any `z : GaussRat` and `L : Nat`. -/
theorem geom_sum_identity (z : GaussRat) (L : Nat) :
    (z - GaussRat.one) * gSum (List.range L) (fun j => z.pow j) ≈g z.pow L - GaussRat.one := by
  induction L with
  | zero =>
    simp only [List.range_zero, gSum, GaussRat.pow]
    have h1 : (z - GaussRat.one) * GaussRat.zero ≈g GaussRat.zero := by
      let w := z - GaussRat.one
      constructor
      · unfold QRat.eqv GaussRat.zero QRat.zero
        change ((w.re.num * 0) * ((w.im.den * 1 : Nat) : Int) - (w.im.num * 0) * ((w.re.den * 1 : Nat) : Int)) * 1 =
          0 * (((w.re.den * 1) * (w.im.den * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      · unfold QRat.eqv GaussRat.zero QRat.zero
        change ((w.re.num * 0) * ((w.im.den * 1 : Nat) : Int) + (w.im.num * 0) * ((w.re.den * 1 : Nat) : Int)) * 1 =
          0 * (((w.re.den * 1) * (w.im.den * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact GaussRat.eqv_trans h1 (GaussRat.eqv_symm (GaussRat.sub_self_eqv _))
  | succ k ih =>
    have h1 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (z - GaussRat.one)) (gSum_range_succ k (fun j => z.pow j))
    have h2 := GaussRat.mul_add_eqv (z - GaussRat.one) (gSum (List.range k) (fun j => z.pow j)) (z.pow k)
    have h3 : (z - GaussRat.one) * z.pow k ≈g z.pow (k + 1) - z.pow k :=
      GaussRat.eqv_trans (GaussRat.sub_mul_eqv z GaussRat.one (z.pow k))
        (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) (GaussRat.one_mul_eqv _))
    have h4 : (z.pow k - GaussRat.one) + (z.pow (k + 1) - z.pow k) ≈g z.pow (k + 1) - GaussRat.one := by
      have qtel : ∀ a b c : QRat, (b - c) + (a - b) ≈q a - c := by
        intro a b c; unfold QRat.eqv
        change ((b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int) +
            (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int)) *
            ((a.den * c.den : Nat) : Int) =
          (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((b.den * c.den) * (a.den * b.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨qtel (z.pow (k + 1)).re (z.pow k).re GaussRat.one.re,
             qtel (z.pow (k + 1)).im (z.pow k).im GaussRat.one.im⟩
    exact GaussRat.eqv_trans h1 (GaussRat.eqv_trans h2
      (GaussRat.eqv_trans (GaussRat.eqv_add_congr ih h3) h4))

/-- For any unit `z` (`|z|² = 1`) and `m : Nat`: `|z^m - 1|² ≤ m² * |z - 1|²`. -/
theorem normSq_pow_sub_one_le {z : GaussRat} (hunit : z.normSq ≈q QRat.one) (m : Nat) :
    (z.pow m - GaussRat.one).normSq ≤ QRat.ofNat (m * m) * (z - GaussRat.one).normSq := by
  have h1 := GaussRat.normSq_eqv_congr (GaussRat.eqv_symm (geom_sum_identity z m))
  have h2 := normSq_mul (z - GaussRat.one) (gSum (List.range m) (fun j => z.pow j))
  have h3 := normSq_gSum_le_rSum (List.range m) (fun j => z.pow j)
  have h4 : rSum (List.range m) (fun j => (z.pow j).normSq) ≈q QRat.ofNat m := by
    have ha := rSum_eqv_congr (List.range m) fun j _ => normSq_pow_eq_one hunit j
    have hb := rSum_const (List.range m) QRat.one
    rw [List.length_range] at hb
    exact QRat.eqv_trans ha (QRat.eqv_trans hb (QRat.mul_one_eqv _))
  have h5 : (gSum (List.range m) (fun j => z.pow j)).normSq ≤ QRat.ofNat (m * m) := by
    rw [List.length_range] at h3
    have hm2 : QRat.ofNat m * QRat.ofNat m ≈q QRat.ofNat (m * m) := by
      unfold QRat.eqv QRat.ofNat
      change ((m : Int) * (m : Int)) * 1 = ((m * m : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right h3 (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h4) hm2)
  have h6 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (z - GaussRat.one)) h5
  exact QRat.le_of_eqv_left (QRat.eqv_trans h1 h2) (QRat.le_of_eqv_right h6 (QRat.mul_comm_eqv _ _))

/-- Partial geometric sum bound for ANY unit `z` and ANY length `L`: `|z - 1|² * |∑_{j<L} z^j|² ≤ 4`. -/
theorem geom_sum_unit_bound {z : GaussRat} (hunit : z.normSq ≈q QRat.one) (L : Nat) :
    (z - GaussRat.one).normSq * (gSum (List.range L) (fun j => z.pow j)).normSq ≤ QRat.ofNat 4 := by
  have h1 := QRat.eqv_symm (normSq_mul (z - GaussRat.one) (gSum (List.range L) (fun j => z.pow j)))
  have h2 := GaussRat.normSq_eqv_congr (geom_sum_identity z L)
  have hneg1 : (-GaussRat.one).normSq ≈q QRat.one := by decide
  have hsub_add : z.pow L - GaussRat.one ≈g z.pow L + (-GaussRat.one) := by
    have hq : ∀ a : QRat, a - QRat.one ≈q a + (-QRat.one) := by
      intro a; unfold QRat.eqv QRat.one QRat.ofInt
      change (a.num * 1 - 1 * (a.den : Int)) * ((a.den * 1 : Nat) : Int) =
        (a.num * 1 + (-1) * (a.den : Int)) * ((a.den * 1 : Nat) : Int); grind
    have hq0 : ∀ a : QRat, a - QRat.zero ≈q a + (-QRat.zero) := by
      intro a; unfold QRat.eqv QRat.zero QRat.ofInt
      change (a.num * 1 - 0 * (a.den : Int)) * ((a.den * 1 : Nat) : Int) =
        (a.num * 1 + (-0) * (a.den : Int)) * ((a.den * 1 : Nat) : Int); grind
    exact ⟨hq _, hq0 _⟩
  have h3 := normSq_add_le_two (z.pow L) (-GaussRat.one)
  have h4 : QRat.ofInt 2 * (z.pow L).normSq + QRat.ofInt 2 * (-GaussRat.one).normSq ≈q QRat.ofNat 4 := by
    have ha := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofInt 2)) (normSq_pow_eq_one hunit L)
    have hb := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofInt 2)) hneg1
    exact QRat.eqv_trans (QRat.eqv_add_congr ha hb) (by decide)
  exact QRat.le_of_eqv_left (QRat.eqv_trans h1 (QRat.eqv_trans h2 (GaussRat.normSq_eqv_congr hsub_add)))
    (QRat.le_of_eqv_right h3 h4)

/-- Wrapping defect: `|χ ω P (r * j) - (ω.pow r).pow j|² ≤ j² * |ω^P - 1|²` whenever `r < P`. -/
theorem χ_mul_pow_approx {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) {P r : Nat} (hr : r < P) (j : Nat) :
    (χ ω P (r * j) - (ω.pow r).pow j).normSq ≤ QRat.ofNat (j * j) * (ω.pow P - GaussRat.one).normSq := by
  unfold χ
  have hpow : (ω.pow r).pow j ≈g ω.pow (r * j) := GaussRat.eqv_symm (GaussRat.pow_mul_eqv ω r j)
  let q := (r * j) / P
  let rem := (r * j) % P
  have hdiv : r * j = rem + P * q := by
    have := Nat.div_add_mod (r * j) P; dsimp only [rem, q]; omega
  have hq_le : q ≤ j := by
    dsimp only [q]
    have hP : 0 < P := by omega
    have h1 : r * j ≤ P * j := Nat.mul_le_mul_right j (Nat.le_of_lt hr)
    have h2 : (r * j) / P ≤ (P * j) / P := Nat.div_le_div_right h1
    rwa [Nat.mul_div_cancel_left j hP] at h2
  have hfac : ω.pow rem - (ω.pow r).pow j ≈g ω.pow rem * (GaussRat.one - (ω.pow P).pow q) := by
    have h1 : ω.pow (r * j) ≈g ω.pow rem * (ω.pow P).pow q := by
      conv => lhs; rw [hdiv]
      exact GaussRat.eqv_trans (GaussRat.pow_add_eqv ω rem (P * q))
        (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) (GaussRat.pow_mul_eqv ω P q))
    exact GaussRat.eqv_trans
      (GaussRat.eqv_sub_congr (GaussRat.eqv_symm (GaussRat.mul_one_eqv _)) (GaussRat.eqv_trans hpow h1))
      (GaussRat.eqv_symm (GaussRat.mul_sub_eqv _ _ _))
  have hns : (ω.pow rem - (ω.pow r).pow j).normSq ≈q ((ω.pow P).pow q - GaussRat.one).normSq := by
    have s1 := GaussRat.normSq_eqv_congr hfac
    have s2 := normSq_mul (ω.pow rem) (GaussRat.one - (ω.pow P).pow q)
    have s3 := QRat.eqv_mul_congr (normSq_pow_eq_one hunit rem) (QRat.eqv_refl (GaussRat.one - (ω.pow P).pow q).normSq)
    have s4 := QRat.one_mul_eqv (GaussRat.one - (ω.pow P).pow q).normSq
    have s5 : (GaussRat.one - (ω.pow P).pow q).normSq ≈q ((ω.pow P).pow q - GaussRat.one).normSq := by
      have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
        intro u v; unfold QRat.eqv
        change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
            (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
          ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
            (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 (QRat.eqv_trans s4 s5)))
  have hbd := normSq_pow_sub_one_le (normSq_pow_eq_one hunit P) q
  have hqq : QRat.ofNat (q * q) ≤ QRat.ofNat (j * j) := by
    change ((q * q : Nat) : Int) * 1 ≤ ((j * j : Nat) : Int) * 1
    have := Nat.mul_le_mul hq_le hq_le; omega
  have hmono : QRat.ofNat (q * q) * (ω.pow P - GaussRat.one).normSq ≤
      QRat.ofNat (j * j) * (ω.pow P - GaussRat.one).normSq :=
    QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hqq) (QRat.mul_comm_eqv _ _))
  exact QRat.le_of_eqv_left hns (QRat.le_trans hbd hmono)

/-- **Full-Period Character Cancellation Bound**:
    For ANY `P ≥ 3`, `E ≥ 1`, `R : RatRootOfUnity P E`, and `1 ≤ r < P`:
    `E² * |∑_{j<P} χ(r * j)|² ≤ 64 * P^6 * 5^P`! -/
theorem geom_sum_χ_full_bound {P E : Nat} (hP : 3 ≤ P) (_hE : 1 ≤ E) (R : RatRootOfUnity P E)
    {r : Nat} (hr1 : 1 ≤ r) (hrP : r < P) :
    QRat.ofNat (E * E) * (gSum (List.range P) (fun j => χ R.ω P (r * j))).normSq ≤
      QRat.ofNat (64 * P * P * P * P * P * P * 5 ^ P) := by
  let S_χ := gSum (List.range P) (fun j => χ R.ω P (r * j))
  let S_pow := gSum (List.range P) (fun j => (R.ω.pow r).pow j)
  let S_err := gSum (List.range P) (fun j => χ R.ω P (r * j) - (R.ω.pow r).pow j)
  have hsplit : S_χ ≈g S_pow + S_err := by
    have h1 : S_χ - S_pow ≈g S_err := GaussRat.eqv_symm (gSum_sub (List.range P) _ _)
    have h2 : S_χ ≈g S_pow + (S_χ - S_pow) := by
      have qid : ∀ a b : QRat, a ≈q b + (a - b) := by
        intro a b; unfold QRat.eqv
        change a.num * ((b.den * (a.den * b.den) : Nat) : Int) =
          (b.num * ((a.den * b.den : Nat) : Int) + (a.num * (b.den : Int) - b.num * (a.den : Int)) * (b.den : Int)) * (a.den : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨qid _ _, qid _ _⟩
    exact GaussRat.eqv_trans h2 (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) h1)
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) (normSq_add_le_two S_pow S_err)
  -- Bound 1: E² * |S_pow|² ≤ 16 * P^4 * 5^P!
  -- Because |ω^r - 1|² * |S_pow|² = |(ω^r)^P - 1|² = |(ω^P)^r - 1|² ≤ r² * |ω^P - 1|² ≤ P² / E²,
  -- and |ω^r - 1|² ≥ 1 / (16 * P² * 5^P)!
  have hpow_bd : QRat.ofNat (E * E) * S_pow.normSq ≤ QRat.ofNat (16 * P * P * P * P * 5 ^ P) := by
    have hgeom := geom_sum_identity (R.ω.pow r) P
    have hcomm : (R.ω.pow r).pow P ≈g (R.ω.pow P).pow r :=
      GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.pow_mul_eqv R.ω r P))
        (by rw [Nat.mul_comm]; exact GaussRat.pow_mul_eqv R.ω P r)
    have hnum_le : ((R.ω.pow r).pow P - GaussRat.one).normSq ≤
        QRat.ofNat (r * r) * (R.ω.pow P - GaussRat.one).normSq :=
      QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr (GaussRat.eqv_sub_congr hcomm (GaussRat.eqv_refl _)))
        (normSq_pow_sub_one_le (normSq_pow_eq_one R.unit P) r)
    have hprod_eq : (R.ω.pow r - GaussRat.one).normSq * S_pow.normSq ≈q
        ((R.ω.pow r).pow P - GaussRat.one).normSq :=
      QRat.eqv_trans (QRat.eqv_symm (normSq_mul _ _)) (GaussRat.normSq_eqv_congr hgeom)
    have hsep := R.sep_universal r hr1 hrP
    have hmin_ge1 : 1 ≤ min r (P - r) := by omega
    have h1_le_sep : QRat.one ≤ QRat.ofNat (16 * P * P * 5 ^ P) * (R.ω.pow r - GaussRat.one).normSq := by
      have h1 : QRat.one ≤ QRat.ofNat (min r (P - r) * min r (P - r)) := by
        change (1 : Int) * 1 ≤ ((min r (P - r) * min r (P - r) : Nat) : Int) * 1
        have := Nat.mul_pos (show 0 < min r (P - r) by omega) (show 0 < min r (P - r) by omega); omega
      exact QRat.le_trans h1 hsep
    -- Multiply 1 ≤ 16 P² 5^P * |ω^r - 1|² by E² * |S_pow|²!
    have hE2S_nn : QRat.zero ≤ QRat.ofNat (E * E) * S_pow.normSq := by
      have h1 : QRat.zero ≤ QRat.ofNat (E * E) := by
        unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((E * E : Nat) : Int) * 1; omega
      have h0 : QRat.zero ≈q QRat.ofNat (E * E) * QRat.zero := by
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((E * E : Nat) : Int) * 0) * 1; grind
      exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left h1 (GaussRat.normSq_nonneg _))
    have hstep1 := QRat.le_of_eqv_left (QRat.eqv_symm (QRat.mul_one_eqv _))
      (QRat.mul_le_mul_of_nonneg_left hE2S_nn h1_le_sep)
    -- Rearrange: (E² * |S_pow|²) * (16 P² 5^P * |ω^r - 1|²) = (16 P² 5^P) * E² * (|ω^r - 1|² * |S_pow|²)
    -- ≤ (16 P² 5^P) * E² * (r² * |ω^P - 1|²) = (16 P² 5^P * r²) * (E² * |ω^P - 1|²) ≤ 16 P^4 5^P!
    have hre1 : (QRat.ofNat (E * E) * S_pow.normSq) *
        (QRat.ofNat (16 * P * P * 5 ^ P) * (R.ω.pow r - GaussRat.one).normSq) ≈q
        QRat.ofNat (16 * P * P * 5 ^ P * (E * E)) * ((R.ω.pow r - GaussRat.one).normSq * S_pow.normSq) := by
      unfold QRat.eqv QRat.ofNat
      let A := S_pow.normSq; let B := (R.ω.pow r - GaussRat.one).normSq
      change ((((E * E : Nat) : Int) * A.num) * (((16 * P * P * 5 ^ P : Nat) : Int) * B.num)) *
          ((1 * (B.den * A.den) : Nat) : Int) =
        (((16 * P * P * 5 ^ P * (E * E) : Nat) : Int) * (B.num * A.num)) *
          (((1 * A.den) * (1 * B.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hcoef_nn : QRat.zero ≤ QRat.ofNat (16 * P * P * 5 ^ P * (E * E)) := by
      unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((16 * P * P * 5 ^ P * (E * E) : Nat) : Int) * 1; omega
    have hstep2 := QRat.mul_le_mul_of_nonneg_left hcoef_nn (QRat.le_of_eqv_left hprod_eq hnum_le)
    have hre2 : QRat.ofNat (16 * P * P * 5 ^ P * (E * E)) *
        (QRat.ofNat (r * r) * (R.ω.pow P - GaussRat.one).normSq) ≈q
        QRat.ofNat (16 * P * P * 5 ^ P * (r * r)) * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change (((16 * P * P * 5 ^ P * (E * E) : Nat) : Int) * (((r * r : Nat) : Int) * W.num)) *
          ((1 * (1 * W.den) : Nat) : Int) =
        (((16 * P * P * 5 ^ P * (r * r) : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) *
          ((1 * (1 * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hcoef2_nn : QRat.zero ≤ QRat.ofNat (16 * P * P * 5 ^ P * (r * r)) := by
      unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((16 * P * P * 5 ^ P * (r * r) : Nat) : Int) * 1; omega
    have hstep3 := QRat.le_of_eqv_right
      (QRat.mul_le_mul_of_nonneg_left hcoef2_nn R.pow_P_close) (QRat.mul_one_eqv _)
    have hrr : QRat.ofNat (16 * P * P * 5 ^ P * (r * r)) ≤ QRat.ofNat (16 * P * P * P * P * 5 ^ P) := by
      change ((16 * P * P * 5 ^ P * (r * r) : Nat) : Int) * 1 ≤ ((16 * P * P * P * P * 5 ^ P : Nat) : Int) * 1
      have h1 : r * r ≤ P * P := Nat.mul_le_mul (Nat.le_of_lt hrP) (Nat.le_of_lt hrP)
      have h2 : 16 * P * P * 5 ^ P * (r * r) ≤ 16 * P * P * 5 ^ P * (P * P) := Nat.mul_le_mul_left _ h1
      have h3 : 16 * P * P * 5 ^ P * (P * P) = 16 * P * P * P * P * 5 ^ P := by grind
      omega
    exact QRat.le_trans hstep1 (QRat.le_trans (QRat.le_of_eqv_left hre1 hstep2)
      (QRat.le_trans (QRat.le_of_eqv_left hre2 hstep3) hrr))
  -- Bound 2: E² * |S_err|² ≤ P^4!
  have herr_bd : QRat.ofNat (E * E) * S_err.normSq ≤ QRat.ofNat (P * P * P * P) := by
    have hcs := normSq_gSum_le_rSum (List.range P) (fun j => χ R.ω P (r * j) - (R.ω.pow r).pow j)
    rw [List.length_range] at hcs
    have hterm : ∀ j ∈ List.range P,
        (χ R.ω P (r * j) - (R.ω.pow r).pow j).normSq ≤ QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      intro j hj
      rw [List.mem_range] at hj
      have h1 := χ_mul_pow_approx R.unit hrP j
      have hjj : QRat.ofNat (j * j) ≤ QRat.ofNat (P * P) := by
        change ((j * j : Nat) : Int) * 1 ≤ ((P * P : Nat) : Int) * 1
        have := Nat.mul_le_mul (Nat.le_of_lt hj) (Nat.le_of_lt hj); omega
      exact QRat.le_trans h1
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hjj) (QRat.mul_comm_eqv _ _)))
    have hsum_le := rSum_le_of_le_const (List.range P) hterm
    rw [List.length_range] at hsum_le
    have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum_le)
    have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) h1
    have hre : QRat.ofNat (E * E) * (QRat.ofNat P * (QRat.ofNat P * (QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq))) ≈q
        QRat.ofNat (P * P * P * P) * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change (((E * E : Nat) : Int) * ((P : Int) * ((P : Int) * (((P * P : Nat) : Int) * W.num)))) *
          ((1 * (1 * W.den) : Nat) : Int) =
        (((P * P * P * P : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) *
          ((1 * (1 * (1 * (1 * W.den))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hP4_nn : QRat.zero ≤ QRat.ofNat (P * P * P * P) := by
      unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((P * P * P * P : Nat) : Int) * 1; omega
    exact QRat.le_trans (QRat.le_of_eqv_right h2 hre)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hP4_nn R.pow_P_close) (QRat.mul_one_eqv _))
  -- Combine: E² * |S_χ|² ≤ 2 * (E² * |S_pow|²) + 2 * (E² * |S_err|²) ≤ 32 P^4 5^P + 2 P^4 ≤ 64 P^6 5^P!
  have hE2_nn : QRat.zero ≤ QRat.ofNat (E * E) := by
    unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((E * E : Nat) : Int) * 1; omega
  have hmul := QRat.mul_le_mul_of_nonneg_left hE2_nn htri
  have hdist : QRat.ofNat (E * E) * (QRat.ofInt 2 * S_pow.normSq + QRat.ofInt 2 * S_err.normSq) ≈q
      QRat.ofInt 2 * (QRat.ofNat (E * E) * S_pow.normSq) + QRat.ofInt 2 * (QRat.ofNat (E * E) * S_err.normSq) := by
    unfold QRat.eqv QRat.ofNat QRat.ofInt; let A := S_pow.normSq; let B := S_err.normSq
    change (((E * E : Nat) : Int) * ((2 * A.num) * ((1 * B.den : Nat) : Int) + (2 * B.num) * ((1 * A.den : Nat) : Int))) *
        (((1 * (1 * A.den)) * (1 * (1 * B.den)) : Nat) : Int) =
      ((2 * (((E * E : Nat) : Int) * A.num)) * ((1 * (1 * B.den) : Nat) : Int) +
        (2 * (((E * E : Nat) : Int) * B.num)) * ((1 * (1 * A.den) : Nat) : Int)) *
        ((1 * ((1 * A.den) * (1 * B.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hcomb := QRat.add_le_add
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hpow_bd)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) herr_bd)
  have hfin : QRat.ofInt 2 * QRat.ofNat (16 * P * P * P * P * 5 ^ P) + QRat.ofInt 2 * QRat.ofNat (P * P * P * P) ≤
      QRat.ofNat (64 * P * P * P * P * P * P * 5 ^ P) := by
    change ((2 * ((16 * P * P * P * P * 5 ^ P : Nat) : Int)) * ((1 * 1 : Nat) : Int) +
        (2 * ((P * P * P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 ≤
      ((64 * P * P * P * P * P * P * 5 ^ P : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have h5 : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
    have hP2 : 1 ≤ P * P := Nat.mul_pos (by omega) (by omega)
    have h1 : P * P * P * P ≤ P * P * P * P * 5 ^ P := Nat.le_mul_of_pos_right _ h5
    have h2 : P * P * P * P * 5 ^ P ≤ P * P * P * P * 5 ^ P * (P * P) := Nat.le_mul_of_pos_right _ hP2
    have h3 : (P * P * P * P * 5 ^ P) * (P * P) = P * P * P * P * P * P * 5 ^ P := by grind
    have h4 : 34 * (P * P * P * P * 5 ^ P) ≤ 64 * (P * P * P * P * P * P * 5 ^ P) := by
      have := Nat.mul_le_mul (by omega : 34 ≤ 64) (Nat.le_trans h2 (Nat.le_of_eq h3)); exact this
    grind
  exact QRat.le_trans (QRat.le_of_eqv_right hmul hdist) (QRat.le_trans hcomb hfin)

/-- **Sharp Partial Geometric Sum Bound** (for Furstenberg–Sárközy Weyl differencing):
    For `P ≥ 128`, `E ≥ P²`, `1 ≤ r < P`, `L ≤ P`:
    `min(r, P - r)² * |∑_{j<L} χ(r * j)|² ≤ 512 * P²`! -/
theorem geom_sum_χ_partial_sharp {P E : Nat} (hP : 128 ≤ P) (hE : P * P ≤ E) (R : RatRootOfUnity P E)
    {r L : Nat} (hr1 : 1 ≤ r) (hrP : r < P) (hLP : L ≤ P) :
    QRat.ofNat (min r (P - r) * min r (P - r)) * (gSum (List.range L) (fun j => χ R.ω P (r * j))).normSq ≤
      QRat.ofNat (512 * P * P) := by
  let S_χ := gSum (List.range L) (fun j => χ R.ω P (r * j))
  let S_pow := gSum (List.range L) (fun j => (R.ω.pow r).pow j)
  let S_err := gSum (List.range L) (fun j => χ R.ω P (r * j) - (R.ω.pow r).pow j)
  have hsplit : S_χ ≈g S_pow + S_err := by
    have h1 : S_χ - S_pow ≈g S_err := GaussRat.eqv_symm (gSum_sub (List.range L) _ _)
    have h2 : S_χ ≈g S_pow + (S_χ - S_pow) := by
      have qid : ∀ a b : QRat, a ≈q b + (a - b) := by
        intro a b; unfold QRat.eqv
        change a.num * ((b.den * (a.den * b.den) : Nat) : Int) =
          (b.num * ((a.den * b.den : Nat) : Int) + (a.num * (b.den : Int) - b.num * (a.den : Int)) * (b.den : Int)) * (a.den : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨qid _ _, qid _ _⟩
    exact GaussRat.eqv_trans h2 (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) h1)
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) (normSq_add_le_two S_pow S_err)
  let m0 := min r (P - r)
  -- Bound 1: m0² * |S_pow|² ≤ 128 * P² (from sep_sharp + geom_sum_unit_bound)!
  have hpow_bd : QRat.ofNat (m0 * m0) * S_pow.normSq ≤ QRat.ofNat (128 * P * P) := by
    have hsep := R.sep_sharp hP r hr1 hrP
    have hgu := geom_sum_unit_bound (normSq_pow_eq_one R.unit r) L
    have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg S_pow) hsep
    have hre : S_pow.normSq * (QRat.ofNat (32 * P * P) * (R.ω.pow r - GaussRat.one).normSq) ≈q
        QRat.ofNat (32 * P * P) * ((R.ω.pow r - GaussRat.one).normSq * S_pow.normSq) := by
      unfold QRat.eqv QRat.ofNat; let A := S_pow.normSq; let B := (R.ω.pow r - GaussRat.one).normSq
      change (A.num * (((32 * P * P : Nat) : Int) * B.num)) * ((1 * (B.den * A.den) : Nat) : Int) =
        (((32 * P * P : Nat) : Int) * (B.num * A.num)) * ((A.den * (1 * B.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (32 * P * P)) hgu
    have h3 : QRat.ofNat (32 * P * P) * QRat.ofNat 4 ≈q QRat.ofNat (128 * P * P) := by
      unfold QRat.eqv QRat.ofNat
      change (((32 * P * P : Nat) : Int) * 4) * 1 = ((128 * P * P : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_trans h1 (QRat.le_trans (QRat.le_of_eqv_left hre h2) (QRat.le_of_eqv h3)))
  -- Bound 2: m0² * |S_err|² ≤ P² * (P^4 / E²) ≤ P²!
  have herr_bd : QRat.ofNat (m0 * m0) * S_err.normSq ≤ QRat.ofNat (P * P) := by
    have hcs := normSq_gSum_le_rSum (List.range L) (fun j => χ R.ω P (r * j) - (R.ω.pow r).pow j)
    rw [List.length_range] at hcs
    have hterm : ∀ j ∈ List.range L,
        (χ R.ω P (r * j) - (R.ω.pow r).pow j).normSq ≤ QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      intro j hj; rw [List.mem_range] at hj
      have hjj : QRat.ofNat (j * j) ≤ QRat.ofNat (P * P) := by
        change ((j * j : Nat) : Int) * 1 ≤ ((P * P : Nat) : Int) * 1
        have := Nat.mul_le_mul (by omega : j ≤ P) (by omega : j ≤ P); omega
      exact QRat.le_trans (χ_mul_pow_approx R.unit hrP j)
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hjj) (QRat.mul_comm_eqv _ _)))
    have hsum_le := rSum_le_of_le_const (List.range L) hterm
    rw [List.length_range] at hsum_le
    have hS_le : S_err.normSq ≤ QRat.ofNat (P * P * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      have h1 := QRat.le_trans hcs
        (QRat.mul_le_mul_of_nonneg_left (by unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ (L : Int) * 1; omega) hsum_le)
      have hre : QRat.ofNat L * (QRat.ofNat L * (QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq)) ≈q
          QRat.ofNat (L * L * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
        unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
        change ((L : Int) * ((L : Int) * (((P * P : Nat) : Int) * W.num))) * ((1 * W.den : Nat) : Int) =
          (((L * L * P * P : Nat) : Int) * W.num) * ((1 * (1 * (1 * W.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hLL : QRat.ofNat (L * L * P * P) ≤ QRat.ofNat (P * P * P * P) := by
        change ((L * L * P * P : Nat) : Int) * 1 ≤ ((P * P * P * P : Nat) : Int) * 1
        have := Nat.mul_le_mul (Nat.mul_le_mul hLP hLP) (Nat.le_refl (P * P)); grind
      exact QRat.le_trans (QRat.le_of_eqv_right h1 hre)
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hLL) (QRat.mul_comm_eqv _ _)))
    have hP4_le_E2 : QRat.ofNat (P * P * P * P) ≤ QRat.ofNat (E * E) := by
      change ((P * P * P * P : Nat) : Int) * 1 ≤ ((E * E : Nat) : Int) * 1
      have := Nat.mul_le_mul hE hE; grind
    have hS_le1 : S_err.normSq ≤ QRat.one :=
      QRat.le_trans hS_le (QRat.le_trans
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hP4_le_E2) (QRat.mul_comm_eqv _ _)))
        R.pow_P_close)
    have hm_le_P : QRat.ofNat (m0 * m0) ≤ QRat.ofNat (P * P) := by
      change ((m0 * m0 : Nat) : Int) * 1 ≤ ((P * P : Nat) : Int) * 1
      have hmP : m0 ≤ P := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt hrP)
      have := Nat.mul_le_mul hmP hmP; omega
    exact QRat.le_trans
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left
        (by unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((m0 * m0 : Nat) : Int) * 1; omega) hS_le1)
        (QRat.mul_one_eqv _))
      hm_le_P
  -- Combine: m0² * |S_χ|² ≤ 2 * 128 P² + 2 * P² ≤ 512 P²!
  have hm_nn : QRat.zero ≤ QRat.ofNat (m0 * m0) := by
    unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((m0 * m0 : Nat) : Int) * 1; omega
  have hmul := QRat.mul_le_mul_of_nonneg_left hm_nn htri
  have hdist : QRat.ofNat (m0 * m0) * (QRat.ofInt 2 * S_pow.normSq + QRat.ofInt 2 * S_err.normSq) ≈q
      QRat.ofInt 2 * (QRat.ofNat (m0 * m0) * S_pow.normSq) + QRat.ofInt 2 * (QRat.ofNat (m0 * m0) * S_err.normSq) := by
    unfold QRat.eqv QRat.ofNat QRat.ofInt; let A := S_pow.normSq; let B := S_err.normSq
    change (((m0 * m0 : Nat) : Int) * ((2 * A.num) * ((1 * B.den : Nat) : Int) + (2 * B.num) * ((1 * A.den : Nat) : Int))) *
        (((1 * (1 * A.den)) * (1 * (1 * B.den)) : Nat) : Int) =
      ((2 * (((m0 * m0 : Nat) : Int) * A.num)) * ((1 * (1 * B.den) : Nat) : Int) +
        (2 * (((m0 * m0 : Nat) : Int) * B.num)) * ((1 * (1 * A.den) : Nat) : Int)) *
        ((1 * ((1 * A.den) * (1 * B.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hcomb := QRat.add_le_add
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hpow_bd)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) herr_bd)
  have hfin : QRat.ofInt 2 * QRat.ofNat (128 * P * P) + QRat.ofInt 2 * QRat.ofNat (P * P) ≤
      QRat.ofNat (512 * P * P) := by
    change ((2 * ((128 * P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int) +
        (2 * ((P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 ≤
      ((512 * P * P : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_trans (QRat.le_of_eqv_right hmul hdist) (QRat.le_trans hcomb hfin)

/-! ### Section 3: Approximate-Exact DFT Parseval & All-Odd-Prime Quadratic Gauss Sums -/

/-- Discrete Fourier Transform over `ℤ/Pℤ` using the exact rational character `χ`. -/
def dft (ω : GaussRat) (P : Nat) (f : Nat → GaussRat) (r : Nat) : GaussRat :=
  gSum (List.range P) (fun x => f x * χ ω P (r * x))

/-- Helper: bounding `|re(z)| ≤ B` whenever `z.normSq ≤ B * B` and `0 ≤ B`. -/
theorem abs_re_le_of_normSq_le {z : GaussRat} {B : QRat} (hB : QRat.zero ≤ B) (hns : z.normSq ≤ B * B) :
    -B ≤ z.re ∧ z.re ≤ B := by
  have hre : z.re * z.re ≤ z.normSq := by
    unfold GaussRat.normSq
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
      (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
  exact qrat_abs_le_of_sq_le hB (QRat.le_trans hre hns)

/-- Helper: `|∑_{r<P} χ(r*x) * conj(χ(r*y))|² ≤ 256 * P^6 * 5^P / E²` for `x ≠ y` in `[0, P)`. -/
theorem orthog_sum_offdiag_bound {P E : Nat} (hP : 3 ≤ P) (hE : 1 ≤ E) (R : RatRootOfUnity P E)
    {x y : Nat} (hx : x < P) (hy : y < P) (hne : x ≠ y) :
    QRat.ofNat (E * E) *
      (gSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj)).normSq ≤
      QRat.ofNat (256 * P * P * P * P * P * P * 5 ^ P) := by
  let d := (x + P - y) % P
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    by_cases hxy : y < x
    · have : x + P - y = (x - y) + P := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · have : x + P - y < P := by omega
      rw [Nat.mod_eq_of_lt this]; omega
  have hdP : d < P := Nat.mod_lt _ (by omega)
  let S_main := gSum (List.range P) (fun r => χ R.ω P (d * r))
  let S_orig := gSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj)
  let S_diff := gSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj - χ R.ω P (d * r))
  have hsplit : S_orig ≈g S_main + S_diff := by
    have h1 : S_orig - S_main ≈g S_diff := GaussRat.eqv_symm (gSum_sub (List.range P) _ _)
    have h2 : S_orig ≈g S_main + (S_orig - S_main) := by
      have qid : ∀ a b : QRat, a ≈q b + (a - b) := by
        intro a b; unfold QRat.eqv
        change a.num * ((b.den * (a.den * b.den) : Nat) : Int) =
          (b.num * ((a.den * b.den : Nat) : Int) + (a.num * (b.den : Int) - b.num * (a.den : Int)) * (b.den : Int)) * (a.den : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨qid _ _, qid _ _⟩
    exact GaussRat.eqv_trans h2 (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) h1)
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) (normSq_add_le_two S_main S_diff)
  -- Each term defect: |χ(rx) * conj(χ(ry)) - χ(dr)|² ≤ 4 * |ω^P - 1|²!
  have hterm_def : ∀ r, (χ R.ω P (r * x) * (χ R.ω P (r * y)).conj - χ R.ω P (d * r)).normSq ≤
      QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq := by
    intro r
    let a := r * x; let b := r * y
    let negb := (P - b % P) % P
    have hmod_dr : (a + negb) % P = (d * r) % P := by
      -- Prove (r*x + (P - (r*y)%P)) ≡ (x + P - y) * r (mod P) via ((a + negb) + b) ≡ (d*r + b) (mod P)!
      have h1 : (a + negb + b) % P = a % P := by
        have hnb : (negb + b) % P = 0 := by
          dsimp only [negb]
          rw [Nat.add_mod, Nat.mod_mod]
          have hb_lt : b % P < P := Nat.mod_lt b (by omega)
          have hsub : (P - b % P) % P + b % P = (P - b % P) % P + b % P := rfl
          rw [Nat.mod_add_mod, show P - b % P + b % P = P by omega, Nat.mod_self]
        rw [Nat.add_assoc, Nat.add_mod, hnb, Nat.add_zero, Nat.mod_mod]
      have h2 : (d * r + b) % P = a % P := by
        dsimp only [d, a, b]
        have hmul : ((x + P - y) % P * r) % P = ((x + P - y) * r) % P := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, hmul, ← Nat.add_mod]
        have heq : (x + P - y) * r + r * y = r * x + r * P := by
          have : (x + P - y) + y = x + P := by omega
          calc (x + P - y) * r + r * y = (x + P - y) * r + y * r := by rw [Nat.mul_comm r y]
            _ = ((x + P - y) + y) * r := by rw [← Nat.add_mul]
            _ = (x + P) * r := by rw [this]
            _ = x * r + P * r := Nat.add_mul x P r
            _ = r * x + r * P := by rw [Nat.mul_comm x r, Nat.mul_comm P r]
        rw [heq, Nat.add_mul_mod_self_right]
      -- Cancel b mod P from (u + b) % P = (v + b) % P!
      have hcancel : ∀ u v : Nat, (u + b) % P = (v + b) % P → u % P = v % P := by
        intro u v huv
        have hlt1 : u % P < P := Nat.mod_lt u (by omega)
        have hlt2 : v % P < P := Nat.mod_lt v (by omega)
        have hltb : b % P < P := Nat.mod_lt b (by omega)
        rw [Nat.add_mod u b, Nat.add_mod v b] at huv
        -- Both u%P + b%P and v%P + b%P are < 2P, so same mod P implies same value or differ by P (impossible since |u%P - v%P| < P)!
        have hstep : ∀ s : Nat, s < 2 * P → s % P = if s < P then s else s - P := by
          intro s hs; split
          · rename_i hlt; exact Nat.mod_eq_of_lt hlt
          · rename_i hge
            have hsub : s = (s - P) + P := by omega
            conv => lhs; rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hstep (u % P + b % P) (by omega), hstep (v % P + b % P) (by omega)] at huv
        split at huv <;> split at huv <;> omega
      exact hcancel (a + negb) (d * r) (by rw [h1, h2])
    have hχ_eq : χ R.ω P (d * r) = χ R.ω P (a + negb) := by unfold χ; rw [hmod_dr]
    rw [hχ_eq]
    -- Split: χ(a)*conj(χ(b)) - χ(a + negb) = χ(a)*(conj(χ(b)) - χ(negb)) + (χ(a)*χ(negb) - χ(a + negb))!
    let t1 := χ R.ω P a * ((χ R.ω P b).conj - χ R.ω P negb)
    let t2 := χ R.ω P a * χ R.ω P negb - χ R.ω P (a + negb)
    have hsp : χ R.ω P a * (χ R.ω P b).conj - χ R.ω P (a + negb) ≈g t1 + t2 := by
      have h1 := GaussRat.mul_sub_eqv (χ R.ω P a) (χ R.ω P b).conj (χ R.ω P negb)
      have qtel : ∀ u v m : QRat, u - v ≈q (u - m) + (m - v) := by
        intro u v m; unfold QRat.eqv
        change (u.num * (v.den : Int) - v.num * (u.den : Int)) * (((u.den * m.den) * (m.den * v.den) : Nat) : Int) =
          ((u.num * (m.den : Int) - m.num * (u.den : Int)) * ((m.den * v.den : Nat) : Int) +
            (m.num * (v.den : Int) - v.num * (m.den : Int)) * ((u.den * m.den : Nat) : Int)) *
            ((u.den * v.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have hmid : χ R.ω P a * (χ R.ω P b).conj - χ R.ω P (a + negb) ≈g
          (χ R.ω P a * (χ R.ω P b).conj - χ R.ω P a * χ R.ω P negb) + t2 :=
        ⟨qtel _ _ _, qtel _ _ _⟩
      exact GaussRat.eqv_trans hmid
        (GaussRat.eqv_add_congr (GaussRat.eqv_symm h1) (GaussRat.eqv_refl _))
    have ht1 : t1.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := by
      have h1 := normSq_mul (χ R.ω P a) ((χ R.ω P b).conj - χ R.ω P negb)
      have h2 := QRat.eqv_trans h1
        (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P a) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
      have hsym : ((χ R.ω P b).conj - χ R.ω P negb).normSq ≈q (χ R.ω P negb - (χ R.ω P b).conj).normSq := by
        have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
          intro u v; unfold QRat.eqv
          change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
              (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
            ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
              (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
      exact QRat.le_of_eqv_left (QRat.eqv_trans h2 hsym) (χ_conj_approx R.unit P (by omega) b)
    have ht2 : t2.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := by
      have hsym : t2.normSq ≈q (χ R.ω P (a + negb) - χ R.ω P a * χ R.ω P negb).normSq := by
        have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
          intro u v; unfold QRat.eqv
          change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
              (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
            ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
              (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
      exact QRat.le_of_eqv_left hsym (χ_add_approx R.unit P (by omega) a negb)
    have hcomb := QRat.le_trans (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) (normSq_add_le_two t1 t2))
      (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) ht1)
                       (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) ht2))
    have h4eq : QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq + QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq ≈q
        QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq := by
      unfold QRat.eqv QRat.ofInt QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change ((2 * W.num) * ((1 * W.den : Nat) : Int) + (2 * W.num) * ((1 * W.den : Nat) : Int)) * ((1 * W.den : Nat) : Int) =
        (4 * W.num) * (((1 * W.den) * (1 * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right hcomb h4eq
  -- Bound |S_diff|² ≤ P * ∑_{r<P} 4 |ω^P - 1|² = 4 P² |ω^P - 1|² ≤ 4 P² / E²!
  have hdiff_bd : QRat.ofNat (E * E) * S_diff.normSq ≤ QRat.ofNat (4 * P * P) := by
    have hcs := normSq_gSum_le_rSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj - χ R.ω P (d * r))
    rw [List.length_range] at hcs
    have hsum := rSum_le_of_le_const (List.range P) (fun r _ => hterm_def r)
    rw [List.length_range] at hsum
    have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
    have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) h1
    have hre : QRat.ofNat (E * E) * (QRat.ofNat P * (QRat.ofNat P * (QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq))) ≈q
        QRat.ofNat (4 * P * P) * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change (((E * E : Nat) : Int) * ((P : Int) * ((P : Int) * (4 * W.num)))) * ((1 * (1 * W.den) : Nat) : Int) =
        (((4 * P * P : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * (1 * (1 * W.den))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h4P2_nn : QRat.zero ≤ QRat.ofNat (4 * P * P) := by
      unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((4 * P * P : Nat) : Int) * 1; omega
    exact QRat.le_trans (QRat.le_of_eqv_right h2 hre)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left h4P2_nn R.pow_P_close) (QRat.mul_one_eqv _))
  -- Combine with geom_sum_χ_full_bound for S_main!
  have hmain_bd := geom_sum_χ_full_bound hP hE R hd1 hdP
  have hE2_nn : QRat.zero ≤ QRat.ofNat (E * E) := by
    unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((E * E : Nat) : Int) * 1; omega
  have hmul := QRat.mul_le_mul_of_nonneg_left hE2_nn htri
  have hdist : QRat.ofNat (E * E) * (QRat.ofInt 2 * S_main.normSq + QRat.ofInt 2 * S_diff.normSq) ≈q
      QRat.ofInt 2 * (QRat.ofNat (E * E) * S_main.normSq) + QRat.ofInt 2 * (QRat.ofNat (E * E) * S_diff.normSq) := by
    unfold QRat.eqv QRat.ofNat QRat.ofInt; let A := S_main.normSq; let B := S_diff.normSq
    change (((E * E : Nat) : Int) * ((2 * A.num) * ((1 * B.den : Nat) : Int) + (2 * B.num) * ((1 * A.den : Nat) : Int))) *
        (((1 * (1 * A.den)) * (1 * (1 * B.den)) : Nat) : Int) =
      ((2 * (((E * E : Nat) : Int) * A.num)) * ((1 * (1 * B.den) : Nat) : Int) +
        (2 * (((E * E : Nat) : Int) * B.num)) * ((1 * (1 * A.den) : Nat) : Int)) *
        ((1 * ((1 * A.den) * (1 * B.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hcomb := QRat.add_le_add
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hmain_bd)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hdiff_bd)
  have hfin : QRat.ofInt 2 * QRat.ofNat (64 * P * P * P * P * P * P * 5 ^ P) + QRat.ofInt 2 * QRat.ofNat (4 * P * P) ≤
      QRat.ofNat (256 * P * P * P * P * P * P * 5 ^ P) := by
    change ((2 * ((64 * P * P * P * P * P * P * 5 ^ P : Nat) : Int)) * ((1 * 1 : Nat) : Int) +
        (2 * ((4 * P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 ≤
      ((256 * P * P * P * P * P * P * 5 ^ P : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have h5 : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
    have hPpos : 0 < P := by omega
    have hP2 : 0 < P * P := Nat.mul_pos hPpos hPpos
    have hP4 : 0 < P * P * P * P := Nat.mul_pos (Nat.mul_pos hP2 hPpos) hPpos
    have h1 : P * P ≤ P * P * (P * P * P * P * 5 ^ P) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hP4 h5)
    have h2 : P * P * (P * P * P * P * 5 ^ P) = P * P * P * P * P * P * 5 ^ P := by grind
    grind
  exact QRat.le_trans (QRat.le_of_eqv_right hmul hdist) (QRat.le_trans hcomb hfin)

/-- **Approximate-Exact All-Modulus Parseval Identity (`dft_parseval_approx`)**:
    For EVERY modulus `P ≥ 3`, precision `E ≥ 1`, `R : RatRootOfUnity P E`, and function `f : Nat → GaussRat`
    bounded by `(f x).normSq ≤ M` (`0 ≤ M`) on `x < P`:
    `E * |∑_{r<P} |dft f r|² - P * ∑_{x<P} |f x|²| ≤ 16 * P^5 * 5^P * M`!
    Choosing `E` arbitrarily large yields Parseval to ANY rational accuracy `ε > 0`! -/
theorem dft_parseval_approx {P E : Nat} (hP : 3 ≤ P) (hE : 1 ≤ E) (R : RatRootOfUnity P E)
    (f : Nat → GaussRat) {M : QRat} (hM_nn : QRat.zero ≤ M) (hM : ∀ x, x < P → (f x).normSq ≤ M) :
    let lhs := rSum (List.range P) (fun r => (dft R.ω P f r).normSq)
    let rhs := QRat.ofNat P * rSum (List.range P) (fun x => (f x).normSq)
    QRat.ofNat E * (lhs - rhs) ≤ QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * M ∧
    QRat.ofNat E * (rhs - lhs) ≤ QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * M := by
  dsimp only
  -- Expand lhs = ∑_x ∑_y Re(f x * conj(f y) * ∑_r χ(rx) * conj(χ(ry)))!
  have h_expand : rSum (List.range P) (fun r => (dft R.ω P f r).normSq) ≈q
      rSum (List.range P) (fun x => rSum (List.range P) (fun y =>
        (f x * (f y).conj * gSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj)).re)) := by
    have s1 := rSum_eqv_congr (List.range P) fun r _ => normSq_gSum_expand (List.range P) (fun x => f x * χ R.ω P (r * x))
    have s2 := rSum_swap (List.range P) (List.range P) (fun r x =>
      rSum (List.range P) (fun y => (f x * χ R.ω P (r * x) * (f y * χ R.ω P (r * y)).conj).re))
    have s3 := rSum_eqv_congr (List.range P) fun x _ =>
      rSum_swap (List.range P) (List.range P) (fun r y => (f x * χ R.ω P (r * x) * (f y * χ R.ω P (r * y)).conj).re)
    have s4 : ∀ x y : Nat,
        rSum (List.range P) (fun r => (f x * χ R.ω P (r * x) * (f y * χ R.ω P (r * y)).conj).re) ≈q
        (f x * (f y).conj * gSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj)).re := by
      intro x y
      have hrearr : ∀ r : Nat, f x * χ R.ω P (r * x) * (f y * χ R.ω P (r * y)).conj ≈g
          (f x * (f y).conj) * (χ R.ω P (r * x) * (χ R.ω P (r * y)).conj) := by
        intro r
        have c1 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (f x * χ R.ω P (r * x))) (GaussRat.conj_mul_eqv (f y) (χ R.ω P (r * y)))
        have c2 : (f x * χ R.ω P (r * x)) * ((f y).conj * (χ R.ω P (r * y)).conj) ≈g
            (f x * (f y).conj) * (χ R.ω P (r * x) * (χ R.ω P (r * y)).conj) := by
          have a1 := GaussRat.mul_assoc_eqv (f x) (χ R.ω P (r * x)) ((f y).conj * (χ R.ω P (r * y)).conj)
          have a2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (f x))
            (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (χ R.ω P (r * x)) (f y).conj (χ R.ω P (r * y)).conj))
          have a3 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (f x))
            (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv (χ R.ω P (r * x)) (f y).conj)
              (GaussRat.eqv_refl (χ R.ω P (r * y)).conj))
          have a4 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (f x))
            (GaussRat.mul_assoc_eqv (f y).conj (χ R.ω P (r * x)) (χ R.ω P (r * y)).conj)
          have a5 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (f x) (f y).conj (χ R.ω P (r * x) * (χ R.ω P (r * y)).conj))
          exact GaussRat.eqv_trans a1 (GaussRat.eqv_trans a2 (GaussRat.eqv_trans a3 (GaussRat.eqv_trans a4 a5)))
        exact GaussRat.eqv_trans c1 c2
      have hsum1 := rSum_eqv_congr (List.range P) fun r _ => (hrearr r).1
      have hsum2 := QRat.eqv_symm (gSum_re_eqv (List.range P) fun r => (f x * (f y).conj) * (χ R.ω P (r * x) * (χ R.ω P (r * y)).conj))
      have hsum3 := (gSum_mul_left (List.range P) (f x * (f y).conj) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj)).1
      exact QRat.eqv_trans hsum1 (QRat.eqv_trans hsum2 hsum3)
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3
      (rSum_eqv_congr (List.range P) fun x _ => rSum_eqv_congr (List.range P) fun y _ => s4 x y)))
  -- Split diagonal y = x (which equals P * |f x|²!) from off-diagonal y ≠ x!
  let term : Nat → Nat → QRat := fun x y =>
    (f x * (f y).conj * gSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj)).re
  let diag : Nat → Nat → QRat := fun x y => if x = y then QRat.ofNat P * (f x).normSq else QRat.zero
  have hdiag_sum : rSum (List.range P) (fun x => rSum (List.range P) (fun y => diag x y)) ≈q
      QRat.ofNat P * rSum (List.range P) (fun x => (f x).normSq) := by
    have hinner : ∀ x ∈ List.range P,
        rSum (List.range P) (fun y => diag x y) ≈q QRat.ofNat P * (f x).normSq := by
      intro x hx
      have hgen : ∀ (l : List Nat), l.Nodup →
          rSum l (fun y => if x = y then QRat.ofNat P * (f x).normSq else QRat.zero) ≈q
            if x ∈ l then QRat.ofNat P * (f x).normSq else QRat.zero := by
        intro l; induction l with
        | nil => intro _; simp [rSum]; exact QRat.eqv_refl _
        | cons a as ih =>
          intro hnd
          have hnot_in : a ∉ as := (List.nodup_cons.mp hnd).1
          have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
          simp only [rSum, List.mem_cons]
          by_cases hxa : x = a
          · subst hxa
            have h1 := ih hnd_as
            simp only [ite_true, true_or, hnot_in, ite_false] at h1 ⊢
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) h1) (QRat.add_zero_eqv _)
          · simp only [hxa, ite_false, false_or]
            exact QRat.eqv_trans (QRat.zero_add_eqv _) (ih hnd_as)
      have hg := hgen (List.range P) List.nodup_range
      simp only [diag, hx, ite_true] at hg ⊢
      exact hg
    exact QRat.eqv_trans (rSum_eqv_congr (List.range P) hinner) (rSum_mul_left (List.range P) (QRat.ofNat P) _)
  -- On each pair (x, y), bound E * |term x y - diag x y| ≤ 16 * P^3 * 5^P * M!
  have hpair_bd : ∀ x ∈ List.range P, ∀ y ∈ List.range P,
      QRat.ofNat E * (term x y - diag x y) ≤ QRat.ofNat (16 * P * P * P * 5 ^ P) * M ∧
      QRat.ofNat E * (diag x y - term x y) ≤ QRat.ofNat (16 * P * P * P * 5 ^ P) * M := by
    intro x hx y hy
    rw [List.mem_range] at hx hy
    by_cases hxy : x = y
    · subst hxy
      -- Diagonal: term x x ≈q P * |f x|² = diag x x!
      have heq_diag : term x x ≈q diag x x := by
        dsimp only [term, diag]; simp only [ite_true]
        have hsum1 : gSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * x)).conj) ≈g
            ⟨QRat.ofNat P, QRat.zero⟩ := by
          have h1 : ∀ r, χ R.ω P (r * x) * (χ R.ω P (r * x)).conj ≈g GaussRat.one := fun r =>
            GaussRat.eqv_trans (GaussRat.mul_conj_eqv _) ⟨χ_normSq R.unit P (r * x), QRat.eqv_refl _⟩
          have h2 := gSum_eqv_congr (List.range P) fun r _ => h1 r
          have hones : ∀ n : Nat, gSum (List.range n) (fun _ => GaussRat.one) ≈g ⟨QRat.ofNat n, QRat.zero⟩ := by
            intro n; induction n with
            | zero => exact GaussRat.eqv_refl _
            | succ k ih =>
              have hst := GaussRat.eqv_trans (gSum_range_succ k (fun _ => GaussRat.one))
                (GaussRat.eqv_add_congr ih (GaussRat.eqv_refl _))
              refine GaussRat.eqv_trans hst ⟨?_, QRat.add_zero_eqv _⟩
              unfold QRat.eqv QRat.ofNat GaussRat.one QRat.one
              change ((k : Int) * 1 + 1 * 1) * 1 = ((k + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
          exact GaussRat.eqv_trans h2 (hones P)
        have h2 := GaussRat.eqv_mul_congr (GaussRat.mul_conj_eqv (f x)) hsum1
        have h3 : (⟨(f x).normSq, QRat.zero⟩ * ⟨QRat.ofNat P, QRat.zero⟩ : GaussRat).re ≈q QRat.ofNat P * (f x).normSq := by
          unfold QRat.eqv QRat.zero QRat.ofNat; let N := (f x).normSq
          change ((N.num * (P : Int)) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((N.den * 1 : Nat) : Int)) * ((1 * N.den : Nat) : Int) =
            ((P : Int) * N.num) * (((N.den * 1) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans h2.1 h3
      have h0a : QRat.ofNat E * (term x x - diag x x) ≈q QRat.zero := by
        have hsub : term x x - diag x x ≈q QRat.zero :=
          QRat.eqv_trans (QRat.eqv_sub_congr heq_diag (QRat.eqv_refl _)) (QRat.sub_self_eqv _)
        have hmul := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) hsub
        exact QRat.eqv_trans hmul (by unfold QRat.eqv QRat.ofNat QRat.zero; change ((E : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
      have h0b : QRat.ofNat E * (diag x x - term x x) ≈q QRat.zero := by
        have hsub : diag x x - term x x ≈q QRat.zero :=
          QRat.eqv_trans (QRat.eqv_sub_congr (QRat.eqv_symm heq_diag) (QRat.eqv_refl _)) (QRat.sub_self_eqv _)
        have hmul := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) hsub
        exact QRat.eqv_trans hmul (by unfold QRat.eqv QRat.ofNat QRat.zero; change ((E : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
      have hRHS_nn : QRat.zero ≤ QRat.ofNat (16 * P * P * P * 5 ^ P) * M := by
        have h1 : QRat.zero ≤ QRat.ofNat (16 * P * P * P * 5 ^ P) := by
          unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((16 * P * P * P * 5 ^ P : Nat) : Int) * 1; omega
        have h0 : QRat.zero ≈q QRat.ofNat (16 * P * P * P * 5 ^ P) * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((16 * P * P * P * 5 ^ P : Nat) : Int) * 0) * 1; grind
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left h1 hM_nn)
      exact ⟨QRat.le_of_eqv_left h0a hRHS_nn, QRat.le_of_eqv_left h0b hRHS_nn⟩
    · -- Off-diagonal x ≠ y: diag x y = 0, bound |E * term x y| ≤ 16 * P^3 * 5^P * M!
      let S := gSum (List.range P) (fun r => χ R.ω P (r * x) * (χ R.ω P (r * y)).conj)
      let z := f x * (f y).conj * S
      have hdiag0 : diag x y = QRat.zero := by dsimp only [diag]; rw [ite_eq_right (fun h => absurd h hxy)]
      have hz_norm : QRat.ofNat (E * E) * z.normSq ≤
          (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) * (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) := by
        have hm1 := normSq_mul (f x * (f y).conj) S
        have hm2 := normSq_mul (f x) (f y).conj
        have hconj_n : (f y).conj.normSq ≈q (f y).normSq := by
          unfold GaussRat.conj GaussRat.normSq
          have hneg : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
            intro q; unfold QRat.eqv
            change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)
        have hfx := hM x hx
        have hfy := QRat.le_of_eqv_left hconj_n (hM y hy)
        have hfxy : (f x * (f y).conj).normSq ≤ M * M := by
          have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (f x)) hfy
          have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
            (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hM_nn hfx) (QRat.mul_comm_eqv _ _))
          exact QRat.le_of_eqv_left hm2 (QRat.le_trans h1 h2)
        have hS_bd := orthog_sum_offdiag_bound hP hE R hx hy hxy
        -- Multiply hfxy and hS_bd:
        have hM2_nn : QRat.zero ≤ M * M := QRat.sq_nonneg M
        have hprod1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (f x * (f y).conj)) hS_bd
        have hprod2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (256 * P * P * P * P * P * P * 5 ^ P)) hfxy)
            (QRat.mul_comm_eqv _ _))
        have hre : QRat.ofNat (E * E) * z.normSq ≈q
            (f x * (f y).conj).normSq * (QRat.ofNat (E * E) * S.normSq) := by
          have ha := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) hm1
          have hb : QRat.ofNat (E * E) * ((f x * (f y).conj).normSq * S.normSq) ≈q
              (f x * (f y).conj).normSq * (QRat.ofNat (E * E) * S.normSq) := by
            unfold QRat.eqv QRat.ofNat; let A := (f x * (f y).conj).normSq; let B := S.normSq
            change (((E * E : Nat) : Int) * (A.num * B.num)) * ((A.den * (1 * B.den) : Nat) : Int) =
              (A.num * (((E * E : Nat) : Int) * B.num)) * ((1 * (A.den * B.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.eqv_trans ha hb
        have hC_le : QRat.ofNat (256 * P * P * P * P * P * P * 5 ^ P) ≤
            QRat.ofNat ((16 * P * P * P * 5 ^ P) * (16 * P * P * P * 5 ^ P)) := by
          change ((256 * P * P * P * P * P * P * 5 ^ P : Nat) : Int) * 1 ≤
            (((16 * P * P * P * 5 ^ P) * (16 * P * P * P * 5 ^ P) : Nat) : Int) * 1
          have h5 : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
          have h1 : 256 * P * P * P * P * P * P * 5 ^ P ≤ (256 * P * P * P * P * P * P * 5 ^ P) * 5 ^ P :=
            Nat.le_mul_of_pos_right _ h5
          have h2 : (256 * P * P * P * P * P * P * 5 ^ P) * 5 ^ P = (16 * P * P * P * 5 ^ P) * (16 * P * P * P * 5 ^ P) := by grind
          omega
        have hstep3 : M * M * QRat.ofNat (256 * P * P * P * P * P * P * 5 ^ P) ≤
            (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) * (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) := by
          have ha := QRat.mul_le_mul_of_nonneg_left hM2_nn hC_le
          have hb : M * M * QRat.ofNat ((16 * P * P * P * 5 ^ P) * (16 * P * P * P * 5 ^ P)) ≈q
              (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) * (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) := by
            unfold QRat.eqv QRat.ofNat; let K := 16 * P * P * P * 5 ^ P
            change ((M.num * M.num) * ((K * K : Nat) : Int)) * (((1 * M.den) * (1 * M.den) : Nat) : Int) =
              (((K : Int) * M.num) * ((K : Int) * M.num)) * (((M.den * M.den) * 1 : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.le_of_eqv_right ha hb
        exact QRat.le_of_eqv_left hre (QRat.le_trans hprod1 (QRat.le_trans hprod2 hstep3))
      have hre_sq : (QRat.ofNat E * z.re) * (QRat.ofNat E * z.re) ≤
          (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) * (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) := by
        have hre_le : z.re * z.re ≤ z.normSq := by
          unfold GaussRat.normSq
          exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
            (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
        have heq : (QRat.ofNat E * z.re) * (QRat.ofNat E * z.re) ≈q QRat.ofNat (E * E) * (z.re * z.re) := by
          unfold QRat.eqv QRat.ofNat
          change (((E : Int) * z.re.num) * ((E : Int) * z.re.num)) * ((1 * (z.re.den * z.re.den) : Nat) : Int) =
            (((E * E : Nat) : Int) * (z.re.num * z.re.num)) * (((1 * z.re.den) * (1 * z.re.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have hE2_nn : QRat.zero ≤ QRat.ofNat (E * E) := by
          unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((E * E : Nat) : Int) * 1; omega
        exact QRat.le_of_eqv_left heq (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hE2_nn hre_le) hz_norm)
      have hB_nn : QRat.zero ≤ QRat.ofNat (16 * P * P * P * 5 ^ P) * M := by
        have h1 : QRat.zero ≤ QRat.ofNat (16 * P * P * P * 5 ^ P) := by
          unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((16 * P * P * P * 5 ^ P : Nat) : Int) * 1; omega
        have h0 : QRat.zero ≈q QRat.ofNat (16 * P * P * P * 5 ^ P) * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((16 * P * P * P * 5 ^ P : Nat) : Int) * 0) * 1; grind
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left h1 hM_nn)
      have habs := qrat_abs_le_of_sq_le hB_nn hre_sq
      rw [hdiag0]
      constructor
      · have heq : QRat.ofNat E * (z.re - QRat.zero) ≈q QRat.ofNat E * z.re :=
          QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.sub_zero_eqv _)
        exact QRat.le_of_eqv_left heq habs.2
      · have h1 := habs.1
        have hneg_le : -(QRat.ofNat E * z.re) ≤ QRat.ofNat (16 * P * P * P * 5 ^ P) * M := by
          let A := QRat.ofNat E * z.re; let B := QRat.ofNat (16 * P * P * P * 5 ^ P) * M
          change (-B.num) * (A.den : Int) ≤ A.num * (B.den : Int) at h1
          change (-A.num) * (B.den : Int) ≤ B.num * (A.den : Int); grind
        have heq : QRat.ofNat E * (QRat.zero - z.re) ≈q -(QRat.ofNat E * z.re) := by
          unfold QRat.eqv QRat.ofNat QRat.zero
          change ((E : Int) * (0 * (z.re.den : Int) - z.re.num * 1)) * ((1 * z.re.den : Nat) : Int) =
            (-((E : Int) * z.re.num)) * ((1 * (1 * z.re.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv_left heq hneg_le
  -- Sum hpair_bd over x < P and y < P!
  have hsum_bd : ∀ (sgn : Bool),
      QRat.ofNat E * (if sgn then
          rSum (List.range P) (fun r => (dft R.ω P f r).normSq) - QRat.ofNat P * rSum (List.range P) (fun x => (f x).normSq)
        else
          QRat.ofNat P * rSum (List.range P) (fun x => (f x).normSq) - rSum (List.range P) (fun r => (dft R.ω P f r).normSq)) ≤
      QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * M := by
    intro sgn
    let diffFn : Nat → Nat → QRat := fun x y => if sgn then term x y - diag x y else diag x y - term x y
    have hdiff_eq : (if sgn then
          rSum (List.range P) (fun r => (dft R.ω P f r).normSq) - QRat.ofNat P * rSum (List.range P) (fun x => (f x).normSq)
        else
          QRat.ofNat P * rSum (List.range P) (fun x => (f x).normSq) - rSum (List.range P) (fun r => (dft R.ω P f r).normSq)) ≈q
        rSum (List.range P) (fun x => rSum (List.range P) (fun y => diffFn x y)) := by
      cases sgn
      · simp only [Bool.false_eq_true, ite_false, diffFn]
        have s1 := QRat.eqv_sub_congr (QRat.eqv_symm hdiag_sum) h_expand
        have s2 := QRat.eqv_symm (rSum_sub (List.range P) (fun x => rSum (List.range P) (fun y => diag x y))
                                                          (fun x => rSum (List.range P) (fun y => term x y)))
        have s3 := rSum_eqv_congr (List.range P) fun x _ => QRat.eqv_symm (rSum_sub (List.range P) (fun y => diag x y) (fun y => term x y))
        exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
      · simp only [ite_true, diffFn]
        have s1 := QRat.eqv_sub_congr h_expand (QRat.eqv_symm hdiag_sum)
        have s2 := QRat.eqv_symm (rSum_sub (List.range P) (fun x => rSum (List.range P) (fun y => term x y))
                                                          (fun x => rSum (List.range P) (fun y => diag x y)))
        have s3 := rSum_eqv_congr (List.range P) fun x _ => QRat.eqv_symm (rSum_sub (List.range P) (fun y => term x y) (fun y => diag x y))
        exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    have hE_pull : QRat.ofNat E * rSum (List.range P) (fun x => rSum (List.range P) (fun y => diffFn x y)) ≈q
        rSum (List.range P) (fun x => rSum (List.range P) (fun y => QRat.ofNat E * diffFn x y)) := by
      have s1 := QRat.eqv_symm (rSum_mul_left (List.range P) (QRat.ofNat E) (fun x => rSum (List.range P) (fun y => diffFn x y)))
      have s2 := rSum_eqv_congr (List.range P) fun x _ => QRat.eqv_symm (rSum_mul_left (List.range P) (QRat.ofNat E) (fun y => diffFn x y))
      exact QRat.eqv_trans s1 s2
    have hle_sum : rSum (List.range P) (fun x => rSum (List.range P) (fun y => QRat.ofNat E * diffFn x y)) ≤
        QRat.ofNat P * (QRat.ofNat P * (QRat.ofNat (16 * P * P * P * 5 ^ P) * M)) := by
      have hinner : ∀ x ∈ List.range P,
          rSum (List.range P) (fun y => QRat.ofNat E * diffFn x y) ≤
            QRat.ofNat P * (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) := by
        intro x hx
        have h1 : rSum (List.range P) (fun y => QRat.ofNat E * diffFn x y) ≤
            QRat.ofNat (List.range P).length * (QRat.ofNat (16 * P * P * P * 5 ^ P) * M) :=
          rSum_le_of_le_const (List.range P) fun y hy => by
            cases sgn
            · exact (hpair_bd x hx y hy).2
            · exact (hpair_bd x hx y hy).1
        rwa [List.length_range] at h1
      have houter := rSum_le_of_le_const (List.range P) hinner
      rwa [List.length_range] at houter
    have hre_fin : QRat.ofNat P * (QRat.ofNat P * (QRat.ofNat (16 * P * P * P * 5 ^ P) * M)) ≈q
        QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * M := by
      unfold QRat.eqv QRat.ofNat
      change ((P : Int) * ((P : Int) * (((16 * P * P * P * 5 ^ P : Nat) : Int) * M.num))) * ((1 * M.den : Nat) : Int) =
        (((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * M.num) * ((1 * (1 * (1 * M.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hdiff_eq) hE_pull)
      (QRat.le_of_eqv_right hle_sum hre_fin)
  exact ⟨hsum_bd true, hsum_bd false⟩

end Wave8Crowns.RationalDFT
