/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Wave8Crowns.ExactRat

/-!
# Shared Exact-Rational Fourier Engine Over `ℚ(i)` (All Moduli `P ≥ 3`, Zero Mathlib, Zero Floats)

Constructs an exact stereographic unit-circle rational `P`-th root of unity
`ω = stereoUnit(t) ∈ ℚ(i)` for **every** integer modulus `P ≥ 3` and every precision `E ≥ 1`
via pure rational bisection on the upper-half-plane predicate `∀ 1 ≤ k ≤ P, Im((1 + i t)^k) > 0`:
1. `|ω|² = 1` **exactly** in `ℚ`.
2. `|ω^P - 1|² ≤ 1 / E²` (arbitrary rational precision).
3. `|ω^k - 1|² ≥ 1 / (32 P²)` for **all** `1 ≤ k < P` (uniform geometric separation!).
4. Approximate-exact geometric sum cancellation `|∑_{x=0}^{P-1} ω^{r x}|² ≤ (64 P^4) / E²` (`1 ≤ r < P`),
   all-modulus Parseval identity, and all-odd-prime quadratic Gauss sum `|G(r, b)|² ≤ p + ε`!

Powers BOTH Pillar 2 (Quantitative Furstenberg–Sárközy over `ℤ`) and Pillar 3
(All-Prime Peluse–Bourgain–Chang `|A|^12 ≤ C p^11` over `𝔽_p`).
-/

namespace Wave8Crowns.RationalFourier

open Wave8Crowns

/-! ### Section 1: Exact `GaussRat` Algebraic Laws & `normSq` Multiplicativity -/

def gEqv (z w : GaussRat) : Prop :=
  z.re ≈q w.re ∧ z.im ≈q w.im

infix:50 " ≈g " => gEqv

theorem gEqv_refl (z : GaussRat) : z ≈g z := ⟨QRat.eqv_refl _, QRat.eqv_refl _⟩
theorem gEqv_symm {z w : GaussRat} (h : z ≈g w) : w ≈g z := ⟨QRat.eqv_symm h.1, QRat.eqv_symm h.2⟩
theorem gEqv_trans {x y z : GaussRat} (h1 : x ≈g y) (h2 : y ≈g z) : x ≈g z :=
  ⟨QRat.eqv_trans h1.1 h2.1, QRat.eqv_trans h1.2 h2.2⟩

theorem gEqv_add_congr {a1 a2 b1 b2 : GaussRat} (ha : a1 ≈g a2) (hb : b1 ≈g b2) :
    a1 + b1 ≈g a2 + b2 :=
  ⟨QRat.eqv_add_congr ha.1 hb.1, QRat.eqv_add_congr ha.2 hb.2⟩

theorem gEqv_sub_congr {a1 a2 b1 b2 : GaussRat} (ha : a1 ≈g a2) (hb : b1 ≈g b2) :
    a1 - b1 ≈g a2 - b2 :=
  ⟨QRat.eqv_sub_congr ha.1 hb.1, QRat.eqv_sub_congr ha.2 hb.2⟩

theorem gEqv_mul_congr {a1 a2 b1 b2 : GaussRat} (ha : a1 ≈g a2) (hb : b1 ≈g b2) :
    a1 * b1 ≈g a2 * b2 :=
  ⟨QRat.eqv_sub_congr (QRat.eqv_mul_congr ha.1 hb.1) (QRat.eqv_mul_congr ha.2 hb.2),
   QRat.eqv_add_congr (QRat.eqv_mul_congr ha.1 hb.2) (QRat.eqv_mul_congr ha.2 hb.1)⟩

theorem gEqv_normSq_congr {z w : GaussRat} (h : z ≈g w) : z.normSq ≈q w.normSq :=
  QRat.eqv_add_congr (QRat.eqv_mul_congr h.1 h.1) (QRat.eqv_mul_congr h.2 h.2)

theorem gMul_comm (z w : GaussRat) : z * w ≈g w * z := by
  constructor
  · exact QRat.eqv_sub_congr (QRat.mul_comm_eqv _ _) (QRat.mul_comm_eqv _ _)
  · exact QRat.eqv_trans (QRat.add_comm_eqv _ _)
      (QRat.eqv_add_congr (QRat.mul_comm_eqv _ _) (QRat.mul_comm_eqv _ _))

theorem normSq_mul (z w : GaussRat) : (z * w).normSq ≈q z.normSq * w.normSq := by
  unfold GaussRat.normSq QRat.eqv
  change (((z.re.num * w.re.num) * ((z.im.den * w.im.den : Nat) : Int) -
      (z.im.num * w.im.num) * ((z.re.den * w.re.den : Nat) : Int)) *
      ((z.re.num * w.re.num) * ((z.im.den * w.im.den : Nat) : Int) -
      (z.im.num * w.im.num) * ((z.re.den * w.re.den : Nat) : Int)) *
      ((((z.re.den * w.im.den) * (z.im.den * w.re.den)) *
        ((z.re.den * w.im.den) * (z.im.den * w.re.den)) : Nat) : Int) +
      ((z.re.num * w.im.num) * ((z.im.den * w.re.den : Nat) : Int) +
      (z.im.num * w.re.num) * ((z.re.den * w.im.den : Nat) : Int)) *
      ((z.re.num * w.im.num) * ((z.im.den * w.re.den : Nat) : Int) +
      (z.im.num * w.re.num) * ((z.re.den * w.im.den : Nat) : Int)) *
      ((((z.re.den * w.re.den) * (z.im.den * w.im.den)) *
        ((z.re.den * w.re.den) * (z.im.den * w.im.den)) : Nat) : Int)) *
      ((((z.re.den * z.re.den) * (z.im.den * z.im.den)) *
        ((w.re.den * w.re.den) * (w.im.den * w.im.den)) : Nat) : Int) =
    (((z.re.num * z.re.num) * ((z.im.den * z.im.den : Nat) : Int) +
      (z.im.num * z.im.num) * ((z.re.den * z.re.den : Nat) : Int)) *
      ((w.re.num * w.re.num) * ((w.im.den * w.im.den : Nat) : Int) +
      (w.im.num * w.im.num) * ((w.re.den * w.re.den : Nat) : Int))) *
      (((((z.re.den * w.re.den) * (z.im.den * w.im.den)) *
        ((z.re.den * w.re.den) * (z.im.den * w.im.den))) *
        (((z.re.den * w.im.den) * (z.im.den * w.re.den)) *
        ((z.re.den * w.im.den) * (z.im.den * w.re.den))) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem normSq_pow_eq_one {z : GaussRat} (hz : z.normSq ≈q QRat.one) (k : Nat) :
    (z.pow k).normSq ≈q QRat.one := by
  induction k with
  | zero => simp [GaussRat.pow, GaussRat.one, GaussRat.normSq]; decide
  | succ m ih =>
    simp only [GaussRat.pow]
    have h1 := normSq_mul z (z.pow m)
    have h2 := QRat.eqv_mul_congr hz ih
    have h3 : QRat.one * QRat.one ≈q QRat.one := by decide
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)

/-- Exact four-term rational addition swap `(a + b) + (c + d) ≈q (a + c) + (b + d)`. -/
theorem qrat_add4_swap (a b c d : QRat) : (a + b) + (c + d) ≈q (a + c) + (b + d) := by
  unfold QRat.eqv
  change (((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int) +
      (c.num * (d.den : Int) + d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)) *
      (((a.den * c.den) * (b.den * d.den) : Nat) : Int)) =
    (((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) +
      (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)) *
      (((a.den * b.den) * (c.den * d.den) : Nat) : Int))
  simp only [Int.natCast_mul]; grind

/-- Exact parallelogram triangle inequality: `|z + w|² ≤ 2 |z|² + 2 |w|²`. -/
theorem normSq_add_le_two (z w : GaussRat) :
    (z + w).normSq ≤ QRat.ofInt 2 * z.normSq + QRat.ofInt 2 * w.normSq := by
  -- 2(|z|² + |w|²) - |z+w|² = |z - w|² ≥ 0!
  have hnn : QRat.zero ≤ (z - w).normSq := GaussRat.normSq_nonneg (z - w)
  have hpara : (z + w).normSq + (z - w).normSq ≈q
      QRat.ofInt 2 * z.normSq + QRat.ofInt 2 * w.normSq := by
    have hr : (z.re + w.re) * (z.re + w.re) + (z.re - w.re) * (z.re - w.re) ≈q
        QRat.ofInt 2 * (z.re * z.re) + QRat.ofInt 2 * (w.re * w.re) := by
      unfold QRat.eqv QRat.ofInt
      let a := z.re; let b := w.re
      change (((a.num * (b.den : Int) + b.num * (a.den : Int)) * (a.num * (b.den : Int) + b.num * (a.den : Int))) *
          (((a.den * b.den) * (a.den * b.den) : Nat) : Int) +
          ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (a.num * (b.den : Int) - b.num * (a.den : Int))) *
          (((a.den * b.den) * (a.den * b.den) : Nat) : Int)) *
          (((1 * (a.den * a.den)) * (1 * (b.den * b.den)) : Nat) : Int) =
        ((2 * (a.num * a.num)) * ((1 * (b.den * b.den) : Nat) : Int) +
          (2 * (b.num * b.num)) * ((1 * (a.den * a.den) : Nat) : Int)) *
          ((((a.den * b.den) * (a.den * b.den)) * ((a.den * b.den) * (a.den * b.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hi : (z.im + w.im) * (z.im + w.im) + (z.im - w.im) * (z.im - w.im) ≈q
        QRat.ofInt 2 * (z.im * z.im) + QRat.ofInt 2 * (w.im * w.im) := by
      unfold QRat.eqv QRat.ofInt
      let a := z.im; let b := w.im
      change (((a.num * (b.den : Int) + b.num * (a.den : Int)) * (a.num * (b.den : Int) + b.num * (a.den : Int))) *
          (((a.den * b.den) * (a.den * b.den) : Nat) : Int) +
          ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (a.num * (b.den : Int) - b.num * (a.den : Int))) *
          (((a.den * b.den) * (a.den * b.den) : Nat) : Int)) *
          (((1 * (a.den * a.den)) * (1 * (b.den * b.den)) : Nat) : Int) =
        ((2 * (a.num * a.num)) * ((1 * (b.den * b.den) : Nat) : Int) +
          (2 * (b.num * b.num)) * ((1 * (a.den * a.den) : Nat) : Int)) *
          ((((a.den * b.den) * (a.den * b.den)) * ((a.den * b.den) * (a.den * b.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    unfold GaussRat.normSq
    have hL := qrat_add4_swap ((z.re + w.re) * (z.re + w.re)) ((z.im + w.im) * (z.im + w.im))
      ((z.re - w.re) * (z.re - w.re)) ((z.im - w.im) * (z.im - w.im))
    have hR := QRat.eqv_trans
      (qrat_add4_swap (QRat.ofInt 2 * (z.re * z.re)) (QRat.ofInt 2 * (w.re * w.re))
        (QRat.ofInt 2 * (z.im * z.im)) (QRat.ofInt 2 * (w.im * w.im)))
      (QRat.eqv_add_congr (QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofInt 2) (z.re * z.re) (z.im * z.im)))
        (QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofInt 2) (w.re * w.re) (w.im * w.im))))
    exact QRat.eqv_trans hL (QRat.eqv_trans (QRat.eqv_add_congr hr hi) hR)
  have hle : (z + w).normSq + QRat.zero ≤ (z + w).normSq + (z - w).normSq :=
    QRat.add_le_add (QRat.le_refl _) hnn
  exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.le_of_eqv_right hle hpara)

/-- Exact finite sum of `GaussRat` over a `List`. -/
def gSum {α : Type} (l : List α) (f : α → GaussRat) : GaussRat :=
  match l with
  | [] => GaussRat.zero
  | x :: xs => f x + gSum xs f

/-- Exact weighted parallelogram inequality: `k * |z + w|² ≤ (k + 1) * (k * |z|² + |w|²)`. -/
theorem normSq_add_weighted (k : Nat) (z w : GaussRat) :
    QRat.ofNat k * (z + w).normSq ≤
    QRat.ofNat (k + 1) * (QRat.ofNat k * z.normSq + w.normSq) := by
  let kz : GaussRat := ⟨QRat.ofNat k * z.re, QRat.ofNat k * z.im⟩
  have hnn := GaussRat.normSq_nonneg (kz - w)
  have hre : (QRat.ofNat k * z.re - w.re) * (QRat.ofNat k * z.re - w.re) +
      QRat.ofNat k * ((z.re + w.re) * (z.re + w.re)) ≈q
      QRat.ofNat (k + 1) * (QRat.ofNat k * (z.re * z.re) + w.re * w.re) := by
    unfold QRat.eqv QRat.ofNat
    let a := z.re; let b := w.re
    change ((((k : Int) * a.num * (b.den : Int) - b.num * ((1 * a.den : Nat) : Int)) *
        ((k : Int) * a.num * (b.den : Int) - b.num * ((1 * a.den : Nat) : Int))) *
        ((1 * ((a.den * b.den) * (a.den * b.den)) : Nat) : Int) +
        ((k : Int) * ((a.num * (b.den : Int) + b.num * (a.den : Int)) *
        (a.num * (b.den : Int) + b.num * (a.den : Int)))) *
        ((((1 * a.den) * b.den) * ((1 * a.den) * b.den) : Nat) : Int)) *
        ((1 * ((1 * (a.den * a.den)) * (b.den * b.den)) : Nat) : Int) =
      (((k + 1 : Nat) : Int) * (((k : Int) * (a.num * a.num)) * ((b.den * b.den : Nat) : Int) +
        (b.num * b.num) * ((1 * (a.den * a.den) : Nat) : Int))) *
        (((((1 * a.den) * b.den) * ((1 * a.den) * b.den)) *
          (1 * ((a.den * b.den) * (a.den * b.den))) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  have him : (QRat.ofNat k * z.im - w.im) * (QRat.ofNat k * z.im - w.im) +
      QRat.ofNat k * ((z.im + w.im) * (z.im + w.im)) ≈q
      QRat.ofNat (k + 1) * (QRat.ofNat k * (z.im * z.im) + w.im * w.im) := by
    unfold QRat.eqv QRat.ofNat
    let a := z.im; let b := w.im
    change ((((k : Int) * a.num * (b.den : Int) - b.num * ((1 * a.den : Nat) : Int)) *
        ((k : Int) * a.num * (b.den : Int) - b.num * ((1 * a.den : Nat) : Int))) *
        ((1 * ((a.den * b.den) * (a.den * b.den)) : Nat) : Int) +
        ((k : Int) * ((a.num * (b.den : Int) + b.num * (a.den : Int)) *
        (a.num * (b.den : Int) + b.num * (a.den : Int)))) *
        ((((1 * a.den) * b.den) * ((1 * a.den) * b.den) : Nat) : Int)) *
        ((1 * ((1 * (a.den * a.den)) * (b.den * b.den)) : Nat) : Int) =
      (((k + 1 : Nat) : Int) * (((k : Int) * (a.num * a.num)) * ((b.den * b.den : Nat) : Int) +
        (b.num * b.num) * ((1 * (a.den * a.den) : Nat) : Int))) *
        (((((1 * a.den) * b.den) * ((1 * a.den) * b.den)) *
          (1 * ((a.den * b.den) * (a.den * b.den))) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  have hsum_id : (kz - w).normSq + QRat.ofNat k * (z + w).normSq ≈q
      QRat.ofNat (k + 1) * (QRat.ofNat k * z.normSq + w.normSq) := by
    unfold GaussRat.normSq
    have h1 := QRat.eqv_add_congr (QRat.eqv_refl (kz - w).normSq)
      (QRat.mul_add_eqv (QRat.ofNat k) ((z.re + w.re) * (z.re + w.re)) ((z.im + w.im) * (z.im + w.im)))
    have h2 := qrat_add4_swap ((kz.re - w.re) * (kz.re - w.re)) ((kz.im - w.im) * (kz.im - w.im))
      (QRat.ofNat k * ((z.re + w.re) * (z.re + w.re))) (QRat.ofNat k * ((z.im + w.im) * (z.im + w.im)))
    have h3 := QRat.eqv_add_congr hre him
    have h4 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat (k + 1))
      (QRat.ofNat k * (z.re * z.re) + w.re * w.re) (QRat.ofNat k * (z.im * z.im) + w.im * w.im))
    have h5 := QRat.eqv_trans
      (qrat_add4_swap (QRat.ofNat k * (z.re * z.re)) (w.re * w.re)
        (QRat.ofNat k * (z.im * z.im)) (w.im * w.im))
      (QRat.eqv_add_congr (QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat k) (z.re * z.re) (z.im * z.im)))
        (QRat.eqv_refl (w.re * w.re + w.im * w.im)))
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_trans h3 (QRat.eqv_trans h4 (QRat.eqv_mul_congr (QRat.eqv_refl _) h5))))
  have hle := QRat.add_le_add hnn (QRat.le_refl (QRat.ofNat k * (z + w).normSq))
  exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _)) (QRat.le_of_eqv_right hle hsum_id)

/-- Exact Cauchy–Schwarz for `GaussRat` finite sums:
    `|∑_{x ∈ l} f(x)|² ≤ l.length * ∑_{x ∈ l} |f(x)|²`! -/
theorem normSq_gSum_le {α : Type} (l : List α) (f : α → GaussRat) :
    (gSum l f).normSq ≤ QRat.ofNat l.length *
      (l.foldl (fun acc x => acc + (f x).normSq) QRat.zero) := by
  have hstep := normSq_add_weighted
  -- Convert foldl to recursive sum for clean induction:
  have hfold : ∀ (xs : List α) (init : QRat),
      xs.foldl (fun acc x => acc + (f x).normSq) init ≈q
      init + xs.foldl (fun acc x => acc + (f x).normSq) QRat.zero := by
    intro xs; induction xs with
    | nil => intro init; exact QRat.eqv_symm (QRat.add_zero_eqv init)
    | cons y ys ihy =>
      intro init
      simp only [List.foldl_cons]
      have h1 := ihy (init + (f y).normSq)
      have h2 := ihy (QRat.zero + (f y).normSq)
      have h3 := QRat.eqv_add_congr (QRat.eqv_refl init)
        (QRat.eqv_trans h2 (QRat.eqv_add_congr (QRat.zero_add_eqv _) (QRat.eqv_refl _)))
      exact QRat.eqv_trans h1 (QRat.eqv_trans (QRat.add_assoc_eqv _ _ _) (QRat.eqv_symm h3))
  induction l with
  | nil => simp only [gSum, List.length_nil, List.foldl_nil]; decide
  | cons x xs ih =>
    simp only [gSum, List.length_cons, List.foldl_cons]
    have hf_split : xs.foldl (fun acc y => acc + (f y).normSq) (QRat.zero + (f x).normSq) ≈q
        (f x).normSq + xs.foldl (fun acc y => acc + (f y).normSq) QRat.zero :=
      QRat.eqv_trans (hfold xs (QRat.zero + (f x).normSq))
        (QRat.eqv_add_congr (QRat.zero_add_eqv _) (QRat.eqv_refl _))
    cases xs with
    | nil =>
      simp only [gSum, List.length_nil, List.foldl_nil]
      have h1 : (f x + GaussRat.zero).normSq ≈q (f x).normSq := by
        apply gEqv_normSq_congr
        exact ⟨QRat.add_zero_eqv _, QRat.add_zero_eqv _⟩
      have h2 : (f x).normSq ≈q QRat.ofNat (0 + 1) * (QRat.zero + (f x).normSq) := by
        have s1 : QRat.ofNat 1 * (f x).normSq ≈q (f x).normSq := by
          unfold QRat.eqv QRat.ofNat
          let p := (f x).normSq
          change (1 * p.num) * (p.den : Int) = p.num * ((1 * p.den : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.zero_add_eqv _)) s1)
      exact QRat.le_of_eqv (QRat.eqv_trans h1 h2)
    | cons y ys =>
      let k := (y :: ys).length
      have hk_pos : (0 : Int) < (k : Int) := by simp [k]
      have hst := hstep k (f x) (gSum (y :: ys) f)
      have hmul_ih : QRat.ofNat k * (f x).normSq + (gSum (y :: ys) f).normSq ≤
          QRat.ofNat k * (f x).normSq + QRat.ofNat k * ((y :: ys).foldl (fun acc z => acc + (f z).normSq) QRat.zero) :=
        QRat.add_le_add (QRat.le_refl _) ih
      have hchain := QRat.le_trans hst
        (QRat.mul_le_mul_of_nonneg_left (show QRat.zero ≤ QRat.ofNat (k + 1) by
          change (0 : Int) * 1 ≤ ((k + 1 : Nat) : Int) * 1; omega) hmul_ih)
      have hdist : QRat.ofNat (k + 1) *
          (QRat.ofNat k * (f x).normSq + QRat.ofNat k * ((y :: ys).foldl (fun acc z => acc + (f z).normSq) QRat.zero)) ≈q
          QRat.ofNat k * (QRat.ofNat (k + 1) *
            ((f x).normSq + (y :: ys).foldl (fun acc z => acc + (f z).normSq) QRat.zero)) := by
        have s1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (k + 1)))
          (QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat k) (f x).normSq
            ((y :: ys).foldl (fun acc z => acc + (f z).normSq) QRat.zero)))
        have s2 : QRat.ofNat (k + 1) * (QRat.ofNat k *
            ((f x).normSq + (y :: ys).foldl (fun acc z => acc + (f z).normSq) QRat.zero)) ≈q
            QRat.ofNat k * (QRat.ofNat (k + 1) *
            ((f x).normSq + (y :: ys).foldl (fun acc z => acc + (f z).normSq) QRat.zero)) := by
          unfold QRat.eqv QRat.ofNat
          let S := (f x).normSq + (y :: ys).foldl (fun acc z => acc + (f z).normSq) QRat.zero
          change (((k + 1 : Nat) : Int) * ((k : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int) =
            ((k : Int) * (((k + 1 : Nat) : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans s1 s2
      have hfin := QRat.le_of_eqv_right hchain (QRat.eqv_trans hdist
        (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hf_split))))
      -- Cancel positive factor QRat.ofNat k!
      let A := (f x + gSum (y :: ys) f).normSq
      let B := QRat.ofNat (k + 1) * (y :: ys).foldl (fun acc z => acc + (f z).normSq) (QRat.zero + (f x).normSq)
      change ((k : Int) * A.num) * ((1 * B.den : Nat) : Int) ≤
        ((k : Int) * B.num) * ((1 * A.den : Nat) : Int) at hfin
      change A.num * (B.den : Int) ≤ B.num * (A.den : Int)
      simp only [Int.natCast_mul, Int.natCast_one] at hfin
      have hmul : (k : Int) * (A.num * (B.den : Int)) ≤ (k : Int) * (B.num * (A.den : Int)) := by grind
      exact Int.le_of_mul_le_mul_left hmul hk_pos

/-! ### Section 2: Constructive All-Modulus Rational `P`-th Root of Unity (`P ≥ 3`) via Bisection -/

/-- Complex integer-like Gaussian power `(1 + i * t)^k` in `ℚ(i)`. -/
def onePlusItPow (t : QRat) (k : Nat) : GaussRat :=
  (⟨QRat.one, t⟩ : GaussRat).pow k

/-- Decidable strict upper-half-plane predicate: `∀ 1 ≤ k ≤ P, Im((1 + i t)^k) > 0`. -/
def allStrictUpper (P : Nat) (t : QRat) : Bool :=
  (List.range P).all (fun j => decide (QRat.zero < (onePlusItPow t (j + 1)).im))

theorem allStrictUpper_iff (P : Nat) (t : QRat) :
    allStrictUpper P t = true ↔ ∀ k : Nat, 1 ≤ k → k ≤ P → QRat.zero < (onePlusItPow t k).im := by
  unfold allStrictUpper
  rw [List.all_eq_true]
  constructor
  · intro h k hk1 hkP
    have hj : k - 1 ∈ List.range P := List.mem_range.mpr (by omega)
    have hd := of_decide_eq_true (h (k - 1) hj)
    have heq : k - 1 + 1 = k := by omega
    rw [heq] at hd; exact hd
  · intro h j hj
    rw [List.mem_range] at hj
    exact decide_eq_true (h (j + 1) (by omega) (by omega))

/-- For small `t = 1 / (2 P)`, every `1 ≤ k ≤ P` keeps `(1 + i t)^k` strictly in the first quadrant
    (`Re > 0` and `Im > 0`). In fact, by induction `0 < Re` and `0 < Im ≤ k * t * Re`? Even simpler:
    `Re_k ≥ (1/2) * Re_0`? Even cleaner: prove `0 < Im_k ≤ (k / P) * Re_k` for `0 < t ≤ 1 / (2 P)`!
    Wait: check `Re_{k+1} = Re_k - t * Im_k ≥ (1 - k * t / P) Re_k ≥ (1 - 1/2) Re_k > 0`
    and `Im_{k+1} = Im_k + t * Re_k`:
    Check `Im_{k+1} / Re_{k+1} = (Im_k/Re_k + t) / (1 - t * Im_k/Re_k)`!
    For `0 < t ≤ 1 / (2 P)` and `r_k := Im_k / Re_k ≤ 2 k t ≤ 1`:
    - `1 - t * r_k ≥ 1 - t ≥ 1/2` (for `P ≥ 1`, `t ≤ 1/2`)
    - `(r_k + t) / (1 - t * r_k) ≤ (2kt + t) / (1 - 1/(2P))` — even simpler:
      with `t = 1 / (4 P)` and `r_k ≤ 2 k t ≤ 1/2`:
      `(2 k t + t) / (1 - t/2) ≤ 2 (k + 1) t` iff `2kt + t ≤ 2(k+1)t (1 - t/2) = 2kt + 2t - (k+1)t^2`
      iff `(k+1) t ≤ 1`, which holds for ALL `k < P` since `P * t = 1/4 < 1`!! -/
theorem onePlusIt_first_quadrant_small (P : Nat) (hP : 1 ≤ P) :
    let t := QRat.mkPos 1 (4 * P) (by omega)
    ∀ k : Nat, k ≤ P →
      QRat.zero < (onePlusItPow t k).re ∧
      QRat.zero ≤ (onePlusItPow t k).im ∧
      (onePlusItPow t k).im ≤ QRat.mkPos (2 * k) (4 * P) (by omega) * (onePlusItPow t k).re ∧
      (1 ≤ k → QRat.zero < (onePlusItPow t k).im) := by
  intro t k
  induction k with
  | zero =>
    intro _
    simp only [onePlusItPow, GaussRat.pow, GaussRat.one]
    refine ⟨by decide, QRat.le_refl _, ?_, fun h => by omega⟩
    change (0 : Int) * ((4 * P * 1 : Nat) : Int) ≤ (2 * (0 : Int) * 1) * 1; simp
  | succ j ih =>
    intro hj
    rcases ih (by omega) with ⟨hre_pos, him_nn, him_le, _⟩
    -- (1 + i t)^(j+1) = (1 + i t) * (1 + i t)^j:
    -- Re' = Re - t * Im, Im' = Im + t * Re!
    let z := onePlusItPow t j
    have hz_re : (onePlusItPow t (j + 1)).re = QRat.one * z.re - t * z.im := rfl
    have hz_im : (onePlusItPow t (j + 1)).im = QRat.one * z.im + t * z.re := rfl
    rw [hz_re, hz_im]
    -- Work directly with numerators & denominators of z.re and z.im!
    have hr_pos : 0 < z.re.num := by
      change (0 : Int) * (z.re.den : Int) < z.re.num * ((1 : Nat) : Int) at hre_pos
      simp at hre_pos; exact hre_pos
    have hi_nn : 0 ≤ z.im.num := by
      change (0 : Int) * (z.im.den : Int) ≤ z.im.num * ((1 : Nat) : Int) at him_nn
      simp at him_nn; exact him_nn
    have hbd : z.im.num * (((4 * P) * z.re.den : Nat) : Int) ≤
        ((2 * j : Nat) : Int) * z.re.num * (z.im.den : Int) := by
      change z.im.num * (((4 * P) * z.re.den : Nat) : Int) ≤
        ((2 * (j : Int)) * z.re.num) * (z.im.den : Int) at him_le
      simp only [Int.natCast_mul] at him_le ⊢; grind
    have hzd_r := QRat.den_int_pos z.re
    have hzd_i := QRat.den_int_pos z.im
    have h4P : (0 : Int) < (4 * P : Int) := by omega
    have h2j_le : (2 * j : Int) ≤ (2 * P : Int) := by omega
    -- First: Re' > 0 because t * Im ≤ (1/(4P)) * (2j/(4P)) * Re ≤ (1/8) * Re < Re!
    have hre'_pos : QRat.zero < QRat.one * z.re - t * z.im := by
      change (0 : Int) * (((1 * z.re.den) * ((4 * P) * z.im.den) : Nat) : Int) <
        ((1 * z.re.num) * (((4 * P) * z.im.den : Nat) : Int) -
          (1 * z.im.num) * ((1 * z.re.den : Nat) : Int)) * ((1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have h1 : z.im.num * (z.re.den : Int) * (4 * (P : Int)) ≤
          (2 * (j : Int)) * z.re.num * (z.im.den : Int) := by
        simp only [Int.natCast_mul] at hbd; grind
      have h2 : (2 * (j : Int)) * (z.re.num * (z.im.den : Int)) ≤
          (2 * (P : Int)) * (z.re.num * (z.im.den : Int)) :=
        Int.mul_le_mul_of_nonneg_right h2j_le (Int.mul_nonneg (Int.le_of_lt hr_pos) (Int.le_of_lt hzd_i))
      have h3 : (0 : Int) < (z.re.num * (z.im.den : Int)) * (4 * (P : Int)) :=
        Int.mul_pos (Int.mul_pos hr_pos hzd_i) h4P
      -- Note z.im.num * z.re.den * (4P) ≤ 2P * z.re.num * z.im.den < 16 P^2 * z.re.num * z.im.den!
      have h4 : (2 * (P : Int)) * (z.re.num * (z.im.den : Int)) <
          (16 * ((P : Int) * (P : Int))) * (z.re.num * (z.im.den : Int)) := by
        have hlt : 2 * (P : Int) < 16 * ((P : Int) * (P : Int)) := by
          have hP2 : (P : Int) ≤ (P : Int) * (P : Int) := by
            have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ (P : Int)) (by omega : (0 : Int) ≤ (P : Int))
            grind
          omega
        exact Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos hr_pos hzd_i)
      have h5 : (z.im.num * (z.re.den : Int)) * (4 * (P : Int)) <
          (z.re.num * (4 * (P : Int) * (z.im.den : Int))) * (4 * (P : Int)) := by grind
      have h6 := Int.lt_of_mul_lt_mul_right h5 (Int.le_of_lt h4P)
      have h4cast : ((4 : Nat) : Int) = 4 := rfl
      rw [h4cast]; grind
    -- Second: Im' > 0 because Im ≥ 0 and t * Re > 0!
    have him'_pos : QRat.zero < QRat.one * z.im + t * z.re := by
      change (0 : Int) * (((1 * z.im.den) * ((4 * P) * z.re.den) : Nat) : Int) <
        ((1 * z.im.num) * (((4 * P) * z.re.den : Nat) : Int) +
          (1 * z.re.num) * ((1 * z.im.den : Nat) : Int)) * ((1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have h4cast : ((4 : Nat) : Int) = 4 := rfl
      rw [h4cast]
      have h1 : 0 ≤ z.im.num * ((4 * (P : Int)) * (z.re.den : Int)) :=
        Int.mul_nonneg hi_nn (Int.mul_nonneg (Int.le_of_lt h4P) (Int.le_of_lt hzd_r))
      have h2 : 0 < z.re.num * (z.im.den : Int) := Int.mul_pos hr_pos hzd_i
      grind
    -- Third: Im' ≤ (2(j+1)/(4P)) * Re'  <=>  4P * (Im + Re/(4P)) ≤ 2(j+1) * (Re - Im/(4P))
    -- <=>  (4P + 2(j+1)/(4P)) * Im ≤ (2j + 1) * Re!
    -- From Im ≤ (2j/(4P)) * Re: LHS ≤ (2j + 4j(j+1)/(16 P^2)) * Re ≤ (2j + 4P^2/(16P^2)) * Re = (2j + 1/4) Re ≤ (2j+1) Re!!
    have him'_le : QRat.one * z.im + t * z.re ≤
        QRat.mkPos (2 * (j + 1)) (4 * P) (by omega) * (QRat.one * z.re - t * z.im) := by
      change ((1 * z.im.num) * (((4 * P) * z.re.den : Nat) : Int) +
          (1 * z.re.num) * ((1 * z.im.den : Nat) : Int)) *
          (((4 * P) * ((1 * z.re.den) * ((4 * P) * z.im.den)) : Nat) : Int) ≤
        ((2 * ((j + 1 : Nat) : Int)) * ((1 * z.re.num) * (((4 * P) * z.im.den : Nat) : Int) -
          (1 * z.im.num) * ((1 * z.re.den : Nat) : Int))) *
          (((1 * z.im.den) * ((4 * P) * z.re.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      have h4cast : ((4 : Nat) : Int) = 4 := rfl
      rw [h4cast]
      have hcore : ((16 * ((P : Int) * (P : Int)) + 2 * ((j : Int) + 1)) * (4 * (P : Int))) *
          (z.im.num * (z.re.den : Int)) ≤
          ((4 * (P : Int)) * (8 * (P : Int) * (j : Int) + 4 * (P : Int))) *
          (z.re.num * (z.im.den : Int)) := by
        have hstep1 : (16 * ((P : Int) * (P : Int)) + 2 * ((j : Int) + 1)) *
            (z.im.num * (z.re.den : Int) * (4 * (P : Int))) ≤
            (16 * ((P : Int) * (P : Int)) + 2 * ((j : Int) + 1)) *
            ((2 * (j : Int)) * (z.re.num * (z.im.den : Int))) := by
          have hpos : (0 : Int) ≤ 16 * ((P : Int) * (P : Int)) + 2 * ((j : Int) + 1) := by
            have := int_sq_nonneg (P : Int); omega
          have hbd' : z.im.num * (z.re.den : Int) * (4 * (P : Int)) ≤
              (2 * (j : Int)) * (z.re.num * (z.im.den : Int)) := by
            simp only [Int.natCast_mul] at hbd; rw [h4cast] at hbd; grind
          exact Int.mul_le_mul_of_nonneg_left hbd' hpos
        have hcoeff : (16 * ((P : Int) * (P : Int)) + 2 * ((j : Int) + 1)) * (2 * (j : Int)) ≤
            (4 * (P : Int)) * (8 * (P : Int) * (j : Int) + 4 * (P : Int)) := by
          have hjP : (j : Int) ≤ (P : Int) := by omega
          have hj1P : (j : Int) + 1 ≤ (P : Int) := by omega
          have hjj : (j : Int) * ((j : Int) + 1) ≤ (P : Int) * (P : Int) :=
            Int.mul_le_mul hjP hj1P (by omega) (by omega)
          have hdiff : (4 * (P : Int)) * (8 * (P : Int) * (j : Int) + 4 * (P : Int)) -
              (16 * ((P : Int) * (P : Int)) + 2 * ((j : Int) + 1)) * (2 * (j : Int)) =
              16 * ((P : Int) * (P : Int)) - 4 * ((j : Int) * ((j : Int) + 1)) := by grind
          have hPsq : 0 ≤ (P : Int) * (P : Int) := int_sq_nonneg (P : Int)
          omega
        have hstep2 := Int.mul_le_mul_of_nonneg_right hcoeff
          (Int.mul_nonneg (Int.le_of_lt hr_pos) (Int.le_of_lt hzd_i))
        grind
      have hcore2 : (16 * ((P : Int) * (P : Int)) + 2 * ((j : Int) + 1)) * (z.im.num * (z.re.den : Int)) ≤
          (8 * (P : Int) * (j : Int) + 4 * (P : Int)) * (z.re.num * (z.im.den : Int)) := by
        have hmul : (4 * (P : Int)) * ((16 * ((P : Int) * (P : Int)) + 2 * ((j : Int) + 1)) * (z.im.num * (z.re.den : Int))) ≤
            (4 * (P : Int)) * ((8 * (P : Int) * (j : Int) + 4 * (P : Int)) * (z.re.num * (z.im.den : Int))) := by grind
        exact Int.le_of_mul_le_mul_left hmul h4P
      have hfac_pos : 0 ≤ (4 * (P : Int)) * ((z.re.den : Int) * (z.im.den : Int)) :=
        Int.mul_nonneg (Int.le_of_lt h4P) (Int.mul_nonneg (Int.le_of_lt hzd_r) (Int.le_of_lt hzd_i))
      have hscaled := Int.mul_le_mul_of_nonneg_right hcore2 hfac_pos
      grind
    exact ⟨hre'_pos, QRat.le_of_lt him'_pos, him'_le, fun _ => him'_pos⟩

theorem allStrictUpper_small (P : Nat) (hP : 1 ≤ P) :
    allStrictUpper P (QRat.mkPos 1 (4 * P) (by omega)) = true := by
  rw [allStrictUpper_iff]
  intro k hk1 hkP
  exact (onePlusIt_first_quadrant_small P hP k hkP).2.2.2 hk1

theorem allStrictUpper_two_false (P : Nat) (hP : 3 ≤ P) :
    allStrictUpper P (QRat.ofInt 2) = false := by
  cases h : allStrictUpper P (QRat.ofInt 2) with
  | false => rfl
  | true =>
    exfalso
    have h3 := (allStrictUpper_iff P (QRat.ofInt 2)).mp h 3 (by omega) hP
    -- (1 + 2i)^3 = -11 - 2i has Im = -2 < 0!
    have hneg : ¬ QRat.zero < (onePlusItPow (QRat.ofInt 2) 3).im := by decide
    exact hneg h3

/-- Exact rational bisection step maintaining `allStrictUpper P a = true ∧ allStrictUpper P b = false`. -/
def bisectStep (P : Nat) (ab : QRat × QRat) : QRat × QRat :=
  let mid := (ab.1 + ab.2) * QRat.mkPos 1 2 (by omega)
  if allStrictUpper P mid then (mid, ab.2) else (ab.1, mid)

def bisectIter (P : Nat) : Nat → QRat × QRat → QRat × QRat
  | 0, ab => ab
  | n + 1, ab => bisectIter P n (bisectStep P ab)

theorem bisectIter_invariant (P : Nat) (n : Nat) (a b : QRat)
    (ha : allStrictUpper P a = true) (hb : allStrictUpper P b = false) (hab : a ≤ b) :
    let res := bisectIter P n (a, b)
    allStrictUpper P res.1 = true ∧ allStrictUpper P res.2 = false ∧
    a ≤ res.1 ∧ res.1 ≤ res.2 ∧ res.2 ≤ b ∧
    QRat.ofNat (2 ^ n) * (res.2 - res.1) ≈q b - a := by
  induction n generalizing a b with
  | zero =>
    refine ⟨ha, hb, QRat.le_refl _, hab, QRat.le_refl _, ?_⟩
    simp only [bisectIter, Nat.pow_zero]
    unfold QRat.eqv QRat.ofNat
    let d := b - a
    change (1 * d.num) * (d.den : Int) = d.num * ((1 * d.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  | succ k ih =>
    let mid := (a + b) * QRat.mkPos 1 2 (by omega)
    have ham : a ≤ mid := by
      change a.num * ((a.den * b.den * 2 : Nat) : Int) ≤
        ((a.num * (b.den : Int) + b.num * (a.den : Int)) * 1) * (a.den : Int)
      change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
      have had := QRat.den_int_pos a
      have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt had)
      simp only [Int.natCast_mul]; grind
    have hmb : mid ≤ b := by
      change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * 1) * (b.den : Int) ≤
        b.num * ((a.den * b.den * 2 : Nat) : Int)
      change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
      have hbd := QRat.den_int_pos b
      have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hbd)
      simp only [Int.natCast_mul]; grind
    have hstep_eq : bisectIter P (k + 1) (a, b) = bisectIter P k (bisectStep P (a, b)) := rfl
    rw [hstep_eq]
    unfold bisectStep
    dsimp only
    cases hmid : allStrictUpper P mid with
    | true =>
      simp only [ite_true]
      rcases ih mid b hmid hb hmb with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, QRat.le_trans ham h3, h4, h5, ?_⟩
      have hhalf : QRat.ofNat 2 * (b - mid) ≈q b - a := by
        unfold QRat.eqv QRat.ofNat
        change (2 * (b.num * (((a.den * b.den) * 2 : Nat) : Int) -
            ((a.num * (b.den : Int) + b.num * (a.den : Int)) * 1) * (b.den : Int))) *
            ((b.den * a.den : Nat) : Int) =
          (b.num * (a.den : Int) - a.num * (b.den : Int)) *
            ((1 * (b.den * ((a.den * b.den) * 2)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hpow : QRat.ofNat (2 ^ (k + 1)) * ((bisectIter P k (mid, b)).2 - (bisectIter P k (mid, b)).1) ≈q
          QRat.ofNat 2 * (QRat.ofNat (2 ^ k) * ((bisectIter P k (mid, b)).2 - (bisectIter P k (mid, b)).1)) := by
        unfold QRat.eqv QRat.ofNat
        let d := (bisectIter P k (mid, b)).2 - (bisectIter P k (mid, b)).1
        rw [Nat.pow_succ]
        change (((2 ^ k * 2 : Nat) : Int) * d.num) * ((1 * (1 * d.den) : Nat) : Int) =
          (2 * (((2 ^ k : Nat) : Int) * d.num)) * ((1 * d.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans hpow (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h6) hhalf)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rcases ih a mid ha hmid ham with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, h4, QRat.le_trans h5 hmb, ?_⟩
      have hhalf : QRat.ofNat 2 * (mid - a) ≈q b - a := by
        unfold QRat.eqv QRat.ofNat
        change (2 * (((a.num * (b.den : Int) + b.num * (a.den : Int)) * 1) * (a.den : Int) -
            a.num * (((a.den * b.den) * 2 : Nat) : Int))) *
            ((b.den * a.den : Nat) : Int) =
          (b.num * (a.den : Int) - a.num * (b.den : Int)) *
            ((1 * (((a.den * b.den) * 2) * a.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hpow : QRat.ofNat (2 ^ (k + 1)) * ((bisectIter P k (a, mid)).2 - (bisectIter P k (a, mid)).1) ≈q
          QRat.ofNat 2 * (QRat.ofNat (2 ^ k) * ((bisectIter P k (a, mid)).2 - (bisectIter P k (a, mid)).1)) := by
        unfold QRat.eqv QRat.ofNat
        let d := (bisectIter P k (a, mid)).2 - (bisectIter P k (a, mid)).1
        rw [Nat.pow_succ]
        change (((2 ^ k * 2 : Nat) : Int) * d.num) * ((1 * (1 * d.den) : Nat) : Int) =
          (2 * (((2 ^ k : Nat) : Int) * d.num)) * ((1 * d.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans hpow (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h6) hhalf)

/-- **Exact Stereographic Power Identity**: `1 - Re(stereoUnit(t)^k) = 2 I_k² / (R_k² + I_k²)`
    and `|stereoUnit(t)^k - 1|² = 4 I_k² / (R_k² + I_k²)` where `R_k + i I_k = (1 + i t)^k`! -/
theorem stereoUnit_pow_sub_one_normSq (t : QRat) (k : Nat) :
    ((GaussRat.stereoUnit t).pow k - GaussRat.one).normSq * (onePlusItPow t k).normSq ≈q
      QRat.ofInt 4 * ((onePlusItPow t k).im * (onePlusItPow t k).im) := by
  -- Prove first that stereoUnit(t) * (1 + t²) ≈g (1 + i t)²!
  -- Actually even cleaner: for z = 1 + i t, z.normSq = 1 + t², and
  -- stereoUnit(t) * (ofQRat (1 + t²)) ≈g z * z!
  -- By induction on k: stereoUnit(t)^k * (ofQRat (z.normSq^k)) ≈g z^k * z^k!
  -- Wait: z.normSq^k = (z^k).normSq = R_k² + I_k²!
  -- So if w = stereoUnit(t)^k and Z = z^k = (R, I), then:
  -- w * (R² + I²) ≈g (R² - I², 2 R I), so
  -- (w - 1) * (R² + I²) ≈g (-2 I², 2 R I), whose normSq is
  -- 4 I^4 + 4 R² I² = 4 I² (R² + I²)!
  -- Dividing by (R² + I²) > 0 gives |(w - 1)|² * (R² + I²) ≈q 4 I²!!
  let z : GaussRat := ⟨QRat.one, t⟩
  let u := GaussRat.stereoUnit t
  have hbase : ∀ m : Nat,
      (u.pow m).re * (onePlusItPow t m).normSq ≈q
        (onePlusItPow t m).re * (onePlusItPow t m).re - (onePlusItPow t m).im * (onePlusItPow t m).im ∧
      (u.pow m).im * (onePlusItPow t m).normSq ≈q
        QRat.ofInt 2 * ((onePlusItPow t m).re * (onePlusItPow t m).im) := by
    intro m
    induction m with
    | zero =>
      simp only [GaussRat.pow, onePlusItPow, GaussRat.one, GaussRat.normSq]
      constructor <;> decide
    | succ j ih =>
      -- (u * u^j) * (|z|² * |z^j|²) = (u * |z|²) * (u^j * |z^j|²) = z² * (z^j)² = (z^(j+1))²!
      have hu1 : u.re * z.normSq ≈q z.re * z.re - z.im * z.im ∧
                 u.im * z.normSq ≈q QRat.ofInt 2 * (z.re * z.im) := by
        unfold u z GaussRat.stereoUnit GaussRat.normSq QRat.eqv QRat.one QRat.ofInt
        have hd := QRat.den_int_pos t
        have h1 := Int.mul_pos hd hd
        have h2 := int_sq_nonneg t.num
        have hD : 0 < (t.den : Int) * (t.den : Int) + t.num * t.num := by omega
        have hcast : (((t.den : Int) * (t.den : Int) + t.num * t.num).toNat : Int) =
            (t.den : Int) * (t.den : Int) + t.num * t.num := Int.toNat_of_nonneg (Int.le_of_lt hD)
        constructor
        · change (((t.den : Int) * (t.den : Int) - t.num * t.num) *
              ((1 * 1) * ((t.den * t.den : Nat) : Int) + (t.num * t.num) * ((1 * 1 : Nat) : Int))) *
              (((1 * 1) * (t.den * t.den) : Nat) : Int) =
            ((1 * 1) * ((t.den * t.den : Nat) : Int) - (t.num * t.num) * ((1 * 1 : Nat) : Int)) *
              ((((t.den : Int) * (t.den : Int) + t.num * t.num).toNat * ((1 * 1) * (t.den * t.den)) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one, hcast]; grind
        · change ((2 * (t.den : Int) * t.num) *
              ((1 * 1) * ((t.den * t.den : Nat) : Int) + (t.num * t.num) * ((1 * 1 : Nat) : Int))) *
              ((1 * (1 * t.den) : Nat) : Int) =
            (2 * (1 * t.num)) *
              ((((t.den : Int) * (t.den : Int) + t.num * t.num).toNat * ((1 * 1) * (t.den * t.den)) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one, hcast]; grind
      -- Now multiply complex-wise: let A = u, B = u^j, |z|² = n1, |z^j|² = n2, z = (a, b), z^j = (c, d):
      -- (A*B).re * (n1*n2) = (A.re*n1)*(B.re*n2) - (A.im*n1)*(B.im*n2)
      --                    = (a²-b²)(c²-d²) - (2ab)(2cd) = (ac-bd)² - (ad+bc)²!
      -- (A*B).im * (n1*n2) = (A.re*n1)*(B.im*n2) + (A.im*n1)*(B.re*n2)
      --                    = (a²-b²)(2cd) + (2ab)(c²-d²) = 2(ac-bd)(ad+bc)!
      have hnorm : (onePlusItPow t (j + 1)).normSq ≈q z.normSq * (onePlusItPow t j).normSq :=
        normSq_mul z (onePlusItPow t j)
      let A := u; let B := u.pow j
      let n1 := z.normSq; let n2 := (onePlusItPow t j).normSq
      let a := z.re; let b := z.im
      let c := (onePlusItPow t j).re; let d := (onePlusItPow t j).im
      constructor
      · have s1 : (A * B).re * (onePlusItPow t (j + 1)).normSq ≈q
            (A.re * n1) * (B.re * n2) - (A.im * n1) * (B.im * n2) := by
          have t1 := QRat.eqv_mul_congr (QRat.eqv_refl (A * B).re) hnorm
          have t2 : (A.re * B.re - A.im * B.im) * (n1 * n2) ≈q
              (A.re * n1) * (B.re * n2) - (A.im * n1) * (B.im * n2) := by
            unfold QRat.eqv
            change (((A.re.num * B.re.num) * ((A.im.den * B.im.den : Nat) : Int) -
                (A.im.num * B.im.num) * ((A.re.den * B.re.den : Nat) : Int)) * (n1.num * n2.num)) *
                ((((A.re.den * n1.den) * (B.re.den * n2.den)) * ((A.im.den * n1.den) * (B.im.den * n2.den)) : Nat) : Int) =
              (((A.re.num * n1.num) * (B.re.num * n2.num)) * (((A.im.den * n1.den) * (B.im.den * n2.den) : Nat) : Int) -
                ((A.im.num * n1.num) * (B.im.num * n2.num)) * (((A.re.den * n1.den) * (B.re.den * n2.den) : Nat) : Int)) *
                ((((A.re.den * B.re.den) * (A.im.den * B.im.den)) * (n1.den * n2.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_trans t1 t2
        have s2 := QRat.eqv_sub_congr (QRat.eqv_mul_congr hu1.1 ih.1) (QRat.eqv_mul_congr hu1.2 ih.2)
        have s3 : (a * a - b * b) * (c * c - d * d) - (QRat.ofInt 2 * (a * b)) * (QRat.ofInt 2 * (c * d)) ≈q
            (a * c - b * d) * (a * c - b * d) - (a * d + b * c) * (a * d + b * c) := by
          unfold QRat.eqv QRat.ofInt
          change ((((a.num * a.num) * ((b.den * b.den : Nat) : Int) - (b.num * b.num) * ((a.den * a.den : Nat) : Int)) *
              ((c.num * c.num) * ((d.den * d.den : Nat) : Int) - (d.num * d.num) * ((c.den * c.den : Nat) : Int))) *
              (((1 * (a.den * b.den)) * (1 * (c.den * d.den)) : Nat) : Int) -
              ((2 * (a.num * b.num)) * (2 * (c.num * d.num))) *
              ((((a.den * a.den) * (b.den * b.den)) * ((c.den * c.den) * (d.den * d.den)) : Nat) : Int)) *
              (((((a.den * c.den) * (b.den * d.den)) * ((a.den * c.den) * (b.den * d.den))) *
                (((a.den * d.den) * (b.den * c.den)) * ((a.den * d.den) * (b.den * c.den))) : Nat) : Int) =
            ((((a.num * c.num) * ((b.den * d.den : Nat) : Int) - (b.num * d.num) * ((a.den * c.den : Nat) : Int)) *
              ((a.num * c.num) * ((b.den * d.den : Nat) : Int) - (b.num * d.num) * ((a.den * c.den : Nat) : Int))) *
              ((((a.den * d.den) * (b.den * c.den)) * ((a.den * d.den) * (b.den * c.den)) : Nat) : Int) -
              (((a.num * d.num) * ((b.den * c.den : Nat) : Int) + (b.num * c.num) * ((a.den * d.den : Nat) : Int)) *
              ((a.num * d.num) * ((b.den * c.den : Nat) : Int) + (b.num * c.num) * ((a.den * d.den : Nat) : Int))) *
              ((((a.den * c.den) * (b.den * d.den)) * ((a.den * c.den) * (b.den * d.den)) : Nat) : Int)) *
              (((((a.den * a.den) * (b.den * b.den)) * ((c.den * c.den) * (d.den * d.den))) *
                ((1 * (a.den * b.den)) * (1 * (c.den * d.den))) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
      · have s1 : (A * B).im * (onePlusItPow t (j + 1)).normSq ≈q
            (A.re * n1) * (B.im * n2) + (A.im * n1) * (B.re * n2) := by
          have t1 := QRat.eqv_mul_congr (QRat.eqv_refl (A * B).im) hnorm
          have t2 : (A.re * B.im + A.im * B.re) * (n1 * n2) ≈q
              (A.re * n1) * (B.im * n2) + (A.im * n1) * (B.re * n2) := by
            unfold QRat.eqv
            change (((A.re.num * B.im.num) * ((A.im.den * B.re.den : Nat) : Int) +
                (A.im.num * B.re.num) * ((A.re.den * B.im.den : Nat) : Int)) * (n1.num * n2.num)) *
                ((((A.re.den * n1.den) * (B.im.den * n2.den)) * ((A.im.den * n1.den) * (B.re.den * n2.den)) : Nat) : Int) =
              (((A.re.num * n1.num) * (B.im.num * n2.num)) * (((A.im.den * n1.den) * (B.re.den * n2.den) : Nat) : Int) +
                ((A.im.num * n1.num) * (B.re.num * n2.num)) * (((A.re.den * n1.den) * (B.im.den * n2.den) : Nat) : Int)) *
                ((((A.re.den * B.im.den) * (A.im.den * B.re.den)) * (n1.den * n2.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_trans t1 t2
        have s2 := QRat.eqv_add_congr (QRat.eqv_mul_congr hu1.1 ih.2) (QRat.eqv_mul_congr hu1.2 ih.1)
        have s3 : (a * a - b * b) * (QRat.ofInt 2 * (c * d)) + (QRat.ofInt 2 * (a * b)) * (c * c - d * d) ≈q
            QRat.ofInt 2 * ((a * c - b * d) * (a * d + b * c)) := by
          unfold QRat.eqv QRat.ofInt
          change ((((a.num * a.num) * ((b.den * b.den : Nat) : Int) - (b.num * b.num) * ((a.den * a.den : Nat) : Int)) *
              (2 * (c.num * d.num))) * (((1 * (a.den * b.den)) * ((c.den * c.den) * (d.den * d.den)) : Nat) : Int) +
              ((2 * (a.num * b.num)) * ((c.num * c.num) * ((d.den * d.den : Nat) : Int) - (d.num * d.num) * ((c.den * c.den : Nat) : Int))) *
              ((((a.den * a.den) * (b.den * b.den)) * (1 * (c.den * d.den)) : Nat) : Int)) *
              ((1 * (((a.den * c.den) * (b.den * d.den)) * ((a.den * d.den) * (b.den * c.den))) : Nat) : Int) =
            (2 * (((a.num * c.num) * ((b.den * d.den : Nat) : Int) - (b.num * d.num) * ((a.den * c.den : Nat) : Int)) *
              ((a.num * d.num) * ((b.den * c.den : Nat) : Int) + (b.num * c.num) * ((a.den * d.den : Nat) : Int)))) *
              (((((a.den * a.den) * (b.den * b.den)) * (1 * (c.den * d.den))) *
                ((1 * (a.den * b.den)) * ((c.den * c.den) * (d.den * d.den))) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
  -- Now since |u^k|² = 1, |u^k - 1|² = (u^k.re - 1)² + u^k.im² = |u^k|² - 2 u^k.re + 1 = 2 - 2 u^k.re!
  -- Multiply by |z^k|² = R² + I²: 2(R² + I²) - 2(R² - I²) = 4 I²!!
  have hunit : (u.pow k).normSq ≈q QRat.one :=
    normSq_pow_eq_one (GaussRat.stereoUnit_normSq_eq_one t) k
  have hre_k := (hbase k).1
  let w := u.pow k
  let R := (onePlusItPow t k).re
  let I := (onePlusItPow t k).im
  have hsub1 : (w - GaussRat.one).normSq ≈q QRat.ofInt 2 - QRat.ofInt 2 * w.re := by
    have hexp : (w - GaussRat.one).normSq ≈q w.normSq + QRat.one - QRat.ofInt 2 * w.re := by
      unfold GaussRat.normSq QRat.eqv GaussRat.one QRat.one QRat.zero QRat.ofInt
      change (((w.re.num * 1 - 1 * (w.re.den : Int)) * (w.re.num * 1 - 1 * (w.re.den : Int))) *
          (((w.im.den * 1) * (w.im.den * 1) : Nat) : Int) +
          ((w.im.num * 1 - 0 * (w.im.den : Int)) * (w.im.num * 1 - 0 * (w.im.den : Int))) *
          (((w.re.den * 1) * (w.re.den * 1) : Nat) : Int)) *
          (((((w.re.den * w.re.den) * (w.im.den * w.im.den)) * 1) * (1 * w.re.den) : Nat) : Int) =
        ((((w.re.num * w.re.num) * ((w.im.den * w.im.den : Nat) : Int) +
          (w.im.num * w.im.num) * ((w.re.den * w.re.den : Nat) : Int)) * 1 +
          1 * (((w.re.den * w.re.den) * (w.im.den * w.im.den) : Nat) : Int)) * ((1 * w.re.den : Nat) : Int) -
          (2 * w.re.num) * ((((w.re.den * w.re.den) * (w.im.den * w.im.den)) * 1 : Nat) : Int)) *
          ((((w.re.den * 1) * (w.re.den * 1)) * ((w.im.den * 1) * (w.im.den * 1)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h2 : w.normSq + QRat.one ≈q QRat.ofInt 2 :=
      QRat.eqv_trans (QRat.eqv_add_congr hunit (QRat.eqv_refl _)) (by decide)
    exact QRat.eqv_trans hexp (QRat.eqv_sub_congr h2 (QRat.eqv_refl _))
  have hmul_sub := QRat.eqv_mul_congr hsub1 (QRat.eqv_refl (onePlusItPow t k).normSq)
  have hdist : (QRat.ofInt 2 - QRat.ofInt 2 * w.re) * (onePlusItPow t k).normSq ≈q
      QRat.ofInt 2 * (onePlusItPow t k).normSq - QRat.ofInt 2 * (w.re * (onePlusItPow t k).normSq) := by
    unfold QRat.eqv QRat.ofInt
    let N := (onePlusItPow t k).normSq
    change ((2 * ((1 * w.re.den : Nat) : Int) - (2 * w.re.num) * 1) * N.num) *
        (((1 * N.den) * (1 * (w.re.den * N.den)) : Nat) : Int) =
      ((2 * N.num) * ((1 * (w.re.den * N.den) : Nat) : Int) -
        (2 * (w.re.num * N.num)) * ((1 * N.den : Nat) : Int)) *
        (((1 * (1 * w.re.den)) * N.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hplug := QRat.eqv_sub_congr (QRat.eqv_refl (QRat.ofInt 2 * (onePlusItPow t k).normSq))
    (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofInt 2)) hre_k)
  have hfinal : QRat.ofInt 2 * (R * R + I * I) - QRat.ofInt 2 * (R * R - I * I) ≈q
      QRat.ofInt 4 * (I * I) := by
    unfold QRat.eqv QRat.ofInt
    change ((2 * ((R.num * R.num) * ((I.den * I.den : Nat) : Int) + (I.num * I.num) * ((R.den * R.den : Nat) : Int))) *
        ((1 * ((R.den * R.den) * (I.den * I.den)) : Nat) : Int) -
        (2 * ((R.num * R.num) * ((I.den * I.den : Nat) : Int) - (I.num * I.num) * ((R.den * R.den : Nat) : Int))) *
        ((1 * ((R.den * R.den) * (I.den * I.den)) : Nat) : Int)) *
        ((1 * (I.den * I.den) : Nat) : Int) =
      (4 * (I.num * I.num)) *
        (((1 * ((R.den * R.den) * (I.den * I.den))) * (1 * ((R.den * R.den) * (I.den * I.den))) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.eqv_trans hmul_sub (QRat.eqv_trans hdist (QRat.eqv_trans hplug hfinal))

/-- Lower bound `(onePlusItPow t k).normSq ≥ 1` for every `t : QRat` and `k : Nat`. -/
theorem onePlusItPow_normSq_ge_one (t : QRat) (k : Nat) :
    QRat.one ≤ (onePlusItPow t k).normSq := by
  induction k with
  | zero => simp [onePlusItPow, GaussRat.pow, GaussRat.one, GaussRat.normSq]; decide
  | succ j ih =>
    have hmul := normSq_mul ⟨QRat.one, t⟩ (onePlusItPow t j)
    have hbase : QRat.one ≤ (⟨QRat.one, t⟩ : GaussRat).normSq := by
      unfold GaussRat.normSq
      have h1 : QRat.one * QRat.one ≈q QRat.one := by decide
      have h2 := QRat.sq_nonneg t
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
        (QRat.add_le_add (QRat.le_of_eqv (QRat.eqv_symm h1)) h2)
    have hprod := QRat.mul_le_mul_of_nonneg_left (show QRat.zero ≤ QRat.one by decide) ih
    have hprod2 : QRat.one * (onePlusItPow t j).normSq ≤
        (⟨QRat.one, t⟩ : GaussRat).normSq * (onePlusItPow t j).normSq := by
      have hnn := GaussRat.normSq_nonneg (onePlusItPow t j)
      have hc := QRat.mul_le_mul_of_nonneg_left hnn hbase
      exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right hc (QRat.mul_comm_eqv _ _))
    have h11 : QRat.one ≈q QRat.one * QRat.one := by decide
    exact QRat.le_of_eqv_right (QRat.le_trans (QRat.le_of_eqv_left h11 hprod) hprod2) (QRat.eqv_symm hmul)

/-- Upper bound `(onePlusItPow t k).normSq ≤ 5^k` whenever `0 ≤ t ≤ 2`. -/
theorem onePlusItPow_normSq_le_pow5 {t : QRat} (ht0 : QRat.zero ≤ t) (ht2 : t ≤ QRat.ofInt 2) (k : Nat) :
    (onePlusItPow t k).normSq ≤ QRat.ofNat (5 ^ k) := by
  induction k with
  | zero => simp [onePlusItPow, GaussRat.pow, GaussRat.one, GaussRat.normSq]; decide
  | succ j ih =>
    have hmul := normSq_mul ⟨QRat.one, t⟩ (onePlusItPow t j)
    have hbase : (⟨QRat.one, t⟩ : GaussRat).normSq ≤ QRat.ofNat 5 := by
      unfold GaussRat.normSq QRat.one QRat.ofNat QRat.ofInt
      change (0 : Int) * (t.den : Int) ≤ t.num * 1 at ht0
      change t.num * 1 ≤ 2 * (t.den : Int) at ht2
      change ((1 * 1) * ((t.den * t.den : Nat) : Int) + (t.num * t.num) * ((1 * 1 : Nat) : Int)) * 1 ≤
        5 * (((1 * 1) * (t.den * t.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one] at ht0 ht2 ⊢
      have ht2' : t.num ≤ 2 * (t.den : Int) := by omega
      have hsq : t.num * t.num ≤ (2 * (t.den : Int)) * (2 * (t.den : Int)) :=
        Int.mul_le_mul ht2' ht2' (by omega) (by have := QRat.den_int_pos t; omega)
      grind
    have h1 : (⟨QRat.one, t⟩ : GaussRat).normSq * (onePlusItPow t j).normSq ≤
        (⟨QRat.one, t⟩ : GaussRat).normSq * QRat.ofNat (5 ^ j) :=
      QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) ih
    have h2 : (⟨QRat.one, t⟩ : GaussRat).normSq * QRat.ofNat (5 ^ j) ≤
        QRat.ofNat 5 * QRat.ofNat (5 ^ j) := by
      have hpos : QRat.zero ≤ QRat.ofNat (5 ^ j) := by
        change (0 : Int) * 1 ≤ ((5 ^ j : Nat) : Int) * 1
        have := Int.natCast_nonneg (5 ^ j); omega
      exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hpos hbase) (QRat.mul_comm_eqv _ _))
    have h3 : QRat.ofNat 5 * QRat.ofNat (5 ^ j) ≈q QRat.ofNat (5 ^ (j + 1)) := by
      unfold QRat.eqv QRat.ofNat; rw [Nat.pow_succ]
      change (5 * ((5 ^ j : Nat) : Int)) * 1 = ((5 ^ j * 5 : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hmul (QRat.le_trans h1 (QRat.le_of_eqv_right h2 h3))

/-! ### Part 2: `GaussRat` Equivalence & Ring Laws -/

theorem GaussRat.eqv_refl (z : GaussRat) : z ≈g z := gEqv_refl z
theorem GaussRat.eqv_symm {z w : GaussRat} (h : z ≈g w) : w ≈g z := gEqv_symm h
theorem GaussRat.eqv_trans {x y z : GaussRat} (h1 : x ≈g y) (h2 : y ≈g z) : x ≈g z := gEqv_trans h1 h2

theorem GaussRat.eqv_add_congr {a1 a2 b1 b2 : GaussRat} (ha : a1 ≈g a2) (hb : b1 ≈g b2) :
    a1 + b1 ≈g a2 + b2 := gEqv_add_congr ha hb

theorem GaussRat.eqv_sub_congr {a1 a2 b1 b2 : GaussRat} (ha : a1 ≈g a2) (hb : b1 ≈g b2) :
    a1 - b1 ≈g a2 - b2 := gEqv_sub_congr ha hb

theorem GaussRat.eqv_mul_congr {a1 a2 b1 b2 : GaussRat} (ha : a1 ≈g a2) (hb : b1 ≈g b2) :
    a1 * b1 ≈g a2 * b2 := gEqv_mul_congr ha hb

theorem GaussRat.eqv_conj_congr {z w : GaussRat} (h : z ≈g w) : z.conj ≈g w.conj :=
  ⟨h.1, QRat.eqv_neg_congr h.2⟩

theorem GaussRat.eqv_pow_congr {z w : GaussRat} (h : z ≈g w) (n : Nat) : z.pow n ≈g w.pow n := by
  induction n with
  | zero => exact GaussRat.eqv_refl _
  | succ k ih => exact GaussRat.eqv_mul_congr h ih

theorem GaussRat.normSq_eqv_congr {z w : GaussRat} (h : z ≈g w) : z.normSq ≈q w.normSq :=
  gEqv_normSq_congr h

theorem GaussRat.add_comm_eqv (z w : GaussRat) : z + w ≈g w + z :=
  ⟨QRat.add_comm_eqv _ _, QRat.add_comm_eqv _ _⟩

theorem GaussRat.add_assoc_eqv (a b c : GaussRat) : (a + b) + c ≈g a + (b + c) :=
  ⟨QRat.add_assoc_eqv _ _ _, QRat.add_assoc_eqv _ _ _⟩

theorem GaussRat.zero_add_eqv (z : GaussRat) : GaussRat.zero + z ≈g z :=
  ⟨QRat.zero_add_eqv _, QRat.zero_add_eqv _⟩

theorem GaussRat.add_zero_eqv (z : GaussRat) : z + GaussRat.zero ≈g z :=
  ⟨QRat.add_zero_eqv _, QRat.add_zero_eqv _⟩

theorem GaussRat.sub_self_eqv (z : GaussRat) : z - z ≈g GaussRat.zero :=
  ⟨QRat.sub_self_eqv _, QRat.sub_self_eqv _⟩

theorem GaussRat.mul_comm_eqv (z w : GaussRat) : z * w ≈g w * z :=
  ⟨QRat.eqv_sub_congr (QRat.mul_comm_eqv _ _) (QRat.mul_comm_eqv _ _),
   QRat.eqv_trans (QRat.add_comm_eqv _ _) (QRat.eqv_add_congr (QRat.mul_comm_eqv _ _) (QRat.mul_comm_eqv _ _))⟩

theorem GaussRat.one_mul_eqv (z : GaussRat) : GaussRat.one * z ≈g z := by
  constructor
  · unfold QRat.eqv GaussRat.one QRat.one QRat.zero
    change ((1 * z.re.num) * ((1 * z.im.den : Nat) : Int) - (0 * z.im.num) * ((1 * z.re.den : Nat) : Int)) *
        (z.re.den : Int) = z.re.num * (((1 * z.re.den) * (1 * z.im.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  · unfold QRat.eqv GaussRat.one QRat.one QRat.zero
    change ((1 * z.im.num) * ((1 * z.re.den : Nat) : Int) + (0 * z.re.num) * ((1 * z.im.den : Nat) : Int)) *
        (z.im.den : Int) = z.im.num * (((1 * z.im.den) * (1 * z.re.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind

theorem GaussRat.mul_one_eqv (z : GaussRat) : z * GaussRat.one ≈g z :=
  GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (GaussRat.one_mul_eqv z)

theorem GaussRat.mul_add_eqv (a b c : GaussRat) : a * (b + c) ≈g a * b + a * c := by
  constructor
  · have h1 := QRat.mul_add_eqv a.re b.re c.re
    have h2 := QRat.mul_add_eqv a.im b.im c.im
    have h3 : (a.re * b.re + a.re * c.re) - (a.im * b.im + a.im * c.im) ≈q
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im) := by
      let x1 := a.re * b.re; let x2 := a.re * c.re; let y1 := a.im * b.im; let y2 := a.im * c.im
      unfold QRat.eqv
      change ((x1.num * (x2.den : Int) + x2.num * (x1.den : Int)) * ((y1.den * y2.den : Nat) : Int) -
          (y1.num * (y2.den : Int) + y2.num * (y1.den : Int)) * ((x1.den * x2.den : Nat) : Int)) *
          (((x1.den * y1.den) * (x2.den * y2.den) : Nat) : Int) =
        ((x1.num * (y1.den : Int) - y1.num * (x1.den : Int)) * ((x2.den * y2.den : Nat) : Int) +
          (x2.num * (y2.den : Int) - y2.num * (x2.den : Int)) * ((x1.den * y1.den : Nat) : Int)) *
          (((x1.den * x2.den) * (y1.den * y2.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans (QRat.eqv_sub_congr h1 h2) h3
  · have h1 := QRat.mul_add_eqv a.re b.im c.im
    have h2 := QRat.mul_add_eqv a.im b.re c.re
    exact QRat.eqv_trans (QRat.eqv_add_congr h1 h2)
      (qrat_add4_swap (a.re * b.im) (a.re * c.im) (a.im * b.re) (a.im * c.re))

theorem GaussRat.mul_sub_eqv (a b c : GaussRat) : a * (b - c) ≈g a * b - a * c := by
  have hsub : ∀ x y z : QRat, x * (y - z) ≈q x * y - x * z := by
    intro x y z; unfold QRat.eqv
    change (x.num * (y.num * (z.den : Int) - z.num * (y.den : Int))) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
      ((x.num * y.num) * ((x.den * z.den : Nat) : Int) - (x.num * z.num) * ((x.den * y.den : Nat) : Int)) *
      ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  constructor
  · have h1 := hsub a.re b.re c.re
    have h2 := hsub a.im b.im c.im
    have h3 : (a.re * b.re - a.re * c.re) - (a.im * b.im - a.im * c.im) ≈q
        (a.re * b.re - a.im * b.im) - (a.re * c.re - a.im * c.im) := by
      let x1 := a.re * b.re; let x2 := a.re * c.re; let y1 := a.im * b.im; let y2 := a.im * c.im
      unfold QRat.eqv
      change ((x1.num * (x2.den : Int) - x2.num * (x1.den : Int)) * ((y1.den * y2.den : Nat) : Int) -
          (y1.num * (y2.den : Int) - y2.num * (y1.den : Int)) * ((x1.den * x2.den : Nat) : Int)) *
          (((x1.den * y1.den) * (x2.den * y2.den) : Nat) : Int) =
        ((x1.num * (y1.den : Int) - y1.num * (x1.den : Int)) * ((x2.den * y2.den : Nat) : Int) -
          (x2.num * (y2.den : Int) - y2.num * (x2.den : Int)) * ((x1.den * y1.den : Nat) : Int)) *
          (((x1.den * x2.den) * (y1.den * y2.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans (QRat.eqv_sub_congr h1 h2) h3
  · have h1 := hsub a.re b.im c.im
    have h2 := hsub a.im b.re c.re
    have h3 : (a.re * b.im - a.re * c.im) + (a.im * b.re - a.im * c.re) ≈q
        (a.re * b.im + a.im * b.re) - (a.re * c.im + a.im * c.re) := by
      let x1 := a.re * b.im; let x2 := a.re * c.im; let y1 := a.im * b.re; let y2 := a.im * c.re
      unfold QRat.eqv
      change ((x1.num * (x2.den : Int) - x2.num * (x1.den : Int)) * ((y1.den * y2.den : Nat) : Int) +
          (y1.num * (y2.den : Int) - y2.num * (y1.den : Int)) * ((x1.den * x2.den : Nat) : Int)) *
          (((x1.den * y1.den) * (x2.den * y2.den) : Nat) : Int) =
        ((x1.num * (y1.den : Int) + y1.num * (x1.den : Int)) * ((x2.den * y2.den : Nat) : Int) -
          (x2.num * (y2.den : Int) + y2.num * (x2.den : Int)) * ((x1.den * y1.den : Nat) : Int)) *
          (((x1.den * x2.den) * (y1.den * y2.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans (QRat.eqv_add_congr h1 h2) h3

theorem GaussRat.add_mul_eqv (a b c : GaussRat) : (a + b) * c ≈g a * c + b * c :=
  GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _)
    (GaussRat.eqv_trans (GaussRat.mul_add_eqv c a b)
      (GaussRat.eqv_add_congr (GaussRat.mul_comm_eqv c a) (GaussRat.mul_comm_eqv c b)))

theorem GaussRat.sub_mul_eqv (a b c : GaussRat) : (a - b) * c ≈g a * c - b * c :=
  GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _)
    (GaussRat.eqv_trans (GaussRat.mul_sub_eqv c a b)
      (GaussRat.eqv_sub_congr (GaussRat.mul_comm_eqv c a) (GaussRat.mul_comm_eqv c b)))

theorem GaussRat.mul_assoc_eqv (a b c : GaussRat) : (a * b) * c ≈g a * (b * c) := by
  have q3 : ∀ x1 x2 y1 y2 z1 z2 : QRat,
      (x1 * y1 - x2 * y2) * z1 - (x1 * y2 + x2 * y1) * z2 ≈q
      x1 * (y1 * z1 - y2 * z2) - x2 * (y1 * z2 + y2 * z1) := by
    intro x1 x2 y1 y2 z1 z2
    let p1 := x1 * y1; let p2 := x2 * y2; let p3 := x1 * y2; let p4 := x2 * y1
    let q1 := y1 * z1; let q2 := y2 * z2; let q3 := y1 * z2; let q4 := y2 * z1
    unfold QRat.eqv
    change (((x1.num * y1.num * ((x2.den * y2.den : Nat) : Int) - x2.num * y2.num * ((x1.den * y1.den : Nat) : Int)) * z1.num) *
        ((((x1.den * y2.den) * (x2.den * y1.den)) * z2.den : Nat) : Int) -
        ((x1.num * y2.num * ((x2.den * y1.den : Nat) : Int) + x2.num * y1.num * ((x1.den * y2.den : Nat) : Int)) * z2.num) *
        ((((x1.den * y1.den) * (x2.den * y2.den)) * z1.den : Nat) : Int)) *
        (((x1.den * ((y1.den * z1.den) * (y2.den * z2.den))) * (x2.den * ((y1.den * z2.den) * (y2.den * z1.den))) : Nat) : Int) =
      ((x1.num * (y1.num * z1.num * ((y2.den * z2.den : Nat) : Int) - y2.num * z2.num * ((y1.den * z1.den : Nat) : Int))) *
        ((x2.den * ((y1.den * z2.den) * (y2.den * z1.den)) : Nat) : Int) -
        (x2.num * (y1.num * z2.num * ((y2.den * z1.den : Nat) : Int) + y2.num * z1.num * ((y1.den * z2.den : Nat) : Int))) *
        ((x1.den * ((y1.den * z1.den) * (y2.den * z2.den)) : Nat) : Int)) *
        (((((x1.den * y1.den) * (x2.den * y2.den)) * z1.den) * (((x1.den * y2.den) * (x2.den * y1.den)) * z2.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have q4 : ∀ x1 x2 y1 y2 z1 z2 : QRat,
      (x1 * y1 - x2 * y2) * z2 + (x1 * y2 + x2 * y1) * z1 ≈q
      x1 * (y1 * z2 + y2 * z1) + x2 * (y1 * z1 - y2 * z2) := by
    intro x1 x2 y1 y2 z1 z2
    unfold QRat.eqv
    change (((x1.num * y1.num * ((x2.den * y2.den : Nat) : Int) - x2.num * y2.num * ((x1.den * y1.den : Nat) : Int)) * z2.num) *
        ((((x1.den * y2.den) * (x2.den * y1.den)) * z1.den : Nat) : Int) +
        ((x1.num * y2.num * ((x2.den * y1.den : Nat) : Int) + x2.num * y1.num * ((x1.den * y2.den : Nat) : Int)) * z1.num) *
        ((((x1.den * y1.den) * (x2.den * y2.den)) * z2.den : Nat) : Int)) *
        (((x1.den * ((y1.den * z2.den) * (y2.den * z1.den))) * (x2.den * ((y1.den * z1.den) * (y2.den * z2.den))) : Nat) : Int) =
      ((x1.num * (y1.num * z2.num * ((y2.den * z1.den : Nat) : Int) + y2.num * z1.num * ((y1.den * z2.den : Nat) : Int))) *
        ((x2.den * ((y1.den * z1.den) * (y2.den * z2.den)) : Nat) : Int) +
        (x2.num * (y1.num * z1.num * ((y2.den * z2.den : Nat) : Int) - y2.num * z2.num * ((y1.den * z1.den : Nat) : Int))) *
        ((x1.den * ((y1.den * z2.den) * (y2.den * z1.den)) : Nat) : Int)) *
        (((((x1.den * y1.den) * (x2.den * y2.den)) * z2.den) * (((x1.den * y2.den) * (x2.den * y1.den)) * z1.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  exact ⟨q3 a.re a.im b.re b.im c.re c.im, q4 a.re a.im b.re b.im c.re c.im⟩

theorem GaussRat.pow_add_eqv (z : GaussRat) (m n : Nat) :
    z.pow (m + n) ≈g z.pow m * z.pow n := by
  induction m with
  | zero =>
    rw [Nat.zero_add]; exact GaussRat.eqv_symm (GaussRat.one_mul_eqv _)
  | succ k ih =>
    rw [Nat.succ_add]
    exact GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl z) ih)
      (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv z (z.pow k) (z.pow n)))

theorem GaussRat.pow_mul_eqv (z : GaussRat) (m n : Nat) :
    z.pow (m * n) ≈g (z.pow m).pow n := by
  induction n with
  | zero => simp [GaussRat.pow]; exact GaussRat.eqv_refl _
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact GaussRat.eqv_trans (GaussRat.pow_add_eqv z m (m * k))
      (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) ih)

theorem GaussRat.mul_conj_eqv (z : GaussRat) : z * z.conj ≈g ⟨z.normSq, QRat.zero⟩ := by
  constructor
  · unfold GaussRat.conj GaussRat.normSq QRat.eqv
    change ((z.re.num * z.re.num) * ((z.im.den * z.im.den : Nat) : Int) -
        (z.im.num * (-z.im.num)) * ((z.re.den * z.re.den : Nat) : Int)) *
        (((z.re.den * z.re.den) * (z.im.den * z.im.den) : Nat) : Int) =
      ((z.re.num * z.re.num) * ((z.im.den * z.im.den : Nat) : Int) +
        (z.im.num * z.im.num) * ((z.re.den * z.re.den : Nat) : Int)) *
        (((z.re.den * z.re.den) * (z.im.den * z.im.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  · unfold GaussRat.conj QRat.eqv QRat.zero
    change ((z.re.num * (-z.im.num)) * ((z.im.den * z.re.den : Nat) : Int) +
        (z.im.num * z.re.num) * ((z.re.den * z.im.den : Nat) : Int)) * 1 =
      0 * (((z.re.den * z.im.den) * (z.im.den * z.re.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind

theorem GaussRat.conj_mul_eqv (z w : GaussRat) : (z * w).conj ≈g z.conj * w.conj := by
  constructor
  · unfold GaussRat.conj QRat.eqv
    change ((z.re.num * w.re.num) * ((z.im.den * w.im.den : Nat) : Int) -
        (z.im.num * w.im.num) * ((z.re.den * w.re.den : Nat) : Int)) *
        (((z.re.den * w.re.den) * (z.im.den * w.im.den) : Nat) : Int) =
      ((z.re.num * w.re.num) * ((z.im.den * w.im.den : Nat) : Int) -
        ((-z.im.num) * (-w.im.num)) * ((z.re.den * w.re.den : Nat) : Int)) *
        (((z.re.den * w.re.den) * (z.im.den * w.im.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  · unfold GaussRat.conj QRat.eqv
    change (-((z.re.num * w.im.num) * ((z.im.den * w.re.den : Nat) : Int) +
        (z.im.num * w.re.num) * ((z.re.den * w.im.den : Nat) : Int))) *
        (((z.re.den * w.im.den) * (z.im.den * w.re.den) : Nat) : Int) =
      ((z.re.num * (-w.im.num)) * ((z.im.den * w.re.den : Nat) : Int) +
        ((-z.im.num) * w.re.num) * ((z.re.den * w.im.den : Nat) : Int)) *
        (((z.re.den * w.im.den) * (z.im.den * w.re.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind

theorem GaussRat.conj_add_eqv (z w : GaussRat) : (z + w).conj ≈g z.conj + w.conj := by
  constructor
  · exact QRat.eqv_refl _
  · unfold GaussRat.conj QRat.eqv
    change (-(z.im.num * (w.im.den : Int) + w.im.num * (z.im.den : Int))) * ((z.im.den * w.im.den : Nat) : Int) =
      ((-z.im.num) * (w.im.den : Int) + (-w.im.num) * (z.im.den : Int)) * ((z.im.den * w.im.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind

/-! ### Part 3: Analytic Bounds on `(1 + i t)^k`, 4-Octant Escape, & Exact Rational Roots of Unity -/

/-- Exact Lipschitz bound: `|(1 + i b)^k - (1 + i a)^k|² ≤ k² * 5^k * (b - a)²` for `0 ≤ a ≤ b ≤ 2`. -/
theorem onePlusItPow_diff_normSq {a b : QRat} (ha0 : QRat.zero ≤ a) (hab : a ≤ b) (hb2 : b ≤ QRat.ofInt 2)
    (k : Nat) :
    (onePlusItPow b k - onePlusItPow a k).normSq ≤
      QRat.ofNat (k * k * 5 ^ k) * ((b - a) * (b - a)) := by
  have ha2 : a ≤ QRat.ofInt 2 := QRat.le_trans hab hb2
  have hb0 : QRat.zero ≤ b := QRat.le_trans ha0 hab
  induction k with
  | zero =>
    simp only [onePlusItPow, GaussRat.pow, Nat.zero_mul]
    have hz : (GaussRat.one - GaussRat.one).normSq ≈q QRat.zero := by decide
    have hr : QRat.ofNat 0 * ((b - a) * (b - a)) ≈q QRat.zero := by
      unfold QRat.eqv QRat.ofNat QRat.zero
      let d := (b - a) * (b - a)
      change (0 * d.num) * 1 = 0 * ((1 * d.den : Nat) : Int); grind
    exact QRat.le_of_eqv (QRat.eqv_trans hz (QRat.eqv_symm hr))
  | succ j ih =>
    -- (1+ib)^(j+1) - (1+ia)^(j+1) = (0, b-a) * (1+ia)^j + (1+ib) * ((1+ib)^j - (1+ia)^j)
    let v : GaussRat := ⟨QRat.zero, b - a⟩ * onePlusItPow a j
    let u : GaussRat := ⟨QRat.one, b⟩ * (onePlusItPow b j - onePlusItPow a j)
    have hsplit : onePlusItPow b (j + 1) - onePlusItPow a (j + 1) ≈g v + u := by
      have h1 : (⟨QRat.one, b⟩ : GaussRat) - ⟨QRat.one, a⟩ ≈g ⟨QRat.zero, b - a⟩ :=
        ⟨QRat.sub_self_eqv _, QRat.eqv_refl _⟩
      have h2 := GaussRat.sub_mul_eqv ⟨QRat.one, b⟩ ⟨QRat.one, a⟩ (onePlusItPow a j)
      have h3 := GaussRat.mul_sub_eqv ⟨QRat.one, b⟩ (onePlusItPow b j) (onePlusItPow a j)
      have h4 : (⟨QRat.one, b⟩ * onePlusItPow b j - ⟨QRat.one, a⟩ * onePlusItPow a j) ≈g
          (⟨QRat.one, b⟩ * onePlusItPow a j - ⟨QRat.one, a⟩ * onePlusItPow a j) +
          (⟨QRat.one, b⟩ * onePlusItPow b j - ⟨QRat.one, b⟩ * onePlusItPow a j) := by
        let X := (⟨QRat.one, b⟩ : GaussRat) * onePlusItPow b j
        let Y := (⟨QRat.one, a⟩ : GaussRat) * onePlusItPow a j
        let M := (⟨QRat.one, b⟩ : GaussRat) * onePlusItPow a j
        have qtel : ∀ x y m : QRat, x - y ≈q (m - y) + (x - m) := by
          intro x y m; unfold QRat.eqv
          change (x.num * (y.den : Int) - y.num * (x.den : Int)) * (((m.den * y.den) * (x.den * m.den) : Nat) : Int) =
            ((m.num * (y.den : Int) - y.num * (m.den : Int)) * ((x.den * m.den : Nat) : Int) +
              (x.num * (m.den : Int) - m.num * (x.den : Int)) * ((m.den * y.den : Nat) : Int)) *
            ((x.den * y.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨qtel X.re Y.re M.re, qtel X.im Y.im M.im⟩
      exact GaussRat.eqv_trans h4
        (GaussRat.eqv_add_congr (GaussRat.eqv_trans (GaussRat.eqv_symm h2) (GaussRat.eqv_mul_congr h1 (GaussRat.eqv_refl _)))
          (GaussRat.eqv_symm h3))
    have hv_norm : v.normSq ≤ QRat.ofNat (5 ^ (j + 1)) * ((b - a) * (b - a)) := by
      have hm := normSq_mul ⟨QRat.zero, b - a⟩ (onePlusItPow a j)
      have hd_eq : (⟨QRat.zero, b - a⟩ : GaussRat).normSq ≈q (b - a) * (b - a) := by
        unfold GaussRat.normSq QRat.eqv QRat.zero
        let d := b - a
        change ((0 * 0) * ((d.den * d.den : Nat) : Int) + (d.num * d.num) * ((1 * 1 : Nat) : Int)) *
            ((d.den * d.den : Nat) : Int) =
          (d.num * d.num) * (((1 * 1) * (d.den * d.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h5j : (onePlusItPow a j).normSq ≤ QRat.ofNat (5 ^ (j + 1)) := by
        have hle1 := onePlusItPow_normSq_le_pow5 ha0 ha2 j
        have hle2 : QRat.ofNat (5 ^ j) ≤ QRat.ofNat (5 ^ (j + 1)) := by
          change ((5 ^ j : Nat) : Int) * 1 ≤ ((5 ^ (j + 1) : Nat) : Int) * 1
          have : 5 ^ j ≤ 5 ^ (j + 1) := by rw [Nat.pow_succ]; omega
          omega
        exact QRat.le_trans hle1 hle2
      have hnn := QRat.sq_nonneg (b - a)
      have hc := QRat.mul_le_mul_of_nonneg_left hnn h5j
      have hm2 := QRat.eqv_trans hm (QRat.eqv_mul_congr hd_eq (QRat.eqv_refl _))
      exact QRat.le_of_eqv_left hm2 (QRat.le_of_eqv_right hc (QRat.mul_comm_eqv _ _))
    cases j with
    | zero =>
      -- j = 0: u = (1+ib)*(1 - 1) = 0, so v + u ≈g v!
      have hu0 : u ≈g GaussRat.zero := by
        have h0 : onePlusItPow b 0 - onePlusItPow a 0 ≈g GaussRat.zero := GaussRat.sub_self_eqv _
        have h1 : (⟨QRat.one, b⟩ : GaussRat) * GaussRat.zero ≈g GaussRat.zero := by
          constructor
          · unfold QRat.eqv GaussRat.zero QRat.zero QRat.one
            change ((1 * 0) * ((b.den * 1 : Nat) : Int) - (b.num * 0) * ((1 * 1 : Nat) : Int)) * 1 =
              0 * (((1 * 1) * (b.den * 1) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          · unfold QRat.eqv GaussRat.zero QRat.zero QRat.one
            change ((1 * 0) * ((b.den * 1 : Nat) : Int) + (b.num * 0) * ((1 * 1 : Nat) : Int)) * 1 =
              0 * (((1 * 1) * (b.den * 1) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) h0) h1
      have hvu : (v + u).normSq ≈q v.normSq :=
        GaussRat.normSq_eqv_congr (GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) hu0) (GaussRat.add_zero_eqv _))
      have h15 : 1 * 1 * 5 ^ 1 = 5 ^ 1 := by decide
      rw [h15]
      exact QRat.le_of_eqv_left (QRat.eqv_trans (GaussRat.normSq_eqv_congr hsplit) hvu) hv_norm
    | succ j' =>
      let m := j' + 1
      have hm_pos : (0 : Int) < (m : Int) := by simp [m]
      have hbase_b : (⟨QRat.one, b⟩ : GaussRat).normSq ≤ QRat.ofNat 5 := by
        have := onePlusItPow_normSq_le_pow5 hb0 hb2 1
        have h1 : onePlusItPow b 1 ≈g ⟨QRat.one, b⟩ := GaussRat.mul_one_eqv _
        exact QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm h1)) this
      have hu_norm : u.normSq ≤ QRat.ofNat (m * m * 5 ^ (m + 1)) * ((b - a) * (b - a)) := by
        have hm_eq := normSq_mul ⟨QRat.one, b⟩ (onePlusItPow b m - onePlusItPow a m)
        have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg ⟨QRat.one, b⟩) ih
        have h2 : (⟨QRat.one, b⟩ : GaussRat).normSq * (QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a))) ≤
            QRat.ofNat 5 * (QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a))) := by
          have hnn : QRat.zero ≤ QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a)) := by
            have h1' : QRat.zero ≤ QRat.ofNat (m * m * 5 ^ m) := by
              change (0 : Int) * 1 ≤ ((m * m * 5 ^ m : Nat) : Int) * 1
              have := Int.natCast_nonneg (m * m * 5 ^ m); omega
            have h0 : QRat.zero ≈q QRat.ofNat (m * m * 5 ^ m) * QRat.zero := by
              unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((m * m * 5 ^ m : Nat) : Int) * 0) * 1; grind
            exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left h1' (QRat.sq_nonneg (b - a)))
          exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
            (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hnn hbase_b) (QRat.mul_comm_eqv _ _))
        have h3 : QRat.ofNat 5 * (QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a))) ≈q
            QRat.ofNat (m * m * 5 ^ (m + 1)) * ((b - a) * (b - a)) := by
          unfold QRat.eqv QRat.ofNat
          let D := (b - a) * (b - a)
          have h5eq : 5 * (m * m * 5 ^ m) = m * m * 5 ^ (m + 1) := by rw [Nat.pow_succ]; grind
          change (5 * (((m * m * 5 ^ m : Nat) : Int) * D.num)) * ((1 * D.den : Nat) : Int) =
            (((m * m * 5 ^ (m + 1) : Nat) : Int) * D.num) * ((1 * (1 * D.den) : Nat) : Int)
          rw [← h5eq]; simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv_left hm_eq (QRat.le_trans h1 (QRat.le_of_eqv_right h2 h3))
      have hw := normSq_add_weighted m v u
      have hcomb : QRat.ofNat m * v.normSq + u.normSq ≤
          QRat.ofNat m * (QRat.ofNat (5 ^ (m + 1)) * ((b - a) * (b - a))) +
          QRat.ofNat (m * m * 5 ^ (m + 1)) * ((b - a) * (b - a)) :=
        QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by change (0 : Int) * 1 ≤ (m : Int) * 1; omega) hv_norm) hu_norm
      have hchain := QRat.le_trans hw
        (QRat.mul_le_mul_of_nonneg_left (by change (0 : Int) * 1 ≤ ((m + 1 : Nat) : Int) * 1; omega) hcomb)
      have hfac : QRat.ofNat (m + 1) * (QRat.ofNat m * (QRat.ofNat (5 ^ (m + 1)) * ((b - a) * (b - a))) +
          QRat.ofNat (m * m * 5 ^ (m + 1)) * ((b - a) * (b - a))) ≈q
          QRat.ofNat m * (QRat.ofNat ((m + 1) * (m + 1) * 5 ^ (m + 1)) * ((b - a) * (b - a))) := by
        unfold QRat.eqv QRat.ofNat
        let D := (b - a) * (b - a)
        change (((m + 1 : Nat) : Int) * (((m : Int) * (((5 ^ (m + 1) : Nat) : Int) * D.num)) * ((1 * D.den : Nat) : Int) +
            (((m * m * 5 ^ (m + 1) : Nat) : Int) * D.num) * ((1 * (1 * D.den) : Nat) : Int))) *
            ((1 * (1 * D.den) : Nat) : Int) =
          ((m : Int) * ((((m + 1) * (m + 1) * 5 ^ (m + 1) : Nat) : Int) * D.num)) *
            ((1 * ((1 * (1 * D.den)) * (1 * D.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      have hfin := QRat.le_of_eqv_right
        (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (GaussRat.normSq_eqv_congr hsplit)) hchain) hfac
      let L := (onePlusItPow b (m + 1) - onePlusItPow a (m + 1)).normSq
      let R := QRat.ofNat ((m + 1) * (m + 1) * 5 ^ (m + 1)) * ((b - a) * (b - a))
      change ((m : Int) * L.num) * ((1 * R.den : Nat) : Int) ≤
        ((m : Int) * R.num) * ((1 * L.den : Nat) : Int) at hfin
      change L.num * (R.den : Int) ≤ R.num * (L.den : Int)
      simp only [Int.natCast_mul, Int.natCast_one] at hfin
      have hmul : (m : Int) * (L.num * (R.den : Int)) ≤ (m : Int) * (R.num * (L.den : Int)) := by grind
      exact Int.le_of_mul_le_mul_left hmul hm_pos

/-- Helper: `0 ≤ x < y → x * x < y * y` in `Int`. -/
theorem int_sq_lt_of_lt {x y : Int} (hx : 0 ≤ x) (hxy : x < y) : x * x < y * y :=
  Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hxy) hx)
    (Int.mul_lt_mul_of_pos_right hxy (by omega))

/-- Helper: `x * x ≤ y * y` with `0 ≤ y` implies `-y ≤ x` and `x ≤ y`. -/
theorem qrat_abs_le_of_sq_le {x y : QRat} (hy : QRat.zero ≤ y) (hsq : x * x ≤ y * y) :
    -y ≤ x ∧ x ≤ y := by
  change (0 : Int) * (y.den : Int) ≤ y.num * 1 at hy
  change (x.num * x.num) * ((y.den * y.den : Nat) : Int) ≤ (y.num * y.num) * ((x.den * x.den : Nat) : Int) at hsq
  simp only [Int.natCast_mul] at hsq
  let A := x.num * (y.den : Int)
  let B := y.num * (x.den : Int)
  have hB : 0 ≤ B := Int.mul_nonneg (by omega) (Int.le_of_lt (QRat.den_int_pos x))
  have hAB : A * A ≤ B * B := by grind
  have hneg : -B ≤ A := by
    apply Classical.byContradiction; intro h
    have h2 : B < -A := by omega
    have h3 : B * B < (-A) * (-A) := int_sq_lt_of_lt hB h2
    have h4 : (-A) * (-A) = A * A := by grind
    omega
  have hpos : A ≤ B := by
    apply Classical.byContradiction; intro h
    have h1 : B < A := by omega
    have h2 : B * B < A * A := int_sq_lt_of_lt hB h1
    omega
  exact ⟨by change (-y.num) * (x.den : Int) ≤ x.num * (y.den : Int); grind,
         by change x.num * (y.den : Int) ≤ y.num * (x.den : Int); exact hpos⟩

/-- Finite-difference monotonicity: if `0 < a ≤ b ≤ 2`, `1 ≤ m`, `R_m(a) > 1/2`, `I_m(a) > 0`,
    and `400 * m² * 5^m * (b - a)² ≤ 1`, then `I_m(b) > 0`! -/
theorem onePlusItPow_im_pos_of_re_gt_half {a b : QRat} (ha0 : QRat.zero < a) (hab : a ≤ b) (hb2 : b ≤ QRat.ofInt 2)
    (m : Nat) (hm : 1 ≤ m)
    (hre : QRat.mkPos 1 2 (by omega) < (onePlusItPow a m).re)
    (him : QRat.zero < (onePlusItPow a m).im)
    (hsmall : QRat.ofNat (400 * m * m * 5 ^ m) * ((b - a) * (b - a)) ≤ QRat.one) :
    QRat.zero < (onePlusItPow b m).im := by
  have ha0_le : QRat.zero ≤ a := QRat.le_of_lt ha0
  have ha2 : a ≤ QRat.ofInt 2 := QRat.le_trans hab hb2
  -- First show R_{m-1}(a) > 1/10 from (1 + a²) R_{m-1}(a) = R_m(a) + a * I_m(a) > 1/2 and 1 + a² ≤ 5!
  have hm1 : m = (m - 1) + 1 := by omega
  let zPrev := onePlusItPow a (m - 1)
  have hz_step : onePlusItPow a m = ⟨QRat.one, a⟩ * zPrev := by
    conv => lhs; rw [hm1]
    rfl
  have hprev_re : QRat.mkPos 1 10 (by omega) < zPrev.re := by
    -- R_m = 1*R_{m-1} - a*I_{m-1}, I_m = 1*I_{m-1} + a*R_{m-1}
    -- => R_m + a*I_m = (1 + a²)*R_{m-1}
    have hid : (onePlusItPow a m).re + a * (onePlusItPow a m).im ≈q
        (QRat.one + a * a) * zPrev.re := by
      rw [hz_step]
      let R := zPrev.re; let I := zPrev.im
      unfold QRat.eqv QRat.one
      change (((1 * R.num) * ((a.den * I.den : Nat) : Int) - (a.num * I.num) * ((1 * R.den : Nat) : Int)) *
          ((a.den * ((1 * I.den) * (a.den * R.den)) : Nat) : Int) +
          (a.num * ((1 * I.num) * ((a.den * R.den : Nat) : Int) + (a.num * R.num) * ((1 * I.den : Nat) : Int))) *
          (((1 * R.den) * (a.den * I.den) : Nat) : Int)) *
          (((1 * (a.den * a.den)) * R.den : Nat) : Int) =
        ((1 * ((a.den * a.den : Nat) : Int) + (a.num * a.num) * 1) * R.num) *
          ((((1 * R.den) * (a.den * I.den)) * (a.den * ((1 * I.den) * (a.den * R.den))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have haI : QRat.zero < a * (onePlusItPow a m).im := by
      change (0 : Int) * ((a.den * (onePlusItPow a m).im.den : Nat) : Int) <
        (a.num * (onePlusItPow a m).im.num) * 1
      change (0 : Int) * (a.den : Int) < a.num * 1 at ha0
      change (0 : Int) * ((onePlusItPow a m).im.den : Int) < (onePlusItPow a m).im.num * 1 at him
      have := Int.mul_pos (by omega : 0 < a.num) (by omega : 0 < (onePlusItPow a m).im.num)
      omega
    have hgt : QRat.mkPos 1 2 (by omega) < (onePlusItPow a m).re + a * (onePlusItPow a m).im := by
      have h1 := QRat.add_lt_add_of_le_of_lt (QRat.le_of_lt hre) haI
      exact QRat.lt_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) h1
    have hgt2 : QRat.mkPos 1 2 (by omega) < (QRat.one + a * a) * zPrev.re :=
      QRat.lt_of_eqv_right hgt hid
    have h1a2_pos : QRat.zero < QRat.one + a * a := by
      have h1 : QRat.zero < QRat.one := by decide
      have h2 := QRat.sq_nonneg a
      exact QRat.lt_of_eqv_left (by decide : QRat.zero ≈q QRat.zero + QRat.zero)
        (QRat.add_lt_add_of_lt_of_le h1 h2)
    have h1a2_le5 : QRat.one + a * a ≤ QRat.ofNat 5 := by
      change (1 * ((a.den * a.den : Nat) : Int) + (a.num * a.num) * 1) * 1 ≤ 5 * ((1 * (a.den * a.den) : Nat) : Int)
      change (0 : Int) * (a.den : Int) ≤ a.num * 1 at ha0_le
      change a.num * 1 ≤ 2 * (a.den : Int) at ha2
      simp only [Int.natCast_mul, Int.natCast_one]
      have ha2' : a.num ≤ 2 * (a.den : Int) := by omega
      have := Int.mul_le_mul ha2' ha2' (by omega) (by have := QRat.den_int_pos a; omega)
      grind
    -- If zPrev.re ≤ 1/10 then (1 + a²) * zPrev.re ≤ 5 * (1/10) = 1/2, contradiction!
    apply Classical.byContradiction; intro hnot
    have hle : zPrev.re ≤ QRat.mkPos 1 10 (by omega) := by
      change ¬ ((1 : Int) * (zPrev.re.den : Int) < zPrev.re.num * 10) at hnot
      change zPrev.re.num * 10 ≤ 1 * (zPrev.re.den : Int); omega
    have hprod1 := QRat.mul_le_mul_of_nonneg_left (QRat.le_of_lt h1a2_pos) hle
    have hprod2 : (QRat.one + a * a) * QRat.mkPos 1 10 (by decide) ≤ QRat.mkPos 1 2 (by decide) := by
      have hc := QRat.mul_le_mul_of_nonneg_left (show QRat.zero ≤ QRat.mkPos 1 10 (by decide) by decide) h1a2_le5
      have h510 : QRat.mkPos 1 10 (by decide) * QRat.ofNat 5 ≈q QRat.mkPos 1 2 (by decide) := by decide
      exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _) (QRat.le_of_eqv_right hc h510)
    have hcontra := QRat.le_trans hprod1 hprod2
    change (1 : Int) * ((QRat.one + a * a) * zPrev.re).den < ((QRat.one + a * a) * zPrev.re).num * 2 at hgt2
    change ((QRat.one + a * a) * zPrev.re).num * 2 ≤ 1 * ((QRat.one + a * a) * zPrev.re).den at hcontra
    omega
  -- Now prove by telescoping induction on k ≤ m that (1+ib)^k - (1+ia)^k = ⟨0, b-a⟩ * ∑_{j<k} (1+ib)^j (1+ia)^(k-1-j),
  -- and that for every j < m, ((1+ib)^j * (1+ia)^(m-1-j)).re > 0!
  have hterm_re : ∀ j : Nat, j < m → QRat.zero < (onePlusItPow b j * onePlusItPow a (m - 1 - j)).re := by
    intro j hj
    let w := onePlusItPow b j * onePlusItPow a (m - 1 - j)
    -- w - zPrev ≈g (onePlusItPow b j - onePlusItPow a j) * onePlusItPow a (m - 1 - j)
    have hdiff_eq : w - zPrev ≈g (onePlusItPow b j - onePlusItPow a j) * onePlusItPow a (m - 1 - j) := by
      have hadd : j + (m - 1 - j) = m - 1 := by omega
      have hzp : zPrev ≈g onePlusItPow a j * onePlusItPow a (m - 1 - j) := by
        have h1 := GaussRat.pow_add_eqv ⟨QRat.one, a⟩ j (m - 1 - j)
        rw [hadd] at h1; exact h1
      exact GaussRat.eqv_trans (GaussRat.eqv_sub_congr (GaussRat.eqv_refl w) hzp)
        (GaussRat.eqv_symm (GaussRat.sub_mul_eqv _ _ _))
    have hnorm_w : (w - zPrev).normSq ≤ QRat.mkPos 1 400 (by decide) := by
      have h1 := GaussRat.normSq_eqv_congr hdiff_eq
      have h2 := normSq_mul (onePlusItPow b j - onePlusItPow a j) (onePlusItPow a (m - 1 - j))
      have h3 := onePlusItPow_diff_normSq ha0_le hab hb2 j
      have h4 := onePlusItPow_normSq_le_pow5 ha0_le ha2 (m - 1 - j)
      have h5 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (onePlusItPow b j - onePlusItPow a j)) h4
      have h6 : (onePlusItPow b j - onePlusItPow a j).normSq * QRat.ofNat (5 ^ (m - 1 - j)) ≤
          (QRat.ofNat (j * j * 5 ^ j) * ((b - a) * (b - a))) * QRat.ofNat (5 ^ (m - 1 - j)) := by
        have hpos : QRat.zero ≤ QRat.ofNat (5 ^ (m - 1 - j)) := by
          change (0 : Int) * 1 ≤ ((5 ^ (m - 1 - j) : Nat) : Int) * 1
          have := Int.natCast_nonneg (5 ^ (m - 1 - j)); omega
        exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hpos h3) (QRat.mul_comm_eqv _ _))
      have h7 : (QRat.ofNat (j * j * 5 ^ j) * ((b - a) * (b - a))) * QRat.ofNat (5 ^ (m - 1 - j)) ≤
          QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a)) := by
        have hnat : j * j * 5 ^ j * 5 ^ (m - 1 - j) ≤ m * m * 5 ^ m := by
          have hpow : 5 ^ j * 5 ^ (m - 1 - j) = 5 ^ (m - 1) := by rw [← Nat.pow_add, show j + (m - 1 - j) = m - 1 by omega]
          have hpow2 : 5 ^ (m - 1) ≤ 5 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          have hjj : j * j ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
          calc j * j * 5 ^ j * 5 ^ (m - 1 - j) = j * j * (5 ^ j * 5 ^ (m - 1 - j)) := by rw [Nat.mul_assoc]
            _ = j * j * 5 ^ (m - 1) := by rw [hpow]
            _ ≤ m * m * 5 ^ m := Nat.mul_le_mul hjj hpow2
        have heq_l : (QRat.ofNat (j * j * 5 ^ j) * ((b - a) * (b - a))) * QRat.ofNat (5 ^ (m - 1 - j)) ≈q
            QRat.ofNat (j * j * 5 ^ j * 5 ^ (m - 1 - j)) * ((b - a) * (b - a)) := by
          unfold QRat.eqv QRat.ofNat; let D := (b - a) * (b - a)
          change ((((j * j * 5 ^ j : Nat) : Int) * D.num) * ((5 ^ (m - 1 - j) : Nat) : Int)) * ((1 * D.den : Nat) : Int) =
            (((j * j * 5 ^ j * 5 ^ (m - 1 - j) : Nat) : Int) * D.num) * (((1 * D.den) * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have hcle : QRat.ofNat (j * j * 5 ^ j * 5 ^ (m - 1 - j)) ≤ QRat.ofNat (m * m * 5 ^ m) := by
          change ((j * j * 5 ^ j * 5 ^ (m - 1 - j) : Nat) : Int) * 1 ≤ ((m * m * 5 ^ m : Nat) : Int) * 1; omega
        exact QRat.le_of_eqv_left (QRat.eqv_trans heq_l (QRat.mul_comm_eqv _ _))
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg (b - a)) hcle) (QRat.mul_comm_eqv _ _))
      -- From hsmall: 400 * (m² * 5^m * (b - a)²) ≤ 1 => m² * 5^m * (b - a)² ≤ 1/400!
      have h8 : QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a)) ≤ QRat.mkPos 1 400 (by decide) := by
        let X := QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a))
        have h400 : QRat.ofNat 400 * X ≈q QRat.ofNat (400 * m * m * 5 ^ m) * ((b - a) * (b - a)) := by
          unfold QRat.eqv QRat.ofNat; let D := (b - a) * (b - a)
          have h4m : 400 * (m * m * 5 ^ m) = 400 * m * m * 5 ^ m := by grind
          change (400 * (((m * m * 5 ^ m : Nat) : Int) * D.num)) * ((1 * D.den : Nat) : Int) =
            (((400 * m * m * 5 ^ m : Nat) : Int) * D.num) * ((1 * (1 * D.den) : Nat) : Int)
          rw [← h4m]; simp only [Int.natCast_mul, Int.natCast_one]; grind
        have h400_le := QRat.le_of_eqv_left h400 hsmall
        change (400 * X.num) * 1 ≤ 1 * ((1 * X.den : Nat) : Int) at h400_le
        change X.num * 400 ≤ 1 * (X.den : Int)
        simp only [Int.natCast_mul, Int.natCast_one] at h400_le; omega
      exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_trans h1 h2) (QRat.le_trans h5 h6)) (QRat.le_trans h7 h8)
    have hre_sq : (w.re - zPrev.re) * (w.re - zPrev.re) ≤ QRat.mkPos 1 20 (by decide) * QRat.mkPos 1 20 (by decide) := by
      have h1 : (w.re - zPrev.re) * (w.re - zPrev.re) ≤ (w - zPrev).normSq := by
        unfold GaussRat.normSq
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
      have h2 : QRat.mkPos 1 400 (by decide) ≈q QRat.mkPos 1 20 (by decide) * QRat.mkPos 1 20 (by decide) := by decide
      exact QRat.le_trans h1 (QRat.le_of_eqv_right hnorm_w h2)
    have hlb := (qrat_abs_le_of_sq_le (show QRat.zero ≤ QRat.mkPos 1 20 (by decide) by decide) hre_sq).1
    -- -1/20 ≤ w.re - zPrev.re and 1/10 < zPrev.re => 1/20 < w.re => 0 < w.re!
    change (-1 : Int) * ((w.re.den * zPrev.re.den : Nat) : Int) ≤
      (w.re.num * (zPrev.re.den : Int) - zPrev.re.num * (w.re.den : Int)) * 20 at hlb
    change (1 : Int) * (zPrev.re.den : Int) < zPrev.re.num * 10 at hprev_re
    change (0 : Int) * (w.re.den : Int) < w.re.num * 1
    simp only [Int.natCast_mul] at hlb
    have hwd := QRat.den_int_pos w.re
    have hzd := QRat.den_int_pos zPrev.re
    have h1 : (zPrev.re.den : Int) * (w.re.den : Int) < (zPrev.re.num * 10) * (w.re.den : Int) :=
      Int.mul_lt_mul_of_pos_right (by omega : (zPrev.re.den : Int) < zPrev.re.num * 10) hwd
    have h2 : 0 < w.re.num * (zPrev.re.den : Int) := by grind
    have h3 : ¬ w.re.num ≤ 0 := by
      intro hle; have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hzd); omega
    omega
  -- Now prove the exact telescoping difference:
  -- onePlusItPow b k - onePlusItPow a k ≈g ⟨0, b - a⟩ * gSum (List.range k) (fun j => onePlusItPow b j * onePlusItPow a (k - 1 - j))
  have htel : ∀ k : Nat, onePlusItPow b k - onePlusItPow a k ≈g
      ⟨QRat.zero, b - a⟩ * gSum (List.range k) (fun j => onePlusItPow b j * onePlusItPow a (k - 1 - j)) := by
    intro k
    induction k with
    | zero =>
      simp only [onePlusItPow, GaussRat.pow, List.range_zero, gSum]
      have h0 : (⟨QRat.zero, b - a⟩ : GaussRat) * GaussRat.zero ≈g GaussRat.zero := by
        constructor
        · unfold QRat.eqv GaussRat.zero QRat.zero
          change ((0 * 0) * (((b - a).den * 1 : Nat) : Int) - ((b - a).num * 0) * ((1 * 1 : Nat) : Int)) * 1 =
            0 * (((1 * 1) * ((b - a).den * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · unfold QRat.eqv GaussRat.zero QRat.zero
          change ((0 * 0) * (((b - a).den * 1 : Nat) : Int) + ((b - a).num * 0) * ((1 * 1 : Nat) : Int)) * 1 =
            0 * (((1 * 1) * ((b - a).den * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact GaussRat.eqv_trans (GaussRat.sub_self_eqv _) (GaussRat.eqv_symm h0)
    | succ r ih =>
      -- gSum (range (r+1)) f = gSum (range r) f + f r
      have hsum_succ : ∀ (f : Nat → GaussRat),
          gSum (List.range (r + 1)) f ≈g gSum (List.range r) f + f r := by
        intro f
        rw [List.range_succ]
        have happ : ∀ (l1 l2 : List Nat), gSum (l1 ++ l2) f ≈g gSum l1 f + gSum l2 f := by
          intro l1 l2; induction l1 with
          | nil => exact GaussRat.eqv_symm (GaussRat.zero_add_eqv _)
          | cons x xs ih1 =>
            simp only [List.cons_append, gSum]
            exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih1)
              (GaussRat.eqv_symm (GaussRat.add_assoc_eqv _ _ _))
        exact GaussRat.eqv_trans (happ (List.range r) [r])
          (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.add_zero_eqv _))
      -- (1+ib)^(r+1) - (1+ia)^(r+1) = ((1+ib)^r - (1+ia)^r) * (1+ia) + (1+ib)^r * ⟨0, b - a⟩!
      have hstep_alg : onePlusItPow b (r + 1) - onePlusItPow a (r + 1) ≈g
          (onePlusItPow b r - onePlusItPow a r) * ⟨QRat.one, a⟩ +
          ⟨QRat.zero, b - a⟩ * (onePlusItPow b r * onePlusItPow a 0) := by
        let zb := onePlusItPow b r; let za := onePlusItPow a r
        let cb : GaussRat := ⟨QRat.one, b⟩; let ca : GaussRat := ⟨QRat.one, a⟩
        have e1 : cb * zb - ca * za ≈g (zb * ca - za * ca) + (cb * zb - zb * ca) := by
          have qtel : ∀ x y m : QRat, x - y ≈q (m - y) + (x - m) := by
            intro x y m; unfold QRat.eqv
            change (x.num * (y.den : Int) - y.num * (x.den : Int)) * (((m.den * y.den) * (x.den * m.den) : Nat) : Int) =
              ((m.num * (y.den : Int) - y.num * (m.den : Int)) * ((x.den * m.den : Nat) : Int) +
                (x.num * (m.den : Int) - m.num * (x.den : Int)) * ((m.den * y.den : Nat) : Int)) *
              ((x.den * y.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact GaussRat.eqv_trans
            (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) (GaussRat.mul_comm_eqv ca za))
            ⟨qtel (cb * zb).re (za * ca).re (zb * ca).re, qtel (cb * zb).im (za * ca).im (zb * ca).im⟩
        have e2 : cb * zb - zb * ca ≈g ⟨QRat.zero, b - a⟩ * (zb * onePlusItPow a 0) := by
          have h1 := GaussRat.eqv_sub_congr (GaussRat.eqv_refl (cb * zb)) (GaussRat.mul_comm_eqv zb ca)
          have h2 := GaussRat.eqv_symm (GaussRat.sub_mul_eqv cb ca zb)
          have h3 : cb - ca ≈g ⟨QRat.zero, b - a⟩ := ⟨QRat.sub_self_eqv _, QRat.eqv_refl _⟩
          have h4 := GaussRat.eqv_symm (GaussRat.mul_one_eqv zb)
          exact GaussRat.eqv_trans h1 (GaussRat.eqv_trans h2 (GaussRat.eqv_mul_congr h3 h4))
        exact GaussRat.eqv_trans e1 (GaussRat.eqv_add_congr (GaussRat.eqv_symm (GaussRat.sub_mul_eqv zb za ca)) e2)
      -- Show gSum (range r) (fun j => z_b^j * z_a^(r - 1 - j)) * ca ≈g gSum (range r) (fun j => z_b^j * z_a^(r - j))!
      have hmul_sum : ∀ (l : List Nat) (hmem : ∀ j ∈ l, j < r),
          gSum l (fun j => onePlusItPow b j * onePlusItPow a (r - 1 - j)) * ⟨QRat.one, a⟩ ≈g
          gSum l (fun j => onePlusItPow b j * onePlusItPow a (r - j)) := by
        intro l
        induction l with
        | nil =>
          intro _; simp only [gSum]
          constructor
          · unfold QRat.eqv GaussRat.zero QRat.zero QRat.one
            change ((0 * 1) * ((1 * a.den : Nat) : Int) - (0 * a.num) * ((1 * 1 : Nat) : Int)) * 1 =
              0 * (((1 * 1) * (1 * a.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          · unfold QRat.eqv GaussRat.zero QRat.zero QRat.one
            change ((0 * a.num) * ((1 * 1 : Nat) : Int) + (0 * 1) * ((1 * a.den : Nat) : Int)) * 1 =
              0 * (((1 * a.den) * (1 * 1) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
        | cons x xs ihL =>
          intro hmem
          simp only [gSum]
          have hx : x < r := hmem x (by simp)
          have hxs : ∀ j ∈ xs, j < r := fun j hj => hmem j (by simp [hj])
          have hstep_x : (onePlusItPow b x * onePlusItPow a (r - 1 - x)) * ⟨QRat.one, a⟩ ≈g
              onePlusItPow b x * onePlusItPow a (r - x) := by
            have heq_exp : r - x = (r - 1 - x) + 1 := by omega
            have hza : onePlusItPow a (r - 1 - x) * ⟨QRat.one, a⟩ ≈g onePlusItPow a (r - x) := by
              rw [heq_exp]; exact GaussRat.mul_comm_eqv _ _
            exact GaussRat.eqv_trans (GaussRat.mul_assoc_eqv _ _ _)
              (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) hza)
          exact GaussRat.eqv_trans (GaussRat.add_mul_eqv _ _ _)
            (GaussRat.eqv_add_congr hstep_x (ihL hxs))
      have hterm1 : (onePlusItPow b r - onePlusItPow a r) * ⟨QRat.one, a⟩ ≈g
          ⟨QRat.zero, b - a⟩ * gSum (List.range r) (fun j => onePlusItPow b j * onePlusItPow a (r - j)) := by
        have h1 := GaussRat.eqv_mul_congr ih (GaussRat.eqv_refl ⟨QRat.one, a⟩)
        have h2 := GaussRat.mul_assoc_eqv ⟨QRat.zero, b - a⟩
          (gSum (List.range r) (fun j => onePlusItPow b j * onePlusItPow a (r - 1 - j))) ⟨QRat.one, a⟩
        have h3 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl ⟨QRat.zero, b - a⟩)
          (hmul_sum (List.range r) (fun j hj => by rw [List.mem_range] at hj; exact hj))
        exact GaussRat.eqv_trans h1 (GaussRat.eqv_trans h2 h3)
      have hr0 : r - r = 0 := Nat.sub_self r
      have hcomb := GaussRat.eqv_trans hstep_alg
        (GaussRat.eqv_add_congr hterm1 (GaussRat.eqv_refl _))
      have hcomb2 : ⟨QRat.zero, b - a⟩ * gSum (List.range r) (fun j => onePlusItPow b j * onePlusItPow a (r - j)) +
          ⟨QRat.zero, b - a⟩ * (onePlusItPow b r * onePlusItPow a (r - r)) ≈g
          ⟨QRat.zero, b - a⟩ * gSum (List.range (r + 1)) (fun j => onePlusItPow b j * onePlusItPow a (r + 1 - 1 - j)) := by
        have hsimpl : (fun j => onePlusItPow b j * onePlusItPow a (r + 1 - 1 - j)) =
            (fun j => onePlusItPow b j * onePlusItPow a (r - j)) := by rfl
        rw [hsimpl]
        exact GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_add_eqv _ _ _))
          (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) (GaussRat.eqv_symm (hsum_succ _)))
      rw [← hr0] at hcomb
      exact GaussRat.eqv_trans hcomb hcomb2
  -- Take imaginary part of htel m:
  -- I_m(b) - I_m(a) ≈q (b - a) * (gSum (range m) f).re ≥ 0 (since b - a ≥ 0 and every term has .re > 0)!
  have hsum_re_nn : ∀ (l : List Nat), (∀ j ∈ l, j < m) →
      QRat.zero ≤ (gSum l (fun j => onePlusItPow b j * onePlusItPow a (m - 1 - j))).re := by
    intro l
    induction l with
    | nil => intro _; exact QRat.le_refl _
    | cons x xs ih =>
      intro hmem
      have h1 := QRat.le_of_lt (hterm_re x (hmem x (by simp)))
      have h2 := ih (fun j hj => hmem j (by simp [hj]))
      exact QRat.le_of_eqv_left (by decide : QRat.zero ≈q QRat.zero + QRat.zero) (QRat.add_le_add h1 h2)
  have hS_nn := hsum_re_nn (List.range m) (fun j hj => by rw [List.mem_range] at hj; exact hj)
  have hba_nn : QRat.zero ≤ b - a := by
    change (0 : Int) * ((b.den * a.den : Nat) : Int) ≤ (b.num * (a.den : Int) - a.num * (b.den : Int)) * 1
    change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab; omega
  have hdiff_im_nn : QRat.zero ≤ (onePlusItPow b m - onePlusItPow a m).im := by
    have him_eq := (htel m).2
    let S := gSum (List.range m) (fun j => onePlusItPow b j * onePlusItPow a (m - 1 - j))
    have hprod_eq : (⟨QRat.zero, b - a⟩ * S).im ≈q (b - a) * S.re := by
      unfold QRat.eqv QRat.zero
      let d := b - a
      change ((0 * S.im.num) * ((d.den * S.re.den : Nat) : Int) +
          (d.num * S.re.num) * ((1 * S.im.den : Nat) : Int)) * ((d.den * S.re.den : Nat) : Int) =
        (d.num * S.re.num) * (((1 * S.im.den) * (d.den * S.re.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hprod_nn : QRat.zero ≤ (b - a) * S.re := by
      have h0 : QRat.zero ≈q (b - a) * QRat.zero := by
        unfold QRat.eqv QRat.zero; let d := b - a
        change 0 * ((d.den * 1 : Nat) : Int) = (d.num * 0) * 1; grind
      exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left hba_nn hS_nn)
    exact QRat.le_of_eqv_right hprod_nn (QRat.eqv_symm (QRat.eqv_trans him_eq hprod_eq))
  -- 0 < I_m(a) and 0 ≤ I_m(b) - I_m(a) => 0 < I_m(b)!
  change (0 : Int) * (((onePlusItPow b m).im.den * (onePlusItPow a m).im.den : Nat) : Int) ≤
    ((onePlusItPow b m).im.num * ((onePlusItPow a m).im.den : Int) -
      (onePlusItPow a m).im.num * ((onePlusItPow b m).im.den : Int)) * 1 at hdiff_im_nn
  change (0 : Int) * ((onePlusItPow a m).im.den : Int) < (onePlusItPow a m).im.num * 1 at him
  change (0 : Int) * ((onePlusItPow b m).im.den : Int) < (onePlusItPow b m).im.num * 1
  have h1 : 0 < (onePlusItPow a m).im.num * ((onePlusItPow b m).im.den : Int) :=
    Int.mul_pos (by omega) (QRat.den_int_pos _)
  have h2 : 0 < (onePlusItPow b m).im.num * ((onePlusItPow a m).im.den : Int) := by omega
  have h3 : ¬ (onePlusItPow b m).im.num ≤ 0 := by
    intro hle; have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt (QRat.den_int_pos (onePlusItPow a m).im)); omega
  omega

/-- **4-Octant Division-Free Escape Theorem**: for `P ≥ 8`, `allStrictUpper P (8 / P) = false`. -/
theorem allStrictUpper_eight_div_P_false (P : Nat) (hP : 8 ≤ P) :
    allStrictUpper P (QRat.mkPos 8 P (by omega)) = false := by
  let t := QRat.mkPos 8 P (by omega)
  have ht_pos : QRat.zero < t := by
    change (0 : Int) * (P : Int) < 8 * 1; omega
  have ht_nn : QRat.zero ≤ t := QRat.le_of_lt ht_pos
  cases h : allStrictUpper P t with
  | false => rfl
  | true =>
    exfalso
    have hall := (allStrictUpper_iff P t).mp h
    let q := P / 8 + 1
    have h4q : 4 * q ≤ P := by omega
    have hqt : QRat.one < QRat.ofNat q * t := by
      change (1 : Int) * ((1 * P : Nat) : Int) < ((q : Int) * 8) * 1
      simp only [Int.natCast_mul, Int.natCast_one]; omega
    have him_nn : ∀ k, k ≤ P → QRat.zero ≤ (onePlusItPow t k).im := by
      intro k hk
      cases k with
      | zero => exact QRat.le_refl _
      | succ k' => exact QRat.le_of_lt (hall (k' + 1) (by omega) hk)
    -- Helper: R_{k+1} = R_k - t * I_k ≤ R_k whenever I_k ≥ 0
    have hre_dec : ∀ k, k < P → (onePlusItPow t (k + 1)).re ≤ (onePlusItPow t k).re := by
      intro k hk
      have hi := him_nn k (by omega)
      change (QRat.one * (onePlusItPow t k).re - t * (onePlusItPow t k).im) ≤ (onePlusItPow t k).re
      have h1 : QRat.one * (onePlusItPow t k).re ≈q (onePlusItPow t k).re := QRat.one_mul_eqv _
      have h2 : QRat.zero ≤ t * (onePlusItPow t k).im := by
        have h0 : QRat.zero ≈q t * QRat.zero := by
          unfold QRat.eqv QRat.zero; change 0 * ((t.den * 1 : Nat) : Int) = (t.num * 0) * 1; grind
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left ht_nn hi)
      have h3 := QRat.sub_le_sub_of_le (QRat.le_of_eqv h1) h2
      exact QRat.le_of_eqv_right h3 (QRat.sub_zero_eqv _)
    -- Transitive monotone decrease of R:
    have hre_antitone : ∀ k1 k2, k1 ≤ k2 → k2 ≤ P → (onePlusItPow t k2).re ≤ (onePlusItPow t k1).re := by
      intro k1 k2 h12 h2P
      induction k2 with
      | zero => have : k1 = 0 := by omega
                subst this; exact QRat.le_refl _
      | succ r ih =>
        by_cases heq : k1 = r + 1
        · subst heq; exact QRat.le_refl _
        · exact QRat.le_trans (hre_dec r (by omega)) (ih (by omega) (by omega))
    -- Helper: I_{k+1} = I_k + t * R_k
    have him_step : ∀ k, (onePlusItPow t (k + 1)).im ≈q (onePlusItPow t k).im + t * (onePlusItPow t k).re := by
      intro k
      change QRat.one * (onePlusItPow t k).im + t * (onePlusItPow t k).re ≈q _
      exact QRat.eqv_add_congr (QRat.one_mul_eqv _) (QRat.eqv_refl _)
    have hre_step : ∀ k, (onePlusItPow t (k + 1)).re ≈q (onePlusItPow t k).re - t * (onePlusItPow t k).im := by
      intro k
      change QRat.one * (onePlusItPow t k).re - t * (onePlusItPow t k).im ≈q _
      exact QRat.eqv_sub_congr (QRat.one_mul_eqv _) (QRat.eqv_refl _)
    -- CLAIM 1: There exists k1 ≤ q with R_{k1} < I_{k1}.
    have hC1 : ∃ k1, k1 ≤ q ∧ (onePlusItPow t k1).re < (onePlusItPow t k1).im := by
      apply Classical.byContradiction; intro hnot
      have hall_ge : ∀ j, j ≤ q → (onePlusItPow t j).im ≤ (onePlusItPow t j).re := by
        intro j hj
        have hn : ¬ (onePlusItPow t j).re < (onePlusItPow t j).im := fun hlt => hnot ⟨j, hj, hlt⟩
        change ¬ ((onePlusItPow t j).re.num * ((onePlusItPow t j).im.den : Int) <
            (onePlusItPow t j).im.num * ((onePlusItPow t j).re.den : Int)) at hn
        change (onePlusItPow t j).im.num * ((onePlusItPow t j).re.den : Int) ≤
          (onePlusItPow t j).re.num * ((onePlusItPow t j).im.den : Int); omega
      -- Induction: (j * t) * R_j ≤ I_j for all j ≤ q!
      have hind : ∀ j, j ≤ q → (QRat.ofNat j * t) * (onePlusItPow t j).re ≤ (onePlusItPow t j).im := by
        intro j
        induction j with
        | zero =>
          intro _
          have h0 : (QRat.ofNat 0 * t) * (onePlusItPow t 0).re ≈q QRat.zero := by
            unfold QRat.eqv QRat.ofNat QRat.zero; let x := (onePlusItPow t 0).re
            change ((0 * t.num) * x.num) * 1 = 0 * (((1 * t.den) * x.den : Nat) : Int); grind
          exact QRat.le_of_eqv h0
        | succ s ih =>
          intro hs
          have hih := ih (by omega)
          have hRs_pos : QRat.zero ≤ (onePlusItPow t s).re :=
            QRat.le_trans (him_nn s (by omega)) (hall_ge s (by omega))
          have hR_dec := hre_dec s (by omega)
          have hst_nn : QRat.zero ≤ QRat.ofNat (s + 1) * t := by
            have h1 : QRat.zero ≤ QRat.ofNat (s + 1) := by change (0 : Int) * 1 ≤ ((s + 1 : Nat) : Int) * 1; omega
            have h0 : QRat.zero ≈q QRat.ofNat (s + 1) * QRat.zero := by
              unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((s + 1 : Nat) : Int) * 0) * 1; grind
            exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left h1 ht_nn)
          have h1 := QRat.mul_le_mul_of_nonneg_left hst_nn hR_dec
          have h2 : (QRat.ofNat (s + 1) * t) * (onePlusItPow t s).re ≈q
              (QRat.ofNat s * t) * (onePlusItPow t s).re + t * (onePlusItPow t s).re := by
            unfold QRat.eqv QRat.ofNat; let R := (onePlusItPow t s).re
            change ((((s + 1 : Nat) : Int) * t.num) * R.num) * ((((1 * t.den) * R.den) * (t.den * R.den) : Nat) : Int) =
              ((((s : Int) * t.num) * R.num) * ((t.den * R.den : Nat) : Int) +
                (t.num * R.num) * (((1 * t.den) * R.den : Nat) : Int)) * (((1 * t.den) * R.den : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
          have h3 := QRat.add_le_add hih (QRat.le_refl (t * (onePlusItPow t s).re))
          exact QRat.le_trans h1 (QRat.le_of_eqv_left h2 (QRat.le_of_eqv_right h3 (QRat.eqv_symm (him_step s))))
      have hq_ind := hind q (Nat.le_refl q)
      have hRq_pos : QRat.zero < (onePlusItPow t q).re :=
        QRat.lt_of_lt_of_le (hall q (by omega) (by omega)) (hall_ge q (Nat.le_refl q))
      -- (q * t) * R_q > 1 * R_q = R_q ≥ I_q, contradicting hq_ind!
      have hlt : (onePlusItPow t q).re < (QRat.ofNat q * t) * (onePlusItPow t q).re := by
        have h1 := QRat.mul_lt_mul_of_pos_right hqt hRq_pos
        exact QRat.lt_of_eqv_left (QRat.eqv_symm (QRat.one_mul_eqv _)) h1
      have hcontra := QRat.lt_of_lt_of_le (QRat.lt_of_le_of_lt (hall_ge q (Nat.le_refl q)) hlt) hq_ind
      change (onePlusItPow t q).im.num * ((onePlusItPow t q).im.den : Int) <
        (onePlusItPow t q).im.num * ((onePlusItPow t q).im.den : Int) at hcontra
      omega
    rcases hC1 with ⟨k1, hk1q, hk1_lt⟩
    -- CLAIM 2: There exists k2 ≤ 2 * q with R_{k2} ≤ 0.
    have hC2 : ∃ k2, k2 ≤ 2 * q ∧ (onePlusItPow t k2).re ≤ QRat.zero := by
      by_cases hk1_le : (onePlusItPow t k1).re ≤ QRat.zero
      · exact ⟨k1, by omega, hk1_le⟩
      · apply Classical.byContradiction; intro hnot
        have hall_pos : ∀ s, s ≤ q → QRat.zero < (onePlusItPow t (k1 + s)).re := by
          intro s hs
          have hn : ¬ (onePlusItPow t (k1 + s)).re ≤ QRat.zero := fun hle => hnot ⟨k1 + s, by omega, hle⟩
          change ¬ ((onePlusItPow t (k1 + s)).re.num * 1 ≤ (0 : Int) * ((onePlusItPow t (k1 + s)).re.den : Int)) at hn
          change (0 : Int) * ((onePlusItPow t (k1 + s)).re.den : Int) < (onePlusItPow t (k1 + s)).re.num * 1; omega
        have hI_inc : ∀ s, s ≤ q → (onePlusItPow t k1).im ≤ (onePlusItPow t (k1 + s)).im := by
          intro s; induction s with
          | zero => intro _; exact QRat.le_refl _
          | succ j ih =>
            intro hj
            have hRj := QRat.le_of_lt (hall_pos j (by omega))
            have htR : QRat.zero ≤ t * (onePlusItPow t (k1 + j)).re := by
              have h0 : QRat.zero ≈q t * QRat.zero := by
                unfold QRat.eqv QRat.zero; change 0 * ((t.den * 1 : Nat) : Int) = (t.num * 0) * 1; grind
              exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left ht_nn hRj)
            have hstep := QRat.le_of_eqv_right
              (QRat.add_le_add (ih (by omega)) htR)
              (QRat.eqv_symm (him_step (k1 + j)))
            exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) hstep
        have hR_drop : ∀ s, s ≤ q →
            (onePlusItPow t (k1 + s)).re + (QRat.ofNat s * t) * (onePlusItPow t k1).im ≤ (onePlusItPow t k1).re := by
          intro s; induction s with
          | zero =>
            intro _
            have h0 : (onePlusItPow t k1).re + (QRat.ofNat 0 * t) * (onePlusItPow t k1).im ≈q (onePlusItPow t k1).re := by
              have hz : (QRat.ofNat 0 * t) * (onePlusItPow t k1).im ≈q QRat.zero := by
                unfold QRat.eqv QRat.ofNat QRat.zero; let x := (onePlusItPow t k1).im
                change ((0 * t.num) * x.num) * 1 = 0 * (((1 * t.den) * x.den : Nat) : Int); grind
              exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) hz) (QRat.add_zero_eqv _)
            exact QRat.le_of_eqv h0
          | succ j ih =>
            intro hj
            have h1 := hre_step (k1 + j)
            have h2 := QRat.mul_le_mul_of_nonneg_left ht_nn (hI_inc j (by omega))
            have h3 : (onePlusItPow t (k1 + j + 1)).re + t * (onePlusItPow t k1).im ≤ (onePlusItPow t (k1 + j)).re := by
              have hsub := QRat.sub_le_sub_of_le (QRat.le_refl (onePlusItPow t (k1 + j)).re) h2
              have hle := QRat.le_of_eqv_left h1 hsub
              have ha := QRat.add_le_add hle (QRat.le_refl (t * (onePlusItPow t k1).im))
              have hcancel : ((onePlusItPow t (k1 + j)).re - t * (onePlusItPow t k1).im) +
                  t * (onePlusItPow t k1).im ≈q (onePlusItPow t (k1 + j)).re := by
                unfold QRat.eqv; let A := (onePlusItPow t (k1 + j)).re; let B := t * (onePlusItPow t k1).im
                change ((A.num * (B.den : Int) - B.num * (A.den : Int)) * (B.den : Int) +
                    B.num * ((A.den * B.den : Nat) : Int)) * (A.den : Int) =
                  A.num * (((A.den * B.den) * B.den : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              exact QRat.le_of_eqv_right ha hcancel
            have h4 := QRat.add_le_add h3 (QRat.le_refl ((QRat.ofNat j * t) * (onePlusItPow t k1).im))
            have h5 : (onePlusItPow t (k1 + (j + 1))).re + (QRat.ofNat (j + 1) * t) * (onePlusItPow t k1).im ≈q
                ((onePlusItPow t (k1 + j + 1)).re + t * (onePlusItPow t k1).im) +
                (QRat.ofNat j * t) * (onePlusItPow t k1).im := by
              unfold QRat.eqv QRat.ofNat
              let R := (onePlusItPow t (k1 + j + 1)).re; let I := (onePlusItPow t k1).im
              change (R.num * (((1 * t.den) * I.den : Nat) : Int) +
                  ((((j + 1 : Nat) : Int) * t.num) * I.num) * (R.den : Int)) *
                  (((R.den * (t.den * I.den)) * ((1 * t.den) * I.den) : Nat) : Int) =
                ((R.num * ((t.den * I.den : Nat) : Int) + (t.num * I.num) * (R.den : Int)) *
                  (((1 * t.den) * I.den : Nat) : Int) +
                  (((j : Int) * t.num) * I.num) * ((R.den * (t.den * I.den) : Nat) : Int)) *
                  ((R.den * ((1 * t.den) * I.den) : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
            exact QRat.le_trans (QRat.le_of_eqv_left h5 h4) (ih (by omega))
        have hq_drop := hR_drop q (Nat.le_refl q)
        have hI_pos : QRat.zero < (onePlusItPow t k1).im := by
          cases k1 with
          | zero => exfalso; exact (by decide : ¬ (QRat.one < QRat.zero)) hk1_lt
          | succ k1' => exact hall (k1' + 1) (by omega) (by omega)
        have hqt_I : (onePlusItPow t k1).im < (QRat.ofNat q * t) * (onePlusItPow t k1).im :=
          QRat.lt_of_eqv_left (QRat.eqv_symm (QRat.one_mul_eqv _)) (QRat.mul_lt_mul_of_pos_right hqt hI_pos)
        have hR_lt := QRat.lt_trans hk1_lt hqt_I
        have hpos_q := hall_pos q (Nat.le_refl q)
        have hsum_gt : (onePlusItPow t k1).re <
            (onePlusItPow t (k1 + q)).re + (QRat.ofNat q * t) * (onePlusItPow t k1).im := by
          have h1 := QRat.add_lt_add_of_lt_of_le hpos_q (QRat.le_of_lt hR_lt)
          exact QRat.lt_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _)) h1
        have hcontra := QRat.lt_of_lt_of_le hsum_gt hq_drop
        change (onePlusItPow t k1).re.num * ((onePlusItPow t k1).re.den : Int) <
          (onePlusItPow t k1).re.num * ((onePlusItPow t k1).re.den : Int) at hcontra
        omega
    rcases hC2 with ⟨k2, hk2q, hk2_le⟩
    -- CLAIM 3: For all j ∈ [k2, P], R_j ≤ 0 and I_{j+1} ≤ I_j; at k3 = k2 + q ≤ 3q, -R_{k3} > I_{k3}!
    have hR_np : ∀ j, k2 ≤ j → j ≤ P → (onePlusItPow t j).re ≤ QRat.zero := fun j h1 h2 =>
      QRat.le_trans (hre_antitone k2 j h1 h2) hk2_le
    have hI_dec : ∀ j, k2 ≤ j → j < P → (onePlusItPow t (j + 1)).im ≤ (onePlusItPow t j).im := by
      intro j h1 h2
      have hRj := hR_np j h1 (by omega)
      have htR : t * (onePlusItPow t j).re ≤ QRat.zero := by
        have h0 : t * QRat.zero ≈q QRat.zero := by
          unfold QRat.eqv QRat.zero; change (t.num * 0) * 1 = 0 * ((t.den * 1 : Nat) : Int); grind
        exact QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left ht_nn hRj) h0
      exact QRat.le_of_eqv_left (him_step j)
        (QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl _) htR) (QRat.add_zero_eqv _))
    have hnegR_ind : ∀ s, s ≤ q →
        (QRat.ofNat s * t) * (onePlusItPow t (k2 + s)).im ≤ -(onePlusItPow t (k2 + s)).re := by
      intro s; induction s with
      | zero =>
        intro _
        have h0 : (QRat.ofNat 0 * t) * (onePlusItPow t k2).im ≈q QRat.zero := by
          unfold QRat.eqv QRat.ofNat QRat.zero; let x := (onePlusItPow t k2).im
          change ((0 * t.num) * x.num) * 1 = 0 * (((1 * t.den) * x.den : Nat) : Int); grind
        have hneg : QRat.zero ≤ -(onePlusItPow t k2).re := by
          change (onePlusItPow t k2).re.num * 1 ≤ (0 : Int) * ((onePlusItPow t k2).re.den : Int) at hk2_le
          change (0 : Int) * ((onePlusItPow t k2).re.den : Int) ≤ (-(onePlusItPow t k2).re.num) * 1; omega
        exact QRat.le_of_eqv_left h0 hneg
      | succ j ih =>
        intro hj
        have hst_nn : QRat.zero ≤ QRat.ofNat (j + 1) * t := by
          have h1 : QRat.zero ≤ QRat.ofNat (j + 1) := by change (0 : Int) * 1 ≤ ((j + 1 : Nat) : Int) * 1; omega
          have h0 : QRat.zero ≈q QRat.ofNat (j + 1) * QRat.zero := by
            unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((j + 1 : Nat) : Int) * 0) * 1; grind
          exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left h1 ht_nn)
        have h1 := QRat.mul_le_mul_of_nonneg_left hst_nn (hI_dec (k2 + j) (by omega) (by omega))
        have h2 : (QRat.ofNat (j + 1) * t) * (onePlusItPow t (k2 + j)).im ≈q
            (QRat.ofNat j * t) * (onePlusItPow t (k2 + j)).im + t * (onePlusItPow t (k2 + j)).im := by
          unfold QRat.eqv QRat.ofNat; let I := (onePlusItPow t (k2 + j)).im
          change ((((j + 1 : Nat) : Int) * t.num) * I.num) * ((((1 * t.den) * I.den) * (t.den * I.den) : Nat) : Int) =
            ((((j : Int) * t.num) * I.num) * ((t.den * I.den : Nat) : Int) +
              (t.num * I.num) * (((1 * t.den) * I.den : Nat) : Int)) * (((1 * t.den) * I.den : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        have h3 := QRat.add_le_add (ih (by omega)) (QRat.le_refl (t * (onePlusItPow t (k2 + j)).im))
        have h4 : -(onePlusItPow t (k2 + j)).re + t * (onePlusItPow t (k2 + j)).im ≈q
            -(onePlusItPow t (k2 + (j + 1))).re := by
          have hstep := QRat.eqv_neg_congr (hre_step (k2 + j))
          have hneg_sub : -((onePlusItPow t (k2 + j)).re - t * (onePlusItPow t (k2 + j)).im) ≈q
              -(onePlusItPow t (k2 + j)).re + t * (onePlusItPow t (k2 + j)).im := by
            unfold QRat.eqv; let A := (onePlusItPow t (k2 + j)).re; let B := t * (onePlusItPow t (k2 + j)).im
            change (-(A.num * (B.den : Int) - B.num * (A.den : Int))) * ((A.den * B.den : Nat) : Int) =
              ((-A.num) * (B.den : Int) + B.num * (A.den : Int)) * ((A.den * B.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_trans (QRat.eqv_symm hneg_sub) (QRat.eqv_symm hstep)
        exact QRat.le_trans h1 (QRat.le_of_eqv_left h2 (QRat.le_of_eqv_right h3 h4))
    let k3 := k2 + q
    have hIk3_pos : QRat.zero < (onePlusItPow t k3).im := hall k3 (by omega) (by omega)
    have hk3_gt : (onePlusItPow t k3).im < -(onePlusItPow t k3).re :=
      QRat.lt_of_lt_of_le
        (QRat.lt_of_eqv_left (QRat.eqv_symm (QRat.one_mul_eqv _)) (QRat.mul_lt_mul_of_pos_right hqt hIk3_pos))
        (hnegR_ind q (Nat.le_refl q))
    -- CLAIM 4: For s ≤ q, I_{k3 + s} + (s * t) * (-R_{k3}) ≤ I_{k3}, giving I_{k3 + q} < 0!
    have hI_drop : ∀ s, s ≤ q →
        (onePlusItPow t (k3 + s)).im + (QRat.ofNat s * t) * (-(onePlusItPow t k3).re) ≤ (onePlusItPow t k3).im := by
      intro s; induction s with
      | zero =>
        intro _
        have h0 : (onePlusItPow t k3).im + (QRat.ofNat 0 * t) * (-(onePlusItPow t k3).re) ≈q (onePlusItPow t k3).im := by
          have hz : (QRat.ofNat 0 * t) * (-(onePlusItPow t k3).re) ≈q QRat.zero := by
            unfold QRat.eqv QRat.ofNat QRat.zero; let x := -(onePlusItPow t k3).re
            change ((0 * t.num) * x.num) * 1 = 0 * (((1 * t.den) * x.den : Nat) : Int); grind
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) hz) (QRat.add_zero_eqv _)
        exact QRat.le_of_eqv h0
      | succ j ih =>
        intro hj
        have hRle := hre_antitone k3 (k3 + j) (by omega) (by omega)
        have htR := QRat.mul_le_mul_of_nonneg_left ht_nn hRle
        have h1 : (onePlusItPow t (k3 + j + 1)).im ≤ (onePlusItPow t (k3 + j)).im + t * (onePlusItPow t k3).re :=
          QRat.le_of_eqv_left (him_step (k3 + j)) (QRat.add_le_add (QRat.le_refl _) htR)
        have h2 := QRat.add_le_add h1 (QRat.le_refl (t * (-(onePlusItPow t k3).re)))
        have hcancel : ((onePlusItPow t (k3 + j)).im + t * (onePlusItPow t k3).re) +
            t * (-(onePlusItPow t k3).re) ≈q (onePlusItPow t (k3 + j)).im := by
          unfold QRat.eqv; let A := (onePlusItPow t (k3 + j)).im; let R := (onePlusItPow t k3).re
          change ((A.num * ((t.den * R.den : Nat) : Int) + (t.num * R.num) * (A.den : Int)) * ((t.den * R.den : Nat) : Int) +
              (t.num * (-R.num)) * ((A.den * (t.den * R.den) : Nat) : Int)) * (A.den : Int) =
            A.num * (((A.den * (t.den * R.den)) * (t.den * R.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        have h3 := QRat.add_le_add (QRat.le_of_eqv_right h2 hcancel)
          (QRat.le_refl ((QRat.ofNat j * t) * (-(onePlusItPow t k3).re)))
        have h4 : (onePlusItPow t (k3 + (j + 1))).im + (QRat.ofNat (j + 1) * t) * (-(onePlusItPow t k3).re) ≈q
            ((onePlusItPow t (k3 + j + 1)).im + t * (-(onePlusItPow t k3).re)) +
            (QRat.ofNat j * t) * (-(onePlusItPow t k3).re) := by
          unfold QRat.eqv QRat.ofNat
          let I := (onePlusItPow t (k3 + j + 1)).im; let M := -(onePlusItPow t k3).re
          change (I.num * (((1 * t.den) * M.den : Nat) : Int) +
              ((((j + 1 : Nat) : Int) * t.num) * M.num) * (I.den : Int)) *
              (((I.den * (t.den * M.den)) * ((1 * t.den) * M.den) : Nat) : Int) =
            ((I.num * ((t.den * M.den : Nat) : Int) + (t.num * M.num) * (I.den : Int)) *
              (((1 * t.den) * M.den : Nat) : Int) +
              (((j : Int) * t.num) * M.num) * ((I.den * (t.den * M.den) : Nat) : Int)) *
              ((I.den * ((1 * t.den) * M.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        exact QRat.le_trans (QRat.le_of_eqv_left h4 h3) (ih (by omega))
    have hq_idrop := hI_drop q (Nat.le_refl q)
    have hM_pos : QRat.zero < -(onePlusItPow t k3).re := QRat.lt_trans hIk3_pos hk3_gt
    have hgt_M : -(onePlusItPow t k3).re < (QRat.ofNat q * t) * (-(onePlusItPow t k3).re) :=
      QRat.lt_of_eqv_left (QRat.eqv_symm (QRat.one_mul_eqv _)) (QRat.mul_lt_mul_of_pos_right hqt hM_pos)
    have hI_end_pos : QRat.zero < (onePlusItPow t (k3 + q)).im := hall (k3 + q) (by omega) (by omega)
    have hsum_gt : (onePlusItPow t k3).im <
        (onePlusItPow t (k3 + q)).im + (QRat.ofNat q * t) * (-(onePlusItPow t k3).re) :=
      QRat.lt_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
        (QRat.add_lt_add_of_lt_of_le hI_end_pos (QRat.le_of_lt (QRat.lt_trans hk3_gt hgt_M)))
    have hcontra := QRat.lt_of_lt_of_le hsum_gt hq_idrop
    change (onePlusItPow t k3).im.num * ((onePlusItPow t k3).im.den : Int) <
      (onePlusItPow t k3).im.num * ((onePlusItPow t k3).im.den : Int) at hcontra
    omega

/-- Elementary Bernoulli reverse inequality: for `0 ≤ x` and `k : Nat`,
    `(1 + x)^k * (1 - k * x) ≤ 1`. Used to prove `|(1 + i a)^k|² ≤ 2` for `P ≥ 128`! -/
theorem onePlusItPow_normSq_le_two_of_le_eight_div {P : Nat} (hP : 128 ≤ P) {t : QRat}
    (ht0 : QRat.zero ≤ t) (ht8 : t ≤ QRat.mkPos 8 P (by omega)) (k : Nat) (hk : k ≤ P) :
    (onePlusItPow t k).normSq ≤ QRat.ofNat 2 := by
  let x := QRat.mkPos 64 (P * P) (by have := Nat.mul_pos (show 0 < P by omega) (show 0 < P by omega); omega)
  have ht2_le : t * t ≤ x := by
    change (0 : Int) * (t.den : Int) ≤ t.num * 1 at ht0
    change t.num * (P : Int) ≤ 8 * (t.den : Int) at ht8
    change (t.num * t.num) * ((P * P : Nat) : Int) ≤ 64 * ((t.den * t.den : Nat) : Int)
    simp only [Int.natCast_mul]
    have h1 : (t.num * (P : Int)) * (t.num * (P : Int)) ≤ (8 * (t.den : Int)) * (8 * (t.den : Int)) :=
      Int.mul_le_mul ht8 ht8 (Int.mul_nonneg (by omega) (by omega)) (by have := QRat.den_int_pos t; omega)
    grind
  have hbase : (⟨QRat.one, t⟩ : GaussRat).normSq ≤ QRat.one + x := by
    unfold GaussRat.normSq
    exact QRat.add_le_add (QRat.le_of_eqv (by decide : QRat.one * QRat.one ≈q QRat.one)) ht2_le
  -- Prove by induction on j ≤ P: (onePlusItPow t j).normSq * (1 - j * x) ≤ 1!
  have hind : ∀ j, j ≤ P →
      (onePlusItPow t j).normSq * (QRat.one - QRat.ofNat j * x) ≤ QRat.one := by
    intro j; induction j with
    | zero =>
      intro _
      have h1 : (onePlusItPow t 0).normSq * (QRat.one - QRat.ofNat 0 * x) ≈q QRat.one := by
        unfold onePlusItPow GaussRat.pow GaussRat.one GaussRat.normSq QRat.eqv QRat.one QRat.zero QRat.ofNat
        change (((1 * 1) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) *
            (1 * ((1 * x.den : Nat) : Int) - (0 * x.num) * 1)) * 1 =
          1 * ((((1 * 1) * (1 * 1)) * (1 * (1 * x.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv h1
    | succ r ih =>
      intro hr
      have h1rx_nn : QRat.zero ≤ QRat.one - QRat.ofNat (r + 1) * x := by
        change (0 : Int) * ((1 * (1 * (P * P)) : Nat) : Int) ≤
          (1 * ((1 * (P * P) : Nat) : Int) - (((r + 1 : Nat) : Int) * 64) * 1) * 1
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
        have : (r + 1) * 64 ≤ P * P := by
          calc (r + 1) * 64 ≤ P * 64 := Nat.mul_le_mul_right 64 hr
            _ ≤ P * P := Nat.mul_le_mul_left P (by omega)
        omega
      have hstep_fac : (QRat.one + x) * (QRat.one - QRat.ofNat (r + 1) * x) ≤
          QRat.one - QRat.ofNat r * x := by
        -- Difference = (r + 1) * x² ≥ 0!
        have hdiff_nn : QRat.zero ≤ QRat.ofNat (r + 1) * (x * x) := by
          have h1 : QRat.zero ≤ QRat.ofNat (r + 1) := by change (0 : Int) * 1 ≤ ((r + 1 : Nat) : Int) * 1; omega
          have h0 : QRat.zero ≈q QRat.ofNat (r + 1) * QRat.zero := by
            unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((r + 1 : Nat) : Int) * 0) * 1; grind
          exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left h1 (QRat.sq_nonneg x))
        have hid : (QRat.one + x) * (QRat.one - QRat.ofNat (r + 1) * x) + QRat.ofNat (r + 1) * (x * x) ≈q
            QRat.one - QRat.ofNat r * x := by
          unfold QRat.eqv QRat.one QRat.ofNat
          change (((1 * (x.den : Int) + x.num * 1) * (1 * ((1 * x.den : Nat) : Int) - (((r + 1 : Nat) : Int) * x.num) * 1)) *
              ((1 * (x.den * x.den) : Nat) : Int) +
              ((((r + 1 : Nat) : Int) * (x.num * x.num)) * (((1 * x.den) * (1 * (1 * x.den)) : Nat) : Int))) *
              ((1 * (1 * x.den) : Nat) : Int) =
            (1 * ((1 * x.den : Nat) : Int) - ((r : Int) * x.num) * 1) *
              ((((1 * x.den) * (1 * (1 * x.den))) * (1 * (x.den * x.den)) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl _) hdiff_nn) hid)
      have hmul := normSq_mul ⟨QRat.one, t⟩ (onePlusItPow t r)
      have h1 : (⟨QRat.one, t⟩ : GaussRat).normSq * (QRat.one - QRat.ofNat (r + 1) * x) ≤
          QRat.one - QRat.ofNat r * x :=
        QRat.le_trans
          (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
            (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left h1rx_nn hbase) (QRat.mul_comm_eqv _ _)))
          hstep_fac
      have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (onePlusItPow t r)) h1
      have hrearr : (onePlusItPow t (r + 1)).normSq * (QRat.one - QRat.ofNat (r + 1) * x) ≈q
          (onePlusItPow t r).normSq * ((⟨QRat.one, t⟩ : GaussRat).normSq * (QRat.one - QRat.ofNat (r + 1) * x)) := by
        have ha := QRat.eqv_mul_congr hmul (QRat.eqv_refl (QRat.one - QRat.ofNat (r + 1) * x))
        have hb : ((⟨QRat.one, t⟩ : GaussRat).normSq * (onePlusItPow t r).normSq) *
            (QRat.one - QRat.ofNat (r + 1) * x) ≈q
            (onePlusItPow t r).normSq * ((⟨QRat.one, t⟩ : GaussRat).normSq * (QRat.one - QRat.ofNat (r + 1) * x)) := by
          exact QRat.eqv_trans
            (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _))
            (QRat.mul_assoc_eqv _ _ _)
        exact QRat.eqv_trans ha hb
      exact QRat.le_trans (QRat.le_of_eqv_left hrearr h2) (ih (by omega))
  -- At k ≤ P: 1 - k * x ≥ 1 - 64 / P ≥ 1/2, so |z^k|² * (1/2) ≤ |z^k|² * (1 - kx) ≤ 1 => |z^k|² ≤ 2!
  have hhalf : QRat.mkPos 1 2 (by omega) ≤ QRat.one - QRat.ofNat k * x := by
    change (1 : Int) * ((1 * (1 * (P * P)) : Nat) : Int) ≤
      (1 * ((1 * (P * P) : Nat) : Int) - ((k : Int) * 64) * 1) * 2
    simp only [Int.natCast_mul, Int.natCast_one]
    have h64 : 128 * k ≤ P * P := by
      calc 128 * k ≤ 128 * P := Nat.mul_le_mul_left 128 hk
        _ ≤ P * P := Nat.mul_le_mul_right P hP
    omega
  have hle1 := QRat.le_trans
    (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (onePlusItPow t k)) hhalf)
    (hind k hk)
  let N := (onePlusItPow t k).normSq
  change (N.num * 1) * 1 ≤ 1 * ((N.den * 2 : Nat) : Int) at hle1
  change N.num * 1 ≤ 2 * (N.den : Int)
  simp only [Int.natCast_mul] at hle1; omega

/-- **Unimodal Monotone-Re Lower Bound on `Im((1 + i a)^k)`**:
    Whenever `allStrictUpper P a = true` and `1/(4P) ≤ a`, for EVERY `1 ≤ k < P`:
    `min(k, P - k) / (8 P) ≤ Im((1 + i a)^k)`! -/
theorem onePlusItPow_im_lower_of_allStrictUpper {P : Nat} (hP : 3 ≤ P) {a : QRat}
    (ha_lo : QRat.mkPos 1 (4 * P) (by omega) ≤ a) (hall : allStrictUpper P a = true)
    (k : Nat) (hk1 : 1 ≤ k) (hkP : k < P) :
    QRat.mkPos ((min k (P - k) : Nat) : Int) (8 * P) (by omega) ≤ (onePlusItPow a k).im := by
  have him_pos := (allStrictUpper_iff P a).mp hall
  have ha_pos : QRat.zero < a := QRat.lt_of_lt_of_le (by change (0 : Int) * ((4 * P : Nat) : Int) < 1 * 1; omega) ha_lo
  have ha_nn : QRat.zero ≤ a := QRat.le_of_lt ha_pos
  have him_nn : ∀ j, j ≤ P → QRat.zero ≤ (onePlusItPow a j).im := by
    intro j hj; cases j with
    | zero => exact QRat.le_refl _
    | succ j' => exact QRat.le_of_lt (him_pos (j' + 1) (by omega) hj)
  -- R_j is monotonically decreasing on 0 ≤ j ≤ P!
  have hre_dec : ∀ j, j < P → (onePlusItPow a (j + 1)).re ≤ (onePlusItPow a j).re := by
    intro j hj
    have h1 : QRat.one * (onePlusItPow a j).re ≈q (onePlusItPow a j).re := QRat.one_mul_eqv _
    have h2 : QRat.zero ≤ a * (onePlusItPow a j).im := by
      have h0 : QRat.zero ≈q a * QRat.zero := by
        unfold QRat.eqv QRat.zero; change 0 * ((a.den * 1 : Nat) : Int) = (a.num * 0) * 1; grind
      exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left ha_nn (him_nn j (by omega)))
    exact QRat.le_of_eqv_right (QRat.sub_le_sub_of_le (QRat.le_of_eqv h1) h2) (QRat.sub_zero_eqv _)
  have hre_antitone : ∀ j1 j2, j1 ≤ j2 → j2 ≤ P → (onePlusItPow a j2).re ≤ (onePlusItPow a j1).re := by
    intro j1 j2 h12 h2P
    induction j2 with
    | zero => have : j1 = 0 := by omega
              subst this; exact QRat.le_refl _
    | succ r ih =>
      by_cases heq : j1 = r + 1
      · subst heq; exact QRat.le_refl _
      · exact QRat.le_trans (hre_dec r (by omega)) (ih (by omega) (by omega))
  have him_step : ∀ j, (onePlusItPow a (j + 1)).im ≈q (onePlusItPow a j).im + a * (onePlusItPow a j).re := fun j =>
    QRat.eqv_add_congr (QRat.one_mul_eqv _) (QRat.eqv_refl _)
  -- If Im((1+ia)^k) ≥ 1/2, done immediately since min(k, P - k) / (8 P) ≤ 1/16 < 1/2!
  by_cases hbig : QRat.mkPos 1 2 (by decide) ≤ (onePlusItPow a k).im
  · have hmin_le : QRat.mkPos ((min k (P - k) : Nat) : Int) (8 * P) (by omega) ≤ QRat.mkPos 1 2 (by decide) := by
      unfold QRat.mkPos; change ((min k (P - k) : Nat) : Int) * 2 ≤ 1 * ((8 * P : Nat) : Int)
      have : min k (P - k) ≤ P := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt hkP)
      omega
    exact QRat.le_trans hmin_le hbig
  · have hIk_lt : (onePlusItPow a k).im < QRat.mkPos 1 2 (by decide) := by
      change ¬ ((1 : Int) * ((onePlusItPow a k).im.den : Int) ≤ (onePlusItPow a k).im.num * 2) at hbig
      change (onePlusItPow a k).im.num * 2 < 1 * ((onePlusItPow a k).im.den : Int); omega
    -- Helper: if 0 ≤ I_j < 1/2, then R_j² > 1/4, so R_j ≥ 0 → R_j ≥ 1/2 and R_j < 0 → -R_j ≥ 1/2!
    have hR_ge_half : ∀ j, (onePlusItPow a j).im < QRat.mkPos 1 2 (by decide) →
        QRat.zero ≤ (onePlusItPow a j).im →
        (QRat.zero ≤ (onePlusItPow a j).re → QRat.mkPos 1 2 (by decide) ≤ (onePlusItPow a j).re) ∧
        ((onePlusItPow a j).re < QRat.zero → QRat.mkPos 1 2 (by decide) ≤ -(onePlusItPow a j).re) := by
      intro j hIlt hInn
      have h1 := onePlusItPow_normSq_ge_one a j
      have hIsq : (onePlusItPow a j).im * (onePlusItPow a j).im < QRat.mkPos 1 4 (by decide) := by
        let I := (onePlusItPow a j).im
        change (0 : Int) * (I.den : Int) ≤ I.num * 1 at hInn
        change I.num * 2 < 1 * (I.den : Int) at hIlt
        change (I.num * I.num) * 4 < 1 * ((I.den * I.den : Nat) : Int)
        simp only [Int.natCast_mul]
        have h := int_sq_lt_of_lt (by omega : 0 ≤ I.num * 2) (by omega : I.num * 2 < (I.den : Int))
        grind
      have hRsq : QRat.mkPos 1 4 (by decide) < (onePlusItPow a j).re * (onePlusItPow a j).re := by
        -- R² + I² ≥ 1 and I² < 1/4 => R² > 3/4 > 1/4!
        let R2 := (onePlusItPow a j).re * (onePlusItPow a j).re
        let I2 := (onePlusItPow a j).im * (onePlusItPow a j).im
        change (1 : Int) * ((R2.den * I2.den : Nat) : Int) ≤
          (R2.num * (I2.den : Int) + I2.num * (R2.den : Int)) * 1 at h1
        change I2.num * 4 < 1 * (I2.den : Int) at hIsq
        change (1 : Int) * (R2.den : Int) < R2.num * 4
        simp only [Int.natCast_mul] at h1
        have hRd := QRat.den_int_pos R2
        have hId := QRat.den_int_pos I2
        have h3 : I2.num * 4 * (R2.den : Int) < (I2.den : Int) * (R2.den : Int) :=
          Int.mul_lt_mul_of_pos_right (by omega : I2.num * 4 < (I2.den : Int)) hRd
        have h4 : 4 * (R2.den : Int) * (I2.den : Int) ≤ 4 * (R2.num * (I2.den : Int)) + 4 * (I2.num * (R2.den : Int)) := by grind
        have h5 : (R2.den : Int) * (I2.den : Int) < (R2.num * 4) * (I2.den : Int) := by grind
        have h6 := Int.lt_of_mul_lt_mul_right h5 (Int.le_of_lt hId)
        omega
      let R := (onePlusItPow a j).re
      change (1 : Int) * ((R.den * R.den : Nat) : Int) < (R.num * R.num) * 4 at hRsq
      simp only [Int.natCast_mul] at hRsq
      constructor
      · intro hRnn
        change (0 : Int) * (R.den : Int) ≤ R.num * 1 at hRnn
        change (1 : Int) * (R.den : Int) ≤ R.num * 2
        apply Classical.byContradiction; intro h
        have hlt : R.num * 2 < (R.den : Int) := by omega
        have := int_sq_lt_of_lt (by omega : 0 ≤ R.num * 2) hlt
        grind
      · intro hRlt
        change R.num * 1 < (0 : Int) * (R.den : Int) at hRlt
        change (1 : Int) * (R.den : Int) ≤ (-R.num) * 2
        apply Classical.byContradiction; intro h
        have hlt : (-R.num) * 2 < (R.den : Int) := by omega
        have := int_sq_lt_of_lt (by omega : 0 ≤ (-R.num) * 2) hlt
        grind
    have hstep_min : QRat.mkPos 1 (8 * P) (by omega) ≤ a * QRat.mkPos 1 2 (by decide) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (show QRat.zero ≤ QRat.mkPos 1 2 (by decide) by decide) ha_lo
      have h2 : QRat.mkPos 1 (8 * P) (by omega) ≈q QRat.mkPos 1 2 (by decide) * QRat.mkPos 1 (4 * P) (by omega) := by
        unfold QRat.eqv QRat.mkPos
        change 1 * ((2 * (4 * P) : Nat) : Int) = (1 * 1) * ((8 * P : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.le_of_eqv_left h2 (QRat.le_of_eqv_right h1 (QRat.mul_comm_eqv _ _))
    -- Split on R_k ≥ 0 vs R_k < 0!
    by_cases hRk : QRat.zero ≤ (onePlusItPow a k).re
    · -- R_j ≥ 0 for all j ≤ k, so I_j is increasing on [0, k], hence I_j < 1/2 and R_j ≥ 1/2 for all j < k!
      have hI_inc : ∀ j, j ≤ k → (onePlusItPow a j).im ≤ (onePlusItPow a k).im := by
        intro j hj
        have hstep_i : ∀ r, r < k → (onePlusItPow a r).im ≤ (onePlusItPow a (r + 1)).im := by
          intro r hr
          have hRr := QRat.le_trans hRk (hre_antitone r k (by omega) (by omega))
          have haR : QRat.zero ≤ a * (onePlusItPow a r).re := by
            have h0 : QRat.zero ≈q a * QRat.zero := by
              unfold QRat.eqv QRat.zero; change 0 * ((a.den * 1 : Nat) : Int) = (a.num * 0) * 1; grind
            exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left ha_nn hRr)
          exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
            (QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl _) haR) (QRat.eqv_symm (him_step r)))
        have htrans : ∀ d, j + d ≤ k → (onePlusItPow a j).im ≤ (onePlusItPow a (j + d)).im := by
          intro d; induction d with
          | zero => intro _; exact QRat.le_refl _
          | succ s ih => intro hs; exact QRat.le_trans (ih (by omega)) (hstep_i (j + s) (by omega))
        have hkj := htrans (k - j) (by omega)
        rwa [show j + (k - j) = k by omega] at hkj
      have hI_lb : ∀ j, j ≤ k → QRat.mkPos j (8 * P) (by omega) ≤ (onePlusItPow a j).im := by
        intro j; induction j with
        | zero => intro _; exact QRat.le_of_eqv (by unfold QRat.eqv QRat.mkPos; change 0 * 1 = 0 * ((8 * P : Nat) : Int); grind)
        | succ s ih =>
          intro hs
          have hIs_lt : (onePlusItPow a s).im < QRat.mkPos 1 2 (by decide) :=
            QRat.lt_of_le_of_lt (hI_inc s (by omega)) hIk_lt
          have hRs_ge := (hR_ge_half s hIs_lt (him_nn s (by omega))).1
            (QRat.le_trans hRk (hre_antitone s k (by omega) (by omega)))
          have haRs := QRat.le_trans hstep_min (QRat.mul_le_mul_of_nonneg_left ha_nn hRs_ge)
          have hadd := QRat.add_le_add (ih (by omega)) haRs
          have hsum_eq : QRat.mkPos (s + 1) (8 * P) (by omega) ≈q
              QRat.mkPos s (8 * P) (by omega) + QRat.mkPos 1 (8 * P) (by omega) := by
            unfold QRat.eqv QRat.mkPos
            change ((s + 1 : Nat) : Int) * (((8 * P) * (8 * P) : Nat) : Int) =
              ((s : Int) * ((8 * P : Nat) : Int) + 1 * ((8 * P : Nat) : Int)) * ((8 * P : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
          exact QRat.le_of_eqv_left hsum_eq (QRat.le_of_eqv_right hadd (QRat.eqv_symm (him_step s)))
      have hmin : QRat.mkPos ((min k (P - k) : Nat) : Int) (8 * P) (by omega) ≤ QRat.mkPos (k : Int) (8 * P) (by omega) := by
        unfold QRat.mkPos
        change ((min k (P - k) : Nat) : Int) * ((8 * P : Nat) : Int) ≤ (k : Int) * ((8 * P : Nat) : Int)
        have : min k (P - k) ≤ k := Nat.min_le_left _ _
        exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      exact QRat.le_trans hmin (hI_lb k (Nat.le_refl k))
    · -- R_k < 0, so R_j < 0 for all k ≤ j ≤ P, I_j is decreasing on [k, P], so I_j < 1/2 and -R_j ≥ 1/2 for all j ∈ [k, P]!
      have hRk_lt : (onePlusItPow a k).re < QRat.zero := by
        change ¬ ((0 : Int) * ((onePlusItPow a k).re.den : Int) ≤ (onePlusItPow a k).re.num * 1) at hRk
        change (onePlusItPow a k).re.num * 1 < (0 : Int) * ((onePlusItPow a k).re.den : Int); omega
      have hI_dec : ∀ j, k ≤ j → j ≤ P → (onePlusItPow a j).im ≤ (onePlusItPow a k).im := by
        intro j hkj hjP
        have hstep_d : ∀ r, k ≤ r → r < P → (onePlusItPow a (r + 1)).im ≤ (onePlusItPow a r).im := by
          intro r hkr hrP
          have hRr := QRat.le_of_lt (QRat.lt_of_le_of_lt (hre_antitone k r hkr (by omega)) hRk_lt)
          have haR : a * (onePlusItPow a r).re ≤ QRat.zero := by
            have h0 : a * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.zero; change (a.num * 0) * 1 = 0 * ((a.den * 1 : Nat) : Int); grind
            exact QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left ha_nn hRr) h0
          exact QRat.le_of_eqv_left (him_step r)
            (QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl _) haR) (QRat.add_zero_eqv _))
        have htrans : ∀ d, k + d ≤ P → (onePlusItPow a (k + d)).im ≤ (onePlusItPow a k).im := by
          intro d; induction d with
          | zero => intro _; exact QRat.le_refl _
          | succ s ih => intro hs; exact QRat.le_trans (hstep_d (k + s) (by omega) (by omega)) (ih (by omega))
        have hjk := htrans (j - k) (by omega)
        rwa [show k + (j - k) = j by omega] at hjk
      have hI_drop : ∀ d, k + d ≤ P →
          (onePlusItPow a (k + d)).im + QRat.mkPos d (8 * P) (by omega) ≤ (onePlusItPow a k).im := by
        intro d; induction d with
        | zero =>
          intro _
          have h0 : (onePlusItPow a k).im + QRat.mkPos 0 (8 * P) (by omega) ≈q (onePlusItPow a k).im := by
            have hz : QRat.mkPos 0 (8 * P) (by omega) ≈q QRat.zero := by
              unfold QRat.eqv QRat.mkPos QRat.zero; change 0 * 1 = 0 * ((8 * P : Nat) : Int); grind
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) hz) (QRat.add_zero_eqv _)
          exact QRat.le_of_eqv h0
        | succ s ih =>
          intro hs
          have hIs_lt : (onePlusItPow a (k + s)).im < QRat.mkPos 1 2 (by decide) :=
            QRat.lt_of_le_of_lt (hI_dec (k + s) (by omega) (by omega)) hIk_lt
          have hRs_lt : (onePlusItPow a (k + s)).re < QRat.zero :=
            QRat.lt_of_le_of_lt (hre_antitone k (k + s) (by omega) (by omega)) hRk_lt
          have hnegR_ge := (hR_ge_half (k + s) hIs_lt (him_nn (k + s) (by omega))).2 hRs_lt
          have haM := QRat.le_trans hstep_min (QRat.mul_le_mul_of_nonneg_left ha_nn hnegR_ge)
          -- I_{k+s+1} + 1/(8P) ≤ (I_{k+s} + a R_{k+s}) + a (-R_{k+s}) = I_{k+s}!
          have h1 : (onePlusItPow a (k + s + 1)).im + QRat.mkPos 1 (8 * P) (by omega) ≤
              (onePlusItPow a (k + s)).im := by
            have hadd := QRat.add_le_add (QRat.le_of_eqv (him_step (k + s))) haM
            have hcancel : ((onePlusItPow a (k + s)).im + a * (onePlusItPow a (k + s)).re) +
                a * (-(onePlusItPow a (k + s)).re) ≈q (onePlusItPow a (k + s)).im := by
              unfold QRat.eqv; let I := (onePlusItPow a (k + s)).im; let R := (onePlusItPow a (k + s)).re
              change ((I.num * ((a.den * R.den : Nat) : Int) + (a.num * R.num) * (I.den : Int)) * ((a.den * R.den : Nat) : Int) +
                  (a.num * (-R.num)) * ((I.den * (a.den * R.den) : Nat) : Int)) * (I.den : Int) =
                I.num * (((I.den * (a.den * R.den)) * (a.den * R.den) : Nat) : Int)
              simp only [Int.natCast_mul]; grind
            exact QRat.le_of_eqv_right hadd hcancel
          have h2 := QRat.add_le_add h1 (QRat.le_refl (QRat.mkPos s (8 * P) (by omega)))
          have hsum_eq : (onePlusItPow a (k + (s + 1))).im + QRat.mkPos (s + 1) (8 * P) (by omega) ≈q
              ((onePlusItPow a (k + s + 1)).im + QRat.mkPos 1 (8 * P) (by omega)) +
              QRat.mkPos s (8 * P) (by omega) := by
            unfold QRat.eqv QRat.mkPos; let I := (onePlusItPow a (k + s + 1)).im
            change (I.num * ((8 * P : Nat) : Int) + ((s + 1 : Nat) : Int) * (I.den : Int)) *
                (((I.den * (8 * P)) * (8 * P) : Nat) : Int) =
              ((I.num * ((8 * P : Nat) : Int) + 1 * (I.den : Int)) * ((8 * P : Nat) : Int) +
                (s : Int) * ((I.den * (8 * P) : Nat) : Int)) * ((I.den * (8 * P) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
          exact QRat.le_trans (QRat.le_of_eqv_left hsum_eq h2) (ih (by omega))
      have hP_drop := hI_drop (P - k) (by omega)
      rw [show k + (P - k) = P by omega] at hP_drop
      have hPk_le : QRat.mkPos ((P - k : Nat) : Int) (8 * P) (by omega) ≤ (onePlusItPow a k).im :=
        QRat.le_trans
          (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
            (QRat.add_le_add (him_nn P (Nat.le_refl P)) (QRat.le_refl _)))
          hP_drop
      have hmin : QRat.mkPos ((min k (P - k) : Nat) : Int) (8 * P) (by omega) ≤ QRat.mkPos ((P - k : Nat) : Int) (8 * P) (by omega) := by
        unfold QRat.mkPos
        change ((min k (P - k) : Nat) : Int) * ((8 * P : Nat) : Int) ≤ ((P - k : Nat) : Int) * ((8 * P : Nat) : Int)
        have : min k (P - k) ≤ P - k := Nat.min_le_right _ _
        exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      exact QRat.le_trans hmin hPk_le

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- **Exact Rational Root of Unity Package**: an exact unit-circle Gaussian rational `ω ∈ ℚ(i)`
    approximating `e^{2πi/P}` to arbitrary inverse-precision `1/E`, with exact unit norm,
    universal separation on `1 ≤ k < P`, and sharp `1/P²`-scale separation & step upper bound
    for `P ≥ 128`. Zero `Real`, zero `Complex`, zero trigonometry, zero Mathlib! -/
structure RatRootOfUnity (P : Nat) (E : Nat) where
  ω : GaussRat
  unit : ω.normSq ≈q QRat.one
  pow_P_close : QRat.ofNat (E * E) * (ω.pow P - GaussRat.one).normSq ≤ QRat.one
  sep_universal : ∀ k, 1 ≤ k → k < P →
    QRat.ofNat (min k (P - k) * min k (P - k)) ≤
      QRat.ofNat (16 * P * P * 5 ^ P) * (ω.pow k - GaussRat.one).normSq
  sep_sharp : 128 ≤ P → ∀ k, 1 ≤ k → k < P →
    QRat.ofNat (min k (P - k) * min k (P - k)) ≤
      QRat.ofNat (32 * P * P) * (ω.pow k - GaussRat.one).normSq
  step_upper : 128 ≤ P →
    QRat.ofNat (P * P) * (ω - GaussRat.one).normSq ≤ QRat.ofNat 256

/-- **Existence of Exact Rational Roots of Unity (`exists_ratRootOfUnity`)**:
    For EVERY modulus `P ≥ 3` and EVERY precision `E ≥ 1`, pure rational bisection constructs an
    exact unit-circle Gaussian rational `ω = stereoUnit(a) ∈ ℚ(i)` satisfying all `RatRootOfUnity` bounds! -/
theorem exists_ratRootOfUnity (P : Nat) (hP : 3 ≤ P) (E : Nat) (hE : 1 ≤ E) :
    Nonempty (RatRootOfUnity P E) := by
  let a0 := QRat.mkPos 1 (4 * P) (by omega)
  let b0 := if h8 : 8 ≤ P then QRat.mkPos 8 P (by omega) else QRat.ofInt 2
  have ha0 : allStrictUpper P a0 = true := allStrictUpper_small P (by omega)
  have hb0 : allStrictUpper P b0 = false := by
    dsimp only [b0]; split
    · rename_i h8; exact allStrictUpper_eight_div_P_false P h8
    · exact allStrictUpper_two_false P hP
  have ha0_le_b0 : a0 ≤ b0 := by
    dsimp only [a0, b0]; split
    · rename_i h8
      change (1 : Int) * (P : Int) ≤ 8 * ((4 * P : Nat) : Int)
      simp only [Int.natCast_mul]; omega
    · change (1 : Int) * 1 ≤ 2 * ((4 * P : Nat) : Int)
      simp only [Int.natCast_mul]; omega
  have hb0_le_2 : b0 ≤ QRat.ofInt 2 := by
    dsimp only [b0]; split
    · rename_i h8
      change (8 : Int) * 1 ≤ 2 * (P : Int); omega
    · exact QRat.le_refl _
  -- Choose B = 200 * P * P * 5 ^ P * E so 2^B ≥ B and b - a ≤ 2 / 2^B ≤ 1 / (100 * P² * 5^P * E)!
  let B := 200 * P * P * 5 ^ P * E
  let res := bisectIter P B (a0, b0)
  let a := res.1
  let b := res.2
  have hinv := bisectIter_invariant P B a0 b0 ha0 hb0 ha0_le_b0
  rcases hinv with ⟨ha_up, hb_dn, ha0_le_a, ha_le_b, hb_le_b0, hwidth⟩
  have ha_pos : QRat.zero < a :=
    QRat.lt_of_lt_of_le (by change (0 : Int) * ((4 * P : Nat) : Int) < 1 * 1; omega) ha0_le_a
  have ha_nn : QRat.zero ≤ a := QRat.le_of_lt ha_pos
  have hb_le_2 : b ≤ QRat.ofInt 2 := QRat.le_trans hb_le_b0 hb0_le_2
  have ha_le_2 : a ≤ QRat.ofInt 2 := QRat.le_trans ha_le_b hb_le_2
  -- Width bound: (b - a) * B ≤ 2, hence 100 * P * P * 5^P * E * (b - a) ≤ 1!
  have hba_nn : QRat.zero ≤ b - a := by
    change (0 : Int) * ((b.den * a.den : Nat) : Int) ≤ (b.num * (a.den : Int) - a.num * (b.den : Int)) * 1
    change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at ha_le_b; omega
  have hb0_sub_le2 : b0 - a0 ≤ QRat.ofInt 2 := by
    have ha0_nn : QRat.zero ≤ a0 := by change (0 : Int) * ((4 * P : Nat) : Int) ≤ 1 * 1; omega
    exact QRat.le_of_eqv_right (QRat.sub_le_sub_of_le hb0_le_2 ha0_nn) (QRat.sub_zero_eqv _)
  have hba_tiny : QRat.ofNat (100 * P * P * 5 ^ P * E) * (b - a) ≤ QRat.one := by
    have hB_le : B ≤ 2 ^ B := nat_le_two_pow B
    have h2 : QRat.ofNat B * (b - a) ≤ QRat.ofNat (2 ^ B) * (b - a) := by
      have hcle : QRat.ofNat B ≤ QRat.ofNat (2 ^ B) := by
        change (B : Int) * 1 ≤ ((2 ^ B : Nat) : Int) * 1; omega
      exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hba_nn hcle) (QRat.mul_comm_eqv _ _))
    have hle2 : QRat.ofNat B * (b - a) ≤ QRat.ofInt 2 :=
      QRat.le_trans h2 (QRat.le_of_eqv_left hwidth hb0_sub_le2)
    have hB2 : B = 2 * (100 * P * P * 5 ^ P * E) := by dsimp only [B]; grind
    let X := QRat.ofNat (100 * P * P * 5 ^ P * E) * (b - a)
    have h2X : QRat.ofNat 2 * X ≈q QRat.ofNat B * (b - a) := by
      dsimp only [X]; rw [hB2]; unfold QRat.eqv QRat.ofNat
      let d := b - a; let K := 100 * P * P * 5 ^ P * E
      change (2 * ((K : Int) * d.num)) * ((1 * d.den : Nat) : Int) =
        (((2 * K : Nat) : Int) * d.num) * ((1 * (1 * d.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hle2' := QRat.le_of_eqv_left h2X hle2
    change (2 * X.num) * 1 ≤ 2 * ((1 * X.den : Nat) : Int) at hle2'
    change X.num * 1 ≤ 1 * (X.den : Int)
    simp only [Int.natCast_mul, Int.natCast_one] at hle2'; omega
  -- Helper: (100 * P * P * 5^P * E)² * (b - a)² ≤ 1!
  have hba_sq : QRat.ofNat ((100 * P * P * 5 ^ P * E) * (100 * P * P * 5 ^ P * E)) * ((b - a) * (b - a)) ≤ QRat.one := by
    let K := 100 * P * P * 5 ^ P * E
    let X := QRat.ofNat K * (b - a)
    have hX_nn : QRat.zero ≤ X := by
      have hK_nn : QRat.zero ≤ QRat.ofNat K := by change (0 : Int) * 1 ≤ (K : Int) * 1; omega
      have h0 : QRat.zero ≈q QRat.ofNat K * QRat.zero := by
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = ((K : Int) * 0) * 1; grind
      exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left hK_nn hba_nn)
    have hXX : X * X ≤ QRat.one := by
      have h1 := QRat.mul_le_mul_of_nonneg_left hX_nn hba_tiny
      have h2 := QRat.le_trans (QRat.le_of_eqv_right h1 (QRat.mul_one_eqv X)) hba_tiny
      exact h2
    have hsq_eq : QRat.ofNat (K * K) * ((b - a) * (b - a)) ≈q X * X := by
      dsimp only [X]; unfold QRat.eqv QRat.ofNat; let d := b - a
      change (((K * K : Nat) : Int) * (d.num * d.num)) * (((1 * d.den) * (1 * d.den) : Nat) : Int) =
        (((K : Int) * d.num) * ((K : Int) * d.num)) * ((1 * (d.den * d.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hsq_eq hXX
  -- Since allStrictUpper P b = false, there exists 1 ≤ m ≤ P with Im((1 + i b)^m) ≤ 0!
  have hex_m : ∃ m, 1 ≤ m ∧ m ≤ P ∧ (onePlusItPow b m).im ≤ QRat.zero := by
    apply Classical.byContradiction; intro hnot
    have hall_b : allStrictUpper P b = true := by
      rw [allStrictUpper_iff]
      intro k hk1 hkP
      have hn : ¬ (onePlusItPow b k).im ≤ QRat.zero := fun hle => hnot ⟨k, hk1, hkP, hle⟩
      change ¬ ((onePlusItPow b k).im.num * 1 ≤ (0 : Int) * ((onePlusItPow b k).im.den : Int)) at hn
      change (0 : Int) * ((onePlusItPow b k).im.den : Int) < (onePlusItPow b k).im.num * 1; omega
    rw [hall_b] at hb_dn; exact Bool.noConfusion hb_dn
  rcases hex_m with ⟨m, hm1, hmP, hm_le0⟩
  -- Bound |I_m(b) - I_m(a)|² ≤ m² * 5^m * (b - a)²!
  have hdiff_m : ((onePlusItPow b m).im - (onePlusItPow a m).im) * ((onePlusItPow b m).im - (onePlusItPow a m).im) ≤
      QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a)) := by
    have h1 : ((onePlusItPow b m).im - (onePlusItPow a m).im) * ((onePlusItPow b m).im - (onePlusItPow a m).im) ≤
        (onePlusItPow b m - onePlusItPow a m).normSq := by
      unfold GaussRat.normSq
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
        (QRat.add_le_add (QRat.sq_nonneg _) (QRat.le_refl _))
    exact QRat.le_trans h1 (onePlusItPow_diff_normSq ha_nn ha_le_b hb_le_2 m)
  -- Since I_m(a) > 0 and I_m(b) ≤ 0, 0 < I_m(a) ≤ I_m(a) - I_m(b), so I_m(a)² ≤ (I_m(b) - I_m(a))²!
  have hIma_pos : QRat.zero < (onePlusItPow a m).im := (allStrictUpper_iff P a).mp ha_up m hm1 hmP
  have hIma_sq : (onePlusItPow a m).im * (onePlusItPow a m).im ≤
      QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a)) := by
    have hle_diff : (onePlusItPow a m).im ≤ (onePlusItPow a m).im - (onePlusItPow b m).im := by
      have hneg : QRat.zero ≤ -(onePlusItPow b m).im := by
        change (onePlusItPow b m).im.num * 1 ≤ (0 : Int) * ((onePlusItPow b m).im.den : Int) at hm_le0
        change (0 : Int) * ((onePlusItPow b m).im.den : Int) ≤ (-(onePlusItPow b m).im.num) * 1; omega
      have h1 := QRat.add_le_add (QRat.le_refl (onePlusItPow a m).im) hneg
      have h2 : (onePlusItPow a m).im + (-(onePlusItPow b m).im) ≈q (onePlusItPow a m).im - (onePlusItPow b m).im := by
        unfold QRat.eqv; let x := (onePlusItPow a m).im; let y := (onePlusItPow b m).im
        change (x.num * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x.den * y.den : Nat) : Int) =
          (x.num * (y.den : Int) - y.num * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.le_of_eqv_right h1 h2)
    have hsq1 : (onePlusItPow a m).im * (onePlusItPow a m).im ≤
        ((onePlusItPow a m).im - (onePlusItPow b m).im) * ((onePlusItPow a m).im - (onePlusItPow b m).im) := by
      let x := (onePlusItPow a m).im; let y := (onePlusItPow a m).im - (onePlusItPow b m).im
      have h1 := QRat.mul_le_mul_of_nonneg_left (QRat.le_of_lt hIma_pos) hle_diff
      have hy_nn := QRat.le_trans (QRat.le_of_lt hIma_pos) hle_diff
      have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hy_nn hle_diff) (QRat.mul_comm_eqv _ _))
      exact QRat.le_trans h1 h2
    have hsym_sq : ((onePlusItPow a m).im - (onePlusItPow b m).im) * ((onePlusItPow a m).im - (onePlusItPow b m).im) ≈q
        ((onePlusItPow b m).im - (onePlusItPow a m).im) * ((onePlusItPow b m).im - (onePlusItPow a m).im) := by
      unfold QRat.eqv; let x := (onePlusItPow a m).im; let y := (onePlusItPow b m).im
      change ((x.num * (y.den : Int) - y.num * (x.den : Int)) * (x.num * (y.den : Int) - y.num * (x.den : Int))) *
          (((y.den * x.den) * (y.den * x.den) : Nat) : Int) =
        ((y.num * (x.den : Int) - x.num * (y.den : Int)) * (y.num * (x.den : Int) - x.num * (y.den : Int))) *
          (((x.den * y.den) * (x.den * y.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.le_trans (QRat.le_of_eqv_right hsq1 hsym_sq) hdiff_m
  -- Helper: comparing natural multiples of (b - a)² against 1 via hba_sq!
  have hmul_ba_sq : ∀ N : Nat, N ≤ (100 * P * P * 5 ^ P * E) * (100 * P * P * 5 ^ P * E) →
      QRat.ofNat N * ((b - a) * (b - a)) ≤ QRat.one := by
    intro N hN
    have hcle : QRat.ofNat N ≤ QRat.ofNat ((100 * P * P * 5 ^ P * E) * (100 * P * P * 5 ^ P * E)) := by
      change (N : Int) * 1 ≤ (((100 * P * P * 5 ^ P * E) * (100 * P * P * 5 ^ P * E) : Nat) : Int) * 1; omega
    exact QRat.le_trans
      (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg (b - a)) hcle) (QRat.mul_comm_eqv _ _)))
      hba_sq
  have h5m_le : 5 ^ m ≤ 5 ^ P := Nat.pow_le_pow_right (by omega) hmP
  have h5P_ge1 : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
  -- Show m = P!
  have hm_eq_P : m = P := by
    -- First show 400 * m² * 5^m * (b - a)² ≤ 1 and 64 * P² * I_m(a)² < 1!
    have h400_le : 400 * m * m * 5 ^ m ≤ (100 * P * P * 5 ^ P * E) * (100 * P * P * 5 ^ P * E) := by
      have hmm : m * m ≤ P * P := Nat.mul_le_mul hmP hmP
      have h1 : 400 * m * m * 5 ^ m ≤ 400 * (P * P) * 5 ^ P := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hmm) h5m_le; grind
      have hK : 100 * P * P * 5 ^ P ≤ 100 * P * P * 5 ^ P * E :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h4_le_K : 4 ≤ 100 * P * P * 5 ^ P * E := by
        have : 1 ≤ P * P * 5 ^ P * E :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h5P_ge1) (by omega)
        have : 100 * 1 ≤ 100 * (P * P * 5 ^ P * E) := Nat.mul_le_mul_left 100 this
        grind
      calc 400 * m * m * 5 ^ m ≤ 400 * (P * P) * 5 ^ P := h1
        _ ≤ (100 * P * P * 5 ^ P) * 4 := by grind
        _ ≤ (100 * P * P * 5 ^ P * E) * (100 * P * P * 5 ^ P * E) := Nat.mul_le_mul hK h4_le_K
    have hsmall_m : QRat.ofNat (400 * m * m * 5 ^ m) * ((b - a) * (b - a)) ≤ QRat.one := hmul_ba_sq _ h400_le
    -- Therefore I_m(a)² ≤ 1 / (64 P²), so I_m(a) ≤ 1 / (8 P) < 1/2!
    have h64_le : 64 * P * P * (m * m * 5 ^ m) ≤ (100 * P * P * 5 ^ P * E) * (100 * P * P * 5 ^ P * E) := by
      have hmm : m * m ≤ P * P := Nat.mul_le_mul hmP hmP
      have h1 : 64 * P * P * (m * m * 5 ^ m) ≤ (64 * P * P) * (P * P * 5 ^ P) :=
        Nat.mul_le_mul_left (64 * P * P) (Nat.mul_le_mul hmm h5m_le)
      have hA : 64 * P * P ≤ 100 * P * P * 5 ^ P * E := by
        have : 1 ≤ 5 ^ P * E := Nat.mul_pos h5P_ge1 hE
        have := Nat.mul_le_mul_left (100 * P * P) this; grind
      have hB : P * P * 5 ^ P ≤ 100 * P * P * 5 ^ P * E := by
        have : 1 ≤ 100 * E := by omega
        have := Nat.mul_le_mul_left (P * P * 5 ^ P) this; grind
      exact Nat.le_trans h1 (Nat.mul_le_mul hA hB)
    have hIma_64 : QRat.ofNat (64 * P * P) * ((onePlusItPow a m).im * (onePlusItPow a m).im) ≤ QRat.one := by
      have h64_nn : QRat.zero ≤ QRat.ofNat (64 * P * P) := by
        unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((64 * P * P : Nat) : Int) * 1; omega
      have h1 := QRat.mul_le_mul_of_nonneg_left h64_nn hIma_sq
      have h2 : QRat.ofNat (64 * P * P) * (QRat.ofNat (m * m * 5 ^ m) * ((b - a) * (b - a))) ≈q
          QRat.ofNat (64 * P * P * (m * m * 5 ^ m)) * ((b - a) * (b - a)) := by
        unfold QRat.eqv QRat.ofNat; let d := (b - a) * (b - a)
        change (((64 * P * P : Nat) : Int) * (((m * m * 5 ^ m : Nat) : Int) * d.num)) * ((1 * d.den : Nat) : Int) =
          (((64 * P * P * (m * m * 5 ^ m) : Nat) : Int) * d.num) * ((1 * (1 * d.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_trans (QRat.le_of_eqv_right h1 h2) (hmul_ba_sq _ h64_le)
    have hIma_le : (onePlusItPow a m).im ≤ QRat.mkPos 1 (8 * P) (by omega) := by
      let I := (onePlusItPow a m).im
      have hsq_le : I * I ≤ QRat.mkPos 1 (8 * P) (by omega) * QRat.mkPos 1 (8 * P) (by omega) := by
        change (((64 * P * P : Nat) : Int) * (I.num * I.num)) * 1 ≤ 1 * ((1 * (I.den * I.den) : Nat) : Int) at hIma_64
        change (I.num * I.num) * (((8 * P) * (8 * P) : Nat) : Int) ≤ (1 * 1) * ((I.den * I.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one] at hIma_64 ⊢; grind
      have hnn8 : QRat.zero ≤ QRat.mkPos 1 (8 * P) (by omega) := by
        unfold QRat.mkPos; change (0 : Int) * ((8 * P : Nat) : Int) ≤ 1 * 1; omega
      exact (qrat_abs_le_of_sq_le hnn8 hsq_le).2
    -- Since I_m(a) ≤ 1/(8P) < 1/2, |R_m(a)| > 1/2!
    -- Show R_m(a) > 1/2 is impossible (by onePlusItPow_im_pos_of_re_gt_half, contradicting hm_le0)!
    have hRma_not_gt : ¬ QRat.mkPos 1 2 (by decide) < (onePlusItPow a m).re := by
      intro hgt
      have hpos_b := onePlusItPow_im_pos_of_re_gt_half ha_pos ha_le_b hb_le_2 m hm1 hgt hIma_pos hsmall_m
      change (0 : Int) * ((onePlusItPow b m).im.den : Int) < (onePlusItPow b m).im.num * 1 at hpos_b
      change (onePlusItPow b m).im.num * 1 ≤ (0 : Int) * ((onePlusItPow b m).im.den : Int) at hm_le0
      omega
    -- Also R_m(a)² > 1/4, so R_m(a) < -1/2!
    have hRma_lt : (onePlusItPow a m).re < -(QRat.mkPos 1 2 (by decide)) := by
      have h1 := onePlusItPow_normSq_ge_one a m
      have hIsq : (onePlusItPow a m).im * (onePlusItPow a m).im < QRat.mkPos 1 4 (by decide) := by
        have h1' : (onePlusItPow a m).im < QRat.mkPos 1 2 (by decide) :=
          QRat.lt_of_le_of_lt hIma_le (by unfold QRat.mkPos; change (1 : Int) * 2 < 1 * ((8 * P : Nat) : Int); omega)
        let I := (onePlusItPow a m).im
        change (0 : Int) * (I.den : Int) < I.num * 1 at hIma_pos
        change I.num * 2 < 1 * (I.den : Int) at h1'
        change (I.num * I.num) * 4 < 1 * ((I.den * I.den : Nat) : Int)
        simp only [Int.natCast_mul]
        have := int_sq_lt_of_lt (by omega : 0 ≤ I.num * 2) (by omega : I.num * 2 < (I.den : Int))
        grind
      have hRsq : QRat.mkPos 1 4 (by decide) < (onePlusItPow a m).re * (onePlusItPow a m).re := by
        let R2 := (onePlusItPow a m).re * (onePlusItPow a m).re
        let I2 := (onePlusItPow a m).im * (onePlusItPow a m).im
        change (1 : Int) * ((R2.den * I2.den : Nat) : Int) ≤
          (R2.num * (I2.den : Int) + I2.num * (R2.den : Int)) * 1 at h1
        change I2.num * 4 < 1 * (I2.den : Int) at hIsq
        change (1 : Int) * (R2.den : Int) < R2.num * 4
        simp only [Int.natCast_mul] at h1
        have hRd := QRat.den_int_pos R2; have hId := QRat.den_int_pos I2
        have h3 := Int.mul_lt_mul_of_pos_right (by omega : I2.num * 4 < (I2.den : Int)) hRd
        have h4 : (R2.den : Int) * (I2.den : Int) < (R2.num * 4) * (I2.den : Int) := by grind
        have h5 := Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt hId)
        omega
      let R := (onePlusItPow a m).re
      change (1 : Int) * ((R.den * R.den : Nat) : Int) < (R.num * R.num) * 4 at hRsq
      change ¬ ((1 : Int) * (R.den : Int) < R.num * 2) at hRma_not_gt
      change R.num * 2 < (-1 : Int) * (R.den : Int)
      simp only [Int.natCast_mul] at hRsq
      apply Classical.byContradiction; intro h
      have hbd1 : -(R.den : Int) ≤ R.num * 2 := by omega
      have hbd2 : R.num * 2 ≤ (R.den : Int) := by omega
      have hsq_le : (R.num * 2) * (R.num * 2) ≤ (R.den : Int) * (R.den : Int) := by
        by_cases hsign : 0 ≤ R.num
        · exact Int.mul_le_mul hbd2 hbd2 (by omega) (by omega)
        · have hneg : (-R.num * 2) * (-R.num * 2) ≤ (R.den : Int) * (R.den : Int) :=
            Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          grind
      grind
    -- Now if m < P, then I_{m+1}(a) = I_m(a) + a * R_m(a) < 1/(8P) + (1/(4P))*(-1/2) = 0, contradicting allStrictUpper P a!
    apply Classical.byContradiction; intro hne
    have hm_lt : m < P := by omega
    have hIm1_pos : QRat.zero < (onePlusItPow a (m + 1)).im :=
      (allStrictUpper_iff P a).mp ha_up (m + 1) (by omega) (by omega)
    have hstep : (onePlusItPow a (m + 1)).im ≈q (onePlusItPow a m).im + a * (onePlusItPow a m).re :=
      QRat.eqv_add_congr (QRat.one_mul_eqv _) (QRat.eqv_refl _)
    have haR_lt : a * (onePlusItPow a m).re < -(QRat.mkPos 1 (8 * P) (by omega)) := by
      -- a ≥ 1/(4P) > 0 and R < -1/2 => a * R < a * (-1/2) ≤ (1/(4P)) * (-1/2) = -1/(8P)!
      have h1 : a * (onePlusItPow a m).re < a * (-(QRat.mkPos 1 2 (by decide))) := by
        have hc := QRat.mul_lt_mul_of_pos_right hRma_lt ha_pos
        exact QRat.lt_of_eqv_left (QRat.mul_comm_eqv _ _) (QRat.lt_of_eqv_right hc (QRat.mul_comm_eqv _ _))
      have h2 : a * (-(QRat.mkPos 1 2 (by decide))) ≤ -(QRat.mkPos 1 (8 * P) (by omega)) := by
        change (1 : Int) * (a.den : Int) ≤ a.num * ((4 * P : Nat) : Int) at ha0_le_a
        change (a.num * (-1)) * ((8 * P : Nat) : Int) ≤ (-1) * ((a.den * 2 : Nat) : Int)
        simp only [Int.natCast_mul] at ha0_le_a ⊢; grind
      exact QRat.lt_of_lt_of_le h1 h2
    have hsum_lt : (onePlusItPow a m).im + a * (onePlusItPow a m).re < QRat.zero := by
      have h1 := QRat.add_lt_add_of_le_of_lt hIma_le haR_lt
      have h0 : QRat.mkPos 1 (8 * P) (by omega) + (-(QRat.mkPos 1 (8 * P) (by omega))) ≈q QRat.zero := by
        unfold QRat.eqv QRat.mkPos QRat.zero
        change (1 * ((8 * P : Nat) : Int) + (-1) * ((8 * P : Nat) : Int)) * 1 = 0 * (((8 * P) * (8 * P) : Nat) : Int)
        grind
      exact QRat.lt_of_eqv_right h1 h0
    have hcontra := QRat.lt_trans hIm1_pos (QRat.lt_of_eqv_left hstep hsum_lt)
    change (0 : Int) * 1 < (0 : Int) * 1 at hcontra; omega
  rw [hm_eq_P] at hIma_sq
  -- Construct ω = stereoUnit(a) and verify all 4 fields!
  let ω := GaussRat.stereoUnit a
  refine ⟨⟨ω, GaussRat.stereoUnit_normSq_eq_one a, ?_, ?_, ?_, ?_⟩⟩
  · -- Field 1: E² * |ω^P - 1|² ≤ 1!
    -- By stereoUnit_pow_sub_one_normSq and |z^P|² ≥ 1: |ω^P - 1|² ≤ 4 * I_P(a)² ≤ 4 * P² * 5^P * (b - a)²!
    have hst := stereoUnit_pow_sub_one_normSq a P
    have hge1 := onePlusItPow_normSq_ge_one a P
    have hwn_le : (ω.pow P - GaussRat.one).normSq ≤ QRat.ofInt 4 * ((onePlusItPow a P).im * (onePlusItPow a P).im) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (ω.pow P - GaussRat.one)) hge1
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.mul_one_eqv _)) (QRat.le_of_eqv_right h1 hst)
    have hE2_nn : QRat.zero ≤ QRat.ofNat (E * E) := by
      unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((E * E : Nat) : Int) * 1; omega
    have hmulE := QRat.mul_le_mul_of_nonneg_left hE2_nn
      (QRat.le_trans hwn_le
        (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 4) hIma_sq))
    have hcomb : QRat.ofNat (E * E) * (QRat.ofInt 4 * (QRat.ofNat (P * P * 5 ^ P) * ((b - a) * (b - a)))) ≈q
        QRat.ofNat (4 * P * P * 5 ^ P * (E * E)) * ((b - a) * (b - a)) := by
      unfold QRat.eqv QRat.ofNat QRat.ofInt; let d := (b - a) * (b - a)
      change (((E * E : Nat) : Int) * (4 * (((P * P * 5 ^ P : Nat) : Int) * d.num))) * ((1 * d.den : Nat) : Int) =
        (((4 * P * P * 5 ^ P * (E * E) : Nat) : Int) * d.num) * ((1 * (1 * (1 * d.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h4E_le : 4 * P * P * 5 ^ P * (E * E) ≤ (100 * P * P * 5 ^ P * E) * (100 * P * P * 5 ^ P * E) := by
      have hA : 4 * P * P * 5 ^ P * E ≤ 100 * P * P * 5 ^ P * E := by
        have h1 : 4 * (P * P * 5 ^ P * E) ≤ 100 * (P * P * 5 ^ P * E) := Nat.mul_le_mul_right _ (by omega)
        grind
      have hB : E ≤ 100 * P * P * 5 ^ P * E := by
        have hpos : 1 ≤ 100 * P * P * 5 ^ P := by
          have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega : 0 < 100) (show 0 < P by omega)) (show 0 < P by omega)) h5P_ge1
          grind
        have := Nat.mul_le_mul_right E hpos; grind
      have h1 := Nat.mul_le_mul hA hB
      grind
    exact QRat.le_trans (QRat.le_of_eqv_right hmulE hcomb) (hmul_ba_sq _ h4E_le)
  · -- Field 2: Universal separation for ALL P ≥ 3 and 1 ≤ k < P!
    intro k hk1 hkP
    have hIk := onePlusItPow_im_lower_of_allStrictUpper hP ha0_le_a ha_up k hk1 hkP
    have hst := stereoUnit_pow_sub_one_normSq a k
    have h5k := onePlusItPow_normSq_le_pow5 ha_nn ha_le_2 k
    have h5P : (onePlusItPow a k).normSq ≤ QRat.ofNat (5 ^ P) :=
      QRat.le_trans h5k (by change ((5 ^ k : Nat) : Int) * 1 ≤ ((5 ^ P : Nat) : Int) * 1
                            have := Nat.pow_le_pow_right (by omega : 1 ≤ 5) (by omega : k ≤ P); omega)
    let m0 := min k (P - k)
    have hI2 : QRat.mkPos m0 (8 * P) (by omega) * QRat.mkPos m0 (8 * P) (by omega) ≤
        (onePlusItPow a k).im * (onePlusItPow a k).im := by
      have hnn1 : QRat.zero ≤ QRat.mkPos m0 (8 * P) (by omega) := by
        unfold QRat.mkPos; change (0 : Int) * ((8 * P : Nat) : Int) ≤ (m0 : Int) * 1; omega
      have hnn2 := QRat.le_trans hnn1 hIk
      exact QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hnn1 hIk)
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hnn2 hIk) (QRat.mul_comm_eqv _ _)))
    have h4I2 := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 4) hI2
    have hst_ub := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (ω.pow k - GaussRat.one)) h5P
    have hchain := QRat.le_trans (QRat.le_of_eqv_right h4I2 (QRat.eqv_symm hst)) hst_ub
    let W := (ω.pow k - GaussRat.one).normSq
    change (4 * ((m0 : Int) * (m0 : Int))) * ((W.den * 1 : Nat) : Int) ≤
      (W.num * ((5 ^ P : Nat) : Int)) * ((1 * ((8 * P) * (8 * P)) : Nat) : Int) at hchain
    change ((m0 * m0 : Nat) : Int) * ((1 * W.den : Nat) : Int) ≤
      (((16 * P * P * 5 ^ P : Nat) : Int) * W.num) * 1
    simp only [Int.natCast_mul, Int.natCast_one] at hchain ⊢; grind
  · -- Field 3: Sharp separation for P ≥ 128!
    intro hP128 k hk1 hkP
    have hIk := onePlusItPow_im_lower_of_allStrictUpper hP ha0_le_a ha_up k hk1 hkP
    have hst := stereoUnit_pow_sub_one_normSq a k
    have ha_le_8 : a ≤ QRat.mkPos 8 P (by omega) := by
      have hb0_eq : b0 = QRat.mkPos 8 P (by omega) := by dsimp only [b0]; rw [dite_eq_left (by omega)]
      rw [← hb0_eq]; exact QRat.le_trans ha_le_b hb_le_b0
    have h2k := onePlusItPow_normSq_le_two_of_le_eight_div hP128 ha_nn ha_le_8 k (by omega)
    let m0 := min k (P - k)
    have hI2 : QRat.mkPos m0 (8 * P) (by omega) * QRat.mkPos m0 (8 * P) (by omega) ≤
        (onePlusItPow a k).im * (onePlusItPow a k).im := by
      have hnn1 : QRat.zero ≤ QRat.mkPos m0 (8 * P) (by omega) := by
        unfold QRat.mkPos; change (0 : Int) * ((8 * P : Nat) : Int) ≤ (m0 : Int) * 1; omega
      have hnn2 := QRat.le_trans hnn1 hIk
      exact QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hnn1 hIk)
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hnn2 hIk) (QRat.mul_comm_eqv _ _)))
    have h4I2 := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 4) hI2
    have hst_ub := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (ω.pow k - GaussRat.one)) h2k
    have hchain := QRat.le_trans (QRat.le_of_eqv_right h4I2 (QRat.eqv_symm hst)) hst_ub
    let W := (ω.pow k - GaussRat.one).normSq
    change (4 * ((m0 : Int) * (m0 : Int))) * ((W.den * 1 : Nat) : Int) ≤
      (W.num * 2) * ((1 * ((8 * P) * (8 * P)) : Nat) : Int) at hchain
    change ((m0 * m0 : Nat) : Int) * ((1 * W.den : Nat) : Int) ≤
      (((32 * P * P : Nat) : Int) * W.num) * 1
    simp only [Int.natCast_mul, Int.natCast_one] at hchain ⊢; grind
  · -- Field 4: Step upper bound P² * |ω - 1|² ≤ 256 for P ≥ 128!
    intro hP128
    have ha_le_8 : a ≤ QRat.mkPos 8 P (by omega) := by
      have hb0_eq : b0 = QRat.mkPos 8 P (by omega) := by dsimp only [b0]; rw [dite_eq_left (by omega)]
      rw [← hb0_eq]; exact QRat.le_trans ha_le_b hb_le_b0
    have hst1 := stereoUnit_pow_sub_one_normSq a 1
    have hge1 := onePlusItPow_normSq_ge_one a 1
    have h1 : (ω.pow 1 - GaussRat.one).normSq ≤ QRat.ofInt 4 * ((onePlusItPow a 1).im * (onePlusItPow a 1).im) := by
      have h := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (ω.pow 1 - GaussRat.one)) hge1
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.mul_one_eqv _)) (QRat.le_of_eqv_right h hst1)
    have hpow1 : ω ≈g ω.pow 1 := GaussRat.eqv_symm (GaussRat.mul_one_eqv ω)
    have him1 : (onePlusItPow a 1).im ≈q a := (GaussRat.mul_one_eqv ⟨QRat.one, a⟩).2
    have h2 : (ω - GaussRat.one).normSq ≤ QRat.ofInt 4 * (a * a) :=
      QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr (GaussRat.eqv_sub_congr hpow1 (GaussRat.eqv_refl _)))
        (QRat.le_of_eqv_right h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr him1 him1)))
    have ha2_le : QRat.ofNat (P * P) * (QRat.ofInt 4 * (a * a)) ≤ QRat.ofNat 256 := by
      change (0 : Int) * (a.den : Int) ≤ a.num * 1 at ha_nn
      change a.num * (P : Int) ≤ 8 * (a.den : Int) at ha_le_8
      change (((P * P : Nat) : Int) * (4 * (a.num * a.num))) * 1 ≤ 256 * ((1 * (1 * (a.den * a.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have hsq : (a.num * (P : Int)) * (a.num * (P : Int)) ≤ (8 * (a.den : Int)) * (8 * (a.den : Int)) :=
        Int.mul_le_mul ha_le_8 ha_le_8 (Int.mul_nonneg (by omega) (by omega)) (by have := QRat.den_int_pos a; omega)
      grind
    exact QRat.le_trans
      (QRat.mul_le_mul_of_nonneg_left (by unfold QRat.zero QRat.ofNat QRat.ofInt; change (0 : Int) * 1 ≤ ((P * P : Nat) : Int) * 1; omega) h2)
      ha2_le

end Wave8Crowns.RationalFourier
