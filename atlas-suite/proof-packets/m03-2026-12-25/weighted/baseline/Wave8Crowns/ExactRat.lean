/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

namespace Wave8Crowns

theorem int_sq_nonneg (z : Int) : (0 : Int) ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have hm : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    have heq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    omega

/-- Exact unreduced rational number `num / den` with `den > 0`. Zero floats, zero Mathlib. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace QRat

def ofInt (z : Int) : QRat := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩
def mkPos (num : Int) (den : Nat) (h : 0 < den) : QRat := ⟨num, den, h⟩

def zero : QRat := ofInt 0
def one : QRat := ofInt 1

/-- Cross-multiplied exact equality (rational equivalence). -/
def eqv (a b : QRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

infix:50 " ≈q " => eqv

/-- Cross-multiplied exact order `a ≤ b`. -/
def le (a b : QRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Cross-multiplied exact strict order `a < b`. -/
def lt (a b : QRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

instance (a b : QRat) : Decidable (a ≈q b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : QRat) : QRat := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

/-- Safe total reciprocal (returns 0 if `a.num = 0`). -/
def inv (a : QRat) : QRat :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    zero

def div (a b : QRat) : QRat := mul a (inv b)

def max (a b : QRat) : QRat := if a ≤ b then b else a
def min (a b : QRat) : QRat := if a ≤ b then a else b
def clip01 (a : QRat) : QRat := min one (max zero a)

instance : Zero QRat := ⟨zero⟩
instance : One QRat := ⟨one⟩
instance : Neg QRat := ⟨neg⟩
instance : Add QRat := ⟨add⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : Div QRat := ⟨div⟩

theorem den_int_pos (a : QRat) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem eqv_refl (a : QRat) : a ≈q a := rfl

theorem eqv_symm {a b : QRat} (h : a ≈q b) : b ≈q a := h.symm

theorem eqv_trans {a b c : QRat} (h1 : a ≈q b) (h2 : b ≈q c) : a ≈q c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) =
      (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := Int.mul_right_comm _ _ _
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := Int.mul_right_comm _ _ _
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem le_refl (a : QRat) : a ≤ a := Int.le_refl _

theorem le_trans {a b c : QRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hchain : (a.num * (c.den : Int)) * (b.den : Int) ≤
      (c.num * (a.den : Int)) * (b.den : Int) := by
    have e1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) :=
      Int.mul_right_comm _ _ _
    have e2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) :=
      Int.mul_right_comm _ _ _
    have e3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) :=
      Int.mul_right_comm _ _ _
    omega
  exact Int.le_of_mul_le_mul_right hchain hb

theorem le_of_lt {a b : QRat} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem lt_of_le_of_lt {a b c : QRat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) < c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' := Int.mul_lt_mul_of_pos_right h2 ha
  have hchain : (a.num * (c.den : Int)) * (b.den : Int) <
      (c.num * (a.den : Int)) * (b.den : Int) := by
    have e1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) :=
      Int.mul_right_comm _ _ _
    have e2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) :=
      Int.mul_right_comm _ _ _
    have e3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) :=
      Int.mul_right_comm _ _ _
    omega
  exact Int.lt_of_mul_lt_mul_right hchain (Int.le_of_lt hb)

theorem add_le_add {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change c.num * (d.den : Int) ≤ d.num * (c.den : Int) at h2
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
    (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have ha := den_int_pos a; have hb := den_int_pos b
  have hc := den_int_pos c; have hd := den_int_pos d
  have hcd : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt hc) (Int.le_of_lt hd)
  have hab : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt hb)
  have p1 := Int.mul_le_mul_of_nonneg_right h1 hcd
  have p2 := Int.mul_le_mul_of_nonneg_right h2 hab
  rw [Int.natCast_mul, Int.natCast_mul]
  have L : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) +
      (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  have R : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
      (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  omega

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (hc : zero ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  change (0 : Int) * (c.den : Int) ≤ c.num * (1 : Nat) at hc
  have hcn : (0 : Int) ≤ c.num := by simp at hc; exact hc
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
    (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  have hcd : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_int_pos c)
  have hfac : (0 : Int) ≤ c.num * (c.den : Int) := Int.mul_nonneg hcn hcd
  have hmul := Int.mul_le_mul_of_nonneg_left hab hfac
  rw [Int.natCast_mul, Int.natCast_mul]
  have L : (c.num * a.num) * ((c.den : Int) * (b.den : Int)) =
      (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by grind
  have R : (c.num * b.num) * ((c.den : Int) * (a.den : Int)) =
      (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by grind
  omega

theorem sq_nonneg (a : QRat) : zero ≤ a * a := by
  change (0 : Int) * ((a.den * a.den : Nat) : Int) ≤ (a.num * a.num) * ((1 : Nat) : Int)
  have hsq := int_sq_nonneg a.num
  simp; exact hsq

/-- Finite sum of `QRat` over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → QRat) : QRat :=
  (List.finRange n).foldl (fun acc i => acc + f i) zero

theorem eqv_add_congr {a1 a2 b1 b2 : QRat} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    a1 + b1 ≈q a2 + b2 := by
  unfold eqv at *
  change (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
    (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  grind

theorem eqv_sub_congr {a1 a2 b1 b2 : QRat} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    a1 - b1 ≈q a2 - b2 := by
  unfold eqv at *
  change (a1.num * (b1.den : Int) - b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
    (a2.num * (b2.den : Int) - b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  grind

theorem eqv_mul_congr {a1 a2 b1 b2 : QRat} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    a1 * b1 ≈q a2 * b2 := by
  unfold eqv at *
  change (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
    (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  grind

theorem add_comm_eqv (a b : QRat) : a + b ≈q b + a := by
  unfold eqv
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
    (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem add_assoc_eqv (a b c : QRat) : (a + b) + c ≈q a + (b + c) := by
  unfold eqv
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
      c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
    (a.num * ((b.den * c.den : Nat) : Int) +
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
      (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem add_zero_eqv (a : QRat) : a + zero ≈q a := by
  unfold eqv zero ofInt
  change (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
    a.num * ((a.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem zero_add_eqv (a : QRat) : zero + a ≈q a :=
  eqv_trans (add_comm_eqv zero a) (add_zero_eqv a)

theorem mul_comm_eqv (a b : QRat) : a * b ≈q b * a := by
  unfold eqv
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
    (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem mul_add_eqv (a b c : QRat) : a * (b + c) ≈q a * b + a * c := by
  unfold eqv
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
      (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
    ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
      (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
      ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem mul_sub_eqv (a b c : QRat) : a * (b - c) ≈q a * b - a * c := by
  unfold eqv
  change (a.num * (b.num * (c.den : Int) - c.num * (b.den : Int))) *
      (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
    ((a.num * b.num) * ((a.den * c.den : Nat) : Int) -
      (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
      ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem sub_add_eqv (a b c : QRat) : (a - b) + (b - c) ≈q a - c := by
  unfold eqv
  change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
      (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) *
      ((a.den * c.den : Nat) : Int) =
    (a.num * (c.den : Int) - c.num * (a.den : Int)) *
      (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem le_of_eqv {a b : QRat} (h : a ≈q b) : a ≤ b := by
  unfold eqv at h; change a.num * (b.den : Int) ≤ b.num * (a.den : Int); omega

theorem le_of_eqv_left {a b c : QRat} (h : a ≈q b) (hle : b ≤ c) : a ≤ c :=
  le_trans (le_of_eqv h) hle

theorem le_of_eqv_right {a b c : QRat} (hle : a ≤ b) (h : b ≈q c) : a ≤ c :=
  le_trans hle (le_of_eqv h)

theorem sub_le_sub_of_le {a b c d : QRat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  have hneg : -c ≤ -d := by
    change d.num * (c.den : Int) ≤ c.num * (d.den : Int) at h2
    change (-c.num) * (d.den : Int) ≤ (-d.num) * (c.den : Int)
    have e1 : (-c.num) * (d.den : Int) = -(c.num * (d.den : Int)) := Int.neg_mul _ _
    have e2 : (-d.num) * (c.den : Int) = -(d.num * (c.den : Int)) := Int.neg_mul _ _
    omega
  have ha := add_le_add h1 hneg
  have e1 : a - c ≈q a + (-c) := by
    unfold eqv
    change (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((a.den * c.den : Nat) : Int) =
      (a.num * (c.den : Int) + (-c.num) * (a.den : Int)) * ((a.den * c.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have e2 : b + (-d) ≈q b - d := by
    unfold eqv
    change (b.num * (d.den : Int) + (-d.num) * (b.den : Int)) * ((b.den * d.den : Nat) : Int) =
      (b.num * (d.den : Int) - d.num * (b.den : Int)) * ((b.den * d.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  exact le_of_eqv_left e1 (le_of_eqv_right ha e2)

theorem add_le_add_iff_right {a b c : QRat} : a + c ≤ b + c ↔ a ≤ b := by
  constructor
  · intro h
    change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) ≤
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) at h
    change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
    simp only [Int.natCast_mul] at h
    have hc : (0 : Int) < (c.den : Int) := den_int_pos c
    have hc2 : (0 : Int) < (c.den : Int) * (c.den : Int) := Int.mul_pos hc hc
    have hmul : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) ≤
        (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by grind
    exact Int.le_of_mul_le_mul_right hmul hc2
  · intro h; exact add_le_add h (le_refl c)

theorem sub_nonpos_iff {a b : QRat} : a - b ≤ zero ↔ a ≤ b := by
  change (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((1 : Nat) : Int) ≤
      0 * ((a.den * b.den : Nat) : Int) ↔ a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  simp; omega

theorem sub_le_iff {a b c : QRat} : a - b ≤ c ↔ a ≤ c + b := by
  change (a.num * (b.den : Int) - b.num * (a.den : Int)) * (c.den : Int) ≤
      c.num * ((a.den * b.den : Nat) : Int) ↔
    a.num * ((c.den * b.den : Nat) : Int) ≤
      (c.num * (b.den : Int) + b.num * (c.den : Int)) * (a.den : Int)
  simp only [Int.natCast_mul]
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  constructor <;> intro h
  · have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hb)
    have hL : (a.num * ((c.den : Int) * (b.den : Int))) * (b.den : Int) ≤
        ((c.num * (b.den : Int) + b.num * (c.den : Int)) * (a.den : Int)) * (b.den : Int) := by grind
    exact Int.le_of_mul_le_mul_right hL hb
  · have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hb)
    have hL : ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (c.den : Int)) * (b.den : Int) ≤
        (c.num * ((a.den : Int) * (b.den : Int))) * (b.den : Int) := by grind
    exact Int.le_of_mul_le_mul_right hL hb

theorem le_total (a b : QRat) : a ≤ b ∨ b ≤ a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨
    b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem lt_or_ge (a b : QRat) : a < b ∨ b ≤ a := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) ∨
    b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem eqv_neg_congr {a b : QRat} (h : a ≈q b) : -a ≈q -b := by
  unfold eqv at h ⊢
  change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  grind

theorem mul_assoc_eqv (a b c : QRat) : (a * b) * c ≈q a * (b * c) := by
  unfold eqv
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
    (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem one_mul_eqv (a : QRat) : one * a ≈q a := by
  unfold eqv one
  change (1 * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one]; grind

theorem mul_one_eqv (a : QRat) : a * one ≈q a :=
  eqv_trans (mul_comm_eqv a one) (one_mul_eqv a)

theorem sub_zero_eqv (a : QRat) : a - zero ≈q a := by
  unfold eqv zero
  change (a.num * 1 - 0 * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one]; grind

theorem sub_self_eqv (a : QRat) : a - a ≈q zero := by
  unfold eqv zero
  change (a.num * (a.den : Int) - a.num * (a.den : Int)) * 1 = 0 * ((a.den * a.den : Nat) : Int)
  grind

theorem lt_trans {a b c : QRat} (h1 : a < b) (h2 : b < c) : a < c := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) < c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have m1 := Int.mul_lt_mul_of_pos_right h1 hc
  have m2 := Int.mul_lt_mul_of_pos_right h2 ha
  have m3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hb)

theorem lt_of_lt_of_le {a b c : QRat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have m1 := Int.mul_lt_mul_of_pos_right h1 hc
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have m3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hb)

theorem lt_of_eqv_left {a b c : QRat} (h : a ≈q b) (hlt : b < c) : a < c :=
  lt_of_le_of_lt (le_of_eqv h) hlt

theorem lt_of_eqv_right {a b c : QRat} (hlt : a < b) (h : b ≈q c) : a < c :=
  lt_of_lt_of_le hlt (le_of_eqv h)

theorem add_lt_add_of_le_of_lt {a b c d : QRat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change c.num * (d.den : Int) < d.num * (c.den : Int) at h2
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) <
    (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c; have hd := den_int_pos d
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hc hd))
  have m2 := Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos ha hb)
  grind

theorem add_lt_add_of_lt_of_le {a b c d : QRat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have h := add_lt_add_of_le_of_lt h2 h1
  exact lt_of_eqv_left (add_comm_eqv a c) (lt_of_eqv_right h (add_comm_eqv d b))

theorem mul_lt_mul_of_pos_right {a b c : QRat} (h : a < b) (hc : zero < c) : a * c < b * c := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) at h
  change (0 : Int) * (c.den : Int) < c.num * 1 at hc
  change (a.num * c.num) * ((b.den * c.den : Nat) : Int) < (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hcd := den_int_pos c
  have hpos : 0 < c.num * (c.den : Int) := Int.mul_pos (by omega) hcd
  have hm := Int.mul_lt_mul_of_pos_right h hpos
  grind

end QRat

/-- Exact Gaussian rational `re + i * im` in `ℚ(i)`. Zero floats, zero Mathlib. -/
structure GaussRat where
  re : QRat
  im : QRat
  deriving Repr

namespace GaussRat

def zero : GaussRat := ⟨QRat.zero, QRat.zero⟩
def one : GaussRat := ⟨QRat.one, QRat.zero⟩
def ofQRat (q : QRat) : GaussRat := ⟨q, QRat.zero⟩
def ofInt (z : Int) : GaussRat := ⟨QRat.ofInt z, QRat.zero⟩

def neg (z : GaussRat) : GaussRat := ⟨-z.re, -z.im⟩
def conj (z : GaussRat) : GaussRat := ⟨z.re, -z.im⟩
def add (z w : GaussRat) : GaussRat := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GaussRat) : GaussRat := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GaussRat) : GaussRat :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def normSq (z : GaussRat) : QRat := z.re * z.re + z.im * z.im

instance : Zero GaussRat := ⟨zero⟩
instance : One GaussRat := ⟨one⟩
instance : Neg GaussRat := ⟨neg⟩
instance : Add GaussRat := ⟨add⟩
instance : Sub GaussRat := ⟨sub⟩
instance : Mul GaussRat := ⟨mul⟩

def pow (z : GaussRat) : Nat → GaussRat
  | 0 => one
  | k + 1 => z * pow z k

/-- Stereographic rational unit-circle point `((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`.
    Has exact norm squared `= 1` in `ℚ` for every `t : QRat`! -/
def stereoUnit (t : QRat) : GaussRat :=
  let n := t.num
  let d := (t.den : Int)
  let denomInt := d * d + n * n
  have hden : 0 < denomInt.toNat := by
    have hd : 0 < d := QRat.den_int_pos t
    have h1 : 0 < d * d := Int.mul_pos hd hd
    have h2 : 0 ≤ n * n := int_sq_nonneg n
    omega
  ⟨⟨d * d - n * n, denomInt.toNat, hden⟩, ⟨2 * d * n, denomInt.toNat, hden⟩⟩

theorem stereoUnit_normSq_eq_one (t : QRat) :
    (stereoUnit t).normSq ≈q QRat.one := by
  unfold stereoUnit normSq QRat.eqv QRat.one QRat.ofInt
  change (((t.den : Int) * (t.den : Int) - t.num * t.num) *
      ((t.den : Int) * (t.den : Int) - t.num * t.num) *
      ((((t.den : Int) * (t.den : Int) + t.num * t.num).toNat *
        ((t.den : Int) * (t.den : Int) + t.num * t.num).toNat : Nat) : Int) +
      (2 * (t.den : Int) * t.num) * (2 * (t.den : Int) * t.num) *
      ((((t.den : Int) * (t.den : Int) + t.num * t.num).toNat *
        ((t.den : Int) * (t.den : Int) + t.num * t.num).toNat : Nat) : Int)) *
      ((1 : Nat) : Int) =
    1 * (((((t.den : Int) * (t.den : Int) + t.num * t.num).toNat *
        ((t.den : Int) * (t.den : Int) + t.num * t.num).toNat) *
        (((t.den : Int) * (t.den : Int) + t.num * t.num).toNat *
        ((t.den : Int) * (t.den : Int) + t.num * t.num).toNat) : Nat) : Int)
  have hd : 0 < (t.den : Int) := QRat.den_int_pos t
  have h1 : 0 < (t.den : Int) * (t.den : Int) := Int.mul_pos hd hd
  have h2 : 0 ≤ t.num * t.num := int_sq_nonneg t.num
  have hD : 0 < (t.den : Int) * (t.den : Int) + t.num * t.num := by omega
  have hcast : (((t.den : Int) * (t.den : Int) + t.num * t.num).toNat : Int) =
      (t.den : Int) * (t.den : Int) + t.num * t.num :=
    Int.toNat_of_nonneg (Int.le_of_lt hD)
  simp only [Int.natCast_mul, hcast]
  grind

theorem normSq_nonneg (z : GaussRat) : QRat.zero ≤ z.normSq := by
  unfold normSq
  have h1 := QRat.sq_nonneg z.re
  have h2 := QRat.sq_nonneg z.im
  have hsum := QRat.add_le_add h1 h2
  have hz : QRat.zero ≤ QRat.zero + QRat.zero := by decide
  exact QRat.le_trans hz hsum

end GaussRat

def listSumProd : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 * p.2 + listSumProd ps

def listSumSq1 : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 * p.1 + listSumSq1 ps

def listSumSq2 : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.2 * p.2 + listSumSq2 ps

def listCrossSum (p : Int × Int) : List (Int × Int) → Int
  | [] => 0
  | q :: qs => (p.1 * q.2 - p.2 * q.1) * (p.1 * q.2 - p.2 * q.1) + listCrossSum p qs

theorem listCrossSum_nonneg (p : Int × Int) (l : List (Int × Int)) : 0 ≤ listCrossSum p l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons q qs ih =>
    unfold listCrossSum
    have hs := int_sq_nonneg (p.1 * q.2 - p.2 * q.1)
    omega

theorem listCrossSum_eq (p : Int × Int) (l : List (Int × Int)) :
    (p.1 * p.1) * listSumSq2 l + (p.2 * p.2) * listSumSq1 l -
      2 * (p.1 * p.2) * listSumProd l = listCrossSum p l := by
  induction l with
  | nil => simp [listSumSq1, listSumSq2, listSumProd, listCrossSum]
  | cons q qs ih =>
    simp only [listSumSq1, listSumSq2, listSumProd, listCrossSum]
    grind

theorem list_cauchy_schwarz_int_rec (l : List (Int × Int)) :
    listSumProd l * listSumProd l ≤ listSumSq1 l * listSumSq2 l := by
  induction l with
  | nil => simp [listSumProd, listSumSq1, listSumSq2]
  | cons p ps ih =>
    simp only [listSumProd, listSumSq1, listSumSq2]
    have hnn := listCrossSum_nonneg p ps
    have hid := listCrossSum_eq p ps
    grind

/-- Exact integer Cauchy-Schwarz on `List (Int × Int)`: `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`. -/
theorem list_cauchy_schwarz_int (xs : List (Int × Int)) :
    (xs.foldl (fun acc p => acc + p.1 * p.2) 0) *
      (xs.foldl (fun acc p => acc + p.1 * p.2) 0) ≤
    (xs.foldl (fun acc p => acc + p.1 * p.1) 0) *
      (xs.foldl (fun acc p => acc + p.2 * p.2) 0) := by
  have hfoldP : ∀ (l : List (Int × Int)) (a : Int),
      l.foldl (fun acc p => acc + p.1 * p.2) a = a + listSumProd l := by
    intro l; induction l with
    | nil => intro a; simp [listSumProd]
    | cons p ps ih => intro a; simp [List.foldl, listSumProd, ih]; omega
  have hfold1 : ∀ (l : List (Int × Int)) (a : Int),
      l.foldl (fun acc p => acc + p.1 * p.1) a = a + listSumSq1 l := by
    intro l; induction l with
    | nil => intro a; simp [listSumSq1]
    | cons p ps ih => intro a; simp [List.foldl, listSumSq1, ih]; omega
  have hfold2 : ∀ (l : List (Int × Int)) (a : Int),
      l.foldl (fun acc p => acc + p.2 * p.2) a = a + listSumSq2 l := by
    intro l; induction l with
    | nil => intro a; simp [listSumSq2]
    | cons p ps ih => intro a; simp [List.foldl, listSumSq2, ih]; omega
  rw [hfoldP, hfold1, hfold2, Int.zero_add, Int.zero_add, Int.zero_add]
  exact list_cauchy_schwarz_int_rec xs

/-- Exact Nat Cauchy-Schwarz on `List (Nat × Nat)`. -/
theorem list_cauchy_schwarz_nat (xs : List (Nat × Nat)) :
    (xs.foldl (fun acc p => acc + p.1 * p.2) 0) ^ 2 ≤
    (xs.foldl (fun acc p => acc + p.1 * p.1) 0) *
      (xs.foldl (fun acc p => acc + p.2 * p.2) 0) := by
  have h := list_cauchy_schwarz_int (xs.map fun p => ((p.1 : Int), (p.2 : Int)))
  have hP : ∀ (l : List (Nat × Nat)) (a : Nat),
      (l.map fun p => ((p.1 : Int), (p.2 : Int))).foldl (fun acc p => acc + p.1 * p.2) (a : Int) =
      ((l.foldl (fun acc p => acc + p.1 * p.2) a : Nat) : Int) := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons p ps ih =>
      intro a
      simp only [List.map, List.foldl]
      have : (a : Int) + (p.1 : Int) * (p.2 : Int) = ((a + p.1 * p.2 : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      rw [this, ih]
  have h1 : ∀ (l : List (Nat × Nat)) (a : Nat),
      (l.map fun p => ((p.1 : Int), (p.2 : Int))).foldl (fun acc p => acc + p.1 * p.1) (a : Int) =
      ((l.foldl (fun acc p => acc + p.1 * p.1) a : Nat) : Int) := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons p ps ih =>
      intro a
      simp only [List.map, List.foldl]
      have : (a : Int) + (p.1 : Int) * (p.1 : Int) = ((a + p.1 * p.1 : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      rw [this, ih]
  have h2 : ∀ (l : List (Nat × Nat)) (a : Nat),
      (l.map fun p => ((p.1 : Int), (p.2 : Int))).foldl (fun acc p => acc + p.2 * p.2) (a : Int) =
      ((l.foldl (fun acc p => acc + p.2 * p.2) a : Nat) : Int) := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons p ps ih =>
      intro a
      simp only [List.map, List.foldl]
      have : (a : Int) + (p.2 : Int) * (p.2 : Int) = ((a + p.2 * p.2 : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      rw [this, ih]
  have h0 : (0 : Int) = ((0 : Nat) : Int) := rfl
  rw [h0, hP, h1, h2] at h
  have hmulL : ((xs.foldl (fun acc p => acc + p.1 * p.2) 0 : Nat) : Int) *
      ((xs.foldl (fun acc p => acc + p.1 * p.2) 0 : Nat) : Int) =
      (((xs.foldl (fun acc p => acc + p.1 * p.2) 0) ^ 2 : Nat) : Int) := by
    rw [Nat.pow_two, Int.natCast_mul]
  have hmulR : ((xs.foldl (fun acc p => acc + p.1 * p.1) 0 : Nat) : Int) *
      ((xs.foldl (fun acc p => acc + p.2 * p.2) 0 : Nat) : Int) =
      (((xs.foldl (fun acc p => acc + p.1 * p.1) 0) *
        (xs.foldl (fun acc p => acc + p.2 * p.2) 0) : Nat) : Int) := by
    rw [Int.natCast_mul]
  rw [hmulL, hmulR] at h
  omega

end Wave8Crowns
