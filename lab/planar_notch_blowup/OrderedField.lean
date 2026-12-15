/-!
# Minimal Ordered-Field Interface (Zero-Mathlib)

Defines an abstract totally ordered commutative field `OrderedField R` extending Lean's
standard algebraic and order notations (`0, 1, +, -, *, /, ≤, <`), together with canonical
embeddings `ofNat`, `ofInt`, and `ofQ`, satisfied verbatim by `ℝ` and `ℚ`.
This allows all theorems in `NotchGeometry.lean` and `NotchBlowup.lean` to apply directly
to arbitrary real-valued midpoint potentials `f : S → ℝ` with zero Mathlib dependencies
and zero custom axioms.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace PlanarNotchBlowup

class OrderedField (R : Type) extends
    Zero R, One R, Add R, Neg R, Sub R, Mul R, Div R, LE R, LT R where
  inv : R → R
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
  div_eq_mul_inv : ∀ a b : R, a / b = a * inv b
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, -a + a = 0
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : R) ≠ 1
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : R}, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, (0 : R) ≤ a → (0 : R) ≤ b → (0 : R) ≤ a * b
  zero_lt_one : (0 : R) < 1

namespace OrderedField

variable {R : Type} [F : OrderedField R]

theorem add_zero (a : R) : a + 0 = a := by rw [F.add_comm, F.zero_add]
theorem add_right_neg (a : R) : a + -a = 0 := by rw [F.add_comm, F.add_left_neg]
theorem mul_one (a : R) : a * 1 = a := by rw [F.mul_comm, F.one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem zero_mul (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + 0 * a = 0 * a + 0 := by
    rw [← right_distrib, F.zero_add, add_zero]
  have h2 := congrArg (fun x => -((0 : R) * a) + x) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h2
  exact h2

theorem mul_zero (a : R) : a * 0 = 0 := by rw [F.mul_comm, zero_mul]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib, add_right_neg, zero_mul]
  have h2 := congrArg (fun x => -(a * b) + x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [F.mul_comm, neg_mul, F.mul_comm]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by rw [add_right_neg, F.add_left_neg]
  have h2 := congrArg (fun x => a + x) h
  rw [← F.add_assoc, add_right_neg, F.zero_add, ← F.add_assoc, add_right_neg, F.zero_add] at h2
  exact h2

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [F.add_assoc, ← F.add_assoc b (-a), F.add_comm b (-a), F.add_assoc (-a) b, ← F.add_assoc]
      _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
      _ = 0 := F.zero_add 0
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero] at h2
  exact h2.symm

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [F.add_comm a c, F.add_comm b c]; exact F.add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  F.le_trans (add_le_add_right h1 c) (F.add_le_add_left h2 b)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (F.lt_iff_le_not_le a b).mp h |>.1

theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact ((F.lt_iff_le_not_le a a).mp h).2 (F.le_refl a)

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  exact ⟨F.le_trans h1 h2.1, fun hca => h2.2 (F.le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  exact ⟨F.le_trans h1.1 h2, fun hca => h1.2 (F.le_trans h2 hca)⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨F.add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have := F.add_le_add_left hle (-c)
  rwa [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at this

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [F.add_comm a c, F.add_comm b c]; exact add_lt_add_left h c

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : (0 : R) ≤ b - a := by
  have := add_le_add_right h (-a)
  rw [add_right_neg, ← F.sub_eq_add_neg] at this; exact this

theorem le_of_sub_nonneg {a b : R} (h : (0 : R) ≤ b - a) : a ≤ b := by
  have := add_le_add_right h a
  rw [F.zero_add, F.sub_eq_add_neg, F.add_assoc, F.add_left_neg, add_zero] at this
  exact this

theorem sub_pos_of_lt {a b : R} (h : a < b) : (0 : R) < b - a := by
  have := add_lt_add_right h (-a)
  rw [add_right_neg, ← F.sub_eq_add_neg] at this; exact this

theorem lt_of_sub_pos {a b : R} (h : (0 : R) < b - a) : a < b := by
  have := add_lt_add_right h a
  rw [F.zero_add, F.sub_eq_add_neg, F.add_assoc, F.add_left_neg, add_zero] at this
  exact this

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : (0 : R) ≤ -a := by
  have := add_le_add_right h (-a)
  rwa [add_right_neg, F.zero_add] at this

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases F.le_total 0 a with ha | ha
  · exact F.mul_nonneg ha ha
  · have hna := neg_nonneg_of_nonpos ha
    have hsq := F.mul_nonneg hna hna
    rwa [neg_mul, mul_neg, neg_neg] at hsq

theorem mul_le_mul_of_nonneg_left {a b c : R} (hab : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  have h1 := F.mul_nonneg hc (sub_nonneg_of_le hab)
  rw [F.sub_eq_add_neg, F.left_distrib, mul_neg, ← F.sub_eq_add_neg] at h1
  exact le_of_sub_nonneg h1

theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [F.mul_comm a c, F.mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc

theorem mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.mul_nonneg (le_of_lt ha) (le_of_lt hb), fun hle => ?_⟩
  have hzero : a * b = 0 := F.le_antisymm hle (F.mul_nonneg (le_of_lt ha) (le_of_lt hb))
  have ha0 : a ≠ 0 := (ne_of_lt ha).symm
  have hb0 : b ≠ 0 := (ne_of_lt hb).symm
  have h1 : b = 0 := by
    calc b = 1 * b := (F.one_mul b).symm
      _ = (F.inv a * a) * b := by rw [F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha0]
      _ = F.inv a * (a * b) := F.mul_assoc _ _ _
      _ = F.inv a * 0 := by rw [hzero]
      _ = 0 := mul_zero _
  exact hb0 h1

theorem mul_lt_mul_of_pos_left {a b c : R} (hab : a < b) (hc : (0 : R) < c) : c * a < c * b := by
  have h1 := mul_pos hc (sub_pos_of_lt hab)
  rw [F.sub_eq_add_neg, F.left_distrib, mul_neg, ← F.sub_eq_add_neg] at h1
  exact lt_of_sub_pos h1

theorem mul_lt_mul_of_pos_right {a b c : R} (hab : a < b) (hc : (0 : R) < c) : a * c < b * c := by
  rw [F.mul_comm a c, F.mul_comm b c]; exact mul_lt_mul_of_pos_left hab hc

theorem inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < F.inv a := by
  rcases F.le_total (F.inv a) 0 with hle | hge
  · have hmul : a * F.inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    rw [F.mul_inv_cancel a (ne_of_lt ha).symm, mul_zero] at hmul
    exact absurd hmul ((F.lt_iff_le_not_le 0 1).mp F.zero_lt_one).2
  · rw [F.lt_iff_le_not_le]
    refine ⟨hge, fun h0 => ?_⟩
    have hi : F.inv a = 0 := F.le_antisymm h0 hge
    have : (1 : R) = 0 := by
      calc (1 : R) = a * F.inv a := (F.mul_inv_cancel a (ne_of_lt ha).symm).symm
        _ = a * 0 := by rw [hi]
        _ = 0 := mul_zero a
    exact F.zero_ne_one this.symm

/-- Canonical embedding of `Nat` into `R`. -/
def ofNat (R : Type) [OrderedField R] : Nat → R
  | 0 => 0
  | n + 1 => ofNat R n + 1

/-- Canonical embedding of `Int` into `R`. -/
def ofInt (R : Type) [OrderedField R] : Int → R
  | Int.ofNat n => ofNat R n
  | Int.negSucc n => -(ofNat R (n + 1))

/-- Canonical rational embedding `p / q` (for `q > 0`) into `R`. -/
def ofQ (R : Type) [OrderedField R] (p : Int) (q : Nat) : R :=
  ofInt R p / ofNat R q

theorem ofNat_add (m n : Nat) : ofNat R (m + n) = ofNat R m + ofNat R n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, ofNat, ih, ofNat, F.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat R (m * n) = ofNat R m * ofNat R n := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat, F.left_distrib, mul_one]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat R n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp only [ofNat, F.zero_add]; exact F.zero_lt_one
    | succ k =>
      have h1 := ih (Nat.succ_pos k)
      have h2 := add_lt_add_left F.zero_lt_one (ofNat R (k + 1))
      rw [add_zero] at h2
      exact lt_trans h1 h2

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat R n := by
  cases n with
  | zero => exact F.le_refl 0
  | succ k => exact le_of_lt (ofNat_pos (Nat.succ_pos k))

theorem ofInt_add (a b : Int) : ofInt R (a + b) = ofInt R a + ofInt R b := by
  have hsub : ∀ m n : Nat, ofInt R ((m : Int) - (n : Int)) = ofNat R m + -(ofNat R n) := by
    intro m n
    by_cases h : n ≤ m
    · have hk : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [hk]; change ofNat R (m - n) = ofNat R m + -(ofNat R n)
      have hmn : m - n + n = m := Nat.sub_add_cancel h
      have h1 : ofNat R (m - n) + ofNat R n = ofNat R m := by rw [← ofNat_add, hmn]
      have h2 := congrArg (fun x => x + -(ofNat R n)) h1
      rw [F.add_assoc, add_right_neg, add_zero] at h2
      exact h2
    · have hk : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
      rw [hk]; simp only [ofInt]
      have hnm : n - m - 1 + 1 + m = n := by omega
      have h1 : ofNat R (n - m - 1 + 1) + ofNat R m = ofNat R n := by rw [← ofNat_add, hnm]
      calc -(ofNat R (n - m - 1 + 1))
          = -(ofNat R (n - m - 1 + 1)) + 0 := (add_zero _).symm
        _ = -(ofNat R (n - m - 1 + 1)) + (ofNat R n + -(ofNat R n)) := by rw [add_right_neg]
        _ = -(ofNat R (n - m - 1 + 1)) + ((ofNat R (n - m - 1 + 1) + ofNat R m) + -(ofNat R n)) := by rw [← h1]
        _ = (-(ofNat R (n - m - 1 + 1)) + ofNat R (n - m - 1 + 1)) + (ofNat R m + -(ofNat R n)) := by
            rw [F.add_assoc (ofNat R _), ← F.add_assoc (-(ofNat R _))]
        _ = 0 + (ofNat R m + -(ofNat R n)) := by rw [F.add_left_neg]
        _ = ofNat R m + -(ofNat R n) := F.zero_add _
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n =>
      have : (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by omega
      change ofInt R ((m : Int) + Int.negSucc n) = _
      rw [this, hsub m (n + 1)]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have : Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by omega
      change ofInt R (Int.negSucc m + (n : Int)) = _
      rw [this, hsub n (m + 1), F.add_comm]; rfl
    | negSucc n =>
      have : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [this]; simp only [ofInt]
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, ofNat_add, neg_add]

theorem ofInt_neg (a : Int) : ofInt R (-a) = -(ofInt R a) := by
  have h : ofInt R a + ofInt R (-a) = 0 := by
    rw [← ofInt_add, Int.add_right_neg]; rfl
  have h2 := congrArg (fun x => -(ofInt R a) + x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero] at h2
  exact h2

theorem ofInt_sub (a b : Int) : ofInt R (a - b) = ofInt R a - ofInt R b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, F.sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : ofInt R (a * b) = ofInt R a * ofInt R b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h : (m : Int) * Int.negSucc n = -(((m * (n + 1) : Nat) : Int)) := by
        rw [Int.negSucc_eq, Int.mul_neg]; simp [Int.natCast_mul, Int.natCast_add]
      change ofInt R ((m : Int) * Int.negSucc n) = _
      rw [h, ofInt_neg]; change -(ofNat R (m * (n + 1))) = ofNat R m * -(ofNat R (n + 1))
      rw [ofNat_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * (n : Int) = -((((m + 1) * n : Nat) : Int)) := by
        rw [Int.negSucc_eq, Int.neg_mul]; simp [Int.natCast_mul, Int.natCast_add]
      change ofInt R (Int.negSucc m * (n : Int)) = _
      rw [h, ofInt_neg]; change -(ofNat R ((m + 1) * n)) = -(ofNat R (m + 1)) * ofNat R n
      rw [ofNat_mul, neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; simp [Int.natCast_mul, Int.natCast_add]
      rw [h]; change ofNat R ((m + 1) * (n + 1)) = -(ofNat R (m + 1)) * -(ofNat R (n + 1))
      rw [ofNat_mul, neg_mul, mul_neg, neg_neg]

theorem ofInt_le_ofInt {a b : Int} (h : a ≤ b) : ofInt R a ≤ ofInt R b := by
  have hk : b - a = ((b - a).toNat : Int) := by omega
  have hnn : (0 : R) ≤ ofInt R (b - a) := by rw [hk]; exact ofNat_nonneg _
  rw [ofInt_sub] at hnn
  exact le_of_sub_nonneg hnn

theorem ofInt_lt_ofInt {a b : Int} (h : a < b) : ofInt R a < ofInt R b := by
  have hk : b - a = ((b - a).toNat : Int) := by omega
  have hpos : 0 < (b - a).toNat := by omega
  have hp : (0 : R) < ofInt R (b - a) := by rw [hk]; exact ofNat_pos hpos
  rw [ofInt_sub] at hp
  exact lt_of_sub_pos hp

theorem ofQ_le_ofQ {p1 p2 : Int} {q1 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * (q2 : Int) ≤ p2 * (q1 : Int)) :
    ofQ R p1 q1 ≤ ofQ R p2 q2 := by
  unfold ofQ
  have h1 : ofInt R p1 * ofNat R q2 ≤ ofInt R p2 * ofNat R q1 := by
    have := ofInt_le_ofInt (R := R) h
    rwa [ofInt_mul, ofInt_mul] at this
  have hi1 : (0 : R) ≤ F.inv (ofNat R q1) := le_of_lt (inv_pos (ofNat_pos hq1))
  have hi2 : (0 : R) ≤ F.inv (ofNat R q2) := le_of_lt (inv_pos (ofNat_pos hq2))
  have h2 := mul_le_mul_of_nonneg_right h1 (F.mul_nonneg hi1 hi2)
  have hq1ne : ofNat R q1 ≠ 0 := (ne_of_lt (ofNat_pos hq1)).symm
  have hq2ne : ofNat R q2 ≠ 0 := (ne_of_lt (ofNat_pos hq2)).symm
  have hl : (ofInt R p1 * ofNat R q2) * (F.inv (ofNat R q1) * F.inv (ofNat R q2)) =
      ofInt R p1 / ofNat R q1 := by
    rw [F.div_eq_mul_inv, F.mul_assoc (ofInt R p1), ← F.mul_assoc (ofNat R q2),
        F.mul_comm (ofNat R q2) (F.inv (ofNat R q1)), F.mul_assoc (F.inv (ofNat R q1)),
        F.mul_inv_cancel _ hq2ne, mul_one]
  have hr : (ofInt R p2 * ofNat R q1) * (F.inv (ofNat R q1) * F.inv (ofNat R q2)) =
      ofInt R p2 / ofNat R q2 := by
    rw [F.div_eq_mul_inv, F.mul_assoc (ofInt R p2), ← F.mul_assoc (ofNat R q1),
        F.mul_inv_cancel _ hq1ne, F.one_mul]
  rwa [hl, hr] at h2

theorem ofQ_lt_ofQ {p1 p2 : Int} {q1 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * (q2 : Int) < p2 * (q1 : Int)) :
    ofQ R p1 q1 < ofQ R p2 q2 := by
  unfold ofQ
  have h1 : ofInt R p1 * ofNat R q2 < ofInt R p2 * ofNat R q1 := by
    have := ofInt_lt_ofInt (R := R) h
    rwa [ofInt_mul, ofInt_mul] at this
  have hi1 : (0 : R) < F.inv (ofNat R q1) := inv_pos (ofNat_pos hq1)
  have hi2 : (0 : R) < F.inv (ofNat R q2) := inv_pos (ofNat_pos hq2)
  have h2 := mul_lt_mul_of_pos_right h1 (mul_pos hi1 hi2)
  have hq1ne : ofNat R q1 ≠ 0 := (ne_of_lt (ofNat_pos hq1)).symm
  have hq2ne : ofNat R q2 ≠ 0 := (ne_of_lt (ofNat_pos hq2)).symm
  have hl : (ofInt R p1 * ofNat R q2) * (F.inv (ofNat R q1) * F.inv (ofNat R q2)) =
      ofInt R p1 / ofNat R q1 := by
    rw [F.div_eq_mul_inv, F.mul_assoc (ofInt R p1), ← F.mul_assoc (ofNat R q2),
        F.mul_comm (ofNat R q2) (F.inv (ofNat R q1)), F.mul_assoc (F.inv (ofNat R q1)),
        F.mul_inv_cancel _ hq2ne, mul_one]
  have hr : (ofInt R p2 * ofNat R q1) * (F.inv (ofNat R q1) * F.inv (ofNat R q2)) =
      ofInt R p2 / ofNat R q2 := by
    rw [F.div_eq_mul_inv, F.mul_assoc (ofInt R p2), ← F.mul_assoc (ofNat R q1),
        F.mul_inv_cancel _ hq1ne, F.one_mul]
  rwa [hl, hr] at h2

theorem ofQ_eq_ofQ {p1 p2 : Int} {q1 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * (q2 : Int) = p2 * (q1 : Int)) :
    ofQ R p1 q1 = ofQ R p2 q2 :=
  F.le_antisymm (ofQ_le_ofQ hq1 hq2 (by omega)) (ofQ_le_ofQ hq2 hq1 (by omega))

theorem ofQ_add {p1 p2 : Int} {q1 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2) :
    ofQ R p1 q1 + ofQ R p2 q2 = ofQ R (p1 * q2 + p2 * q1) (q1 * q2) := by
  have hq1ne : ofNat R q1 ≠ 0 := (ne_of_lt (ofNat_pos hq1)).symm
  have hq2ne : ofNat R q2 ≠ 0 := (ne_of_lt (ofNat_pos hq2)).symm
  have hq12 : 0 < q1 * q2 := Nat.mul_pos hq1 hq2
  have hq12ne : ofNat R (q1 * q2) ≠ 0 := (ne_of_lt (ofNat_pos hq12)).symm
  have hmul : (ofQ R p1 q1 + ofQ R p2 q2) * ofNat R (q1 * q2) =
      ofQ R (p1 * q2 + p2 * q1) (q1 * q2) * ofNat R (q1 * q2) := by
    unfold ofQ
    have hL : (ofInt R p1 / ofNat R q1 + ofInt R p2 / ofNat R q2) * ofNat R (q1 * q2) =
        ofInt R p1 * ofNat R q2 + ofInt R p2 * ofNat R q1 := by
      rw [F.div_eq_mul_inv, F.div_eq_mul_inv, right_distrib, ofNat_mul,
          F.mul_assoc (ofInt R p1), ← F.mul_assoc (F.inv (ofNat R q1)),
          F.mul_comm (F.inv (ofNat R q1)) (ofNat R q1), F.mul_inv_cancel _ hq1ne, F.one_mul,
          F.mul_assoc (ofInt R p2), F.mul_comm (ofNat R q1) (ofNat R q2),
          ← F.mul_assoc (F.inv (ofNat R q2)), F.mul_comm (F.inv (ofNat R q2)) (ofNat R q2),
          F.mul_inv_cancel _ hq2ne, F.one_mul]
    have hR : (ofInt R (p1 * q2 + p2 * q1) / ofNat R (q1 * q2)) * ofNat R (q1 * q2) =
        ofInt R p1 * ofNat R q2 + ofInt R p2 * ofNat R q1 := by
      rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hq12ne,
          mul_one, ofInt_add, ofInt_mul, ofInt_mul]; rfl
    rw [hL, hR]
  calc ofQ R p1 q1 + ofQ R p2 q2
      = (ofQ R p1 q1 + ofQ R p2 q2) * (ofNat R (q1 * q2) * F.inv (ofNat R (q1 * q2))) := by
        rw [F.mul_inv_cancel _ hq12ne, mul_one]
    _ = ((ofQ R p1 q1 + ofQ R p2 q2) * ofNat R (q1 * q2)) * F.inv (ofNat R (q1 * q2)) := (F.mul_assoc ..).symm
    _ = (ofQ R (p1 * q2 + p2 * q1) (q1 * q2) * ofNat R (q1 * q2)) * F.inv (ofNat R (q1 * q2)) := by rw [hmul]
    _ = ofQ R (p1 * q2 + p2 * q1) (q1 * q2) * (ofNat R (q1 * q2) * F.inv (ofNat R (q1 * q2))) := F.mul_assoc ..
    _ = ofQ R (p1 * q2 + p2 * q1) (q1 * q2) := by rw [F.mul_inv_cancel _ hq12ne, mul_one]

theorem ofQ_mul {p1 p2 : Int} {q1 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2) :
    ofQ R p1 q1 * ofQ R p2 q2 = ofQ R (p1 * p2) (q1 * q2) := by
  have hq1ne : ofNat R q1 ≠ 0 := (ne_of_lt (ofNat_pos hq1)).symm
  have hq2ne : ofNat R q2 ≠ 0 := (ne_of_lt (ofNat_pos hq2)).symm
  have hq12 : 0 < q1 * q2 := Nat.mul_pos hq1 hq2
  have hq12ne : ofNat R (q1 * q2) ≠ 0 := (ne_of_lt (ofNat_pos hq12)).symm
  have hmul : (ofQ R p1 q1 * ofQ R p2 q2) * ofNat R (q1 * q2) =
      ofQ R (p1 * p2) (q1 * q2) * ofNat R (q1 * q2) := by
    unfold ofQ
    have hL : (ofInt R p1 / ofNat R q1 * (ofInt R p2 / ofNat R q2)) * ofNat R (q1 * q2) =
        ofInt R p1 * ofInt R p2 := by
      have c1 : (ofInt R p1 / ofNat R q1) * ofNat R q1 = ofInt R p1 := by
        rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hq1ne, mul_one]
      have c2 : (ofInt R p2 / ofNat R q2) * ofNat R q2 = ofInt R p2 := by
        rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hq2ne, mul_one]
      rw [ofNat_mul]
      calc (ofInt R p1 / ofNat R q1 * (ofInt R p2 / ofNat R q2)) * (ofNat R q1 * ofNat R q2)
          = ((ofInt R p1 / ofNat R q1) * ofNat R q1) * ((ofInt R p2 / ofNat R q2) * ofNat R q2) := by
            rw [F.mul_assoc (ofInt R p1 / ofNat R q1),
                ← F.mul_assoc (ofInt R p2 / ofNat R q2) (ofNat R q1),
                F.mul_comm (ofInt R p2 / ofNat R q2) (ofNat R q1),
                F.mul_assoc (ofNat R q1), ← F.mul_assoc (ofInt R p1 / ofNat R q1)]
        _ = ofInt R p1 * ofInt R p2 := by rw [c1, c2]
    have hR : (ofInt R (p1 * p2) / ofNat R (q1 * q2)) * ofNat R (q1 * q2) =
        ofInt R p1 * ofInt R p2 := by
      rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hq12ne,
          mul_one, ofInt_mul]
    rw [hL, hR]
  calc ofQ R p1 q1 * ofQ R p2 q2
      = (ofQ R p1 q1 * ofQ R p2 q2) * (ofNat R (q1 * q2) * F.inv (ofNat R (q1 * q2))) := by
        rw [F.mul_inv_cancel _ hq12ne, mul_one]
    _ = ((ofQ R p1 q1 * ofQ R p2 q2) * ofNat R (q1 * q2)) * F.inv (ofNat R (q1 * q2)) := (F.mul_assoc ..).symm
    _ = (ofQ R (p1 * p2) (q1 * q2) * ofNat R (q1 * q2)) * F.inv (ofNat R (q1 * q2)) := by rw [hmul]
    _ = ofQ R (p1 * p2) (q1 * q2) * (ofNat R (q1 * q2) * F.inv (ofNat R (q1 * q2))) := F.mul_assoc ..
    _ = ofQ R (p1 * p2) (q1 * q2) := by rw [F.mul_inv_cancel _ hq12ne, mul_one]

theorem ofQ_one (p : Int) : ofQ R p 1 = ofInt R p := by
  unfold ofQ
  have h1 : ofNat R 1 = 1 := by simp only [ofNat, F.zero_add]
  rw [F.div_eq_mul_inv, h1]
  have hi : F.inv (1 : R) = 1 := by
    have := F.mul_inv_cancel (1 : R) F.zero_ne_one.symm
    rwa [F.one_mul] at this
  rw [hi, mul_one]

theorem two_le_of_add_le {a b c : R} (h : a + a ≤ b + c) (hb : b ≤ c) : a ≤ c := by
  have h2 : a + a ≤ c + c := F.le_trans h (add_le_add_right hb c)
  rcases F.le_total a c with hac | hca
  · exact hac
  · have hcc : c + c ≤ a + a := add_le_add hca hca
    have heq : a + a = c + c := F.le_antisymm h2 hcc
    have hsub : (a - c) + (a - c) = 0 := by
      have : (a + a) + -(c + c) = 0 := by rw [heq, add_right_neg]
      rw [neg_add] at this
      calc (a - c) + (a - c) = (a + -c) + (a + -c) := by rw [F.sub_eq_add_neg]
        _ = (a + a) + (-c + -c) := by
          rw [F.add_assoc a (-c), ← F.add_assoc (-c) a, F.add_comm (-c) a, F.add_assoc a (-c), ← F.add_assoc]
        _ = 0 := this
    have hnn : (0 : R) ≤ a - c := sub_nonneg_of_le hca
    have hle0 : a - c ≤ 0 := by
      have := add_le_add_right hnn (a - c)
      rw [F.zero_add, F.add_comm, hsub] at this
      exact this
    have h0 : a - c = 0 := F.le_antisymm hle0 hnn
    have : a = c := by
      have := congrArg (fun x => x + c) h0
      rw [F.sub_eq_add_neg, F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at this
      exact this
    rw [this]; exact F.le_refl c

end OrderedField

end PlanarNotchBlowup
