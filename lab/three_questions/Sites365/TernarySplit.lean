import Std

/-!
Arithmetic progressions on 365 sites.
The interval rank bounds and the complement search are explicit hypotheses.
No external computation is introduced as an axiom.
-/
namespace TernarySplit
abbrev Word := Nat → Bool
def count (A : Word) : Nat → Nat
| 0 => 0
| n + 1 => count A n + (A n).toNat

def Free (n : Nat) (A : Word) : Prop :=
  ∀ x y z : Nat, x < y → y < z → z < n → x + z = 2 * y →
    A x = true → A y = true → A z = true → False

def noLine (x y z : Nat) : Prop :=
  x + y ≠ 2 * z ∧ x + z ≠ 2 * y ∧ y + z ≠ 2 * x

def cls (A : Word) (r i : Nat) := A (3*i+r)

theorem fullBlocks (A : Word) (q : Nat) :
    count A (3*q) = count (cls A 0) q + count (cls A 1) q + count (cls A 2) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show 3*(q+1)=3*q+3 by omega]
    simp only [count, cls, Nat.add_zero] at *
    omega

theorem decompose (A : Word) :
    count A 365 = count (cls A 0) 122 + count (cls A 1) 122 + count (cls A 2) 121 := by
  have h := fullBlocks A 121
  change count A 363 = _ at h
  change count A 363 + (A 363).toNat + (A 364).toNat =
    count (cls A 0) 121 + (A 363).toNat +
    (count (cls A 1) 121 + (A 364).toNat) + count (cls A 2) 121
  omega

theorem classFree (A : Word) (h : Free 365 A) (r n : Nat) (hr : 3*n+r ≤ 367) :
    Free n (cls A r) := by
  intro x y z hxy hyz hz he
  exact h (3*x+r) (3*y+r) (3*z+r) (by omega) (by omega) (by omega) (by omega)

theorem crossFree (A : Word) (h : Free 365 A)
    (x y z : Nat) (hx : x < 122) (hy : y < 122) (hz : z < 121)
    (ax : cls A 0 x = true) (ay : cls A 1 y = true) (az : cls A 2 z = true) :
    noLine (3*x) (3*y+1) (3*z+2) := by
  have neq₁ := h (3*x) (3*y+1) (3*z+2)
  have neq₂ := h (3*x) (3*z+2) (3*y+1)
  have neq₃ := h (3*y+1) (3*x) (3*z+2)
  have neq₄ := h (3*y+1) (3*z+2) (3*x)
  have neq₅ := h (3*z+2) (3*x) (3*y+1)
  have neq₆ := h (3*z+2) (3*y+1) (3*x)
  constructor
  · intro hsum
    by_cases hlt : 3*x < 3*y+1
    · exact neq₂ (by omega) (by omega) (by omega) (by omega) ax az ay
    · exact neq₄ (by omega) (by omega) (by omega) (by omega) ay az ax
  constructor
  · intro hsum
    by_cases hlt : 3*x < 3*z+2
    · exact neq₁ (by omega) (by omega) (by omega) (by omega) ax ay az
    · exact neq₆ (by omega) (by omega) (by omega) (by omega) az ay ax
  · intro hsum
    by_cases hlt : 3*y+1 < 3*z+2
    · exact neq₃ (by omega) (by omega) (by omega) (by omega) ay ax az
    · exact neq₅ (by omega) (by omega) (by omega) (by omega) az ax ay

def reflected (A : Word) (x : Nat) := A (364-x)

theorem reflectFree (A : Word) (h : Free 365 A) : Free 365 (reflected A) := by
  intro x y z hxy hyz hz he hx hy ha
  exact h (364-z) (364-y) (364-x) (by omega) (by omega) (by omega) (by omega) ha hy hx

theorem split (A : Word) (m n : Nat) :
    count A (m+n) = count A m + count (fun i => A (m+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    change count A (m+n) + _ = _
    rw [ih]
    simp only [count, Nat.add_assoc]

theorem rev (A : Word) (n : Nat) : count (fun i => A (n-1-i)) n = count A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := split (fun i => A (n-i)) 1 n
    rw [Nat.add_comm 1 n] at hh
    have e : (fun i => A (n-(1+i))) = (fun i => A (n-1-i)) := by
      funext i; congr 1; omega
    rw [e, ih] at hh
    change count (fun i => A (n-i)) (n+1) = _
    rw [hh]
    simp only [count, Nat.sub_zero, Nat.add_zero, Nat.add_comm]

theorem rev0 (A : Word) :
    count (cls (reflected A) 0) 122 = count (cls A 1) 122 := by
  have eq : ∀ n, n ≤ 122 → count (cls (reflected A) 0) n =
      count (fun i => cls A 1 (121-i)) n := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [count, count, ih (by omega)]
      have h : cls (reflected A) 0 n = cls A 1 (121-n) := by
        unfold cls reflected
        congr 1
        omega
      rw [h]
  rw [eq 122 (by decide)]
  exact rev (cls A 1) 122

def Cross (X Y Z : Word) : Prop :=
  ∀ x y z, x < 122 → y < 122 → z < 121 →
    X x = true → Y y = true → Z z = true → noLine (3*x) (3*y+1) (3*z+2)

def RankBound (n k : Nat) := ∀ A : Word, Free n A → count A n ≤ k

/-- The two ordered residual searches after fixing a 32-point first class. -/
def Excluded : Prop :=
  ∀ X Y Z : Word, Free 122 X → Free 122 Y → Free 121 Z → Cross X Y Z →
    count X 122 = 32 → count Y 122 + count Z 121 = 33 →
    ((1 ≤ count Y 122 ∧ count Y 122 ≤ 16 ∧ 17 ≤ count Z 121) ∨
     (1 ≤ count Z 121 ∧ count Z 121 ≤ 16 ∧ 17 ≤ count Y 122)) → False

theorem noFull (small : RankBound 121 31) (big : RankBound 122 32) (search : Excluded)
    (A : Word) (h : Free 365 A) (hc : count A 365 = 65) :
    count (cls A 0) 122 ≤ 31 := by
  have h0 := classFree A h 0 122 (by decide)
  have h1 := classFree A h 1 122 (by decide)
  have h2 := classFree A h 2 121 (by decide)
  have b0 := big _ h0
  have b1 := big _ h1
  have b2 := small _ h2
  have t := decompose A
  by_cases e : count (cls A 0) 122 = 32
  · exact False.elim (search _ _ _ h0 h1 h2 (crossFree A h) e (by omega) (by omega))
  · omega

theorem profile (small : RankBound 121 31) (big : RankBound 122 32) (search : Excluded)
    (A : Word) (h : Free 365 A) (hc : count A 365 = 65) :
    (3 ≤ count (cls A 0) 122 ∧ count (cls A 0) 122 ≤ 31) ∧
    (3 ≤ count (cls A 1) 122 ∧ count (cls A 1) 122 ≤ 31) ∧
    (3 ≤ count (cls A 2) 121 ∧ count (cls A 2) 121 ≤ 31) := by
  have b0 := noFull small big search A h hc
  have b1 := noFull small big search (reflected A) (reflectFree A h) ((rev A 365).trans hc)
  rw [rev0] at b1
  have b2 := small _ (classFree A h 2 121 (by decide))
  have t := decompose A
  omega

/-- The lower bound and the two full rows use direct ternary digits. -/
def seed : Nat → Word
  | 0 => fun x => x == 0
  | d + 1 => fun x => decide (x % 3 < 2) && seed d (x / 3)

theorem seedMidpoint (d : Nat) :
    ∀ x y z, x + z = 2*y → seed d x = true → seed d y = true →
      seed d z = true → x = y ∧ y = z := by
  induction d with
  | zero =>
    intro x y z _ hx hy hz
    simp [seed] at hx hy hz
    omega
  | succ d ih =>
    intro x y z eq hx hy hz
    simp only [seed, Bool.and_eq_true, decide_eq_true_eq] at hx hy hz
    have e : x / 3 + z / 3 = 2 * (y / 3) := by omega
    have a := ih _ _ _ e hx.2 hy.2 hz.2
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem lowerWitness :
    Free 365 (seed 6) ∧ count (seed 6) 365 = 64 ∧
    count (cls (seed 6) 0) 122 = 32 ∧ count (cls (seed 6) 1) 122 = 32 ∧
    count (cls (seed 6) 2) 121 = 0 := by
  constructor
  · intro x y z hxy _ _ e hx hy hz
    exact (Nat.ne_of_lt hxy) (seedMidpoint 6 _ _ _ e hx hy hz).1
  · decide +kernel

#print axioms lowerWitness

#print axioms profile
end TernarySplit
