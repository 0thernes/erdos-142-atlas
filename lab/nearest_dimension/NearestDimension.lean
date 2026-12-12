import Std

/-!
# Nearest-integer rounding in the Behrend dimension

Theorems `uniqueDimension` and `nearestMax` certify a strict maximum at
N = 69, d = 3 conditional on `SquareLog`. This separates the exact ordered
ring argument from the real logarithm and square root identities.
See README.md for the short analytic bridge.
-/

open Lean.Grind Std
namespace NearestDimension

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

open OrderedRing
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 600000

private theorem squareMono {x y : R} (hz : 0 ≤ x) (h : x ≤ y) :
    x*x ≤ y*y := by
  have h1 := mul_le_mul_of_nonneg_right h hz
  have h2 := mul_le_mul_of_nonneg_left h (by grind : 0 ≤ y)
  grind

private theorem tail {x d : R} (hx : 0 ≤ x)
    (h : 2*x ≤ 2*d+1) (g : 2*d ≤ 2*x+1) (hd : 4 ≤ d ∨ x ≤ d) :
    32*x*(x-d)^2 ≤ 9*d := by
  have h1 : 0 ≤ 1+2*(x-d) := by grind
  have h2 : 0 ≤ 1-2*(x-d) := by grind
  have pr := mul_nonneg h1 h2
  have b : 4*(x-d)^2 ≤ 1 := by grind
  have a := mul_le_mul_of_nonneg_left b hx
  grind

private theorem smallOne {x : R} (h : 1 ≤ x) (hu : x*x ≤ 2) :
    32*x*(x-1)^2 ≤ 9 := by
  have t : 50*x ≤ 71 := by
    by_cases hh : 50*x ≤ 71
    · exact hh
    have c := squareMono (by grind : (0:R) ≤ 71) (by grind : 71 ≤ 50*x)
    grind
  have b := squareMono (by grind : 0 ≤ 50*(x-1)) (by grind : 50*(x-1) ≤ 21)
  have a := mul_le_mul_of_nonneg_left b (by grind : 0 ≤ x)
  grind

/-- The analytic input. For x = sqrt(2 log₂ n), take binary logarithms
of the comparisons of integer powers. The exponents a,b are naturals. -/
structure SquareLog (n : Nat) (x : R) : Prop where
  nonneg : 0 ≤ x
  le (a b : Nat) : 0 < b → n^b ≤ 2^a → (b:R)*x*x ≤ 2*(a:R)
  lt (a b : Nat) : 0 < b → n^b < 2^a → (b:R)*x*x < 2*(a:R)
  gt (a b : Nat) : 0 < b → 2^a < n^b → 2*(a:R) < (b:R)*x*x

private theorem oneBound {n : Nat} {x : R} (H : SquareLog n x)
    (hx : 2*x ≤ 3) : x*x ≤ 2 := by
  have hn : n ≤ 2 := by
    by_cases h : n ≤ 2
    · exact h
    have hp := Nat.lt_of_lt_of_le (by decide : 2^9 < 3^8) (Nat.pow_le_pow_left (by omega : 3 ≤ n) 8)
    have he := H.gt 9 8 (by decide) hp
    have hz := H.nonneg
    have hs := squareMono (by grind : 0 ≤ 2*x) hx
    grind
  have he := H.le 1 1 (by decide) (by simpa using hn)
  grind

private theorem twoBound {n : Nat} {x : R} (H : SquareLog n x)
    (hx : 2*x ≤ 5) : x*x ≤ 6 := by
  have hn : n ≤ 8 := by
    by_cases h : n ≤ 8
    · exact h
    have hp := Nat.lt_of_lt_of_le (by decide : 2^25 < 9^8) (Nat.pow_le_pow_left (by omega : 9 ≤ n) 8)
    have he := H.gt 25 8 (by decide) hp
    have hz := H.nonneg
    have hs := squareMono (by grind : 0 ≤ 2*x) hx
    grind
  have he := H.le 3 1 (by decide) (by simpa using hn)
  grind

private theorem smallTwo {x : R} (h : 2 ≤ x) (hu : x*x ≤ 6) :
    32*x*(x-2)^2 ≤ 18 := by
  have t : 20*x ≤ 49 := by
    by_cases hh : 20*x ≤ 49
    · exact hh
    have c := squareMono (by grind : (0:R) ≤ 49) (by grind : 49 ≤ 20*x)
    grind
  have b := squareMono (by grind : 0 ≤ 20*(x-2)) (by grind : 20*(x-2) ≤ 9)
  have a := mul_le_mul_of_nonneg_left b (by grind : 0 ≤ x)
  grind

private theorem smallThree {x : R} (h : 3 ≤ x) (hu : 11*x*x < 134) :
    32*x*(x-3)^2 ≤ 27 := by
  have t : 1000*x ≤ 3491 := by
    by_cases hh : 1000*x ≤ 3491
    · exact hh
    have c := squareMono (by grind : (0:R) ≤ 3491) (by grind : 3491 ≤ 1000*x)
    grind
  have b := squareMono (by grind : 0 ≤ 1000*(x-3)) (by grind : 1000*(x-3) ≤ 491)
  have a := mul_le_mul_of_nonneg_left b (by grind : 0 ≤ x)
  grind

private theorem threeBound {n : Nat} {x : R} (H : SquareLog n x)
    (hx : 2*x ≤ 7) (hn : n ≠ 69) : 11*x*x < 134 := by
  by_cases h : n ≤ 68
  · have hp := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h 11) (by decide : 68^11 < 2^67)
    have he := H.lt 67 11 (by decide) hp
    grind
  have hp := Nat.lt_of_lt_of_le (by decide : 2^49 < 70^8) (Nat.pow_le_pow_left (by omega : 70 ≤ n) 8)
  have he := H.gt 49 8 (by decide) hp
  have hz := H.nonneg
  have hs := squareMono (by grind : 0 ≤ 2*x) hx
  grind

theorem peak {x : R} (H : SquareLog 69 x) :
    5 < 2*x ∧ 2*x < 7 ∧ 27 < 32*x*(x-3)^2 := by
  have hl := H.gt 226 37 (by decide) (by decide)
  have hu := H.lt 49 8 (by decide) (by decide)
  have hz := H.nonneg
  have t : 699 ≤ 200*x := by
    by_cases hh : 699 ≤ 200*x
    · exact hh
    have c := squareMono (by grind : 0 ≤ 200*x) (by grind : 200*x ≤ 699)
    grind
  have s : 2*x < 7 := by
    by_cases hh : 2*x < 7
    · exact hh
    have c := squareMono (by grind : (0:R) ≤ 7) (by grind : 7 ≤ 2*x)
    grind
  have b := squareMono (by grind : (0:R) ≤ 99) (by grind : 99 ≤ 200*(x-3))
  have a := mul_le_mul_of_nonneg_left b hz
  grind

private theorem splitDimension (d : Nat) (h : 0 < d) :
    (d : R) = 1 ∨ (d : R) = 2 ∨ (d : R) = 3 ∨ (4:R) ≤ (d : R) := by
  have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d := by omega
  rcases cases with e | e | e | e
  · subst d
    grind
  · subst d
    grind
  · subst d
    grind
  · have eq : d = (d-4)+4 := by omega
    rw [eq]
    grind

/-- A nearest positive integer, including either tie choice. -/
def Nearest (x : R) (d : Nat) : Prop :=
  0 < d ∧ 2*(d:R) ≤ 2*x+1 ∧ 2*x ≤ 2*(d:R)+1

theorem uniqueDimension {x : R} (H : SquareLog 69 x) (d : Nat) :
    Nearest x d ↔ d = 3 := by
  unfold Nearest
  have a := (peak H).1
  have b := (peak H).2.1
  constructor
  · rintro ⟨hd, lo, hi⟩
    have c : d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d := by omega
    rcases c with e | e | e | e
    · subst d
      grind
    · subst d
      grind
    · exact e
    · have eq : d = (d-4)+4 := by omega
      rw [eq] at lo
      grind
  · intro e
    subst d
    grind

/-- Covers every positive integer dimension. Ties are allowed in either direction. -/
theorem offPeak {n : Nat} {x d : R} (H : SquareLog n x)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d)
    (lo : 2*d ≤ 2*x+1) (hi : 2*x ≤ 2*d+1) (hn : n ≠ 69) :
    32*x*(x-d)^2 ≤ 9*d := by
  by_cases h : x ≤ d
  · exact tail H.nonneg hi lo (.inr h)
  rcases hd with e | e | e | e
  · subst d
    have p := smallOne (by grind : 1 ≤ x) (oneBound H (by grind))
    grind
  · subst d
    have p := smallTwo (by grind : 2 ≤ x) (twoBound H (by grind))
    grind
  · subst d
    have p := smallThree (by grind : 3 ≤ x) (threeBound H (by grind) hn)
    grind
  · exact tail H.nonneg hi lo (.inl e)

/-- Strict comparison after clearing the positive denominators d and 3. -/
theorem strictMax {n : Nat} {x d y : R} (H : SquareLog n x) (Y : SquareLog 69 y)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d)
    (lo : 2*d ≤ 2*x+1) (hi : 2*x ≤ 2*d+1) (hn : n ≠ 69) :
    3*x*(x-d)^2 < d*y*(y-3)^2 := by
  have a := offPeak H hd lo hi hn
  have b := mul_lt_mul_of_pos_left (peak Y).2.2 (by grind : 0 < d)
  grind

/-- For any other interval length and any nearest positive dimension,
the normalized loss is strictly smaller than the value at 69. -/
theorem nearestMax {n d : Nat} {x y : R}
    (H : SquareLog n x) (Y : SquareLog 69 y) (D : Nearest x d) (hn : n ≠ 69) :
    3*x*(x-(d:R))^2 < (d:R)*y*(y-3)^2 :=
  strictMax H Y (splitDimension d D.1) D.2.1 D.2.2 hn

#print axioms peak
#print axioms uniqueDimension
#print axioms offPeak
#print axioms nearestMax
end NearestDimension
