import Init

/- Arithmetic for the two-state interpolation certificate. No file I/O.
   The analytic interpolation estimate and the node data are hypotheses.
   All rational comparisons below use positive integer denominators. -/
namespace ReflectAllowance

-- a = 336557/500000, k = 4679/16384, H = a/(2k), r = 4743/16384.
-- 0 < k < 1/2 implies |g| = |H − 2a| ≤ H.
theorem basicSlopes :
    2 * 4679 < 16384 ∧
    500000 * 2 * 4679 < 336557 * 16384 ∧
    916 < 1000000 ∧ 1723 - 1711 ≤ 1711 := by decide

-- The transition slope 256(ht+b) has extremes at t = -5/4 and 3/4.
-- Both have absolute value < 1/2, hence < H.
theorem transitionSlopes :
    916 * 4743 ≤ 1723 * 20480 + 26 * 16384 ∧
    26 * 16384 ≤ 1723 * 12288 + 916 * 4743 ∧
    2 * 256 * (1723 * 20480 + 26 * 16384 - 916 * 4743) < 1000000 * 16384 ∧
    2 * 256 * (1723 * 12288 + 916 * 4743 - 26 * 16384) < 1000000 * 16384 := by
  decide

-- 3a/(4k^2) < 6.2, 3/k < 11, and 3e^2/a < 13.1 / 10^6.
theorem curvatureConstants :
    10 * 3 * 336557 * 16384^2 < 62 * 4 * 500000 * 4679^2 ∧
    3 * 16384 < 11 * 4679 ∧
    10000000 * 3 * 1711^2 * 500000 < 131 * 1000000^2 * 336557 := by
  decide

def ls : Nat := 15832645632
def lt : Nat := 15441088
def ds : Nat := 10 * 8 * 32768^2
def dt : Nat := 10000000 * 8 * 128^2
def den : Nat := ds * dt
def num (s t : Nat) : Nat := (62 * s + 110 * t) * dt + 131 * 4 * s * ds

-- A single ceiling is taken only after adding the two rational errors.
theorem errorInterval : 17 * den < num ls lt ∧ num ls lt < 18 * den := by
  decide

theorem allowance : (num ls lt + den - 1) / den = 18 := by
  decide

theorem errorCap (s t : Nat) (hs : s ≤ ls) (ht : t ≤ lt) :
    num s t ≤ 18 * den := by
  unfold num den ds dt
  unfold ls at hs
  unfold lt at ht
  omega

def scale : Nat := 1000000000000
def target : Nat := 580509635952

theorem floorIff (f total cost p : Nat) (hf : 0 < f) :
    p ≤ scale * (total - cost) / f ↔ p * f ≤ scale * (total - cost) :=
  Nat.le_div_iff_mul_le hf

-- The positive target forces total ≥ cost even with truncated Nat subtraction.
theorem nodeFromProduct (f total cost p : Nat) (hf : 0 < f) (hp : 0 < p)
    (h : p * f ≤ scale * (total - cost)) :
    p * f + scale * cost ≤ scale * total := by
  have hpos := Nat.mul_pos hp hf
  unfold scale at *
  omega

theorem nodeFromFloor (f total cost p : Nat) (hf : 0 < f) (hp : 0 < p)
    (h : p ≤ scale * (total - cost) / f) :
    p * f + scale * cost ≤ scale * total :=
  nodeFromProduct f total cost p hf hp ((floorIff f total cost p hf).mp h)

theorem nodeExact (f total : Nat) (hf : 0 < f)
    (h : 580509635952 ≤ 1000000000000 * (total - 18) / f) :
    580509635952 * f + 18000000000000 ≤ 1000000000000 * total :=
  nodeFromFloor f total 18 target hf (by decide) h

-- The interpolation loss is expressed before the ceiling.
theorem nodeWithError (f total s t p : Nat) (hf : 0 < f) (hp : 0 < p)
    (hs : s ≤ ls) (ht : t ≤ lt)
    (h : p ≤ scale * (total - 18) / f) :
    p * f * den + scale * num s t ≤ scale * total * den := by
  have a := Nat.mul_le_mul_right den (nodeFromFloor f total 18 p hf hp h)
  have b := Nat.mul_le_mul_left scale (errorCap s t hs ht)
  rw [Nat.add_mul, Nat.mul_assoc scale 18] at a
  exact Nat.le_trans (Nat.add_le_add_left b _) a

end ReflectAllowance

#print axioms ReflectAllowance.basicSlopes
#print axioms ReflectAllowance.transitionSlopes
#print axioms ReflectAllowance.curvatureConstants
#print axioms ReflectAllowance.errorInterval
#print axioms ReflectAllowance.allowance
#print axioms ReflectAllowance.errorCap
#print axioms ReflectAllowance.floorIff
#print axioms ReflectAllowance.nodeFromProduct
#print axioms ReflectAllowance.nodeFromFloor
#print axioms ReflectAllowance.nodeExact
#print axioms ReflectAllowance.nodeWithError
